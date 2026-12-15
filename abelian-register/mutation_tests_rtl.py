"""Inject four independent faults into freshly elaborated exact256 JSON.

Run `python3 -B mutation_tests_rtl.py > rtl_faults.json` with YOSYS on PATH
or set to the chosen executable. Set PYTHONPATH if the Yosys wrapper needs it.
The original Verilog and the original equivalence checker are read-only here.
"""
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import verify_rtl


TOP = "exact256"
ELABORATE = "read_verilog adder_tree.v; hierarchy -top exact256; proc; flatten; write_json raw.json"


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def unique(items, label):
    selected = list(items)
    check(len(selected) == 1, f"expected one {label}, found {len(selected)}")
    return selected[0]


def adders(net):
    return (cell for cell in net["cells"].values() if cell["type"] == "$add")


def first_adder(net):
    samples = net["ports"]["samples"]["bits"]
    return unique((c for c in adders(net)
                   if c["connections"]["A"] == samples[:8] + ["0"]*8
                   and c["connections"]["B"] == samples[8:16] + ["0"]*8),
                  "16-bit adder directly combining lanes 0 and 1")


def wrong_lane(net):
    foreign = net["ports"]["samples"]["bits"][8]
    first_adder(net)["connections"]["A"][0] = foreign
    return f"cone reaches unsupplied or undefined bit {foreign}"


def truncated_sum(net):
    child = first_adder(net)
    full = child["connections"]["Y"]
    check(len(full) == 16, "first sum width has changed")
    parent = unique((c for c in adders(net) if c["connections"]["A"] == full),
                    "next-level consumer of the first sum")
    # Port widths and physical links are changed together. This is a valid
    # unsigned eight-bit intermediate, not a malformed width declaration.
    child["connections"]["Y"] = full[:8]
    child["parameters"]["Y_WIDTH"] = format(8, "032b")
    parent["connections"]["A"] = full[:8]
    parent["parameters"]["A_WIDTH"] = format(8, "032b")
    return "exact256: sum may wrap at depth 1"


def wrong_offset(net):
    report = net["ports"]["report"]["bits"]
    post = unique((c for c in adders(net) if c["connections"]["Y"][:16] == report),
                  "report adder")
    offset = post["connections"]["B"]
    check(all(bit == "0" for bit in offset), "baseline offset is not zero")
    offset[0] = "1"
    return "exact256: output decoder does not match"


def decoder_bypass(net):
    raw = net["ports"]["samples"]["bits"][0]
    report = net["ports"]["report"]["bits"]
    alias = net["netnames"]["report"]["bits"]
    check(report == alias, "port and its public wire differ before mutation")
    report[10] = alias[10] = raw
    return f"cone reaches unsupplied or undefined bit {raw}"


# The listed byte values occupy low-order lanes; all remaining lanes are zero.
CASES = (
    ("cross_lane_connection", wrong_lane, [1], 0),
    ("eight_bit_partial_sum", truncated_sum, [255, 1], 0),
    ("decoder_offset_plus_one", wrong_offset, [], 1),
    ("decoder_input_bypass", decoder_bypass, [1], 1025),
)


def yosys(command, directory, env, quiet):
    exe = env.get("YOSYS", "yosys")
    args = [exe, "-q"] if quiet else [exe, "-Q", "-T"]
    return subprocess.run([*args, "-p", command], cwd=directory, env=env, check=True,
                          stdout=subprocess.PIPE, text=True).stdout


def simulate(filename, witnesses, directory, env):
    commands = [f"read_json {filename}"]
    for samples in witnesses:
        encoded = int.from_bytes(bytes(samples), "little")
        commands.append(f"eval -set samples 2048'h{encoded:x} -show report")
    log = yosys("; ".join(commands), directory, env, quiet=False)
    values = re.findall(r"^Eval result: \\report = 16'([01]{16})\.$", log, re.MULTILINE)
    check(len(values) == len(witnesses), "Yosys did not return every binary report")
    return [int(v, 2) for v in values]


def run():
    here = Path(__file__).resolve().parent
    rtl = (here / "adder_tree.v").read_bytes()
    env = dict(os.environ, RAYON_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
    results = {}
    with TemporaryDirectory() as path:
        tmp = Path(path)
        (tmp / "adder_tree.v").write_bytes(rtl)
        yosys(ELABORATE, tmp, env, quiet=True)
        original = json.loads((tmp / "raw.json").read_bytes())
        baseline = verify_rtl.verify(TOP, original["modules"][TOP])
        check(baseline["worst_absolute_error"] == 0, "baseline was not an exact adder")
        healthy = simulate("raw.json", [case[2] for case in CASES], tmp, env)

        for (name, mutate, samples, expected_fault), correct in zip(CASES, healthy):
            check(correct == sum(samples), f"{name}: unexpected baseline witness result")
            damaged = deepcopy(original)
            net = damaged["modules"][TOP]
            expected_error = mutate(net)
            # The patched netlist must still be evaluable by Yosys, and the
            # selected input must exhibit the specified mathematical error.
            (tmp / "mutant.json").write_text(json.dumps(damaged))
            actual, = simulate("mutant.json", [samples], tmp, env)
            check(actual == expected_fault and actual != correct,
                  f"{name}: mutant witness gave {actual}, expected {expected_fault}")
            try:
                verify_rtl.verify(TOP, net)
            except ValueError as error:
                if str(error) != expected_error:
                    raise RuntimeError(f"{name}: rejection for an unexpected reason") from error
            else:
                raise RuntimeError(f"{name}: the checker accepted the faulty circuit")
            results[name] = {
                "checker_outcome": "rejected", "diagnostic": expected_error,
                "witness_low_order_bytes": samples, "all_other_bytes": 0,
                "yosys_original_report": correct, "yosys_mutated_report": actual,
            }

    return {
        "top": TOP, "rtl_sha256": sha256(rtl).hexdigest(),
        "checker_sha256": sha256((here / "verify_rtl.py").read_bytes()).hexdigest(),
        "yosys_creator": original["creator"].partition(" (")[0], "elaboration": ELABORATE,
        "original_full_input_check": "passed", "faults": results,
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
