"""Check the LUT4 JSON against a pre-ABC gate network via ABC's miter command."""
from pathlib import Path
import os
import json
from shutil import copyfile
import subprocess
from tempfile import TemporaryDirectory

from split_chips import require


INPUTS = [f"samples[{i}]" for i in range(2048)]
OUTPUTS = [f"report[{i}]" for i in range(16)]


def to_blif(net, path, invert=False):
    ports = net["ports"]
    ins, outs = ports["samples"], ports["report"]
    require(set(ports) == {"samples", "report"} and ins["direction"] == "input"
            and outs["direction"] == "output", "port mismatch")
    require(len(ins["bits"]) == len(set(ins["bits"])) == 2048
            and len(outs["bits"]) == 16, "port widths")
    names = dict(zip(ins["bits"], INPUTS))
    names.update({"0": "zero", "1": "one"})
    gates = {}
    for cell in net["cells"].values():
        if cell["type"] == "$scopeinfo":
            continue
        require(cell["type"] == "$lut", "unexpected cell")
        con = cell["connections"]
        y, = con["Y"]
        xs = con["A"]
        table = cell["parameters"]["LUT"]
        require(isinstance(y, int) and y not in names and 1 <= len(xs) <= 4
                and len(table) == 1 << len(xs) and set(table) <= {"0", "1"}, "bad LUT")
        names[y] = f"n{y}"
        gates[y] = xs, int(table, 2)

    with path.open("w", encoding="ascii") as f:
        print(".model mapped", file=f)
        print(".inputs", *INPUTS, file=f)
        print(".outputs", *OUTPUTS, file=f)
        print(".names one\n1\n.names zero", file=f)
        for y, (xs, word) in gates.items():
            print(".names", *(names[x] for x in xs), names[y], file=f)
            for m in range(1 << len(xs)):
                if word >> m & 1:
                    print("".join(str(m >> j & 1) for j in range(len(xs))), 1, file=f)
        for i, x in enumerate(outs["bits"]):
            print(".names", names[x], OUTPUTS[i], file=f)
            print("0 1" if invert and i == 8 else "1 1", file=f)
        print(".end", file=f)
    return len(gates)


def lines(path):
    return [s.split() for s in path.read_text().replace("\\\n", " ").splitlines()
            if s.strip() and not s.lstrip().startswith("#")]


def check(top, source=None):
    with TemporaryDirectory() as tmp:
        root = Path(tmp)

        def run(cmd):
            subprocess.run([os.environ.get("YOSYS", "yosys"), "-q", "-p", cmd],
                           cwd=tmp, check=True)

        if source is None:
            files = ["adder_tree.v", "split_tree.v"]
            for name in files:
                copyfile(Path(__file__).with_name(name), root / name)
        else:
            files = ["generated.v"]
            (root / files[0]).write_text(source)
        synth = f"read_verilog {' '.join(files)}; synth -flatten -top {top} -lut 4"
        run(synth + "; write_json mapped.json")
        net = json.loads((root / "mapped.json").read_text())["modules"][top]
        count = to_blif(net, root / "mapped.blif")
        run(synth + " -run :fine; opt -fast -full; memory_map; opt -full; "
            "techmap; opt -fast; write_blif gold.blif")
        gold = lines(root / "gold.blif")
        require(gold[:3] == [[".model", top], [".inputs", *INPUTS], [".outputs", *OUTPUTS]]
                and gold[-1] == [".end"], "reference interface")
        # Run the linked ABC even on builds that have no standalone ABC executable.
        (root / "probe.v").write_text("module pin(input a,b,output c); assign c=a^b; endmodule\n")

        def compare(name, bit):
            run("read_verilog probe.v; techmap; abc -lut 4 -script +write_blif,setup.blif;"
                f"miter,gold.blif,{name}.blif;strash;ifraig;write_blif,{name}_check.blif;"
                "read_blif,setup.blif")
            raw = lines(root / (name + "_check.blif"))
            require(raw[0] == [".model", top + "_mapped_miter"]
                    and raw[1] == [".inputs", *sorted(INPUTS)]
                    and raw[2:] == [[".outputs", "miter"], [".names", "miter"],
                                    [str(bit)], [".end"]], f"{top} {name}: expected constant {bit}")

        compare("mapped", 0)
        to_blif(net, root / "inverted.blif", invert=True)
        compare("inverted", 1)
        return dict(lut4_count=count, miter=0, miter_after_inverting_report_bit_8=1)


if __name__ == "__main__":
    for name in ("split52", "phased52", "rounded51", "split51"):
        print(name, json.dumps(check(name)), flush=True)
