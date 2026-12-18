"""Check Yosys-elaborated truth tables and connectivity against the certified DAG."""
from contextlib import redirect_stdout
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import subprocess

from counter_tree import Network, check, require


def audit(mode, pipeline, folder, factory=Network, certify=check):
    network = factory(mode)
    facts = certify(network)
    top = mode + ("_pipe" if pipeline else "")
    with (folder / "counter.v").open("w", encoding="ascii") as out:
        with redirect_stdout(out):
            network.verilog(pipeline)
    subprocess.run([os.environ.get("YOSYS", "yosys"), "-q", "-p",
                    f"read_verilog counter.v; hierarchy -top {top}; proc; opt_clean; write_json net.json"],
                   cwd=folder, check=True)
    design = json.loads((folder / "net.json").read_text())["modules"][top]
    wires = design["netnames"]
    ports = design["ports"]
    require(set(ports) == ({"samples", "report", "clk"} if pipeline else {"samples", "report"}))
    require(ports["report"]["direction"] == "output" and ports["samples"]["direction"] == "input")
    require(len(ports["samples"]["bits"]) == 2048)
    values = {"1'b0": "0", "1'b1": "1"}
    for i, signal in enumerate(ports["samples"]["bits"]):
        values[f"samples[{i}]"] = signal
    for i, signal in enumerate(wires["state"]["bits"]):
        values[f"state[{i}]"] = signal
    gates = {}
    regs = []
    for gate in design["cells"].values():
        con = gate["connections"]
        par = {k: int(v, 2) for k, v in gate["parameters"].items()}
        if gate["type"] == "$dff":
            require(par["CLK_POLARITY"] == 1 and con["CLK"] == ports["clk"]["bits"])
            regs.append((con["D"], con["Q"]))
            continue
        require(gate["type"] == "$shiftx" and par["B_SIGNED"] == 0)
        require(len(con["A"]) == 16 and len(con["Y"]) == 1 and 1 <= len(con["B"]) <= 4)
        require(set(con["A"]) <= {"0", "1"})
        word = sum(int(b) << i for i, b in enumerate(con["A"]))
        out, = con["Y"]
        require(out not in gates)
        gates[out] = (word, con["B"])
    require(len(gates) == facts["lut4_count"])
    for name, (word, args) in network.nodes.items():
        signal, = wires[name]["bits"]
        require(gates.pop(signal) == (word, [values[s] for s in args]))
        values[name] = signal
    require(not gates)
    total = [values[s] for s in network.total]
    state = wires["state"]["bits"]
    if pipeline:
        require(regs == [(total, state)])
    else:
        require(not regs and total == state)
    require(ports["report"]["bits"] == [values[s] for s in network.report])
    return dict(top=top, tables=len(network.nodes), registered_bits=len(state) if pipeline else 0)


def run():
    with TemporaryDirectory() as tmp:
        return [audit(m, p, Path(tmp)) for m in ["exact", "shift", "fast29"] for p in [False, True]]


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
