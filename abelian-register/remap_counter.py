"""Remap the direct networks and the carry-in implementation with ABC."""
from contextlib import redirect_stdout
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from counter_tree import Network, check
from check_luts import check as simulate


def run():
    results = {}
    with TemporaryDirectory() as work:
        folder = Path(work)
        for top, reference in [("exact", "exact256"), ("shift", "shift256"),
                               ("fast29", "fast29"), ("fused29", "clip29")]:
            path = folder / (top + ".v")
            if top == "fused29":
                path.write_bytes(Path(__file__).with_name("fused29.v").read_bytes())
            else:
                network = Network(top)
                check(network)
                with path.open("w", encoding="ascii") as stream, redirect_stdout(stream):
                    network.verilog(False)
            cmd = f"read_verilog {top}.v; synth -flatten -top {top} -lut 4; write_json out.json"
            subprocess.run([os.environ.get("YOSYS", "yosys"), "-q", "-p", cmd], cwd=work, check=True)
            model = json.loads((folder / "out.json").read_text())
            results[top] = simulate(reference, model["modules"][top])
    return results


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
