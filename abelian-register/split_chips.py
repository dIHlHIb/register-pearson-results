"""Independent finite-alphabet checks and optional mapped RTL simulations."""
import argparse
import json
import os
from pathlib import Path
from shutil import copyfile
import subprocess
from tempfile import TemporaryDirectory

from check_luts import check as simulate


def require(condition, message):
    if not condition:
        raise ValueError(message)


def encode(top, i, x):
    if top in ("split51", "rounded51"):
        if i == 0:
            return (x//51) % 3, int(x >= 153)
        if i == 1:
            return x//51, 0
        if top == "rounded51":
            x -= x % 2
        return min(x//51, 4), 0
    if i == 0:
        q = min(x//52, 3)
        return q, int(x-52*q >= 50)
    return (x+4*int(top == "phased52"))//52, 0


def certify(top, mapped):
    gain = 51 if top.endswith("51") else 52
    offset = 153 if gain == 51 else 50
    bias = 6527-4*255*int(top == "phased52")
    taps = main = lower = upper = 0
    left, right = [], []
    for i in range(256):
        values = [encode(top, i, x) for x in range(256)]
        require(i == 0 or all(flag == 0 for q, flag in values), "flag alias")
        taps += sum(any(values[x] != values[x ^ (1 << b)] for x in range(256))
                    for b in range(8))
        main += max(q for q, flag in values)
        residual = [x-gain*q-offset*flag for x, (q, flag) in enumerate(values)]
        left.append(residual.index(min(residual)))
        right.append(residual.index(max(residual)))
        lower += min(residual)
        upper += max(residual)
    require(main == 1023 and bias-lower == upper-bias == 6527, "invalid range")

    def estimate(xs):
        q, flag = zip(*(encode(top, i, x) for i, x in enumerate(xs)))
        return bias+gain*sum(q)+offset*flag[0]

    require(estimate(left)-sum(left) == sum(right)-estimate(right) == 6527,
            "invalid worst-case vectors")
    result = dict(input_bits=taps, main_max=main, signed_errors=[-6527, 6527])
    if not mapped:
        return result
    with TemporaryDirectory() as folder:
        for name in ("adder_tree.v", "split_tree.v"):
            copyfile(Path(__file__).with_name(name), Path(folder, name))
        cmd = (f"read_verilog adder_tree.v split_tree.v; synth -flatten -top {top} "
               "-lut 4; write_json out.json")
        subprocess.run([os.environ.get("YOSYS", "yosys"), "-q", "-p", cmd],
                       cwd=folder, check=True)
        net = json.loads(Path(folder, "out.json").read_text())["modules"][top]
        result["mapped"] = simulate(top, net, estimate, 6527, (left, right))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--map", action="store_true", help="also run Yosys and simulate LUTs")
    opts = parser.parse_args()
    print(json.dumps({name: certify(name, opts.map)
                      for name in ("split51", "rounded51", "split52", "phased52")}, indent=2))
