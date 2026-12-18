"""LUT4 compressor for the 10+1 bit optimum. No FPGA-specific primitives."""
import argparse
from collections import Counter
from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from counter_tree import Network, check_groups, evaluate, require
from split_chips import encode, simulate


MODES = ("direct52", "direct4")
BASE = dict(direct52="split52", direct4="phased52")


class Split(Network):
    def __init__(self, mode):
        self.mode = mode
        self.width = 11
        self.nodes = {}
        self.depth = {"1'b0": 0, "1'b1": 0}
        self.starts = []
        self.groups = []
        terms = []
        shifted = mode == "direct4"
        for i in range(256):
            x = [f"samples[{8*i+j}]" for j in range(8)]
            self.depth.update(dict.fromkeys(x, 0))
            start = len(self.nodes)
            if i == 0:
                q = [min(j//13, 3) for j in range(64)]
                bits = [(b, self.table(x[2:], [(a >> b) & 1 for a in q])) for b in (0, 1)]
                flag = self.table(x[1:], [int(2*j-52*q[j//2] >= 50) for j in range(128)])
            else:
                group = x[2:5]+[x[6]]
                u = self.lut(0x0630 if shifted else 0x0c60, *group)
                w = self.lut(0xf8c0 if shifted else 0xf080, *group)
                correction = self.lut(0x0ea8, x[5], x[7], u, w)
                bits = [(0, x[6]), (1, x[7]), (0, correction)]
            terms.extend(bits)
            self.starts.append((x, start, len(self.nodes), bits))
        self.row_end = len(self.nodes)
        self.total = self.compress(terms, 10, self.groups) + [flag]
        self.tree_end = len(self.nodes)
        self.bus = [f"state[{i}]" for i in range(self.width)]
        self.depth.update({x: self.depth[y] for x, y in zip(self.bus, self.total)})
        terms = [(i, self.bus[10]) for i in (1, 4, 5)]
        bias = 6527 - 1020*shifted
        for pos in (0, 4, 8):
            chunk = self.bus[pos:min(pos+4, 10)]
            offset = bias >> pos
            if pos < 8:
                offset &= 15
            values = [52*j + offset for j in range(1 << len(chunk))]
            for i in range(max(values).bit_length()):
                bits = [v >> i & 1 for v in values]
                if any(bits):
                    terms.append((pos+i, self.table(chunk, bits)))
        self.report = self.compress(terms, 16, [])

    def table(self, wires, values):
        require(len(values) == 1 << len(wires))
        if min(values) == max(values):
            return "1'b" + str(values[0])
        if len(wires) <= 4:
            return self.lut(sum(v << j for j, v in enumerate(values)), *wires)
        half = len(values)//2
        lo = self.table(wires[:-1], values[:half])
        hi = self.table(wires[:-1], values[half:])
        return self.lut(0xca, lo, hi, wires[-1])


def certify(net):
    names = list(net.nodes)
    require(net.width == len(net.total) == 11 and len(net.starts) == 256)
    require(len(net.report) == 16 and net.bus == [f"state[{j}]" for j in range(11)])
    live = Counter()
    end = hi = 0
    errors = []
    for i, (inputs, start, stop, terms) in enumerate(net.starts):
        require(inputs == [f"samples[{8*i+k}]" for k in range(8)] and start == end)
        end = stop
        residual = []
        row_max = 0
        for x in range(256):
            values = evaluate(net.nodes, names, start, stop,
                              {s: (x >> j) & 1 for j, s in enumerate(inputs)})
            got = sum(values[s] << j for j, s in terms)
            flag = values[net.total[10]] if i == 0 else 0
            require((got, flag) == encode(BASE[net.mode], i, x))
            row_max = max(row_max, got)
            residual.append(x-52*got-50*flag)
        hi += row_max
        errors.append(residual)
        live.update(terms)
    require(end == net.row_end and hi == 1023)
    end = check_groups(net, names, end, live, 10, net.total[:10])
    bias = 6527 if net.mode == "direct52" else 5507
    for x in range(2048):
        v = evaluate(net.nodes, names, end, len(names),
                     {s: (x >> j) & 1 for j, s in enumerate(net.bus)})
        report = sum(v[s] << j for j, s in enumerate(net.report))
        require(report == 52*(x % 1024) + 50*(x//1024) + bias)
    bounds = [sum(f(a) for a in errors)-bias for f in [min, max]]
    require(bounds == [-6527, 6527])
    stage = {"1'b0": 0, "1'b1": 0, **dict.fromkeys(net.bus, 0)}
    for name in names[end:]:
        stage[name] = 1 + max(stage[x] for x in net.nodes[name][1])
    return dict(row_luts=net.row_end, tree_luts=end-net.row_end,
                decoder_luts=len(names)-end, lut4_count=len(names),
                lut_depth=max(net.depth[x] for x in net.report),
                stage_depths=[max(net.depth[x] for x in net.total), max(stage[x] for x in net.report)],
                register_bits=11, max_main=hi, signed_residual=bounds)


def run(mode, args):
    net = Split(mode)
    facts = certify(net)
    if not (args.rtl or args.map or args.cec):
        return facts
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        if args.rtl:
            from check_counter_rtl import audit
            return [audit(mode, p, folder, Split, certify) for p in (False, True)]
        source = io.StringIO()
        with redirect_stdout(source):
            net.verilog(False)
        if args.cec:
            from split_cec import check
            return check(mode, source.getvalue())
        (folder / "counter.v").write_text(source.getvalue())
        cmd = f"read_verilog counter.v; synth -flatten -top {mode} -lut 4; write_json net.json"
        subprocess.run([os.environ.get("YOSYS", "yosys"), "-q", "-p", cmd], cwd=tmp, check=True)
        model = json.loads((folder / "net.json").read_text())["modules"][mode]

        def estimate(xs):
            q, flag = zip(*(encode(BASE[mode], i, x) for i, x in enumerate(xs)))
            return (6527 if mode == "direct52" else 5507)+52*sum(q)+50*flag[0]

        return simulate(mode, model, estimate, 6527)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--emit", choices=MODES)
    group.add_argument("--rtl", action="store_true")
    group.add_argument("--map", action="store_true")
    group.add_argument("--cec", action="store_true")
    parser.add_argument("--pipeline", action="store_true")
    opts = parser.parse_args()
    if opts.pipeline and not opts.emit:
        parser.error("--pipeline requires --emit")
    if opts.emit:
        network = Split(opts.emit)
        certify(network)
        network.verilog(opts.pipeline)
    else:
        print(json.dumps({m: run(m, opts) for m in MODES}, indent=2))
