"""Construct and check networks of single-output four-input lookup tables.

python3 -B counter_tree.py
python3 -B counter_tree.py --emit fast29 > fast29.v
python3 -B counter_tree.py --emit fast29 --pipeline > fast29_pipe.v
"""

import argparse
from collections import Counter
from heapq import heappush, heappop
import json


def require(condition):
    if not condition:
        raise ValueError("network certificate failed")


class Network:
    def __init__(self, mode, shifts=1):
        require(1 <= shifts <= 32)
        self.shifts = shifts
        self.mode = mode
        self.width = 16 if mode == "exact" else 11
        self.nodes = {}
        self.depth = {"1'b0": 0, "1'b1": 0}
        self.starts = []
        self.groups = []
        terms = []
        for lane in range(256):
            x = [f"samples[{8*lane+i}]" for i in range(8)]
            self.depth.update(dict.fromkeys(x, 0))
            start = len(self.nodes)
            bits = list(enumerate(x if mode == "exact" else x[5:]))
            if mode == "fast29" and lane < 256-shifts:
                a = self.lut(0xec3e, x[0], x[5], x[1], x[6])
                b = self.lut(0xce31, x[1], x[6], a, x[3])
                t = self.lut(0xe0f8, a, x[2], x[7], b)
                c = self.lut(0xea80, t, b, x[3], x[4])
                bits.append((0, c))
            terms.extend(bits)
            self.starts.append((x, start, len(self.nodes), bits))
        self.row_end = len(self.nodes)
        self.total = self.compress(terms, self.width, self.groups)
        self.tree_end = len(self.nodes)
        self.bus = [f"state[{i}]" for i in range(self.width)]
        self.depth.update({x: self.depth[y] for x, y in zip(self.bus, self.total)})
        if mode == "exact":
            self.report = self.bus
        elif mode == "shift":
            terms = list(enumerate(self.bus, 5)) + [(j, "1'b1") for j in range(7, 12)]
            self.report = self.compress(terms, 16, [])
        else:
            terms = []
            offset = 3584 + 12*shifts
            for pos, size in [(0, 9), (4, 9), (8, 8)]:
                bias = (offset >> pos) & 15
                chunk = self.bus[pos:pos+4]
                for i in range(size):
                    word = sum((((29*j+bias) >> i) & 1) << j for j in range(1 << len(chunk)))
                    if word:
                        terms.append((pos+i, self.lut(word, *chunk)))
            self.report = self.compress(terms, 16, [])

    def lut(self, word, *xs):
        require(1 <= len(xs) <= 4 and 0 <= word < (1 << (1 << len(xs))))
        name = f"n{len(self.nodes)}"
        self.nodes[name] = (word, xs)
        self.depth[name] = 1 + max(self.depth[x] for x in xs)
        return name

    def compress(self, terms, width, groups):
        # Compress early signals first. A carry above the register is
        # discarded only in modular arithmetic at the declared width.
        bins = [[] for _ in range(width)]
        def put(w, x):
            heappush(bins[w], (self.depth[x], x))
        for w, x in terms:
            put(w, x)
        out = []
        for w, queue in enumerate(bins):
            while len(queue) > 1:
                xs = tuple(heappop(queue)[1] for _ in range(min(3, len(queue))))
                s = self.lut(0x96 if len(xs) == 3 else 6, *xs)
                put(w, s)
                c = None
                if w+1 < width:
                    c = self.lut(0xe8 if len(xs) == 3 else 8, *xs)
                    put(w+1, c)
                groups.append((w, xs, s, c))
            out.append(queue[0][1] if queue else "1'b0")
        return out

    def verilog(self, pipeline):
        top = self.mode + ("_pipe" if pipeline else "")
        clk = "input clk, " if pipeline else ""
        print(f"module {top}({clk}input [2047:0] samples, output [15:0] report);")
        def gates(start, stop):
            for i in range(start, stop):
                name = f"n{i}"
                word, xs = self.nodes[name]
                print(f"  localparam [15:0] t{i} = 16'h{word:04x};")
                print("  wire "+name+" = t"+str(i)+"[{"+",".join(xs[::-1])+"}];")
        gates(0, self.tree_end)
        concat = "{" + ",".join(self.total[::-1]) + "}"
        if pipeline:
            print(f"  reg [{self.width-1}:0] state;")
            print("  always @(posedge clk) state <= "+concat+";")
        else:
            print(f"  wire [{self.width-1}:0] state = "+concat+";")
        gates(self.tree_end, len(self.nodes))
        print("  assign report = {"+",".join(self.report[::-1])+"};")
        print("endmodule")


def evaluate(nodes, names, start, stop, inputs):
    v = {"1'b0": 0, "1'b1": 1}
    v.update(inputs)
    for i in range(start, stop):
        word, args = nodes[names[i]]
        index = sum(v[x] << k for k, x in enumerate(args))
        v[names[i]] = (word >> index) & 1
    return v


def check_groups(net, names, end, live, width, total):
    """Consume precisely the multiset of inputs and verify each weighted counter."""
    for w, xs, s, c in net.groups:
        for x in xs:
            require(live[(w, x)] > 0)
            live[(w, x)] -= 1
        require(0 <= w < width and (c is None) == (w+1 == width))
        require(names[end] == s and net.nodes[s][1] == xs)
        end += 1
        if c is not None:
            require(names[end] == c and net.nodes[c][1] == xs)
            end += 1
        for mask in range(1 << len(xs)):
            value = (net.nodes[s][0] >> mask) & 1
            if c is not None:
                value += 2*((net.nodes[c][0] >> mask) & 1)
            require((value << w) % (1 << width) == (mask.bit_count() << w) % (1 << width))
        live[(w, s)] += 1
        if c is not None:
            live[(w+1, c)] += 1
    require(end == net.tree_end and +live == Counter(enumerate(total)))
    return end


def check(net):
    # Check the actual gates at the three cuts. All primary assignments
    # are covered by independence of lanes and the weighted sum invariant.
    names = list(net.nodes)
    require(len(net.starts) == 256 and len(net.total) == net.width)
    require(len(net.report) == 16)
    live = Counter()
    hi = 0
    errors = []
    end = 0
    for j, (inputs, start, stop, terms) in enumerate(net.starts):
        require(inputs == [f"samples[{8*j+k}]" for k in range(8)] and start == end)
        end = stop
        codes = []
        for x in range(256):
            v = evaluate(net.nodes, names, start, stop,
                         {s: (x >> i) & 1 for i, s in enumerate(inputs)})
            got = sum(v[s] << i for i, s in terms)
            ref = {"exact": x, "shift": x//32, "fast29": x//29 if j < 256-net.shifts else x//32}
            require(got == ref[net.mode])
            codes.append(got)
        live.update(terms)
        hi += max(codes)
        errors.append([x - gain(net.mode)*codes[x] for x in range(256)])
    require(end == net.row_end and hi < (1 << net.width))
    end = check_groups(net, names, end, live, net.width, net.total)
    offset = {"exact": 0, "shift": 3968, "fast29": 3584+12*net.shifts}[net.mode]
    require(net.bus == [f"state[{i}]" for i in range(net.width)])
    require(gain(net.mode)*hi+offset < 65536)
    for x in range(1 << net.width):
        v = evaluate(net.nodes, names, end, len(names),
                     {s: (x >> i) & 1 for i, s in enumerate(net.bus)})
        require(sum(v[s] << i for i, s in enumerate(net.report)) == (gain(net.mode)*x+offset) % 65536)
    residual = [sum(f(a) for a in errors)-offset for f in [min, max]]
    require(residual == [-offset, offset])
    stage = {"1'b0": 0, "1'b1": 0, **dict.fromkeys(net.bus, 0)}
    for name in names[end:]:
        stage[name] = 1 + max(stage[x] for x in net.nodes[name][1])
    return dict(row_luts=net.row_end, tree_luts=end-net.row_end,
                decoder_luts=len(names)-end, lut4_count=len(names),
                lut_depth=max(net.depth[x] for x in net.report),
                stage_depths=[max(net.depth[x] for x in net.total), max(stage[x] for x in net.report)],
                register_bits=net.width, max_code=hi, signed_residual=residual)


def gain(mode):
    return {"exact": 1, "shift": 32, "fast29": 29}[mode]


if __name__ == "__main__":
    modes = ["exact", "shift", "fast29"]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", choices=modes)
    parser.add_argument("--pipeline", action="store_true")
    parser.add_argument("--shifts", type=int, default=1, help="fast29 shift-only lanes, 1 to 32")
    parser.add_argument("--sweep", action="store_true", help="check all 32 designs")
    args = parser.parse_args()
    if args.emit:
        network = Network(args.emit, args.shifts)
        check(network)
        network.verilog(args.pipeline)
    elif args.sweep:
        print(json.dumps({2049-k: check(Network("fast29", k)) for k in range(1, 33)}, indent=2))
    else:
        print(json.dumps({m: check(Network(m, args.shifts)) for m in modes}, indent=2))
