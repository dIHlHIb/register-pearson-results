"""Prove the five combinational RTL formulas on all 256-byte inputs.

Run `python3 -B verify_rtl.py > rtl_checks.json`. YOSYS may select another
Yosys binary. No synthesis, LUT mapping, simulation sampling, internal net
names, or Verilog source pattern matching participates in the checks.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


VARIANTS = {
    # gain, output offset, regular cap, number of regular lanes, last-lane cap
    "exact256": (1, 0, 255, 256, 255),
    "shift255": (32, 4080, 7, 255, 0),
    "shift256": (32, 3968, 7, 256, 7),
    "clip29": (29, 3596, 8, 255, 7),
    "clip32": (32, 4096, 7, 248, 6),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def planes(numbers, width):
    """Transpose unsigned numbers into one packed truth table per output bit."""
    packed = [bytearray((len(numbers) + 7) // 8) for _ in range(width)]
    for i, n in enumerate(numbers):
        require(0 <= n < 1 << width, "reference value exceeds port width")
        byte, bit = divmod(i, 8)
        for b in range(width):
            packed[b][byte] |= ((n >> b) & 1) << bit
    return [int.from_bytes(bits, "little") for bits in packed]


def add_planes(a, b):
    carry = 0
    result = []
    for left, right in zip(a, b):
        result.append(left ^ right ^ carry)
        carry = (left & right) | ((left ^ right) & carry)
    return result


class Circuit:
    def __init__(self, net):
        self.ports = net["ports"]
        require(set(self.ports) == {"samples", "report"}, "unexpected top-level interface")
        for name, direction, width in [("samples", "input", 2048), ("report", "output", 16)]:
            port = self.ports[name]
            require(port["direction"] == direction and len(port["bits"]) == width
                    and not any(port.get(k, 0) for k in ("offset", "upto", "signed")),
                    f"unexpected declaration of {name}")
        self.inputs = set(self.ports["samples"]["bits"])
        require(len(self.inputs) == 2048 and all(type(b) is int for b in self.inputs),
                "aliased or constant primary inputs")
        self.cells = {}
        self.drivers = {}
        for name, cell in net["cells"].items():
            op = cell["type"]
            if op == "$scopeinfo":
                require(not cell["connections"], "scope marker has signals")
                continue
            require(op in {"$eq", "$ge", "$logic_or", "$lt", "$mux", "$and", "$not", "$add", "$mul"},
                    f"unsupported operator {op}")
            con = cell["connections"]
            param = {k: int(v, 2) for k, v in cell["parameters"].items()}
            expected = {"A", "B", "S", "Y"} if op == "$mux" else (
                {"A", "Y"} if op == "$not" else {"A", "B", "Y"})
            require(set(con) == expected, f"unexpected pins at {name}")
            for pin, bits in con.items():
                direction = "output" if pin == "Y" else "input"
                require(cell["port_directions"][pin] == direction, f"wrong pin direction at {name}")
                if op == "$mux":
                    width = 1 if pin == "S" else param["WIDTH"]
                else:
                    width = param[pin + "_WIDTH"]
                    if pin != "Y":
                        require(param[pin + "_SIGNED"] == 0, f"signed operand at {name}")
                require(width > 0 and width == len(bits), f"incorrect width at {name}")
            for bit in con["Y"]:
                require(type(bit) is int and bit not in self.inputs and bit not in self.drivers,
                        "non-unique operator output")
                self.drivers[bit] = name
            self.cells[name] = op, con

    def evaluate(self, word, supplied, n):
        """Read a cone with only the listed independent bits available."""
        mask = (1 << n) - 1
        cache = {"0": 0, "1": mask, **supplied}
        active = set()

        def read(bit):
            if bit in cache:
                return cache[bit]
            require(bit in self.drivers, f"cone reaches unsupplied or undefined bit {bit}")
            name = self.drivers[bit]
            require(name not in active, "cyclic operator cone")
            active.add(name)
            op, con = self.cells[name]
            width = len(con["Y"])

            def operand(pin, size):
                return [read(b) for b in con[pin][:size]] + [0] * max(0, size-len(con[pin]))

            if op in {"$eq", "$lt", "$ge"}:
                size = max(len(con["A"]), len(con["B"]))
                a, b = operand("A", size), operand("B", size)
                lt, eq = 0, mask
                for left, right in zip(a, b):
                    eq &= mask ^ (left ^ right)
                    lt = ((mask ^ left) & right) | ((mask ^ (left ^ right)) & lt)
                value = {"$lt": lt, "$ge": mask ^ lt, "$eq": eq}[op]
                result = [value] + [0] * (width-1)
            elif op == "$logic_or":
                require(width == len(con["A"]) == len(con["B"]) == 1, "wide logical or")
                result = [read(con["A"][0]) | read(con["B"][0])]
            elif op == "$mux":
                select = read(con["S"][0])
                result = [(a & (mask ^ select)) | (b & select)
                          for a, b in zip(operand("A", width), operand("B", width))]
            elif op == "$not":
                result = [mask ^ a for a in operand("A", width)]
            else:
                a, b = operand("A", width), operand("B", width)
                if op == "$and":
                    result = [x & y for x, y in zip(a, b)]
                elif op == "$add":
                    result = add_planes(a, b)
                elif op == "$mul":
                    result = [0] * width
                    for j, plane in enumerate(b):
                        if plane:
                            term = [0] * j + [x & plane for x in a[:width-j]]
                            result = add_planes(result, term)
                else:
                    raise ValueError(op)
            cache.update(zip(con["Y"], result))
            active.remove(name)
            return cache[bit]

        return [read(b) for b in word]

    def tree(self):
        # Only exact ordered vectors of output wire IDs are accepted as child links.
        adders = {tuple(con["Y"]): (tuple(con["A"]), tuple(con["B"]))
                  for op, con in self.cells.values() if op == "$add"}

        @lru_cache(None)
        def height(word):
            if word not in adders:
                return 0
            left, right = (height(w) for w in adders[word])
            return left + 1 if left >= 0 and left == right else -1

        roots = [word for word in adders if height(word) == 8]
        require(len(roots) == 1, "expected precisely one balanced eight-level adder tree")
        return roots[0], adders


def verify(top, net):
    gain, offset, cap, full_lanes, last_cap = VARIANTS[top]
    circuit = Circuit(net)
    root, adders = circuit.tree()
    samples = circuit.ports["samples"]["bits"]
    visited = set()
    stats = defaultdict(list)
    source_planes = planes(range(256), 8)
    min_error, max_error = offset, offset

    def inspect(word, depth, first):
        nonlocal min_error, max_error
        if depth == 0:
            require(word not in adders, "unexpected leaf adder")
            # Leaf first can read primary inputs only from byte first.
            supplied = dict(zip(samples[8*first:8*(first+1)], source_planes))
            expected = [min(x // gain, cap if first < full_lanes else last_cap) for x in range(256)]
            got = circuit.evaluate(word, supplied, 256)
            require(got == planes(expected, len(word)), f"{top}: lane {first} truth table differs")
            require(set(expected) == set(range(max(expected)+1)), "non-contiguous lane range")
            errors = [gain*value - x for x, value in enumerate(expected)]
            min_error += min(errors)
            max_error += max(errors)
            return max(expected)

        require(word not in visited, "a subtree was reused")
        visited.add(word)
        left, right = adders[word]
        left_max = inspect(left, depth-1, first)
        right_max = inspect(right, depth-1, first + (1 << (depth-1)))
        maximum = left_max + right_max
        require(maximum < (1 << len(word)), f"{top}: sum may wrap at depth {depth}")
        stats[depth].append((len(word), maximum))
        return maximum

    maximum = inspect(root, 8, 0)
    require(len(visited) == 255, "tree is missing nodes")
    # Independent children attain every integer from zero to their summed maximum.
    totals = range(maximum+1)
    decoded = [gain*t + offset for t in totals]
    output = circuit.ports["report"]["bits"]
    got = circuit.evaluate(output, dict(zip(root, planes(totals, len(root)))), len(totals))
    require(got == planes(decoded, len(output)), f"{top}: output decoder does not match")
    return {
        "input_bytes": 256, "leaf_input_values_each": 256, "leaf_checks": 65536,
        "gain": gain, "output_offset": offset, "initial_lanes": full_lanes,
        "initial_cap": cap, "remaining_cap": last_cap,
        "unshared_adders": len(visited), "sum_bits": len(root),
        "levels": [{"depth": depth, "adders": len(values),
                    "widths": sorted({width for width, _ in values}),
                    "maximum_subtree_sum": max(limit for _, limit in values)}
                   for depth, values in sorted(stats.items())],
        "reachable_sum_range": [0, maximum], "decoder_values_checked": len(totals),
        "report_range": [decoded[0], decoded[-1]],
        "exact_report_minus_input_sum_range": [min_error, max_error],
        "worst_absolute_error": max(abs(min_error), abs(max_error)),
        "operators": dict(sorted(Counter(op for op, _ in circuit.cells.values()).items())),
    }


def run():
    rtl = Path(__file__).with_name("adder_tree.v").read_bytes()
    env = dict(os.environ, RAYON_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
    exe = env.get("YOSYS") or "yosys"
    creator = None
    record = {
        "source": "adder_tree.v", "source_sha256": sha256(rtl).hexdigest(),
        "passes": "read_verilog adder_tree.v; hierarchy -top TOP; proc; flatten; write_json raw.json",
        "coverage": "all 2^2048 binary input words, combinational elaboration before LUT mapping",
        "variants": {},
    }
    with TemporaryDirectory() as path:
        tmp = Path(path)
        (tmp / "adder_tree.v").write_bytes(rtl)
        for top in VARIANTS:
            subprocess.run([exe, "-q", "-p", record["passes"].replace("TOP", top)],
                           cwd=tmp, env=env, check=True)
            raw = tmp / "raw.json"
            netlist = json.loads(raw.read_bytes())
            if creator is not None:
                require(creator == netlist["creator"], "Yosys build changed")
            creator = netlist["creator"]
            record["yosys_creator"] = creator.partition(" (")[0]
            record["variants"][top] = verify(top, netlist["modules"][top])
            raw.unlink()
    return record


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
