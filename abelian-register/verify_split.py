"""Check the pre-mapping split-register netlists for all binary inputs."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from split_chips import encode
from verify_rtl import Circuit, planes, require


def verify(top, net):
    circuit = Circuit(net)
    root, adders = circuit.tree()
    require(len(root) == 10, "incorrect register width")
    flag, = net["netnames"]["impl.flag"]["bits"]
    require(flag in circuit.drivers and flag not in root, "flag is not independent")
    require(len(circuit.cells[circuit.drivers[flag]][1]["Y"]) == 1, "partial flag cut")
    gain, weight = (51, 153) if top.endswith("51") else (52, 50)
    bias = 6527 - 4*255*int(top == "phased52")
    inputs = circuit.ports["samples"]["bits"]
    byte = planes(range(256), 8)
    seen = set()
    low = high = bias

    def inspect(word, depth, i):
        nonlocal low, high
        if depth == 0:
            require(word not in adders, "unexpected adder leaf")
            supplied = dict(zip(inputs[8*i:8*i+8], byte))
            values = [encode(top, i, x) for x in range(256)]
            q, b = zip(*values)
            require(circuit.evaluate(word, supplied, 256) == planes(q, len(word)),
                    f"{top}: unexpected byte {i} table")
            if i == 0:
                require(circuit.evaluate([flag], supplied, 256) == planes(b, 1),
                        "incorrect flag")
            else:
                require(not any(b), "nonzero flag on ordinary byte")
            errors = [gain*v + weight*f - x for x, (v, f) in enumerate(values)]
            low += min(errors)
            high += max(errors)
            return max(q)
        require(word not in seen, "shared tree node")
        seen.add(word)
        a, b = adders[word]
        maximum = inspect(a, depth-1, i) + inspect(b, depth-1, i+(1 << (depth-1)))
        require(maximum < 1 << len(word), "possible overflow")
        return maximum

    require(inspect(root, 8, 0) == 1023 and len(seen) == 255, "unexpected tree")
    require((low, high) == (-6527, 6527), "incorrect error range")
    # A complete pair of cut signals. The decoder must work on unreachable codes too.
    messages = range(2048)
    supplied = dict(zip((*root, flag), planes(messages, 11)))
    reports = [gain*(m % 1024) + weight*(m // 1024) + bias for m in messages]
    output = circuit.ports["report"]["bits"]
    require(circuit.evaluate(output, supplied, 2048) == planes(reports, len(output)),
            "unexpected decoder")
    return dict(byte_checks=65536, flag_checks=256, adders=len(seen), decoder_checks=2048,
                signed_error_extrema=[low, high])


def run():
    cmd = ("read_verilog adder_tree.v split_tree.v; hierarchy -top TOP; "
           "proc; flatten; write_json raw.json")
    hashes = {}
    records = {}
    creator = None
    with TemporaryDirectory() as d:
        for name in ("adder_tree.v", "split_tree.v"):
            data = Path(__file__).with_name(name).read_bytes()
            hashes[name] = sha256(data).hexdigest()
            Path(d, name).write_bytes(data)
        for top in ("split51", "rounded51", "split52", "phased52"):
            subprocess.run([os.environ.get("YOSYS") or "yosys", "-q", "-p",
                            cmd.replace("TOP", top)], cwd=d, check=True)
            net = json.loads(Path(d, "raw.json").read_bytes())
            require(creator in (None, net["creator"]), "Yosys version changed")
            creator = net["creator"]
            records[top] = verify(top, net["modules"][top])
    return dict(yosys=creator.partition(" (")[0], passes=cmd,
                source_sha256=hashes, variants=records)


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
