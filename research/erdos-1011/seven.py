"""Check one rainbow-free coloring per graph in the published order-22 census."""

from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import sys

DIGEST = "ec4358eaeb681842b09e73a8c7ea8bdc9779ab08852661d2975af767727419ab"


def check(graph, row):
    assert graph[0] == 63 + 22 and len(graph) == 40
    bits = "".join(format(byte - 63, "06b") for byte in graph[1:])
    pairs = ((u, v) for v in range(22) for u in range(v))
    edges = {pair for pair, bit in zip(pairs, bits) if bit == "1"}
    blocks = [[v for v in range(22) if mask & (1 << v)] for mask in map(int, row.split())]
    assert len(blocks) == 5 and all(blocks)
    assert sorted(sum(blocks, [])) == list(range(22))
    assert all(edges.isdisjoint(combinations(block, 2)) for block in blocks)
    assert all(not edges.isdisjoint(combinations(sorted(t), 2)) for t in product(*blocks))
    return len(edges)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization to enable assertions.")
    data = Path(sys.argv[1]).read_bytes()
    assert sha256(data).hexdigest() == DIGEST
    rows = Path(__file__).with_name("seven-colors.txt").read_text().splitlines()
    counts = [check(g, row) for g, row in zip(data.splitlines(), rows, strict=True)]
    assert len(counts) == 80 and max(counts) == 72
    print("Verified 80 rainbow-free five-colorings. Maximum edge count 72.")
