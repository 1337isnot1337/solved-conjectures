"""Test just Horn descriptor 1722 of the August 2026 order-ten draft."""

from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from io import BytesIO
import json
from math import comb
from pathlib import Path
from pickle import Unpickler
import sys


class PlainData(Unpickler):
    def find_class(self, module, name):
        raise ValueError("Expected only literal data")


def pinned(path, digest):
    data = Path(path).read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected file digest for {path}")
    return data


def check(certificate, cache):
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    cert = json.loads(pinned(certificate,
        "f494b1fd3d2b49f4693b2a6d6d599928018ff8296ac2b7f0aa04f9cd8e27b5a9"))
    raw = pinned(cache,
        "4e6ed6b1a07db2c9f1b540e20d953b2afc3f979847de967d613962090fd757a6")
    states = PlainData(BytesIO(raw)).load()["decomp"]
    row = cert["descriptors"][1722]
    assert row["kind"] == "horn" and row["root"] == 1
    assert cert["descriptor_numerators"][1722] == 2258465378555
    cycle = row["cycle"]
    assert cycle == [[], [0, 6], [5], [0, 1, 2, 3, 4, 6], [7]]

    # Classify states by first-profile sizes among the 90 ordered pairs.
    index = defaultdict(list)
    for j, pairs in enumerate(states):
        assert len(pairs) == 90
        sizes = Counter(len(x) for _, x, _ in pairs)
        index[tuple(sizes[k] for k in range(9))].append(j)

    weights = Counter()
    for a in range(11):
        for b in range(11-a):
            h = 10-a-b
            sizes = Counter()
            for degree in [b]*a + [a]*b + [0]*h:
                sizes[degree] += 9-degree
                sizes[degree-1] += degree
            j, = index[tuple(sizes[k] for k in range(9))]
            weights[j] += comb(10, a) * comb(10-a, b) * 3**(a+b) * 2**h
    assert len(weights) == 26 and sum(weights.values()) == 8**10

    terms = {}
    for j, weight in sorted(weights.items()):
        value = 0
        for root, x, y in states[j]:
            if root == row["root"] and list(x) in cycle and list(y) in cycle:
                following = (cycle.index(list(y)) - cycle.index(list(x))) % 5 == 1
                value += 1 - 4 * following
        if value:
            terms[j] = (value, weight)
    print("State to (coefficient numerator, sampling numerator):", terms)
    result = Fraction(sum(v*w for v, w in terms.values()), 90 * 8**10)
    print("Horn value:", result)
    assert result == Fraction(-63, 1048576)


if __name__ == "__main__":
    check(*sys.argv[1:])
