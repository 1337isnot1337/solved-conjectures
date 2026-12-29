"""Finite check for CORE.md. Reuse enumerate_31.cpp with triangle charge four."""

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


SOURCE = "d022246de158b7675d0f5d792e75ac363a89ceb057042cd8b271c7540e838efa"
STREAM = "7b08cccf2db68fb14bbc5dd5da9fa9a162a1d30c2025d06193a67977df7c8f5d"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def weight(loss):
    return Fraction(3, 17 + 3 * loss)


def inspect_record(line):
    n, size, *data = map(int, line.split())
    require(6 <= n <= 42 and 1 <= size <= 41, "header")
    require(len(data) == n + 2 * size, "length")
    vertices = set(range(n))
    require(all(0 <= mask < 2**n for mask in data[:n]), "mask")
    adj = [{v for v in vertices if mask >> v & 1} for mask in data[:n]]
    for v, row in enumerate(adj):
        require(v not in row and len(row) <= 5, "simple host or degree")
        require(all(v in adj[u] for u in row), "symmetry")
    red = {tuple(sorted(pair)) for pair in zip(data[n::2], data[n+1::2])}
    require(len(red) == size and set().union(*red) <= vertices, "edge data")
    total = Fraction()
    for x, y in red:
        require(y in adj[x], "red edge")
        seen = adj[x] | adj[y]
        require(all(a in seen or b in seen for a, b in red), "missing conflict")
        rest = seen - {x, y}
        internal = sum(v in adj[u] for u, v in combinations(rest, 2))
        loss = 4 * len(adj[x] & adj[y]) + internal
        require(loss <= 9, "loss cap")
        total += weight(loss)
    degree = Counter(v for edge in red for v in edge)
    central = [(x, y) for x, y in red if degree[x] == degree[y] == 5]
    core = Counter(v for edge in central for v in edge)
    require(any(core[x] + core[y] >= 4 for x, y in central), "central degrees")
    b = 2 if any(set(e).isdisjoint(f) for e, f in combinations(central, 2)) else 1
    require(total < 2 + Fraction(b, 25), "excess bound")
    return b, total


def audit(data):
    counts, maxima = Counter(), Counter()
    for line in data.splitlines():
        b, total = inspect_record(line)
        counts[b] += 1
        maxima[b] = max(maxima[b], total)
    require(counts == {1: 6, 2: 3228}, "record counts")
    for b in (1, 2):
        print(f"b={b} records={counts[b]} maximum={maxima[b]}")
    require(sha256(data).hexdigest() == STREAM, "unexpected enumeration stream")


def discounts():
    for m, k in ((4, 27), (6, 28), (7, 29)):
        cap = 30 + m - k

        def saving(h):
            return (5 - h) * (weight(cap - (m - 1 - h)) - weight(cap))

        best = min(saving(x) + saving(y) for x in range(1, 6)
                   for y in range(1, 6) if x + y <= m)
        require(best > Fraction(1, 25), "pair discount")
        print(f"m={m} K={k} minimum pair discount={best}")


def enumerate_models(source):
    text = source.read_bytes()
    require(sha256(text).hexdigest() == SOURCE, "unexpected enumerate_31.cpp")
    old = b"int sum = 5 * std::popcount"
    require(text.count(old) == 1, "triangle multiplier")
    with TemporaryDirectory() as name:
        work = Path(name)
        cpp, exe = work / "enumerate.cpp", work / "enumerate"
        cpp.write_bytes(text.replace(old, b"int sum = 4 * std::popcount"))
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3",
                        "-march=native", "-Wall", "-Wextra", "-Wpedantic",
                        "-Werror", str(cpp), "-o", str(exe)], check=True)
        return subprocess.check_output([str(exe)])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path,
                        default=Path(__file__).with_name("enumerate_31.cpp"))
    args = parser.parse_args()
    discounts()
    audit(enumerate_models(args.source))
