"""Verify the finite part of the diameter-three theorem. Standard library only."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path


def types(n):
    """Numbers of extra triangles in decreasing order."""
    for z in range((n - 1) // 3 + 1):
        for y in range(z, (n - 1 - z) // 2 + 1):
            yield n - 1 - y - z, y, z


def maximum(n):
    return 3 * n + int(n % 4 in (2, 3))


def check_labels(n, triples):
    """Directly check a complete witness and return its sorted multiplicities."""
    assert len(triples) == n
    central = triples[0]
    used = set(central)
    assert len(used) == 3
    counts = Counter()
    for x, u, v in triples[1:]:
        assert x in central and u not in used and v not in used and u != v
        used.update((u, v))
        counts[x] += 1
    assert len(used) == 2 * n + 1 and min(used) == 0 and max(used) == maximum(n)
    differences = sorted(abs(v - u) for tri in triples for u, v in combinations(tri, 2))
    assert differences == [*range(1, 3 * n), maximum(n)]
    return tuple(sorted((counts[x] for x in central), reverse=True))


def decode(fields):
    return [tuple(map(int, t.split(","))) for t in fields]


def short(n, left, word):
    assert len(word) == len(left) == n - 1
    triples = [(0, 1, 3)]
    for i, (u, digit) in enumerate(zip(left, word), 4):
        arm, second = divmod(int(digit), 2)
        x = (0, 1, 3)[arm]
        v = n + 2 + u + i
        triples.append((x, x + (n + 2 + u if second else i), x + v))
    return check_labels(n, triples)


def bits(values):
    result = 0
    for v in values:
        result |= 1 << v
    return result


def packet(n, low, tail, direct):
    """Verify a common template once, then every permitted pair of cuts."""
    assert low[0] == (1, 3)
    s = 3 * len(low) + len(tail)
    L = 2 * s + 1
    N = s + L
    fixed = [(0, u, v) for u, v in low]
    fixed.extend((0, v - u, N + 2 * L + v) for u, v in tail)
    pairs = []
    for j in range(-s, s + 1):
        u = 1 + j % L
        v = L + 1 + (2 * j) % L
        pairs.append((N + v, v - u if j < 0 else N + u))
    pairs.sort()
    # At zero, all these triangles must already have the correct differences.
    base = fixed + [(0, u, v) for u, v in pairs]
    assert check_labels(n, base) == (n - 1, 0, 0)
    fixed_bits = bits(v for tri in fixed for v in tri)
    prefix = [0]
    for u, v in pairs:
        prefix.append(prefix[-1] | bits((u, v)))
    # Translating a triangle preserves all its differences. Three consecutive
    # intervals move by 0, 1 and 3. Bit counts detect every label collision.
    for a, b, c in types(n):
        i = a - len(fixed) + 1
        j = i + b
        assert 0 <= i <= j <= L and L - j == c
        first = prefix[i]
        second = (prefix[j] ^ prefix[i]) << 1
        third = (prefix[L] ^ prefix[j]) << 3
        labels = fixed_bits | first | second | third
        assert labels.bit_count() == 2 * n + 1 and labels.bit_length() <= maximum(n) + 1
        if direct:
            translated = [
                (x, u + x, v + x)
                for k, (u, v) in enumerate(pairs)
                for x in (0 if k < i else 1 if k < j else 3,)
            ]
            assert check_labels(n, fixed + translated) == (a, b, c)
        yield a, b, c


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--direct",
        action="store_true",
        help="also expand every template and verify every difference",
    )
    args = parser.parse_args()
    wanted = {
        (n, config)
        for n in range(1, 229)
        if n < [129, 229, 29][n % 3]
        for config in types(n)
    }
    records = Counter()
    data = Path(__file__).with_name("diameter-three.txt").read_text()
    n = 0
    left = None
    for row in data.splitlines():
        if not row or row.startswith("#"):
            continue
        if row.isdecimal():
            assert left is not None
            wanted.remove((n, short(n, left, row)))
            records["word"] += 1
            continue
        kind, size, *fields = row.split()
        n = int(size)
        left = None
        records[kind] += 1
        if kind == "D":
            wanted.remove((n, check_labels(n, decode(fields))))
        elif kind == "L":
            left = list(map(int, fields))
            assert len(left) == n - 1
        else:
            assert kind == "P"
            split = fields.index("|")
            for config in packet(
                n, decode(fields[:split]), decode(fields[split + 1 :]), args.direct
            ):
                wanted.remove((n, config))
                records["cuts"] += 1
    assert not wanted
    print("Checked", records["word"] + records["D"] + records["cuts"], "configurations")
    print(dict(records))
    if args.direct:
        print("Expanded all templates and verified every edge difference.")


if __name__ == "__main__":
    main()
