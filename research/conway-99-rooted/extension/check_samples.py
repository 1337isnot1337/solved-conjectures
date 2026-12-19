#!/usr/bin/env python3
"""Find rows that cannot have even a local neighbourhood in the 52 samples."""
from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from check_short import LABELS, PAIRS, mask, verify


def bits(value):
    while value:
        yield (value & -value).bit_length() - 1
        value &= value - 1


def core(triple):
    rows = [0] * 24

    def link(i, j):
        rows[i] |= 1 << j
        rows[j] |= 1 << i

    link(0, 1)
    for i, label in enumerate(LABELS, 5):
        for j in label:
            link(i, j)
    for k, (pair, path) in enumerate(zip(PAIRS, triple), 21):
        for j in pair:
            link(k, j)
        for j in bits(path):
            link(k, 5 + j)
    return rows


def rejected(triple, cols):
    rows = core(triple)
    incident = [mask(j for j, c in enumerate(cols) if c >> i & 1)
                for i in range(24)]
    conflicts = [mask(j for j, d in enumerate(cols) if (c & d).bit_count() >= 2)
                 for c in cols]

    def fits(need, available, remaining):
        # Remove all vertices touching a fully used marked row.
        for i, n in enumerate(need):
            if n < 0:
                return False
            if n == 0:
                available &= ~incident[i]
        if remaining == 0:
            return not any(need)
        if available.bit_count() < remaining or not any(need):
            return False
        _, i = min(((available & incident[i]).bit_count() - n, i)
                   for i, n in enumerate(need) if n)
        for group in combinations(bits(available & incident[i]), need[i]):
            after = available
            rest = need.copy()
            for j in group:
                if not after >> j & 1:
                    break
                after &= ~conflicts[j]
                for h in bits(cols[j]):
                    rest[h] -= 1
            else:
                if fits(rest, after, remaining - len(group)):
                    return True
        return False

    bad = []
    for j, c in enumerate(cols):
        need = [2 - (c & row).bit_count() - ((c >> i) & 1)
                for i, row in enumerate(rows)]
        # Every column has weight at least two, so j itself is removed too.
        assert c.bit_count() >= 2
        if not fits(need, ((1 << 75) - 1) & ~conflicts[j], 14 - c.bit_count()):
            bad.append(j)
    return bad


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    counts = []
    for line in (ROOT / 'incidence.txt').read_text().splitlines():
        vals = list(map(int, line.split()))
        verify(vals[:3], vals[3:])
        counts.append(len(rejected(vals[:3], vals[3:])))
    print('samples, min, max, total failed rows', len(counts), min(counts),
          max(counts), sum(counts))
    assert (len(counts), min(counts), max(counts), sum(counts)) == (52, 3, 16, 424)
