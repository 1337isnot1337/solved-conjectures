"""Fixed-split profile certificates for scores 43, 44 and 45. See profile.md."""
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
# Boruszewski's Score39.kinds in (root-A, root-B, AA, AB, BB) order.
TYPES = [(a, b, i, c, j) for a, b, i, c, j in product(
    range(2), range(2), range(2), range(3), range(2))
    if a+b <= 1 and a+2*i+c <= 3 and b+2*j+c <= 3
    and a+b+i+c+j <= 2 and not (a*i or b*j)]
KINDS = "OICDDIJDGFHGHF"
ORDER = "OICDJGFH"
DOUBLE = [k for k, t in enumerate(TYPES) if sum(t) == 2]
SWAP = [TYPES.index((b, a, j, c, i)) for a, b, i, c, j in TYPES]
assert len(TYPES) == len(KINDS) == 14

# Exterior masks, in the same order as completion.cpp.
TRIPLES = [x for x in range(512) if x.bit_count() == 3]
FOURS = [x for x in range(512) if x.bit_count() == 4]


def masks(size):
    return [x for x in range(512) if x.bit_count() == size]


def profiles():
    """Choose doubled colours. Their counts force the single and absent counts."""
    p = [0] * 14

    def visit(pos, left):
        if pos == len(DOUBLE):
            for k, t in enumerate(TYPES):
                if sum(t) == 1:
                    p[k] = left[t.index(1)]
            p[0] = 15 - sum(p[1:])
            if p[0] >= 0 and p <= [p[i] for i in SWAP]:
                yield tuple(p)
            return
        k = DOUBLE[pos]
        for n in range(1 + min(a//b for a, b in zip(left, TYPES[k]) if b)):
            p[k] = n
            yield from visit(pos+1, [a-n*b for a, b in zip(left, TYPES[k])])

    yield from visit(0, [3, 3, 3, 9, 3])


def group(p):
    h = sum(p[i] for i in (9, 10, 12, 13))
    return h, p[4]+p[6], p[0], p[10]+p[12], p[6]


def matching(t):
    """Complete a single colour of the given type to a perfect matching."""
    cells = [[0], [1, 2, 3], [4, 5, 6], list(range(7, 16))]
    edges = []

    def take(i, j):
        edges.append((1 << cells[i].pop()) | (1 << cells[j].pop()))

    for (i, j), count in zip([(0, 1), (0, 2), (1, 1), (1, 2), (2, 2)], t):
        for _ in range(count):
            take(i, j)
    for i in range(4):
        while cells[i]:
            take(i, 3)
    assert len(edges) == 8 and sum(edges) == 65535
    root = next(e for e in edges if e & 1) >> 7
    ordinary = sum(e >> 7 for e in edges if e & 126)
    outside = [e >> 7 for e in edges if not e & 127]

    def closed(s):
        return all(e & s in (0, e) for e in edges)

    marks = [t for t in TRIPLES if any(closed((t << 7) | a) for a in (1, 14, 112))
             or closed((511 ^ t) << 7)]
    return root, ordinary, outside, marks


def prices():
    """Read the same thirteen rows that are checked by the Lean kernel."""
    text = (HERE / "WildProfile.lean").read_text()
    data = text.split("def rules : List Price := [", 1)[1].split("⟩]", 1)[0]
    for line in data.splitlines():
        if line.strip():
            u, v, *nums = map(int, re.findall(r"-?\d+", line))
            assert len(nums) == 21
            yield u, v, nums[:8], nums[8:13], nums[13:]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def placements(rule):
    """Return bitsets for the low and high bits of each mark weight."""
    u, v, w, fees, allowance = rule
    assert all(0 <= a <= 3 for a in w)
    templates = [(ORDER.index(k), matching(t)) for k, t in zip(KINDS, TYPES)]
    result = []
    for a, b in product(masks(u), masks(v)):
        if a & b:
            continue

        def weight(t):
            i = (a & t).bit_count()
            return w[4*i + (b & t).bit_count() if v else i]

        for k, (root, ordinary, edges, marks) in templates:
            counts = [int(bool(root & a)), int(bool(root & b)), (ordinary & a).bit_count(),
                      sum(e & a == e for e in edges), sum(e & b == e for e in edges)]
            assert sum(map(weight, marks)) <= allowance[k] + dot(fees, counts)
        result.append(tuple(sum(1 << j for j, t in enumerate(TRIPLES) if weight(t) & bit)
                            for bit in (1, 2)))
    assert len(result) == comb(9, u) * comb(9-u, v)
    return result


def budget(rule, p):
    u, v, _, fees, allowance = rule
    kinds = [sum(n for n, k in zip(p, KINDS) if k == name) for name in ORDER]
    return dot(fees, (u, v, 6*u, comb(u, 2), comb(v, 2))) + dot(allowance, kinds)


def prepare():
    rules = list(prices())
    assert len(rules) == 13 and rules[0][:3] == (1, 0, [0, 1, 0, 0, 0, 0, 0, 0])
    caps = {}
    counts = Counter()
    for p in profiles():
        key = group(p)
        h, j, x, y, _ = key
        score = 36+h+3*j
        if 43 <= score <= 45:
            counts[score, "all"] += 1
            assert budget(rules[0], p) == 18+h+j-x+2*y
            counts[score, "degree"] += budget(rules[0], p) < 28
            if h+j-x <= 2:
                counts[score, "tested"] += 1
                costs = [budget(r, p) for r in rules]
                assert caps.setdefault(key, costs) == costs
                counts[score, "direct"] += key[:4] in [(4, 1, 3, 2), (1, 2, 2, 1)]
    assert len(caps) == 15
    for s, exp in [(43, (144, 128, 19, 5)), (44, (166, 133, 12, 0)), (45, (175, 144, 6, 0))]:
        row = tuple(counts[s, k] for k in ("all", "degree", "tested", "direct"))
        assert row == exp
        print("profiles", s, *row)
    return caps, [placements(r) for r in rules]


def family(test):
    return sum(1 << i for i, t in enumerate(TRIPLES) if test(t))


# For the direct obstruction, s has size four, r is the missing triple
# and 511 ^ s ^ r is the twin pair in the note.
PARITY = {s: family(lambda t: (s & t).bit_count() % 2 == 0) for s in FOURS}
SPECIAL = set()
for s, odd in PARITY.items():
    for r in TRIPLES:
        if not r & s:
            pair = 511 ^ s ^ r
            SPECIAL.add(odd ^ family(lambda t: t == r or (t & ~s) == pair))


def check(leaves):
    caps, tables = prepare()
    assert max((a & b).bit_count() for a in PARITY.values() for b in PARITY.values()
               if a != b) == 21
    keys = sorted(caps)
    # A set bit keeps one of 15 groups possible. Each weight is nonnegative.
    size_ok = [sum(1 << i for i, (h, j, *_) in enumerate(keys) if n <= 36+h+3*j)
               for n in range(46)]
    limits = [[sum(1 << i for i, key in enumerate(keys) if d <= caps[key][j])
               for d in range(136)] for j in range(len(tables))]
    count = 0
    surviving = Counter()
    odd_min = {k: 100 for k in keys}
    for line in leaves:
        if not line.startswith("leaf "):
            continue
        count += 1
        marks = int(line[5:], 2)
        n = marks.bit_count()
        keep = size_ok[n]
        for j, (tests, ok) in enumerate(zip(tables, limits, strict=True)):
            d = max((marks & lo).bit_count() + 2*(marks & hi).bit_count() for lo, hi in tests)
            if j == 0 and n < 34:
                assert d == 28  # Price 1 measures maximum point degree.
            keep &= ok[d]
            if not keep:
                break
        if not keep:
            continue
        odd = max((marks & f).bit_count() for f in PARITY.values())
        for i, k in enumerate(keys):
            if keep >> i & 1:
                score = 36+k[0]+3*k[1]
                assert n >= 40 and odd >= {43: 39, 44: 38, 45: 34}[score]
                assert n > 42 or odd == 40
                assert score == 45 or odd >= min(40, 82-n)
                assert k[:4] != (1, 2, 2, 1)
                if k[:4] == (4, 1, 3, 2):
                    assert marks in SPECIAL
                surviving[k] += 1
                odd_min[k] = min(odd_min[k], odd)
    assert count == 176849 and len(SPECIAL) == 1260
    assert surviving[4, 1, 3, 2, 0] == 2
    print("checked leaves", count, "exceptional families", len(SPECIAL))
    for k in keys:
        print("group", k, "passing leaves", surviving[k], "minimum odd",
              odd_min[k] if surviving[k] else "-")


def main():
    with tempfile.TemporaryDirectory() as d:
        checker = Path(d) / "profiles"
        subprocess.run(["c++", "-std=c++20", "-O3", "-DWILD_PROFILE",
                        str(HERE / "completion.cpp"), "-o", checker], check=True)
        with tempfile.TemporaryFile(mode="w+t") as leaves:
            subprocess.run([checker], stdout=leaves, check=True)
            leaves.seek(0)
            check(leaves)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O for certificate checks.")
    main()
