"""Count orientations and sign tests, and audit the full-hook expansion for BKS 8.1.

python3 hook_audit.py                          # predictions, no expansion log
python3 hook_audit.py HOOK_LOG [LOG_DIRECTORY] # compare with exact_signs if supplied
"""

from collections import Counter
from functools import lru_cache
from itertools import accumulate
from math import comb, factorial, prod
from pathlib import Path
import re
import sys

RANGES = {"small": (1, 80), "aft5": (81, 599), "aft7": (81, 299), "thin": (81, 339)}

# Billey, Konvalinka and Swanson, Conjecture 8.1, in source order.
# https://arxiv.org/pdf/1905.00975#page=24
SPORADIC = (
    (3, 3, 2), (4, 2, 2), (4, 4, 2), (4, 4, 1, 1),
    (5, 3, 3), (7, 5), (6, 2, 1, 1, 1, 1), (5, 5, 2),
    (5, 5, 1, 1), (5, 3, 2, 2), (4, 4, 3, 1), (4, 4, 2, 2),
    (7, 3, 3), (8, 6), (6, 6, 2), (6, 6, 1, 1),
    (5, 5, 2, 2), (5, 3, 3, 3), (4, 4, 4, 2), (11, 5),
    (10, 6), (9, 7), (7, 7, 2), (7, 7, 1, 1),
    (6, 6, 4), (6, 6, 1, 1, 1, 1), (6, 5, 5), (5, 5, 3, 3),
    (12, 6), (11, 7), (10, 8), (15, 5),
    (14, 6), (11, 9), (16, 6), (12, 10),
    (18, 6), (14, 10), (20, 6), (22, 6),
)


def transpose(a):
    return tuple(sum(r >= j for r in a) for j in range(1, a[0] + 1))


def exceptions():
    assert len({max(a, transpose(a)) for a in SPORADIC}) == len(SPORADIC) == 40
    raw = list(SPORADIC)
    for k in range(2, 81):
        raw.extend((k,) * h for h in range(2, 80 // k + 1))
        if k >= 6:
            raw.append((k, 2, 2))
        if k % 2 == 0:
            raw.append((k, 2, 1, 1))
            if k >= 4:
                raw.append((k, 2))
            if k >= 6:
                raw.append((k, 4))
    small = {a for t in raw if sum(t) <= 80 for a in (t, transpose(t))}
    oriented = {a for a in small if a[0] >= len(a)}
    assert len({max(a, transpose(a)) for a in oriented}) == 330
    return {"small": oriented, "aft5": set(), "aft7": set(),
            "thin": {(k, k) for k in range(41, 170)}}


def direct(a):
    """Integer division passes first, with no cancellation or reduction modulo a power of 2."""
    n = sum(a)
    hooks = [w-j + sum(v > j for v in a[i+1:]) for i, w in enumerate(a) for j in range(w)]
    degree = n*(n+1)//2 - sum(hooks)
    c = [1] + [0]*(degree//2)
    for h in sorted(hooks, reverse=True):
        for i in range(h, len(c)):
            c[i] += c[i-h]
    for h in range(n, 0, -1):
        for i in range(len(c)-1, h-1, -1):
            c[i] -= c[i-h]
    assert min(c) >= 0
    size = 2*sum(c) - (c[-1] if degree % 2 == 0 else 0)
    assert size*prod(hooks) == factorial(n)
    return [c[0]] + [v-u for u, v in zip(c, c[1:])]


def enumerate_sporadic():
    """Insert 1,...,n in increasing order. Check every coefficient against direct()."""
    shapes = set(SPORADIC)
    orientations = shapes | {transpose(a) for a in shapes}
    assert len(orientations) == 77
    total = 0
    for a in sorted(orientations):
        n = sum(a)
        rows = [0] * len(a)
        hits = Counter()

        def insert(k, last, major):
            if k == n:
                hits[major] += 1
                return
            for r in range(len(a)):
                if rows[r] == a[r] or (r and rows[r] == rows[r-1]):
                    continue
                rows[r] += 1
                insert(k+1, r, major + (k if r > last else 0))
                rows[r] -= 1

        insert(0, 0, 0)
        assert min(hits) == sum(i*v for i, v in enumerate(a))
        degree = max(hits) - min(hits)
        half = list(accumulate(direct(a)))
        mirror = half[-2::-1] if degree % 2 == 0 else half[::-1]
        assert half + mirror == [hits[k] for k in range(min(hits), max(hits)+1)]
        if a in shapes:
            total += hits.total()
    assert total == 2_002_952
    print(len(shapes), "sporadic shapes,", total, "tableaux,", len(orientations), "orientations checked")


def check_family_inputs():
    """Test the three initial values on each of the six progressions in the Lean proof."""
    for t in range(18):
        l = 2*t + 4
        m = 2*t + 6
        u = 2*t + 2
        v = t + 6
        examples = [
            ((l, 2), l-1, -1),
            ((m, 4), 2*m-3, -1),
            ((u, 2, 1, 1), 2*u-1, -1),
            ((v, 2, 2), 2*v-1, -(v//6 + int(v % 6 == 4))),
        ]
        for a, k, value in examples:
            f = direct(a)
            assert f[k] == value and f == direct(transpose(a)), a


def verify_bounds():
    assert factorial(80) < 2**396
    assert comb(599, 26)**2 * factorial(26) < 2**394
    assert 2**339 * 339**4 < 2**373
    v = direct((8, 7, 7, 7, 6, 6, 5, 4))
    assert len(v) == 468 and min(v) >= 0 and v[2] == 8 and v[252] == 0x6b4c26ece7643229c1
    assert [k for k, t in enumerate(direct((4, 4))) if t < 0] == [1, 5]


# Statistics are (number of diagrams, sum of degrees, number of odd degrees).
def shift(stats, k):
    n, total, odd = stats
    return n, total + n*k, n - odd if k % 2 else odd


def combine(*rows):
    return tuple(map(sum, zip(*rows)))


@lru_cache(None)
def box(n, w, h):
    if n == 0:
        return 1, 0, 0
    if n < 0 or w*h < n:
        return 0, 0, 0
    w, h = min(w, n), min(h, n)
    # Split according to whether the top row fills the width.
    return combine(box(n, w-1, h), shift(box(n-w, w, h-1), (w-1)*(n-w)))


def expected(mode, n):
    if mode == "small":
        rows = [shift(box(n-l, l, l-1), (l-1)*(n-l)) for l in range(1, n+1)]
    elif mode == "thin":
        rows = []
        for r in range(5):
            for b in range(27-r, (n-r)//2+1):
                l = n - b - r
                rows.append(shift(box(r, r, r), (b-1)*r + (l-1)*(b+r)))
    else:
        aft = range(5, 7) if mode == "aft5" else range(7, 27)
        rows = [shift(box(m, m, m), (n-m-1)*m) for m in aft]
    count, degree, odd = combine(*rows)
    assert (degree - odd) % 2 == 0
    return count, (degree - odd) // 2


def audit_full_hook(name, predictions, dips):
    seen = set()
    actual = {mode: {} for mode in RANGES}
    pending = {}
    for line in Path(name).read_text().splitlines():
        if line.startswith("dip "):
            left, right = line[4:].split(" | ")
            degree, *shape = map(int, left.split())
            a = tuple(shape)
            assert a and a not in pending and list(a) == sorted(a, reverse=True) and min(a) > 0
            n = sum(a)
            assert 2*degree == n*(n-1) - sum(x*(x-1+2*i) for i, x in enumerate(a))
            ks = tuple(map(int, right.split()))
            assert ks and ks == tuple(sorted(set(ks))) and 1 <= ks[0] <= ks[-1] <= degree//2
            assert ks == tuple(k for k, t in enumerate(direct(a)) if t < 0), a
            pending[a] = (degree, len(ks), ks[:4])
            continue
        mode, n, count, tests, number = line.split()
        tag = mode, int(n)
        assert tag not in seen and predictions[tag] == (int(count), int(tests)), tag
        seen.add(tag)
        assert int(number) == len(pending) and all(sum(a) == tag[1] for a in pending)
        actual[mode].update(pending)
        pending.clear()
    assert not pending and seen == set(predictions)
    for mode, found in actual.items():
        assert found.keys() == dips[mode], (mode, set(found) ^ dips[mode])
    return actual


def compare(directory, predictions, actual):
    logs = {
        "small": [(f"small80_{i}.log", f"all 1 80 {i} 16") for i in range(16)],
        "aft5": [("aft_5.log", "aft 5 6 81 599")],
        "aft7": [("aft_7.log", "aft 7 26 81 299")],
        "thin": [("thin.log", "thin 81 339")],
    }
    for mode, files in logs.items():
        got, count, stages = {}, 0, Counter()
        for filename, header in files:
            *lines, end = (Path(directory) / filename).read_text().splitlines()
            match = re.fullmatch(header + r": nu=\d+ shapes=(\d+) certified: double=(\d+) "
                                 r"long_double=(\d+) with_negative=(\d+)", end)
            assert match, filename
            n, a, b, neg = map(int, match.groups())
            assert n >= a + b + neg and len(lines) == neg
            count += n
            stages.update(double=a, extended=b, integer=n-a-b)
            for row in lines:
                match = re.fullmatch(r"n=(\d+) \(([\d,]+)\) D=(\d+) neg=(\d+) k= ([\d ]+)", row)
                assert match, row
                cells, shape, degree, negatives, ks = match.groups()
                key = tuple(map(int, shape.split(",")))
                assert key not in got and sum(key) == int(cells)
                got[key] = int(degree), int(negatives), tuple(map(int, ks.split()))
        assert count == sum(c for (name, _), (c, _) in predictions.items() if name == mode)
        assert got == actual[mode], mode
        print(mode, "agrees with exact_signs", dict(stages))


def main():
    if not __debug__ or len(sys.argv) > 3:
        raise SystemExit("Use python3 hook_audit.py [HOOK_LOG [LOG_DIRECTORY]] without -O")
    verify_bounds()
    check_family_inputs()
    dips = exceptions()
    enumerate_sporadic()
    predictions = {}
    for mode, (lo, hi) in RANGES.items():
        stats = [expected(mode, n) for n in range(lo, hi+1)]
        predictions.update({(mode, lo+i): row for i, row in enumerate(stats)})
        count, tests = combine(*stats)
        print(mode, count, "orientations", tests, "signs", len(dips[mode]), "expected with a descent")
    if len(sys.argv) >= 2:
        actual = audit_full_hook(sys.argv[1], predictions, dips)
        print("All sizes and exceptional orientations agree with the predictions")
        if len(sys.argv) == 3:
            compare(sys.argv[2], predictions, actual)


if __name__ == "__main__":
    main()
