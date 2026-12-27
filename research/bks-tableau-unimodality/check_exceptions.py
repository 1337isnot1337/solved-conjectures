"""Check the logs of exact_signs for completeness and compare the descents with BKS Conjecture 8.1.

python3 check_exceptions.py all n0 n1 LOG...          (logs of `exact_signs fall n0 n1`, all parts)
python3 check_exceptions.py aft m0 m1 n0 n1 LOG
python3 check_exceptions.py thin n0 n1 LOG

The number of shapes is recomputed independently. A shape whose first row and first column have the same
length is visited together with its transpose. The forty sporadic shapes are read from check_thin.py.
"""
import re
import sys
from functools import lru_cache


def transpose(a):
    return tuple(sum(x > i for x in a) for i in range(a[0]))


def key(a):
    return max(tuple(a), transpose(a))


@lru_cache(None)
def count(n, part, rows):
    """partitions of n into at most `rows` parts of size at most `part`"""
    if n == 0:
        return 1
    if part == 0 or rows == 0 or part * rows < n:
        return 0
    return count(n, part - 1, rows) + (count(n - part, part, rows - 1) if part <= n else 0)


def exceptions(n0, n1):
    source = open("check_thin.py").read()
    start = source.index("special = [")
    scope = {}
    exec(source[start : source.index("]\n", start) + 2], scope)
    special = scope["special"]
    assert len(set(special)) == 40
    listed = {key(a) for a in special if n0 <= sum(a) <= n1}
    for n in range(n0, n1 + 1):
        listed |= {key((n // a,) * a) for a in range(2, n) if n % a == 0 and n // a >= 2}
        if n - 4 >= 6:
            listed.add(key((n - 4, 2, 2)))
        if n % 2 == 0:
            if n - 2 >= 4:
                listed.add(key((n - 2, 2)))
            if n - 4 >= 6:
                listed.add(key((n - 4, 4)))
            if n - 4 >= 2:
                listed.add(key((n - 4, 2, 1, 1)))
    return listed


mode = sys.argv[1]
k = 4 if mode == "aft" else 2
arg = list(map(int, sys.argv[2 : 2 + k]))
n0, n1 = arg[-2:]
if mode == "all":
    # first row at least as long as the first column
    wanted = sum(count(n - a, a, a - 1) for n in range(n0, n1 + 1) for a in range(1, n + 1))
elif mode == "aft":
    assert n0 >= 2 * arg[1] + 1
    wanted = sum(count(m, m, m) for m in range(arg[0], arg[1] + 1)) * (n1 - n0 + 1)
else:
    # (L,M,p) with |p|=r<=4, L>=M and M+r>=27, so that L exceeds the number of rows
    wanted = sum(
        count(r, min(r, M), r)
        for n in range(n0, n1 + 1)
        for r in range(5)
        for M in range(max(1, 27 - r), n)
        if n - r - M >= M
    )

found, shapes, parts, total = [], 0, [], set()
for name in sys.argv[2 + k :]:
    text = open(name).read()
    lines = re.findall(r"^n=\d+ \(([0-9,]+)\) ", text, re.M)
    summary = re.findall(rf"^{mode} ([0-9 ]+): nu=\d+ shapes=(\d+) .*with_negative=(\d+)$", text, re.M)
    assert len(summary) == 1, name
    words = list(map(int, summary[0][0].split()))
    assert words[:k] == arg, name
    part, of = words[k:] or (0, 1)
    parts.append(part)
    total.add(of)
    shapes += int(summary[0][1])
    assert len(lines) == int(summary[0][2]), name
    found += [key(tuple(map(int, x.split(",")))) for x in lines]
assert len(total) == 1 and sorted(parts) == list(range(*total)), "missing or repeated part"
assert shapes == wanted, (shapes, wanted)
found = set(found)


def inside(a):
    if mode == "aft":
        return arg[0] <= sum(a) - a[0] <= arg[1]
    return mode == "all" or (len(a) > 1 and sum(a[2:]) <= 4 and sum(a[1:]) >= 27)


listed = {a for a in exceptions(n0, n1) if inside(a)}
print(f"{mode} {arg}: {shapes} shapes, {len(found)} with a descent, {len(listed)} expected")
assert found == listed, (sorted(found - listed)[:5], sorted(listed - found)[:5])
