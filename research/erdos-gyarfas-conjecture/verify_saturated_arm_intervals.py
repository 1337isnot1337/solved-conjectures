"""Self-check the explicit saturation constructions. No search assumption."""
from itertools import product
from math import prod


def edges(path):
    return {frozenset((a, b)) for a, b in zip(path, path[1:])}


def arm(n, w, left, right):
    old = [left] + [(n, i) for i in range(1, w)] + [right]
    ears = {}
    for i in range(1, w-3, 2):
        ears[i] = [old[i], (n, i, 0), (n, i, 1), old[i+3]]
    return old, ears


def detour(old, ears, r):
    starts = sorted(ears)[:r]
    p = [old[0]]
    for i in starts:
        p.extend(ears[i])
    p.extend(old[starts[-1]+4:])
    return p


def test_arm(w):
    old, ears = arm("a", w, "s", "t")
    g = edges(old)
    for ear in ears.values():
        g |= edges(ear)
    for r in range(1, len(ears)+1):
        p = detour(old, ears, r)
        assert len(p) == len(set(p)) == w+1+2*(r-1)
        assert p[0]=="s" and p[-1]=="t" and edges(p) <= g
    return len(ears)


def collision(i, j):
    a, A = arm("a", 9, "v", "x")
    b, B = arm("b", 11, "v", "y")
    B[j][1:3] = A[i][1:3]
    g = edges(a) | edges(b)
    for ear in list(A.values())+list(B.values()):
        g |= edges(ear)
    if i == j:
        cycle = a[:i+1] + [A[i][1]] + list(reversed(b[1:j+1]))
    elif i == 1:
        cycle = ["v", a[1], A[1][1], b[3], *reversed(B[1])]
    else:
        cycle = ["v", b[1], B[1][1], a[3], *reversed(A[1])]
    assert len(cycle) == len(set(cycle)) in (4, 8)
    assert edges(cycle+[cycle[0]]) <= g


def twice_ears_walk(widths, counts):
    take = []
    g = set()
    n = len(widths)
    for i, (w, r) in enumerate(zip(widths, counts)):
        old, ears = arm(i, w, ("branch", i), ("branch", (i+1)%n))
        take += detour(old, ears, r)[:-1] if r else old[:-1]
        g |= edges(old)
        for ear in ears.values():
            g |= edges(ear)
    assert len(take) == len(set(take))
    assert len(take) == sum(widths)+sum(2*max(0,r-1) for r in counts)
    assert edges(take+[take[0]]) <= g
    return len(take)


def hits(lo, hi):
    p = 1 << (lo-1).bit_length()
    return p <= hi


def main():
    npath = sum(test_arm(w) for w in range(5, 206, 2))
    for i,j in product((1,3), repeat=2):
        collision(i,j)
    ncycle = 0
    cases = [(5,7,9,11), (9,7,5,13,9,7)]
    for ws in cases:
        cap = [(w-3)//2 for w in ws]
        lengths = {twice_ears_walk(ws, rs)
                   for rs in product(*(range(1, k+1) for k in cap))}
        assert lengths == set(range(sum(ws), sum(ws)+sum(w-5 for w in ws)+1, 2))
        ncycle += prod(cap)
    for w in range(7, 10002, 2):
        assert hits(4*w, 8*w-20) or hits(6*w, 9*w-15)
        if w != 11:
            assert hits(4*w, 7*w-15) or hits(6*w, 9*w-15)
    print(f"Checked {npath} explicit arm paths, 4 local collisions, "
          f"{ncycle} unequal-arm cycles, and 4998 uniform arithmetic cases.")


if __name__ == "__main__":
    main()
