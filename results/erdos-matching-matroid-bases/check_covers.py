"""Integer checks for the multi-core extension of the Erdős endpoint comparison."""

from itertools import combinations
from math import comb


def require(condition, *parameters):
    if not condition:
        raise ArithmeticError(parameters)


def count(n, r, c, t):
    m = (c + 1)*t - 1
    return sum(comb(m, j)*comb(n - m, r - j) for j in range(t, r + 1))


def check(n, r, q):
    # For non-star tests, maximize the sum of sizes even if the cores overlap.
    H = [[0] + [count(n, r, c, t) for t in range(1, r + 1)]
         for c in range(q + 1)]
    sums = [0]
    for c in range(1, q + 1):
        for t in range(3, r + 1):
            require((c - 1)*H[c][t] >= c*H[c - 1][t], n, r, c, t)
        for i in range(1, 2*c + 1):
            j = 2*c + 1 - i
            if i <= j:
                require(i*comb(n - i - 1, r - 2) <=
                        j*comb(n - j - 1, r - 2), n, r, c, i)
        for d in range(1, c):
            require(H[d][2] + H[c - d][2] <= H[c][2], n, r, c, d)
        sums.append(max(sums[c - d] + max(H[d][2:]) for d in range(1, c + 1)))
        require(sums[c] == max(H[c][2:]), n, r, c)
    bound = max(H[q][1], H[q][r])
    for a in range(q + 1):
        require(H[a][1] + comb((q + 1 - a)*r - 1, r) <= bound, n, r, q, a)


def obstructions():
    # All maximal single tests of cost one on six points.
    universe = range(6)
    tests = [({*core}, t) for t in range(1, 4)
             for core in combinations(universe, 2*t - 1)]
    H = [{*e} for e in combinations(universe, 3)
         if e == (1, 2, 3) or (0 in e and {1, 2, 3}.intersection(e))]
    require(all(x & y for x, y in combinations(H, 2)), H)
    require(all(any(len(x & core) < t for x in H) for core, t in tests), H)
    # Two disjoint complete triple systems on five vertices each.
    G = [set(e) for start in (0, 5)
         for e in combinations(range(start, start + 5), 3)]
    for t in range(1, 4):
        for core in combinations(range(10), 3*t - 1):
            require(any(len(x.intersection(core)) < t for x in G), core)


if __name__ == "__main__":
    total = 0
    for r in range(2, 11):
        for q in range(1, 15):
            for h in sorted({0, 1, (q + 2)//2, q + 1, q*r + 3}):
                check((q + 1)*r - 1 + h, r, q)
                total += 1
    obstructions()
    print(total, "parameter runs and both obstruction examples passed")
