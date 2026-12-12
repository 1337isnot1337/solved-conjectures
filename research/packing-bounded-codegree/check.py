"""Finite checks of the graph packing argument. Python standard library."""

from fractions import Fraction as Q
from itertools import combinations, permutations


def check_step():
    # Nonconstant strike probabilities, common neighbors, and nonuniform rows.
    u = 6
    vertices = range(u)
    cells = [(i, z) for i in vertices for z in vertices if (z - i) % u != 5]
    h = [{(i + j) % u for j in (1, 3, 5)} for i in vertices]
    f = [{(i + j) % u for j in (1, 5)} for i in vertices]
    f[0].add(3)
    f[3].add(0)
    mass = {(i, z): Q((1, 2, 3, 2, 1)[(z - i) % u], 9 * u) for i, z in cells}
    for a in vertices:
        for index in (0, 1):
            assert sum(mass[c] for c in cells if c[index] == a) == Q(1, u)

    def struck(i, z, pair):
        return pair[0] in h[i] and pair[1] in f[z]

    theta = Q(2, 5)
    risk = {c: sum(mass[p] for p in cells if struck(*c, p)) for c in cells}
    assert len(set(risk.values())) > 1 and max(risk.values()) < theta
    coin = {c: (theta - risk[c]) / (1 - risk[c]) for c in cells}
    stay = {(c, p): 0 if struck(*c, p) else 1 - coin[c] for c in cells for p in cells}
    for c in cells:
        assert sum(mass[p] * stay[c, p] for p in cells) == 1 - theta
        for idx in (0, 1):
            surviving = sum(mass[p] * stay[c, p] for p in cells if p[idx] != c[idx])
            assert surviving == (1 - theta) * Q(u - 1, u) + (coin[c] - theta) / u

    count = 0
    for a, b in combinations(cells, 2):
        if a[1] != b[1]:
            continue
        z = a[1]
        remain = sum(mass[p] * stay[a, p] * stay[b, p] for p in cells if p[1] != z)
        joint = sum(mass[p] for p in cells if struck(*a, p) and struck(*b, p))
        assert remain <= 1 - 2 * theta + joint + 3 * theta**2 - Q(1, u) + 2 * theta / u
        count += 1
    print(f"{len(cells)} pair choices, {2*len(cells)} single and {count} overlap checks")


def check_switches():
    # Renaming the columns makes the current bijection the identity.
    vertices = range(4)
    edges = list(combinations(vertices, 2))
    graphs = []
    for mask in range(1 << len(edges)):
        g = [set() for _ in vertices]
        for bit, (i, j) in enumerate(edges):
            if mask >> bit & 1:
                g[i].add(j)
                g[j].add(i)
        graphs.append(g)
    count = 0
    for h in graphs:
        for f in graphs:
            old = {e for e in edges if e[1] in h[e[0]] & f[e[0]]}
            if not old:
                continue
            for x, j, k in permutations(vertices, 3):
                if not h[x] & f[x] or {j, k} & h[x] or k in h[j]:
                    continue
                if h[x] & f[j] or h[j] & f[k] or h[k] & f[x]:
                    continue
                new = list(vertices)
                new[x], new[j], new[k] = j, k, x
                assert {e for e in edges if e[1] in h[e[0]] and
                        new[e[1]] in f[new[e[0]]]} < old
                count += 1
    assert count
    print(f"{len(graphs)**2} graph pairs, {count} admissible conflict switches")


def check_exponents():
    # Exponents of D, dropping logarithmic factors only at strict inequalities.
    rho, p, eps, slack, var, scale = map(
        Q, ("-.001", "-.0001", "-.01", "-.04", "-.035", "-.002"))
    assert rho + 2*p > scale and -Q(1, 19) < -Q(".05")
    assert slack - rho < eps and -1 - slack - rho - 2*p < eps
    assert max(-Q(".05") - rho, -Q(1, 19), -Q(".5") - p - rho) - 2*scale < var
    assert 2*eps > var
    assert eps < p and -1 - slack - rho - 4*p < 0 and rho < 2*p
    # Exceptional edges and the directed-cut correction in the large-order proof.
    theta, loss, cap = map(Q, ("-.125", ".02", ".0001"))
    assert theta - Q(".25") < 2*theta
    assert -Q(".5") + loss + cap < -Q(".02")
    assert 1 + 2*theta + loss < Q(".78") < Q(".79")
    print("Exponent margins passed")


if __name__ == "__main__":
    check_step()
    check_switches()
    check_exponents()
