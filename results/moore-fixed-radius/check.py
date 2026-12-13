"""Finite cross-checks for the fixed-radius Moore gap proof. Python 3.10+."""
from itertools import combinations


def sub(a, b, scale=1):
    return [(a[i] if i < len(a) else 0) - scale*(b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))]


def derivative_identity(k):
    # Coefficients are in order of increasing powers, z = 1.
    q, p = [1], [0, 1]
    for _ in range(2, k+1):
        q, p = p, sub([0]+p, q)
    deriv = [i*p[i] for i in range(1, k+1)]
    # 2(k+1) p_{k-1} - (4-X^2) p'_k vanishes modulo p_k.
    r = sub([2*(k+1)*a for a in q], sub([4*a for a in deriv], [0, 0]+deriv))
    while len(r) >= len(p):
        r = sub(r, [0]*(len(r)-len(p))+p, r[-1])[:-1]
    assert not any(r)


def path_moments(k):
    # tr((4I-T^2)T^h) = 2(k+1) (T^h)_{11}, T the path matrix.
    power = [[int(i == j) for j in range(k)] for i in range(k)]
    traces, corner = [], []
    for _ in range(k+2):
        traces.append(sum(power[i][i] for i in range(k)))
        corner.append(power[0][0])
        extended = [[0]*k] + power + [[0]*k]
        power = [[extended[i][j]+extended[i+2][j] for j in range(k)]
                 for i in range(k)]
    for h in range(k):
        assert 4*traces[h]-traces[h+2] == 2*(k+1)*corner[h]


def walk_identity(n, subsets, k):
    adj = [[j for j in range(n) if i != j and not (a & subsets[j])]
           for i, a in enumerate(subsets)]
    d = len(adj[0])
    assert all(len(row) == d for row in adj)
    # Compare a direct walk enumeration to the polynomial recurrence.
    for root in range(n):
        counts = [0]*n
        frontier = [(None, root)]
        for _ in range(k+1):
            for _, y in frontier:
                counts[y] += 1
            frontier = [(y, w) for x, y in frontier for w in adj[y] if w != x]
        q = [int(y == root) for y in range(n)]
        p = [int(y in adj[root]) for y in range(n)]
        for _ in range(2, k+1):
            q, p = p, sub([sum(p[w] for w in row) for row in adj], q, d-1)
        assert counts == [a+b for a, b in zip(q, p)]
        assert sum(counts) == 1+d*sum((d-1)**i for i in range(k))


if __name__ == "__main__":
    for radius in range(3, 33):
        derivative_identity(radius)
        path_moments(radius)
    print("Polynomial derivatives and endpoint spectral moments passed at k=3,...,32.")
    for length in (1, 2, 3):
        system = [set(a) for a in combinations(range(2*length+1), length)]
        for radius in range(2, 6):
            walk_identity(len(system), system, radius)
    print("Walk counts agree on K3, the Petersen graph and the odd graph O4.")
