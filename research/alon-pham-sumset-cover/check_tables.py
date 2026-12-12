"""Small exact tests for TABLES.md. Run with python3 check_tables.py."""

from collections import Counter
from itertools import product


def check_instance(A, phi, psi, m, q, binary):
    n = len(phi)
    if binary:
        add = lambda x, y: x ^ y
        row = letter = add
        E = H = [0]
    else:
        add = lambda x, y: (x + y) % n
        row = lambda x, y: (x + y) % m
        letter = lambda x, y: (x + y) % q
        E, H = [0, m - 1], [0, q - 1]

    buckets = Counter(phi[a] for a in A)
    isolated = [a for a in A if buckets[phi[a]] == 1]
    real = {phi[a]: psi[a] for a in isolated}

    # Compute the full function table, including all dummy positions.
    table = Counter()
    if binary:
        f = {(v, i): (real[v], 0) if v in real else (0, 1 << i)
             for v in range(m) for i in range(2)}
        for (u, i), (v, j) in product(f, repeat=2):
            a, flag = f[u, i]
            b, tag = f[v, j]
            if (i ^ j) == 1 and (flag ^ tag) == 0:
                table[row(u, v), letter(a, b)] += 1
        assert all(c % 2 == 0 for c in table.values())
        table = Counter({k: c // 2 for k, c in table.items()})
    else:
        f = [(real[v], 0) if v in real else (0, 1) for v in range(m)]
        for u, v in product(range(m), repeat=2):
            a, flag = f[u]
            b, tag = f[v]
            if (flag + tag) % 3 == 0:
                table[row(u, v), letter(a, b)] += 1

    counts = Counter(add(a, b) for a, b in product(A, repeat=2))
    surviving = Counter(add(a, b) for a, b in product(isolated, repeat=2))
    extras = 0
    for x in range(n):
        rows = {row(phi[x], e) for e in E}
        letters = {letter(psi[x], h) for h in H}
        total = sum(table[u, w] for u in rows for w in letters)
        spurious = 0
        for a, b in product(isolated, repeat=2):
            y = add(a, b)
            meets = (row(phi[a], phi[b]) in rows and
                     letter(psi[a], psi[b]) in letters)
            if x == y:
                assert meets
            elif meets:
                assert rows & {row(phi[y], e) for e in E}
                assert letters & {letter(psi[y], h) for h in H}
                spurious += 1
        assert total == surviving[x] + spurious
        extras += spurious
    return len(A) ** 2 - sum(surviving.values()), extras


def run(n, pairs, m, q, binary):
    cases = loss = extra = 0
    for phi, psi in pairs:
        for mask in range(1, 1 << n):
            A = [a for a in range(n) if mask >> a & 1]
            lost, added = check_instance(A, phi, psi, m, q, binary)
            loss += lost
            extra += added
            cases += 1
    assert loss and extra  # These stress tests deliberately cause collisions.
    print("binary" if binary else "cyclic", n, cases, loss, extra)


def main():
    for n in (5, 6, 7):
        maps = (([3 * (a * x % n) // n for x in range(n)],
                 [4 * (b * x % n) // n for x in range(n)])
                for a, b in product(range(n), repeat=2))
        run(n, maps, 3, 4, False)
    forms = [[(a & x).bit_count() % 2 for x in range(8)] for a in range(8)]
    maps = [([2 * x + y for x, y in zip(forms[1], forms[b])], forms[c])
            for b in (2, 4, 6) for c in range(8)]
    run(8, maps, 4, 2, True)


if __name__ == "__main__":
    main()
