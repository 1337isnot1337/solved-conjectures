"""Integral cross-checks for OPPOSITE.md. Labels and positions start at zero."""
from itertools import combinations, product
from random import Random


def require(condition, witness):
    if not condition:
        raise ArithmeticError(witness)


def cube(dimension):
    return tuple(product((-1, 1), repeat=dimension))


def cells(r):
    a, b, mono = [], [], []
    for y in cube(r):
        (a if y[0] > y[1] else b if y[0] < y[1] else mono).append(y + (0,))
    return a, b, mono


def check(parts, m, table, sharp=False):
    a, b, mono = parts
    n = len(b)
    xs = cube(m - 1)
    total = n * len(xs)
    tail = range(2, len(b[0]))
    rows = [(y, 0) for y in a] + list(zip(b + mono, table, strict=True))
    # The extra position of value zero represents any unseen hat.
    coeff = [[sum(y[j] for y, f in rows if f == i) for i in range(m)]
             for j in range(len(b[0]))]
    direct = sum(max(sum(xi * ci for xi, ci in zip(x, col)) for col in coeff)
                 for x in cube(m))
    left = list(zip(b, table[:n]))
    right = list(zip(mono, table[n:]))

    def smaller(x, ell):
        return max(sum(x[i] * (y[j] - y[0]) for y, i in right if y[ell] == y[0])
                   for j in tail)

    excess = k_sum = u_sum = 0
    cases = []
    for xx in xs:
        x = (0,) + xx
        d = abs(sum(x[i] for y, i in left))
        h = [sum(x[i] * y[j] for y, i in left) for j in tail]
        k = [sum(x[i] * (y[j] - y[0]) for y, i in right) // 2 for j in tail]
        w = max(c + 2 * z for c, z in zip(h, k))
        k_max = max(0, *k)
        u = max(0, *(abs(c + z) - n for c, z in zip(h, k)))
        excess += max(0, w - n + d) + max(0, w - n - d)
        k_sum += k_max
        u_sum += u
        cases.append((x, k_max, u))
    require(direct == 2 * total + excess, ("head scores", table))
    require(excess <= 2 * k_sum + u_sum, ("separation", table))
    if sharp:
        residual = sum(smaller(x, 2) for x, _, _ in cases)
        require(2 * direct == 6 * total + residual, ("recursion", table))
    for i, j in combinations(range(1, m), 2):
        q = sum(label not in (i, j) for _, label in left)
        values = [sum(((f == i) - (f == j)) * y[t] for y, f in left)
                  for t in list(tail)[:-1]]
        idx = max(range(len(values)), key=lambda v: abs(values[v]))
        ell = idx + 2
        if values[idx] < 0:
            i, j = j, i
        beta = sum(((f == i) - (f == j)) * (y[ell] - y[0]) for y, f in right) // 2
        agree = [(x, k, u) for x, k, u in cases if x[i] == x[j]]
        count = len(agree)
        k_same = sum(k for _, k, _ in agree)
        u_same = sum(u for _, _, u in agree)
        rest = sum(smaller(x, ell) for x, _, _ in agree)
        require(2 * (k_sum - k_same) <= n * count, ("width", table))
        require(2 * k_same <= rest + (n - beta) * count, ("merge", table))
        require(u_same <= q * count, ("agreement", table))
        require(u_sum - u_same <= max(n // 2 + q, beta - q) * count,
                ("disagreement", table))
        require(2 * u_sum <= max(n // 2 + 2 * q, beta) * len(xs),
                ("combined", table))


def main():
    parts = cells(3)
    count = 0
    for table in product((1, 2, 3), repeat=6):
        check(parts, 4, table)
        count += 1
    random = Random(1764)
    exact = 0
    for m, r in [(5, 4), (6, 5), (7, 6)]:
        parts = cells(r)
        a, b, mono = parts
        for rep in range(40):
            table = [random.randrange(1, m) for _ in b + mono]
            sharp = rep % 4 == 0
            if sharp:
                table = [1 if y[2] == -1 else 2 for y in b]
                table += [random.randrange(2, m) if y[0] == y[2]
                          else 1 if y[0] == 1 else 2 for y in mono]
                exact += 1
            elif rep % 4 == 1:
                for i in range(len(b)):
                    table[i] = random.choice((1, 2)) if i else 3
            check(parts, m, table, sharp)
            count += 1
    print(f"Passed {count} selector tables, including {exact} prescribed recursions.")


if __name__ == "__main__":
    main()
