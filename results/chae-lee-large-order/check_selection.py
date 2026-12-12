"""Finite stress tests for selection and reuse in PROOF.md. Standard library only."""

from itertools import product


def require(condition, context):
    if not condition:
        raise AssertionError(context)


def addition(moduli):
    points = list(product(*(range(m) for m in moduli)))
    index = {x: i for i, x in enumerate(points)}
    return [[index[tuple((a + b) % m for a, b, m in zip(x, y, moduli))]
             for y in points] for x in points]


def check(add, A, k, totals):
    def plus(X, Y):
        return {add[x][y] for x in X for y in Y}

    def shift(X, a):
        return {add[x][a] for x in X}

    def power(X, h):
        result = {0}
        for _ in range(h):
            result = plus(result, X)
        return result

    sums = [{0}]
    for _ in range(k):
        sums.append(plus(sums[-1], A))
    N = len(sums[k])
    for p in range(1, k + 1):
        require(len(sums[p]) ** k >= N ** p, ("projection", A, k, p))
    totals["inputs"] += 1

    # Use small budgets even where the asymptotic budget would take all of A.
    for m in (1, 2, 3, 5):
        Y = [{0}]
        deficits = []
        B = set()
        for j in range(1, min(k, 5) + 1):
            choices = [(a, shift(Y[-1], a)) for a in sorted(A)]
            union = set()
            for _ in range(m):
                a, new = max(choices, key=lambda pair: len(pair[1] - union))
                union.update(new)
                B.add(a)
            deficit = max(len(S - union) for _, S in choices)
            deficits.append(deficit)
            Y.append(union)
            require(m * deficit <= len(union), ("greedy", A, j, m))
            require(len(B) <= j * m and union <= power(B, j), ("increments", A))
            totals["levels"] += 1

            blocks = k // j
            Z = power(Y[j], blocks)
            required = shift(Z, next(iter(power({min(B)}, k - j * blocks))))
            require(required <= power(B, k), ("padding", A, m, j))

            for i in range(j):
                d = j - i
                p = d * blocks
                bad = sum(deficits[i:j])
                missed = max(len(shift(Y[i], x) - Y[j]) for x in sums[d])
                require(missed <= bad, ("first exit", A, m, i, j))
                require(len(Y[i]) * len(Z) >=
                        (len(Y[i]) - blocks * bad) * len(sums[p]),
                        ("reuse", A, m, i, j))
                totals["windows"] += 1
                totals["losses"] += int(missed > 0)
                if blocks >= 2 and missed > 0 and blocks * bad < len(Y[i]):
                    totals["positive reuse with losses"] += 1


def main():
    totals = dict.fromkeys(("inputs", "levels", "windows", "losses",
                           "positive reuse with losses"), 0)
    groups = [(m,) for m in range(2, 9)] + [(2, 2), (2, 3), (2, 2, 2), (3, 3)]
    for group in groups:
        add = addition(group)
        for mask in range(1, 1 << len(add)):
            A = {a for a in range(len(add)) if mask >> a & 1}
            check(add, A, 7, totals)

    for n in (19, 37, 61):
        add = addition((n,))
        for gap in (1, 2, 5, 9):
            A = {0, 1, gap, (gap + 2) % n, (2 * gap + 3) % n}
            check(add, A, 11, totals)
    for key, count in totals.items():
        print(key, count)
    require(totals["losses"] and totals["positive reuse with losses"],
            "need a test with an actual exit and a nonvacuous block bound")


if __name__ == "__main__":
    main()
