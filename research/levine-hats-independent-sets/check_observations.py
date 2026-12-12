"""Exact small checks for observations.md, using the standard library."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from random import Random


def biases(rows, active, message):
    """Squared posterior means, averaged over the messages."""
    groups = defaultdict(list)
    for x in active:
        groups[message[x]].append(rows[x])
    return [sum(Fraction(sum(x[a] for x in group)**2, len(group))
                for group in groups.values()) / len(active)
            for a in range(len(rows[0]))]


def check(n, messages, choices, first_orders=None):
    t = len(choices)
    rows = list(product((-1, 1), repeat=n))
    inputs = list(product(range(len(rows)), repeat=t))
    count = len(inputs)
    for length in range(n + 1):
        scale = 2**length
        popular = [sorted(range(n), key=lambda a: -list(c.values()).count(a))[:length]
                   for c in choices]
        active = [{x for x, row in enumerate(rows)
                   if all(row[a] < 0 for a in popular[i])} for i in range(t)]
        b = {}
        h = {}
        for i, j in messages:
            b[i, j] = biases(rows, active[i], messages[i, j])
            if first_orders:
                order = [a for a in first_orders[i, j] if a not in popular[i]]
                for r, a in enumerate(order):
                    assert b[i, j][a] == Fraction(1, 2**r)
            for x in inputs:
                u = tuple(0 if k in (i, j) else v for k, v in enumerate(x))
                if (i, j, u) in h:
                    continue
                selector = {v: choices[j][u[:i] + (v,) + u[i+1:]] for v in active[i]}
                h[i, j, u] = biases(rows, active[i], selector)
                for a in range(n):
                    if a in popular[i]:
                        h[i, j, u][a] = b[i, j][a] = 0
                    assert h[i, j, u][a] <= b[i, j][a]

        wins = square = diagonal = cross = conditional = fixed = main = residual = 0
        for x in inputs:
            picks = [c[x] for c in choices]
            signs = [rows[v][picks[i]] for i, v in enumerate(x)]
            white = [scale * (v in active[i]) for i, v in enumerate(x)]
            d = [white[i]*signs[i]*(picks[i] not in popular[i]) for i in range(t)]
            wins += min(signs) > 0
            square += (t - sum(white) + sum(d))**2
            diagonal += sum(v*v for v in d)
            for i, j in messages:
                u = tuple(0 if k in (i, j) else v for k, v in enumerate(x))
                cross += d[i]*d[j]
                conditional += white[j]*h[i, j, u][picks[i]]
                fixed += white[j]*b[i, j][picks[i]]
                main += b[i, j][picks[i]]
            for i, a in product(range(t), range(n)):
                residual += sum((white[j]-1)*b[i, j][a] for j in range(t) if j != i)**2

        total = sum(sum(v) for v in b.values())
        norm = sum(sum(v*v for v in bs) for bs in b.values())
        assert wins*t*t <= square == count*t*(scale-1) + diagonal + cross
        assert diagonal <= count*t*scale
        assert cross <= conditional <= fixed
        assert main*(length+1) <= count*total
        assert residual == count*(scale-1)*norm
        assert (fixed-main)**2 <= count*t*residual


def test():
    # All two-player strategies with two hats and full observation.
    for left, right in product(product(range(2), repeat=4), repeat=2):
        inputs = list(product(range(4), repeat=2))
        choices = [{x: table[x[1-i]] for x in inputs}
                   for i, table in enumerate((left, right))]
        check(2, {(0, 1): range(4), (1, 0): range(4)}, choices)
    print("256 two-player games, every white-list length")

    rng = Random(1452)
    rows = list(product((-1, 1), repeat=3))
    pairs = [(i, j) for i, j in product(range(3), repeat=2) if i != j]
    for rule in ("first black", "binary"):
        for _ in range(32):
            orders = {ij: rng.sample(range(3), 3) for ij in pairs}
            messages = {}
            for ij in pairs:
                if rule == "first black":
                    messages[ij] = [next((a for a in orders[ij] if row[a] > 0), 3)
                                    for row in rows]
                else:
                    messages[ij] = [rng.randrange(2) for _ in rows]
            choices = []
            for j in range(3):
                table = defaultdict(lambda: rng.randrange(3))
                choices.append({x: table[tuple(messages[i, j][x[i]]
                                               for i in range(3) if i != j)]
                                for x in product(range(8), repeat=3)})
            check(3, messages, choices, orders if rule == "first black" else None)
        print(f"32 three-player games ({rule}), every white-list length")


if __name__ == "__main__":
    test()
