"""Finite checks of the adaptive read-once estimate. Standard Python 3."""

from collections import defaultdict
from itertools import product
from math import log, sqrt
from random import Random

from check import close, entropy_term, require, walsh


# A row is (input bit mask, ((child, sign), (child, sign))).
# For an idle step the two transitions are identical.
def random_program(n, depth, width, rng):
    out = [rng.choice((-1, 1)) for _ in range(width)]
    future = [0] * width
    layers = []
    for t in reversed(range(depth)):
        possible = []
        layer = []
        for _ in range(width if t else 1):
            plus, minus = (rng.randrange(width) for _ in range(2))
            used = future[plus] | future[minus]
            bits = [1 << j for j in range(n) if not used >> j & 1]
            signs = [rng.choice((-1, 1)) for _ in range(2)]
            if not bits or rng.randrange(8) == 0:
                row = (0, ((plus, signs[0]),) * 2)
                used = future[plus]
            else:
                bit = rng.choice(bits)
                row = (bit, ((plus, signs[0]), (minus, signs[1])))
                used |= bit
            possible.append(used)
            layer.append(row)
        layers.append(layer)
        future = possible
    return list(reversed(layers)), out


def adaptive_tree(n, rng, labels):
    layer = [0]
    layers = []
    for _ in range(n):
        next_layer = []
        rows = []
        for mask in layer:
            bit = rng.choice([1 << j for j in range(n) if not mask >> j & 1])
            first = len(next_layer)
            next_layer.extend([mask | bit] * 2)
            rows.append((bit, ((first, 1), (first + 1, 1))))
        layers.append(rows)
        layer = next_layer
    return layers, labels


def delayed_data(times):
    # A complete path first queries the data sign in any one of 'times'
    # distinct layers. Its unconditional output is always that data sign.
    wait = (0, ((0, 1),) * 2)
    query = (1, ((2, 1), (2, -1)))
    done = (0, ((2, 1),) * 2)
    layers = []
    for i in range(1, times):
        choose = (1 << i, ((1, 1), (0, 1)))
        layers.append([choose, done, done] if i > 1 else [choose])
        layers.append([wait, query, done])
    layers.append([query, done, done] if times > 1 else [query])
    return layers, [1, 1, 1]


def evaluate(layers, out, x):
    z, s, bits = 0, 1, 0
    for layer in layers:
        bit, choices = layer[z]
        require(not bit & bits, (bits, bit))
        bits |= bit
        z, sign = choices[int(bool(bit & x))]
        s *= sign
    return out[z] * s


def upper(x, y):
    require(x <= y + 1e-9 * (1 + abs(x) + abs(y)), (x, y))


def test(n, layers, out, delayed=False):
    size = 1 << n
    coeff = [[a] + [0] * (size - 1) for a in out]
    coefficients = []
    # Compute all the continuation coefficients from the graph.
    for layer in reversed(layers):
        previous = []
        for bit, ((zp, ep), (zm, em)) in layer:
            c = [0] * size
            for t, (x, y) in enumerate(zip(coeff[zp], coeff[zm])):
                if t & bit:
                    require(x == y == 0, (t, bit, x, y))
                    continue
                c[t] = (ep * x + em * y) / 2
                if bit:
                    c[t | bit] = (ep * x - em * y) / 2
            previous.append(c)
        coeff = previous
        coefficients.append(coeff)
    truth = [evaluate(layers, out, x) for x in range(size)]
    direct = [x / size for x in walsh(truth)]
    require(direct == coeff[0], direct)
    mu = [x * x for x in direct]
    influence = sum(t.bit_count() * m for t, m in enumerate(mu))
    entropy = sum(map(entropy_term, mu))
    sets = defaultdict(set)
    atoms = [[(m, m)] if m else [] for m in mu]
    exits = [[] for _ in mu]
    exits[0].append(1.0)
    prob = {0: 1.0}
    width = 1
    for time, (layer, coeff) in enumerate(zip(layers, reversed(coefficients))):
        width = max(width, len(prob))
        children = defaultdict(float)
        for z, p in prob.items():
            bit, edges = layer[z]
            for child, _ in edges:
                children[child] += p / 2
            if not bit:
                continue
            sets[bit].add(time)
            for t, a in enumerate(coeff[z]):
                if t & bit:
                    continue
                d = coeff[z][t | bit]
                if d:
                    l = p * d * d
                    atoms[t].append((l, p * (a * a + d * d)))
                    exits[t | bit].append(l)
        prob = children
    b = max(map(len, sets.values()), default=0)
    nmax = 0
    A = D = B = 0.0
    Q = [sum(weights) for weights in exits]
    close(sum(Q), 1 + influence)
    for t, mass in enumerate(Q):
        close(sum(l for l, _ in atoms[t]), mass)
        if not mass:
            continue
        if t:
            nmax = max(nmax, len(exits[t]))
        upper(sum(sqrt(l * q**3) for l, q in atoms[t]), 2 * mass**2)
        A += sum(l * log(mass / l) for l, _ in atoms[t])
        D += sum(l * log(mass / q) for l, q in atoms[t])
        B += sum(e * log(mass / e) for e in exits[t])
    require(nmax <= width**b, (nmax, width, b))
    if delayed:
        require(nmax == n and mu[1] == 1, (nmax, n, mu))
    close(A - B, entropy)
    upper(A, 3 * D + 2 * (1 + influence) * log(2))
    upper(D, B + 3 * influence)
    upper(B, b * log(width) * influence)
    upper(entropy, 2 * B + (9 + 2 * log(2)) * influence)
    return sum(len(x) for x in exits[1:])


def main():
    rng = Random(8109703799)
    n_programs = n_atoms = 0
    for n in range(1, 4):
        for labels in product((-1, 1), repeat=1 << n):
            n_atoms += test(n, *adaptive_tree(n, rng, labels))
            n_programs += 1
    for n in range(2, 9):
        for _ in range(120):
            depth, width = rng.randrange(1, n + 6), rng.randrange(1, 8)
            n_atoms += test(n, *random_program(n, depth, width, rng))
            n_programs += 1
    for n in range(1, 11):
        n_atoms += test(n, *delayed_data(n), delayed=True)
        n_programs += 1
    print(f"{n_programs} programs, {n_atoms} positive nonempty exit atoms")


if __name__ == "__main__":
    main()
