"""Check the segmented first-query argument on small signed programs."""

from collections import defaultdict
from itertools import product
from math import log, sqrt
from random import Random

from adaptive import adaptive_tree, delayed_data, evaluate, random_program, upper
from check import close, entropy_term, require, walsh


def test(n, layers, out, rng):
    size = 1 << n

    def suffix(layer_index, z, x):
        sign = 1
        for layer in layers[layer_index:]:
            bit, choices = layer[z]
            z, edge = choices[int(bool(bit & x))]
            sign *= edge
        return sign * out[z]

    # Recompute continuations independently from all suffix truth tables.
    coeff = {}
    for t, layer in enumerate(layers):
        for z in range(len(layer)):
            table = [suffix(t, z, x) for x in range(size)]
            coeff[t, z] = [a / size for a in walsh(table)]
    for z, value in enumerate(out):
        coeff[len(layers), z] = [value] + [0] * (size - 1)
    truth = [evaluate(layers, out, x) for x in range(size)]
    mu = [(a / size) ** 2 for a in walsh(truth)]
    influence = sum(k.bit_count() * m for k, m in enumerate(mu))
    entropy = sum(map(entropy_term, mu))

    # A state is a pair (layer, vertex). Run the serial schedule on every
    # input, so that waiting times and pivotal events are checked directly.
    current = [(0, 0)] * size
    past = [0] * size
    atoms = [[(m, m)] if m else [] for m in mu]
    carry = [0.0] * size
    previous = [0.0] * size
    norm_cost = split_cost = exits = before = bound = 0.0
    A = D = M = 0.0
    intervals = corrections = 0

    def finish(k, R, e):
        nonlocal A, D, M, norm_cost, split_cost, exits, intervals, corrections
        close(carry[k] + sum(l for l, _ in atoms[k]), R)
        upper(e, R)
        if R:
            intervals += 1
            if k:
                M += R
            if carry[k]:
                corrections += 1
                split_cost += carry[k] * log(previous[k] / R)
            if e:
                norm_cost += e * log(R / e)
                exits += e
            A += sum(l * log(R / l) for l, _ in atoms[k])
            D += sum(l * log(R / q) for l, q in atoms[k])
            upper(sum(sqrt(l * q**3) for l, q in atoms[k]), 2 * R**2)
        previous[k], carry[k] = R, R - e
        atoms[k] = []

    for t, layer in enumerate(layers):
        order = list(range(len(layer)))
        rng.shuffle(order)
        for z in order:
            bit, choices = layer[z]
            active = [x for x in range(size) if current[x] == (t, z)]
            if bit and active:
                p = len(active) / size
                pivotal = [x for x in range(size) if truth[x] != truth[x ^ bit]]
                before += sum(not (past[x] & bit) for x in pivotal) / size
                bound += len(pivotal) / size
                prob = defaultdict(float)
                for key in current:
                    prob[key] += 1 / size
                a = coeff[t, z]
                for k in range(size):
                    if k & bit:
                        R = sum(v * coeff[key][k] ** 2 for key, v in prob.items())
                        finish(k, R, p * a[k] ** 2)
                    elif a[k | bit]:
                        l = p * a[k | bit] ** 2
                        atoms[k].append((l, l + p * a[k] ** 2))
            for x in active:
                require(not (past[x] & bit), (t, z, x, bit))
                past[x] |= bit
                current[x] = (t + 1, choices[int(bool(bit & x))][0])
    for k in range(size):
        finish(k, float(not k), 0)
    close(M, before)
    upper(influence, M)
    upper(M, bound)
    close(exits, influence)
    close(A, entropy + norm_cost + split_cost)
    upper(split_cost, influence)
    upper(D, norm_cost + split_cost + 3 * influence)
    upper(A - 3 * D, 2 * (1 + influence) * log(2 * (1 + M) / (1 + influence)))
    if influence:
        upper(norm_cost, influence * log(M / influence))
        upper(entropy, (11 + 2 * log(2) + 4 * log(M / influence)) * influence)
    return intervals, corrections


def main():
    rng = Random(2026122707)
    programs = intervals = corrections = 0

    def check(n, program):
        nonlocal programs, intervals, corrections
        i, c = test(n, *program, rng)
        programs += 1
        intervals += i
        corrections += c

    for n in range(1, 4):
        for labels in product((-1, 1), repeat=1 << n):
            check(n, adaptive_tree(n, rng, labels))
    for n in range(2, 8):
        for _ in range(50):
            check(n, random_program(n, rng.randrange(1, n + 5), rng.randrange(1, 7), rng))
    for n in range(1, 9):
        check(n, delayed_data(n))
    print(f"{programs} programs, {intervals} positive segments, {corrections} positive carry masses")


if __name__ == "__main__":
    main()
