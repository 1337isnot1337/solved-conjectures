"""Exact closure and uniform-triple certificates on all six-port partition columns."""

from itertools import permutations, product

from verify_connected_seven_port import indicator, partitions
from verify_zero_total_ring_transfer import category


PERMUTATIONS = list(permutations(range(3)))
# Indexed by permutation index and switch bitmask, or by uniform input test.
# Each entry gives a common denominator and multipliers at word orbit minima.
CERTIFICATES = {
    (0, 0): (2, {
        22: 2, 25: 12, 27: 2, 28: 5, 30: 2, 31: 6,
        37: 14, 50: 12, 87: 12,
    }),
    (0, 1): (1, {
        1: 6, 27: 3, 28: 3, 31: 3, 35: 6, 37: 15,
        50: 6, 87: 6, 138: 12, 151: 12, 202: 6,
    }),
    (0, 3): (2, {
        1: 3, 9: 6, 12: 12, 34: 6, 37: 6, 50: 12,
        62: 6, 65: 3, 66: 6, 72: 12, 74: 30, 87: 12,
        101: 12, 162: 12, 176: 12,
    }),
    (0, 7): (1, {
        12: 12, 25: 4, 26: 2, 27: 3, 28: 1, 37: 8,
        50: 6, 87: 6,
    }),
    (1, 0): (4, {
        7: 9, 25: 12, 26: 6, 27: 6, 29: 6, 30: 6,
        31: 12, 32: 3, 35: 12, 37: 60, 50: 24, 87: 24,
        138: 36, 151: 48, 202: 24,
    }),
    (1, 2): (2, {
        9: 6, 22: 3, 26: 9, 30: 3, 33: 3, 37: 36,
        50: 12, 63: 18, 64: 6, 68: 3, 71: 9, 74: 6,
        87: 12, 101: 3, 138: 12, 151: 21, 202: 12,
    }),
    (1, 6): (4, {
        7: 12, 12: 24, 26: 3, 27: 9, 30: 12, 31: 3,
        35: 18, 36: 3, 37: 66, 50: 24, 65: 6, 87: 24,
        101: 6, 138: 24, 151: 42, 202: 24,
    }),
    (1, 1): (1, {
        1: 6, 26: 3, 27: 3, 31: 3, 35: 3, 37: 18,
        50: 6, 87: 6, 138: 12, 151: 12, 202: 6,
    }),
    (1, 3): (2, {
        9: 6, 12: 12, 25: 6, 26: 3, 27: 6, 30: 3,
        33: 3, 37: 27, 50: 12, 63: 6, 64: 9, 65: 9,
        71: 3, 74: 12, 75: 3, 87: 12, 102: 3, 113: 6,
        138: 6, 151: 24, 202: 12,
    }),
    (1, 7): (1, {
        12: 12, 26: 3, 27: 3, 28: 3, 30: 3, 36: 3,
        37: 12, 50: 6, 87: 6, 138: 12, 151: 12, 202: 6,
    }),
    (3, 0): (1, {
        24: 4, 25: 4, 26: 4, 27: 1, 28: 1, 29: 1,
        30: 1, 31: 1, 37: 12, 50: 6, 87: 6,
    }),
    (3, 1): (1, {
        9: 3, 25: 6, 28: 3, 29: 3, 35: 6, 37: 12,
        50: 6, 62: 6, 65: 3, 69: 3, 72: 6, 74: 9,
        87: 12, 162: 6, 176: 6,
    }),
    (3, 3): (4, {
        9: 12, 12: 24, 24: 6, 25: 6, 26: 3, 28: 3,
        29: 15, 30: 3, 33: 6, 37: 54, 50: 24, 62: 24,
        64: 9, 71: 12, 72: 6, 87: 48, 101: 24, 104: 24,
        105: 15, 111: 24, 162: 24,
    }),
    (3, 7): (1, {
        1: 1, 12: 12, 25: 2, 26: 2, 29: 3, 30: 3,
        37: 10, 50: 6, 87: 6,
    }),
    "uniform0": (2, {
        22: 2, 28: 3, 31: 4, 37: 2,
    }),
    "uniform1": (2, {
        1: 6, 27: 3, 28: 6, 31: 9, 32: 3, 35: 6,
        36: 3, 74: 12,
    }),
}

# Integral coefficients on the 41 partition columns in their native order.
SHARPNESS = {
    "closure": (
        0, 2, 2, 2, 0, -2, 2, 0, 2, 0, 0, 2,
        -1, -5, -1, 2, -2, 0, 2, 0, 0, 2, -5, -1,
        -1, 2, 0, 0, -2, -1, 0, 2, 2, -1, -5, 3,
        -1, -1, -1, -5, -1,
    ),
    "uniform": (
        0, 9, 9, 9, -2, -3, 9, -2, -3, -2, 10, 9,
        0, 0, 0, -3, -3, -2, 9, 10, -2, 9, 0, 0,
        0, 9, -2, -2, -3, 0, 10, -3, 9, 0, 0, 0,
        5, 5, -24, 0, 5,
    ),
    "retention": (
        0, 6, 6, 6, -4, 6, 6, 20, -18, -4, -4, 6,
        11, -13, -13, -18, 6, -4, 6, -4, 20, 6, -13, -13,
        11, 6, -4, 20, 6, -13, -4, -18, 6, 11, -13, -13,
        11, 11, -13, 35, 11,
    ),
}


def normalize(word):
    scale = pow(word[0], -1, 5)
    return tuple(scale * v % 5 for v in word)


def agreement(word, perm, mask):
    left = word[:3]
    if sum(left) % 5:
        return 0
    right = tuple(-v % 5 for v in word[3:])
    i, m = category(left)
    j, n = category(right)
    return int(j == perm[i] and (m ^ n) == ((mask >> i) & 1))


def normalized_key(perm, mask):
    fixed = [i for i in range(3) if perm[i] == i]
    count = mask.bit_count()
    if len(fixed) != 1:
        # Conjugation classifies the identity or a three-cycle with marked sites.
        return (0 if perm == (0, 1, 2) else 3, (1 << count) - 1)
    fixed_bit = (mask >> fixed[0]) & 1
    moved_count = count - fixed_bit
    return 1, fixed_bit + 2 * ((1 << moved_count) - 1)


def main():
    words = [(1, *tail) for tail in product(range(1, 5), repeat=5) if (1 + sum(tail)) % 5 == 0]
    columns = partitions(6)
    rows = [[indicator(w, p) for p in columns] for w in words]
    index = {w: i for i, w in enumerate(words)}
    assert (len(words), len(columns)) == (205, 41)
    actions = []
    for perm in PERMUTATIONS:
        for reverse in (0, 1):
            order = [j + 3 * (side ^ reverse) for side in (0, 1) for j in perm]
            actions.append([index[normalize([w[j] for j in order])] for w in words])
    cap = [int(sum(w[:3]) % 5 == 0) for w in words]
    closure = [int(all((u + v) % 5 == 0 for u, v in zip(w[:3], w[3:]))) for w in words]
    uniform = [int(w == (1, 1, 1, 4, 4, 4)) for w in words]

    for key, (denom, weights) in CERTIFICATES.items():
        if isinstance(key, tuple):
            pi, mask = key
            target = [
                6 * c + 2 * b - 3 * agreement(w, PERMUTATIONS[pi], mask)
                for w, b, c in zip(words, cap, closure)
            ]
        else:
            mask = int(key == "uniform1")
            target = [
                6 * u + (1 + mask) * b - (2 + mask) * agreement(w, PERMUTATIONS[0], mask)
                for w, b, u in zip(words, cap, uniform)
            ]
        sym = [g for g in actions if all(target[i] == target[g[i]] for i in range(len(words)))]
        assert denom > 0 and all(n > 0 for n in weights.values())
        coeff = [weights.get(min(g[i] for g in sym), 0) for i in range(len(words))]
        for values in zip(*rows):
            assert denom * sum(a * v for a, v in zip(target, values)) == sum(
                a * v for a, v in zip(coeff, values)
            )

    keys = {key for key in CERTIFICATES if isinstance(key, tuple)}
    assert keys == {normalized_key(p, k) for p in PERMUTATIONS for k in range(8)}
    for kind, coeff in SHARPNESS.items():
        assert len(coeff) == len(columns)
        tensor = [sum(a * b for a, b in zip(row, coeff)) for row in rows]
        assert min(tensor) >= 0
        b = sum(v * w for v, w in zip(tensor, cap))
        z = sum(v * w for v, w in zip(tensor, closure))
        u = sum(v * w for v, w in zip(tensor, uniform))
        pi, mask = (0, 7) if kind == "closure" else (3, 0) if kind == "retention" else (0, 0)
        a = sum(v * agreement(w, PERMUTATIONS[pi], mask) for w, v in zip(words, tensor))
        assert b > 0
        if kind == "closure":
            assert z == 0 and 3 * a == 2 * b
        elif kind == "retention":
            assert a == b and 6 * z == b
        else:
            assert u == 0 and 2 * a == b
    print("Verified 14 closure and two uniform-current certificates on all 41 partition columns.")
    print("Three extremal nonnegative partition tensors attain the stated limits.")


if __name__ == "__main__":
    main()
