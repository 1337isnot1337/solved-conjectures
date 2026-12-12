#!/usr/bin/env python3
"""Rational partition certificates for one-sheet closure with a periodic cap."""

from itertools import permutations, product

from verify_bipartite_six_cut import normalize, rank
from verify_connected_seven_port import indicator, partitions
from verify_primitive_three_current_class import balanced_index, recurrent_rows


# Hex keys encode allowed rows in the canonical ordered 36-word list.
# The weights index orbit representatives among the 205 outward words.
ROTATION = "46289130c"
WEAK = "04501a045"
CERTIFICATES = {
    "caps": (1, {1: 15, 26: 30, 37: 30, 87: 15}),
    "match": (2, {1: 3, 12: 22, 22: 3, 27: 15, 32: 3, 36: 9, 37: 20, 50: 10, 74: 2, 87: 10, 151: 20, 202: 10}),
    "move": (1, {16: 6, 26: 6, 28: 66, 29: 48, 34: 36, 35: 90, 37: 132, 39: 18, 50: 66, 62: 180, 65: 114, 74: 42, 87: 51, 94: 18, 101: 81, 108: 42, 129: 54, 131: 24, 162: 87, 176: 66}),
    "0040f00f0": (2, {24: 12, 50: 12, 87: 6, 101: 12, 124: 18, 162: 12}),
    "46230c090": (2, {12: 24, 22: 6, 50: 12, 101: 24, 162: 12, 176: 12}),
    "404202090": (2, {7: 24, 50: 12, 124: 24, 151: 24, 162: 12, 189: 24, 202: 12}),
    "024102090": (2, {22: 12, 50: 12, 87: 12, 101: 12, 162: 12, 176: 12}),
    "04400a090": (1, {1: 6, 50: 6, 101: 12, 162: 6, 176: 6}),
    "1f81f81f8": (1, {12: 12, 50: 6, 87: 6, 101: 12, 138: 12, 202: 6}),
    "198002198": (4, {7: 24, 50: 24, 87: 24, 101: 48, 202: 24}),
    "89100230c": (2, {22: 12, 50: 12, 87: 12, 101: 18, 151: 6, 202: 12}),
    "59aa6559a": (1, {1: 2, 12: 12, 50: 6, 87: 6}),
    "806806601": (2, {1: 18, 24: 6, 50: 12, 87: 24, 101: 24, 162: 12, 176: 24, 202: 12}),
    "05480a501": (4, {1: 9, 9: 18, 22: 6, 50: 24, 101: 48, 162: 24, 176: 24}),
    "824112241": (4, {1: 18, 24: 6, 50: 24, 87: 48, 101: 24, 162: 24}),
    "016016141": (4, {1: 18, 24: 6, 50: 24, 87: 48, 101: 24, 162: 24}),
    "04501a045": (2, {22: 2, 25: 20, 50: 18, 87: 18}),
    "weak-reverse": (2, {0: 9, 131: 9, 138: 30, 148: 6}),
    "reverse": (1, {24: 60, 50: 33, 55: 18, 60: 60, 61: 24, 87: 33, 101: 66, 129: 18, 202: 54}),
    "same": (2, {21: 18, 50: 6, 87: 6, 131: 15}),
    "opposite": (1, {48: 3, 88: 3}),
}
SHARPNESS = (
    0, 6, 6, 6, -4, 30, 30, 20, -42, -4, -4, 6, 11, -13,
    -13, -42, 30, -4, 30, -4, 20, 6, -13, -13, 11, 6, -4, 20,
    30, -13, -4, -42, 30, 11, -13, -85, 11, 11, -85, 179, 11,
)


def support_code(kernel):
    return sum(1 << i for i, value in enumerate(kernel) if value)


def cap(word, flip=()):
    left, right = list(word[:3]), list(word[3:])
    for j in flip:
        left[j], right[j] = right[j], left[j]
    if sum(left) % 5:
        return None
    return balanced_index(left), balanced_index(tuple(-v % 5 for v in right))


def main():
    words = [(1, *tail) for tail in product(range(1, 5), repeat=5)
             if (1 + sum(tail)) % 5 == 0]
    generators = partitions(6)
    rows = [[indicator(w, p) for p in generators] for w in words]
    index = {w: j for j, w in enumerate(words)}
    wire = [int(all((x + y) % 5 == 0 for x, y in zip(w, w[3:]))) for w in words]
    ports = [cap(w) for w in words]
    balanced = [j for j, p in enumerate(ports) if p is not None]
    cap0 = [int(p is not None) for p in ports]
    flipped = [cap(w, (0,)) for w in words]
    cap1 = [int(p is not None) for p in flipped]
    actions = []
    for perm in permutations(range(3)):
        for exchange in (0, 1):
            order = [j + 3 * (side ^ exchange) for side in (0, 1) for j in perm]
            actions.append([index[normalize([w[j] for j in order])] for w in words])

    def certificate(key, forbidden, target):
        denominator, weights = CERTIFICATES[key]
        assert denominator > 0 and all(c > 0 for c in weights.values())
        actions_fixing = [m for m in actions if {m[i] for i in forbidden} == forbidden
                          and all(a == target[m[i]] for i, a in enumerate(target))]
        reps = [min(m[i] for m in actions_fixing) for i in range(len(words))]
        assert set(weights) <= set(reps) - forbidden
        functional = [denominator * a - weights.get(r, 0) for r, a in zip(reps, target)]
        residual = [sum(x * y for x, y in zip(functional, c)) for c in zip(*rows)]
        zeros = [rows[i] for i in sorted(forbidden)]
        assert rank(zeros) == rank([*zeros, residual]), key

    kernels = recurrent_rows([ports[j] for j in balanced])
    by_mask = {support_code(k): k for k in kernels}
    maximal = [k for mask, k in by_mask.items()
               if not any(mask != other and mask & other == mask for other in by_mask)]

    def canonical(k):
        row = dict(zip(balanced, k))
        return min(tuple(row[m[j]] for j in balanced) for m in actions)

    representatives = {f"{support_code(k):09x}": k for k in map(canonical, maximal)}
    assert (len(kernels), len(maximal), len(representatives)) == (682, 46, 15)
    assert set(representatives) - {ROTATION} == {k for k in CERTIFICATES if len(k) == 9 and "-" not in k}

    for key, kernel in representatives.items():
        no = {i for i, value in zip(balanced, kernel) if not value}
        if key != ROTATION:
            factor = 9 if key == WEAK else 6
            certificate(key, no, [factor * a - b for a, b in zip(wire, cap0)])
        if key == WEAK:
            certificate("weak-reverse", no, [2 * a - 5 * b for a, b in zip(cap1, cap0)])

    def wrong_rotation(lookup, step):
        return {i for i, p in enumerate(lookup) if p is not None
                and (p[1] // 4 - p[0] // 4) % 3 != step}

    no = wrong_rotation(ports, 1)
    same = [int(p is not None and p[0] // 4 == p[1] // 4 == 0) for p in ports]
    moved = [int(p is not None and (p[0] // 4, p[1] // 4) == (0, 1)) for p in ports]
    cap2 = [int(cap(w, (1,)) is not None) for w in words]
    caps_total = [sum(cap(w, flip) is not None for flip in ((), (0,), (1,), (2,))) for w in words]
    matches = [sum((w[j] + w[j + 3]) % 5 == 0 for j in range(3)) for w in words]
    certificate("caps", set(), [15 * a + 3 * b - 2 * h for a, b, h in zip(wire, caps_total, matches)])
    certificate("match", set(), [5 * a + 3 * b - 12 * q for a, b, q in zip(wire, cap0, same)])
    certificate("move", set(), [66 * a + 38 * b + 7 * (s + t) - 180 * q
                                for a, b, s, t, q in zip(wire, cap0, cap1, cap2, moved)])
    rotate_canonical = representatives[ROTATION]
    assert wrong_rotation(ports, 2) == {j for j, v in zip(balanced, rotate_canonical) if not v}
    certificate("reverse", no, [33 * a + 7 * b - 11 * c for a, b, c in zip(wire, cap1, cap0)])
    for step, key in ((1, "same"), (2, "opposite")):
        certificate(key, no | wrong_rotation(flipped, step),
                    [3 * a - b - c for a, b, c in zip(wire, cap1, cap0)])

    # In the zero closure the only free balanced parameters are the total
    # row count and the number of completions with exact ratio +1.
    zero_rows = [rows[i] for i in sorted(no | {i for i, v in enumerate(wire) if v})]
    live = {(ports[i][0] // 4, (ports[i][1] - ports[i][0]) % 4): rows[i]
            for i in balanced if i not in no}
    identities = []
    for i in (1, 2):
        for e in range(4):
            identities.append([a - b for a, b in zip(live[i, e], live[0, e])])
    identities.append([a - b for a, b in zip(live[0, 1], live[0, 3])])
    identities.append([a + 2 * b - 2 * c for a, b, c in zip(live[0, 2], live[0, 0], live[0, 1])])
    assert rank(zero_rows) == rank([*zero_rows, *identities])

    mass = [sum(a * b for a, b in zip(r, SHARPNESS)) for r in rows]
    assert len(SHARPNESS) == 41 and min(mass) >= 0 and all(mass[i] == 0 for i in no)
    b = sum(mass[j] for j in balanced)
    z = sum(v * t for v, t in zip(mass, wire))
    assert b > 0 and 33 * z == 4 * b
    for j in range(3):
        assert sum(t for w, t in zip(words, mass) if cap(w, (j,)) is not None) <= b
    print("46 maximal supports, 15 orbits and 21 rational certificates verified")
    print("The residual period-three law and the abstract 4/33 equality are exact")


if __name__ == "__main__":
    main()
