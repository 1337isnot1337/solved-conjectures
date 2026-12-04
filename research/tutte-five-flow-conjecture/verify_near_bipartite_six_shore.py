"""Exact boundary tensor ranks and retained mass for six-port flow extensions."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product

from verify import balanced, partitions


def rank_and_rows(rows):
    pivots = {}
    independent_rows = []
    for index, row in enumerate(rows):
        vec = list(map(Fraction, row))
        for pivot in sorted(pivots):
            factor = vec[pivot]
            if factor:
                vec = [a - factor * b for a, b in zip(vec, pivots[pivot])]
        pivot = next((j for j, value in enumerate(vec) if value), None)
        if pivot is None:
            continue
        pivots[pivot] = [value / vec[pivot] for value in vec]
        independent_rows.append(index)
    return len(pivots), independent_rows


def canonical(word, classes):
    return min(tuple(a for block in classes for a in
                     sorted(scale * word[i] % 5 for i in block))
               for scale in range(1, 5))


def scaled_socket_loads(word, left):
    """Yield the physical and recorded two-layer loads for each permitted scaling."""
    for scale in range(1, 5):
        norm = [(scale * value * (1 if i in left else -1)) % 5
                for i, value in enumerate(word)]
        if 2 in norm:
            continue
        loads = [{3: 0, 1: 1, 4: 2}[j] for j in norm]
        encoded = [z if i in left else 2 - z for i, z in enumerate(loads)]
        yield loads, encoded


def cut_open_restoration(word, left, shared=None):
    """Return whether the one-deletion conditions guarantee the boundary."""
    for loads, encoded in scaled_socket_loads(word, left):
        if shared is not None and loads[shared] == 2:
            continue
        if len(left) == 2:
            if sum(encoded) == 5 and any(encoded[i] < 2 for i in left):
                return True
        elif len(left) == 5 and sum(encoded) == 3:
            return True
    return False


def balanced_sign_restoration(word, left):
    return any(sum(encoded) == 3 + len(left)
               for _, encoded in scaled_socket_loads(word, left))


def star_switch_restoration(word, majority, candidates, number_to_switch):
    for chosen in combinations(candidates, number_to_switch):
        left = majority.difference(chosen)
        for loads, encoded in scaled_socket_loads(word, left):
            if all(loads[i] == 0 for i in chosen) and sum(encoded) == 3 + len(left):
                return True
    return False


def symmetric_triplets(word):
    return len(set(word)) == 2 and word.count(word[0]) == 3


def check_profile(name, classes, guaranteed, expected, bound, dual, primal):
    assert [i for block in classes for i in sorted(block)] == list(range(6))
    all_words = [w for w in product(range(1, 5), repeat=6) if sum(w) % 5 == 0]
    orbits = sorted({canonical(w, classes) for w in all_words})
    part_orbits = defaultdict(list)
    for partition in partitions(range(6)):
        if any(len(block) == 1 for block in partition):
            continue
        key = tuple(sorted(tuple(len(block.intersection(color)) for color in classes)
                           for block in partition))
        part_orbits[key].append(partition)
    rows = [[sum(balanced(w, p) for p in part_orbits[key])
             for key in sorted(part_orbits)] for w in orbits]
    restored = [i for i, w in enumerate(orbits) if guaranteed(w)]
    for word in all_words:
        assert guaranteed(word) == guaranteed(canonical(word, classes))
    full_rank, _ = rank_and_rows(rows)
    kept_rank, independent = rank_and_rows([rows[i] for i in restored])
    observed = (len(orbits), len(part_orbits), len(restored), kept_rank, full_rank)
    assert observed == expected, (name, observed, expected)
    sizes = Counter(canonical(w, classes) for w in all_words)
    lower = Fraction(bound)
    multipliers = {i: Fraction(value) for i, value in dual.items()}
    assert min(multipliers.values()) >= 0
    for j in range(len(part_orbits)):
        total = sum(sizes[w] * rows[i][j] for i, w in enumerate(orbits))
        kept = sum(sizes[orbits[i]] * rows[i][j] for i in restored)
        assert kept - lower * total == sum(z * rows[i][j] for i, z in multipliers.items())
    points = [sum(row[j] * coefficient for j, coefficient in primal.items()) for row in rows]
    assert min(points) >= 0 and max(points) > 0
    assert sum(sizes[orbits[i]] * points[i] for i in restored) == lower * sum(
        sizes[w] * points[i] for i, w in enumerate(orbits))
    print(f"{name}: {len(restored)}/{len(orbits)} row orbits, "
          f"{len(part_orbits)} partition columns, exact ranks {kept_rank}/{full_rank}, "
          f"sharp lower fraction {lower}")
    print("  Independent restored rows:",
          ", ".join("".join(map(str, orbits[restored[i]])) for i in independent))


if __name__ == "__main__":
    check_profile("four of each, interior", ({0, 1}, {2, 3, 4, 5}),
                  lambda w: cut_open_restoration(w, {0, 1}),
                  (19, 8, 11, 7, 7), "1/6",
                  {3: "256/3", 6: 64, 7: "272/3", 13: 66, 14: "40/3", 15: 8}, {6: 1})
    check_profile("seven and one, interior", ({0, 1, 2, 3, 4}, {5}),
                  lambda w: cut_open_restoration(w, {0, 1, 2, 3, 4}) or symmetric_triplets(w),
                  (11, 5, 6, 4, 4), "1/14", {1: "370/7", 3: 100, 7: "200/7"},
                  {0: -1, 2: 1})
    check_profile("one shared owner", ({0}, {1}, {2, 3, 4, 5}),
                  lambda w: (cut_open_restoration(w, {0, 1}, shared=0)
                             or cut_open_restoration(w, {0, 2, 3, 4, 5}, shared=0)),
                  (28, 9, 19, 8, 8), "1/4",
                  {1: 39, 5: 90, 7: 22, 12: 84, 15: 42, 18: 18, 21: 4}, {0: 1})

    balanced_certificates = [
        (0, (5, 4, 2, 2, 3), "0", {0: 120, 3: 40}, {2: 1}),
        (1, (11, 5, 6, 4, 4), "1/6", {3: "160/3", 9: "280/3", 10: "110/3"}, {2: 1}),
        (2, (19, 8, 11, 7, 7), "1/6",
         {3: "256/3", 6: 64, 7: "272/3", 13: 66, 14: "40/3", 15: 8}, {6: 1}),
        (3, (20, 8, 11, 7, 7), "1/4",
         {3: 12, 4: 42, 10: 72, 12: 3, 13: 36, 19: 78}, {5: 1}),
    ]
    for u, expected, bound, dual, primal in balanced_certificates:
        left = set(range(u))
        classes = tuple(block for block in (left, set(range(u, 6))) if block)
        check_profile(f"balanced signing, {u} old ports on the smaller color", classes,
                      lambda w: balanced_sign_restoration(w, left), expected, bound, dual, primal)

    two_tripods = (frozenset(range(3)), frozenset(range(3, 6)))
    assert all(not balanced_sign_restoration(word, set())
               for word in product(range(1, 5), repeat=6) if balanced(word, two_tripods))

    star_certificates = [
        (4, 1, 3, (40, 12, 17, 11, 11), "1/12",
         {7: "104/15", 8: "68/3", 10: "706/15", 14: "199/5", 15: 22, 25: "46/5",
          27: "1292/15", 28: "712/15", 34: "192/5", 39: 80}, {4: 1}),
        (4, 1, 4, (19, 8, 9, 7, 7), "1/2",
         {0: 30, 2: 8, 3: 16, 6: 64, 7: 48}, {4: 1}),
        (5, 1, 2, (40, 12, 13, 11, 11), "1/6",
         {0: "32/3", 2: "46/3", 3: "76/3", 5: "100/3", 7: 4, 8: "56/9",
          15: "112/9", 30: "68/3", 35: 64, 38: "16/3"}, {5: 1}),
        (5, 1, 5, (11, 5, 5, 4, 4), "1/2", {0: 30, 1: 20, 5: 80}, {0: 1}),
        (6, 1, 1, (11, 5, 3, 3, 4), "1/7",
         {3: "40/7", 8: "240/7", 9: "160/7"}, {0: -1, 3: 2}),
        (6, 1, 6, (5, 4, 3, 3, 3), "3/4", {0: 105}, {0: 1}),
        (6, 2, 6, (5, 4, 2, 2, 3), "5/7", {1: "60/7", 3: "40/7"},
         {0: -1, 2: -1, 3: 6}),
    ]
    for u, d, k, expected, bound, dual, primal in star_certificates:
        majority = set(range(u))
        candidates = set(range(k))
        classes = tuple(block for block in (candidates, majority - candidates,
                                             set(range(u, 6))) if block)
        check_profile(f"switch {d} of {k} candidates with {u} original majority ports",
                      classes, lambda w: star_switch_restoration(w, majority, candidates, d),
                      expected, bound, dual, primal)
