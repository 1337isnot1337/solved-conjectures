"""Check affine socket-list lifts and the marked coefficients of the 33-port seed."""

from collections import defaultdict
from itertools import combinations, permutations, product

from verify_two_tree_girth_eleven import PATH, coefficient
from verify_tree_quartet_surface_tests import rooted_tree


def check_four_socket_lists():
    # The three nonroot labels have three allowed values. The specified root
    # fixes their sum, and the two inner edge forms may avoid arbitrary shifts.
    field = range(5)
    words = list(product(field, repeat=3))
    lists = list(combinations(field, 3))
    good = []
    for root_sum, first, second in product(field, repeat=3):
        good.append(sum(1 << i for i, (x, y, z) in enumerate(words)
                        if (x + y + z) % 5 == root_sum
                        and (x + y) % 5 != first and (x + z) % 5 != second))
    minimum = len(words)
    for allowed in product(lists, repeat=3):
        grid = sum(1 << i for i, word in enumerate(words)
                   if all(x in options for x, options in zip(word, allowed)))
        minimum = min(minimum, *(int.bit_count(grid & sector) for sector in good))
    assert minimum >= 1
    return len(lists)**3 * len(good), minimum


def product_coefficient(factors, target):
    terms = {(0,) * len(target): 1}
    for factor in factors:
        updated = defaultdict(int)
        for exponent, value in terms.items():
            for i in factor:
                if exponent[i] < target[i]:
                    lifted = exponent[:i] + (exponent[i] + 1,) + exponent[i+1:]
                    updated[lifted] += value
        terms = {e: v % 5 for e, v in updated.items() if v % 5}
    return terms.get(target, 0)


def direct_marked(left, right, mark):
    size = len(left)
    target = tuple(0 if i == mark else 2 for i in range(size))
    internal = [order[:j] for order in (left, right) for j in range(2, size)]
    whole = tuple(range(size))
    return product_coefficient(internal + [whole] * (4 if mark == size else 2), target)


def check_petersen():
    first = rooted_tree([(0, 1), (1, 2), (2, 3), (0, 5)], [3, 0, 5, 5, 1, 2, 3], 6)
    second = rooted_tree([(6, 8), (7, 9), (9, 6), (4, 9)], [4, 4, 7, 8, 6, 7, 8], 6)

    def cuts(tree):
        if isinstance(tree, int):
            return [(tree,)]
        left, right = map(cuts, tree)
        return left + right + [left[-1] + right[-1]]

    factors = [(i,) for i in range(6)] + [tuple(range(6))]
    for tree in (first, second):
        factors.extend(edge for edge in cuts(tree) if 1 < len(edge) < 6)
    assert len(factors) == 15
    assert product_coefficient(factors, (1, 2, 1, 3, 4, 4)) == 3


def check_marked_coefficients():
    small = tuple(range(4))
    for order in permutations(small):
        for mark in range(5):
            totals = tuple(0 if i == mark else 2 for i in small)
            powers = (2, 2) if mark == 4 else (1, 1)
            assert coefficient(small, order, None, totals, powers) == direct_marked(small, order, mark)

    left = tuple(range(32))
    right = tuple((7*i + 7) % 32 for i in left)
    marked = []
    for mark in left:
        totals = tuple(0 if i == mark else 2 for i in left)
        # X^2 can be distributed differently between the two root tensors.
        first = coefficient(left, right, PATH, totals, (1, 1))
        assert first == coefficient(left, right, PATH, totals, (2, 0))
        marked.append(first)
    marked.append(coefficient(left, right, PATH))
    assert marked == [2, 3, 2, 4, 4, 2, 0, 3, 1, 2, 2, 4, 2, 0, 1, 0, 2,
                      1, 3, 0, 2, 0, 4, 0, 0, 3, 2, 4, 2, 2, 3, 4, 1]
    return sum(bool(value) for value in marked)


def check_seam_lists():
    # On an oriented joining wire its endpoints see +z and -z. With one half
    # fixed, the other is forced by that port's prescribed native divergence.
    field = range(5)
    minimum = 5
    for forbidden, left, right, left_demand, right_demand, left_pin, right_pin in product(field, repeat=7):
        left_loads = {z for z in field if (left_demand - left_pin - z) % 5 != left}
        right_loads = {z for z in field if (right_demand - right_pin + z) % 5 != right}
        retained = (left_loads & right_loads) - {forbidden}
        minimum = min(minimum, len(retained))
    assert minimum == 2


if __name__ == "__main__":
    check_petersen()
    count, least = check_four_socket_lists()
    print(f"All {count} affine four-socket list tests passed; least number of extensions {least}.")
    check_seam_lists()
    print("All 78,125 pairs of port constraints leave at least two joining currents.")
    marked = check_marked_coefficients()
    print(f"Two root allocations agree on the seed; {marked} sockets allow either half to be pinned.")
