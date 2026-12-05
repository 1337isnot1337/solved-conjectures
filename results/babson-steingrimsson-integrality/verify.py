"""Reproduce the finite obstruction without a linear programming solver."""

from itertools import combinations, combinations_with_replacement, product


CYLINDERS = (3, 5, 11, 14, 18, 20, 26, 31, 32, 38, 40, 45, 49, 55, 57, 60)
ASSIGNMENTS = tuple(product(range(2), repeat=6))
LITERALS = tuple(product(range(4), repeat=3))


def accepts(column, assignment):
    return all(assignment[2*i + literal//2] == literal % 2
               for i, literal in enumerate(column))


def verify():
    rows = [{c for c, literal in enumerate(LITERALS) if accepts(literal, assignment)}
            for assignment in ASSIGNMENTS]
    numerators = [len(row.intersection(CYLINDERS)) for row in rows]
    assert all(x in (0, 2, 4) for x in numerators)
    zero = [i for i, x in enumerate(numerators) if x == 0]
    assert zero == [2, 13, 16, 24, 35, 43, 49, 62]
    excluded = set.union(*(rows[i] for i in zero))

    def combine(weights):
        active = [i for i in range(64) if i not in excluded]
        result = {c: sum(sign * (c in rows[i]) for i, sign in weights.items()) for c in active}
        return {c: v for c, v in result.items() if v}, sum(sign*numerators[i]//2
                                                           for i, sign in weights.items())

    assert combine({6: 1, 7: -1, 20: -1, 21: 1}) == ({46: 1, 63: 1}, 0)
    assert combine({20: -1, 22: 1, 52: 1, 54: -1}) == ({13: 1, 28: 1}, 0)
    assert combine({20: -1, 26: -1, 29: -1, 30: 1, 59: 1}) == ({13: 1, 60: -2, 63: -1}, -1)
    print('All 64 rows verified. The three equations force 2*x[60] = 1.')


def test_word(assignment):
    """Use separated value bands for the three thresholds and their fillers."""
    word = []
    low = 20
    for gap in range(4):
        for offset in range(5):
            if offset == 4 and gap < 3:
                word.append(25 + 8*gap)
            word.append(low)
            low -= 1
        if gap < 3:
            for side in range(2):
                word.append(21 + 8*gap + side + 5*assignment[2*gap + side])
    return tuple(word)


def order(word):
    return tuple(sorted(range(len(word)), key=word.__getitem__))


def marker(word, starts):
    lows = tuple(word[start+i] for start in starts[:3] for i in (0, 1, 2, 3, 5))
    lows += word[starts[3]:starts[3]+5]
    thresholds = tuple(word[start+4] for start in starts[:3])
    return (all(x > y for x, y in zip(lows, lows[1:]))
            and lows[0] < thresholds[0] < thresholds[1] < thresholds[2])


def verify_test_words():
    """Check the marker support and the cylinder restrictions in the testers."""
    cores = tuple(tuple(x+7*i for i, x in enumerate(shifts))
                  for shifts in combinations_with_replacement(range(4), 4))
    filler_pairs = ((6, 7), (14, 15), (22, 23))
    fixed = set(range(29)).difference(*filler_pairs)
    sides = tuple(product(range(2), repeat=3))
    layouts = {side: tuple(sorted(fixed | {pair[i] for pair, i in zip(filler_pairs, side)}))
               for side in sides}
    all_layouts = set(layouts.values())
    orders = {side: {} for side in sides}
    for assignment in ASSIGNMENTS:
        word = test_word(assignment)
        assert len(word) == len(set(word)) == 29
        assert [starts for starts in cores if marker(word, starts)] == [(0, 8, 16, 24)]
        starts = (0, 8, 16, 24)
        actual_bits = tuple(int(word[p] > word[starts[i]+4])
                            for i, pair in enumerate(filler_pairs) for p in pair)
        assert actual_bits == assignment

        supported = set()
        for positions in combinations(range(29), 26):
            subword = tuple(word[i] for i in positions)
            if marker(subword, (0, 7, 14, 21)):
                supported.add(positions)
        assert supported == all_layouts

        for side, positions in layouts.items():
            signature = order(tuple(word[i] for i in positions))
            cylinder = tuple(2*i + assignment[2*g+i] for g, i in enumerate(side))
            orders[side].setdefault(signature, (cylinder, []))
            seen_cylinder, worlds = orders[side][signature]
            assert seen_cylinder == cylinder
            worlds.append(assignment)
    for by_signature in orders.values():
        assert len(by_signature) == 8
        for cylinder, worlds in by_signature.values():
            assert worlds == [world for world in ASSIGNMENTS if accepts(cylinder, world)]
    print('All tester markers, 26-letter supports, and 64 cylinder restrictions verified.')


if __name__ == '__main__':
    verify()
    verify_test_words()
