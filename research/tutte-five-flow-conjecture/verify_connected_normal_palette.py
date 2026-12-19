"""Test triangle-connected rank-five palettes with nine projective F5 normals.

A rank-growing triangle at an old pivot u adds the projective points e_j and
e_j + u after extending the basis. Equality in the bound of two new points
per rank increase leaves 1*3*5*7 possible histories. For each history, choose
a projective basis of secant directions. All normals must have every coordinate
nonzero in that basis, and every dual point must annihilate a normal or an axis.
"""

from functools import lru_cache
from itertools import combinations, product


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


class ProjectiveSpace:
    def __init__(self, dimension):
        self.dimension = dimension
        self.points = [
            (0,) * i + (1,) + tail
            for i in range(dimension)
            for tail in product(range(5), repeat=dimension - 1 - i)
        ]
        self.index = {point: i for i, point in enumerate(self.points)}
        self.full = (1 << len(self.points)) - 1
        # Dot-product incidence is symmetric in the normal and the dual point.
        self.incidence = [
            sum(1 << j for j, q in enumerate(self.points)
                if sum(a * b for a, b in zip(p, q)) % 5 == 0)
            for p in self.points
        ]
        self.basis = [self.index[tuple(int(i == j) for j in range(dimension))]
                      for i in range(dimension)]

    def combination(self, a, b, coefficient):
        v = tuple((x + coefficient * y) % 5 for x, y in zip(self.points[a], self.points[b]))
        inverse = pow(next(x for x in v if x), -1, 5)
        return self.index[tuple((inverse * x) % 5 for x in v)]

    @lru_cache(None)
    def secant(self, a, b):
        return sum(1 << self.combination(a, b, c) for c in range(1, 5))

    def histories(self, palette, rank):
        if rank == self.dimension:
            yield palette
            return
        fresh = self.basis[rank]
        for pivot in palette:
            yield from self.histories(palette + (fresh, self.combination(pivot, fresh, 1)),
                                      rank + 1)

    def axes_for(self, palette, shore):
        # Avoided dual points still need to meet one chosen axis. An axis is a
        # projective secant point of the shore and cannot itself be a normal.
        avoided = self.full
        for point in palette:
            avoided &= ~self.incidence[point]
        eligible = 0
        for a, b in combinations(shore, 2):
            eligible |= self.secant(a, b)
        eligible &= ~sum(1 << point for point in palette)
        maximal_hit = max((avoided & self.incidence[a]).bit_count() for a in indices(eligible))

        def search(uncovered, available, common, facet_witnesses, selected):
            slots = self.dimension - len(selected)
            if uncovered.bit_count() > slots * maximal_hit:
                return None
            if slots == 1:
                # The final axis must meet every still-uncovered dual point.
                choices = available
                for h in indices(uncovered):
                    choices &= self.incidence[h]
                    if not choices:
                        return None
            elif uncovered:
                # Any solution contains an axis through this dual point.
                h = (uncovered & -uncovered).bit_length() - 1
                choices = self.incidence[h] & available
            else:
                choices = available
            for axis in indices(choices):
                available &= ~(1 << axis)
                vanishing = self.incidence[axis]
                new_witness = common & ~vanishing
                if not new_witness:
                    continue
                retained = [w & vanishing for w in facet_witnesses]
                if not all(retained):
                    continue
                enlarged = selected + (axis,)
                if slots == 1:
                    return enlarged
                new_common = common & vanishing
                if new_common:
                    # The dual coordinate of every still-missing axis annihilates
                    # all selected axes. Each existing axis also needs its own
                    # witness annihilating all the others but nonzero on itself.
                    result = search(uncovered & ~vanishing, available, new_common,
                                    retained + [new_witness], enlarged)
                    if result is not None:
                        return result
            return None

        return search(avoided, eligible, avoided, [], ())


def main():
    space = ProjectiveSpace(5)
    count = 0
    for palette in space.histories((space.basis[0],), 1):
        if space.axes_for(palette, palette) is not None:
            raise AssertionError(f"unexpected nine-normal solution: {palette}")
        count += 1
    if count != 105:
        raise AssertionError(f"incomplete enumeration: {count} histories")
    print("Five parameters: every one of the 105 nine-normal histories fails.")

    # This rank-four example works even if only the first seven normals can
    # supply secant axes. The eighth is on a secant of those same seven.
    space = ProjectiveSpace(4)
    palette = tuple(space.index[tuple(map(int, row))] for row in
                    ("1000", "0100", "1100", "0010", "1010", "0001", "0101", "1012"))
    if not any(space.secant(a, b) & (1 << palette[-1]) for a, b in combinations(palette[:-1], 2)):
        raise AssertionError("eighth normal is not on an old secant")
    if space.axes_for(palette, palette[:-1]) is None:
        raise AssertionError("missing eight-normal example in four parameters")
    print("Four parameters: eight normals suffice, using only secants of the first seven.")


if __name__ == "__main__":
    main()
