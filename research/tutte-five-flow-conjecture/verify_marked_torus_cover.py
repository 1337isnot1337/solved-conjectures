"""Check the sharp full-support hyperplane cover size over F_5 in arities 4 and 5."""

from itertools import combinations, product


def verify(arity):
    # Normalize the first coordinate of every projective point and normal to one.
    vectors = [(1, *tail) for tail in product(range(1, 5), repeat=arity - 1)]
    masks = {}
    for normal in vectors:
        masks[normal] = sum(
            1 << j for j, point in enumerate(vectors)
            if sum(a * b for a, b in zip(normal, point)) % 5 == 0
        )
    full = (1 << len(vectors)) - 1
    size = masks[vectors[0]].bit_count()
    assert all(mask.bit_count() == size for mask in masks.values())
    through = [[mask for mask in masks.values() if mask & (1 << j)]
               for j in range(len(vectors))]

    def can_cover(uncovered, remaining):
        if not uncovered:
            return True
        if uncovered.bit_count() > remaining * size:
            return False
        # Every completion must choose a hyperplane through this point.
        point = (uncovered & -uncovered).bit_length() - 1
        if remaining == 1:
            return any(uncovered & ~mask == 0 for mask in through[point])
        return any(can_cover(uncovered & ~mask, remaining - 1) for mask in through[point])

    # A diagonal variable scaling takes any chosen normal to the all-ones normal.
    if can_cover(full & ~masks[(1,) * arity], 5):
        raise AssertionError("six hyperplanes suffice")

    covered = 0
    for u, v in [(0, 0), *product((-1, 0, 1), (-1, 1))]:
        normal = (1, 2 + u, 2 + v) + (1,) * (arity - 3)
        covered |= masks[normal]
    if covered != full:
        raise AssertionError("the seven explicit normals miss a point")
    # Move a secant to coordinate 2, then normalize one endpoint to all ones.
    # Swapping the endpoints inverts the nonunit entry, leaving ratios 2 and 4.
    by_mask = {mask: normal for normal, mask in masks.items()}
    anchored_covers = set()

    def complete(uncovered, selected, remaining):
        if not uncovered:
            assert remaining == 0  # already excluded every smaller cover
            anchored_covers.add(tuple(sorted(selected)))
            return
        point = (uncovered & -uncovered).bit_length() - 1
        for mask in through[point]:
            leftover = uncovered & ~mask
            if leftover.bit_count() <= (remaining - 1) * size:
                complete(leftover, (*selected, by_mask[mask]), remaining - 1)

    first = (1,) * arity
    for ratio in (2, 4):
        second = (1, ratio) + (1,) * (arity - 2)
        complete(full & ~masks[first] & ~masks[second], (first, second), 5)

    for cover in anchored_covers:
        directions = set()
        for a, b in combinations(cover, 2):
            for scale in range(1, 5):
                mismatch = [j for j in range(arity) if (a[j] - scale * b[j]) % 5]
                if len(mismatch) == 1:
                    directions.add(mismatch[0])
        assert len(directions) == 2
        # Off the two secant directions all normals are proportional to all ones.
        # These two coordinate directions and the all-ones vector span the cover.
        for normal in cover:
            assert len({normal[j] for j in range(arity) if j not in directions}) == 1
    assert len(anchored_covers) == {4: 33, 5: 44}[arity]
    print(f"Checked {len(anchored_covers)} distinct covers containing a normalized secant.")
    print(f"Arity {arity}: {len(vectors)} points, {size} per hyperplane, optimum 7.")


if __name__ == "__main__":
    for arity in (4, 5):
        verify(arity)
