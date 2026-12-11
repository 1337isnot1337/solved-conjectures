"""Small exhaustive checks for the seven-summand reduction. Python 3.12+."""

from itertools import combinations, combinations_with_replacement


def require(ok, details):
    if not ok:
        raise ValueError(details)


def subset_masks(labels, size, positive=False):
    """Masks of sets containing the pair sums of size distinct integers."""
    limit = max(labels)
    bit = {x: 1 << i for i, x in enumerate(labels)}
    found = bytearray(1 << len(labels))

    def search(chosen, candidates, mask):
        if len(chosen) == size:
            found[mask] = 1
            return
        for i, x in enumerate(candidates):
            if len(candidates) - i < size - len(chosen):
                break
            new = mask
            for y in chosen:
                new |= bit[x + y]
            rest = [z for z in candidates[i + 1:] if z + x in bit]
            search(chosen + (x,), rest, new)

    # 2x = (x+y) + (x+z) - (y+z), for any two other summands.
    low = 1 if positive else (2 - limit) // 2
    search((), list(range(low, limit + 1)), 0)
    for i in range(len(labels)):
        step = 1 << i
        for j in range(0, len(found), 2 * step):
            for k in range(j, j + step):
                found[k + step] |= found[k]
    return found


def members(values, mask):
    return [x for i, x in enumerate(values) if mask & (1 << i)]


def test_gluing():
    spaced = translated = four = 0
    for d in range(2, 10):
        lo = list(range(1, d + 1))
        hi = list(range(2 * d, 2 * d + 8))
        five = subset_masks([2 * x for x in lo + hi], 5)
        tails = []
        for mask in range(1, 1 << len(hi)):
            y = members(hi, mask)
            sums = [a + b for a, b in combinations_with_replacement(y, 2)]
            if len(set(sums)) == len(sums):
                tails.append((mask << d, y))
        for core in range(1, 1 << d):
            if five[core]:
                continue
            g = set(members(lo, core))
            for extra, y in tails:
                far = all(b - a >= d for a, b in zip(y, y[3:]))
                movable = False
                for start in g:
                    v = [start + z - y[0] for z in y]
                    if set(v) <= g and all(a + b - c not in g
                                          for a, b in combinations(v, 2)
                                          for c in v if c != a and c != b):
                        movable = True
                        break
                if far or movable:
                    require(not five[core | extra], (g, y))
                    spaced += far
                    translated += movable
                    four += movable and len(y) >= 4
    require(four > 0, "no four-point translate tested")
    print(f"Gluing: {spaced} spaced, {translated} translated, {four} translates of size at least four.")


def test_lower_construction():
    count = 0
    for positive in (False, True):
        for n in range(3, 10):
            width = (n + 1) // 2
            five = subset_masks(list(range(2, 2 * width + 1, 2)), 5, positive)
            seven = subset_masks(list(range(1, 2 * n + 1)), 7, positive)
            for mask, forbidden in enumerate(five):
                if forbidden:
                    continue
                b = members(range(1, width + 1), mask)
                a = list(range(1, 2 * n + 1, 2)) + [4 * x - 2 for x in b]
                require(not seven[sum(1 << (x - 1) for x in a)], (n, positive, b))
                count += 1
    print(f"All-odd construction: {count} instances across both summand conventions.")


if __name__ == "__main__":
    test_lower_construction()
    test_gluing()
