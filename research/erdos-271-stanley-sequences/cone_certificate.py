"""Check the finite carry calculation in prefix-cones.md. No dependencies."""
from itertools import combinations, product


MASKS = tuple(combinations(range(4), 2))
HOLES = ("03", "112", "0231", "20", "223", "231")


def advance(lane, digit):
    first, middle, carry, strict = lane
    result = set()
    for x in first:
        for y in middle:
            if not strict and x > y:
                continue
            remaining = 4 * carry + 2 * y - x - digit
            if abs(remaining) <= 1:
                result.add((first, middle, remaining, strict or x < y))
    return result


def covering(lane):
    return lane[2] == 0 and lane[3]


def safe_lanes(target):
    lanes = {(a, b, c, True) for a, b, c in product(MASKS, MASKS, (-1, 0, 1))}
    lanes.update((target, target, c, False) for c in (-1, 0, 1))
    lanes = {lane for lane in lanes if not covering(lane)}
    while True:
        retained = {
            lane for lane in lanes
            if all(advance(lane, d) <= lanes for d in target)
        }
        if retained == lanes:
            return lanes
        lanes = retained


if __name__ == "__main__":
    for target, word in zip(MASKS, HOLES):
        lanes = safe_lanes(target)
        sizes = [len(lanes)]
        assert any(int(d) not in target for d in word)
        for digit in map(int, word):
            lanes = set().union(*(advance(lane, digit) for lane in lanes))
            sizes.append(len(lanes))
        assert not any(map(covering, lanes))
        print(target, word, sizes)
