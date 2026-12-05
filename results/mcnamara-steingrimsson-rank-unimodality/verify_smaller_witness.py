"""Check the three exact rank counts of the length-372 witness."""

from math import comb


def short_layer_coefficient(weight):
    all_ones = int(0 <= weight <= 19)
    with_two = sum(0 <= weight - 2 - before <= 11 for before in range(8))
    return all_ones + with_two


def long_layer_coefficient(weight):
    return sum(
        comb(length, weight - length)
        for length in range(20)
        if 0 <= weight - length <= length
    )


def pointed_coefficient(layer_coefficient, weight):
    return (
        layer_coefficient(weight)
        + layer_coefficient(weight - 1)
        - int(weight in (1, 2))
    )


def rank_count(rank):
    long = pointed_coefficient(long_layer_coefficient, rank)
    correction = sum(
        (pointed_coefficient(short_layer_coefficient, prefix) - int(prefix == 21))
        * comb(18, rank - prefix)
        for prefix in range(max(0, rank - 18), min(21, rank) + 1)
    )
    return 9 * long + correction


if __name__ == "__main__":
    counts = tuple(rank_count(rank) for rank in (22, 23, 24))
    if counts != (4_779_709, 4_778_890, 4_786_406) or not counts[0] > counts[1] < counts[2]:
        raise SystemExit(f"Unexpected rank counts: {counts}")
    print("{:,} > {:,} < {:,}".format(*counts))
