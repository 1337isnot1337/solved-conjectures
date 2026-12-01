"""Certify a uniform bound on the two-position prime interval union."""

from itertools import combinations_with_replacement


def prime_cells(position_cell, position_scale, prime_scale):
    """Bit j is set if our outward bounds permit prime cell j."""
    bits = 1
    for j in range(1, prime_scale):
        denominator = position_scale * (j + 1)
        lower_left = position_cell * prime_scale // denominator
        lower_right = (position_scale - position_cell - 1) * prime_scale // denominator
        if prime_scale // j > lower_left + lower_right:
            bits |= 1 << j
    return bits


def main():
    position_scale = 512
    prime_scale = 4096
    cells = [prime_cells(i, position_scale, prime_scale)
             for i in range(position_scale // 2)]
    worst = max((a | b).bit_count() for a, b in combinations_with_replacement(cells, 2))
    assert worst == 3845
    print(f"32896 position pairs; maximum union {worst}/{prime_scale}.")


if __name__ == "__main__":
    main()
