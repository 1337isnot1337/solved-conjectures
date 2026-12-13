"""Exact local checks for FOUR-SCALE-MAPS.md, using only Python integers.

A face of size r and its entire ring of adjacent faces form a subdivided
prism. Between successive spokes the inner edge has length 1 and the outer
arc has length (peripheral face size) - 3. The check computes lengths by
walking in this graph, without using the disk-count inequalities.
"""

S = 128
LENGTHS = tuple(1 + S * 4**i for i in range(4))
LIMIT = 2 * S**2
MASK = (1 << (LIMIT + 1)) - 1


def surrounding(arcs, spoke):
    """Lengths enclosing the center and at least one neighbor, as a bit set."""
    answer = 0
    for first in (0, 1):
        # State is (last ring used, has used the outer ring).
        states = {(first, first): 1 << (arcs[0] if first else 1)}
        for arc in arcs[1:]:
            new = {}
            for (last, used), bits in states.items():
                for ring, distance in enumerate((1, arc)):
                    key = (ring, used or ring)
                    shift = distance + (ring != last) * spoke
                    new[key] = new.get(key, 0) | ((bits << shift) & MASK)
            states = new
        for (last, used), bits in states.items():
            if used:
                answer |= (bits << ((last != first) * spoke)) & MASK
    return answer


def peripheral(arcs, spoke):
    """Cycles avoiding the center use both rings along a proper interval."""
    bits = 0
    # Before contraction there are two end spokes. After contraction
    # any interval longer than one repeats an intermediate vertex.
    for start in range(3):
        length = 2 * spoke
        for width in range(1, len(arcs) if spoke else 2):
            length += arcs[(start + width - 1) % len(arcs)] + 1
            if length > LIMIT:
                break
            if width != 1:
                bits |= 1 << length
            else:
                assert length in {n - 2 + 2 * spoke for n in LENGTHS}
    return bits


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    powers = [1 << k for k in range(2, LIMIT.bit_length())]
    for name, size in zip("ABCD", LENGTHS):
        arcs = [length - 3 for length in LENGTHS if length != size] * (size // 3)
        assert len(arcs) == size
        for spoke in (1, 0):
            multi = surrounding(arcs, spoke) | peripheral(arcs, spoke)
            singles = {size, *(arc + 1 + 2 * spoke for arc in arcs)}
            dyadic = [p for p in powers if p in singles or multi >> p & 1]
            if spoke:
                assert all(not (multi >> p) & 7 for p in powers if p < LIMIT)
                assert singles == set(LENGTHS)
                if name == "C":
                    assert LIMIT in dyadic
            elif name == "A":
                assert all(p == LIMIT for p in dyadic)
            print(f"center {name}  spoke {spoke}  dyadic lengths <= {LIMIT}: {dyadic}")


if __name__ == "__main__":
    check()
