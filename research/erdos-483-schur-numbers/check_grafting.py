"""Exact finite exercise of the residue construction in every-colour.md."""

from math import gcd, lcm


def check():
    # The five-cycle on 0, 1, 2, 3, 4 uses distances 1 and 4.
    graph_labels = range(5)
    differences = (1, 4)
    width = max(graph_labels)
    prime = 17
    old_count = 12
    total_count = old_count + prime - 1
    endpoint = prime * (2**old_count - 1)
    steps = (1, 2, 3)
    common_factor = lcm(*steps)
    base = (total_count + 1) * prime * width

    classes = [set() for _ in range(total_count)]
    point_colour = {}
    for x in range(1, endpoint + 1):
        quotient, residue = divmod(x, prime)
        colour = old_count + residue - 1 if residue else (quotient & -quotient).bit_length() - 1
        point_colour[x] = colour
        classes[colour].add(x)

    reserved = set()
    for colour in range(total_count):
        residue = max(0, colour - old_count + 1)
        for multiplier in range(1, prime):
            residues = {(multiplier * d) % prime for d in differences}
            if residue and ((2 * residue) % prime in residues or any(
                (a + b) % prime == residue or (a - b) % prime == residue
                for a in residues for b in residues
            )):
                continue
            break
        else:
            raise AssertionError("no multiplier for the starting class")

        w = (multiplier * pow(common_factor, -1, prime)) % prime
        dilation = common_factor * (base + (colour + 1) * prime + w)
        assert dilation % prime == multiplier and gcd(dilation, prime) == 1
        distances = {dilation * d for d in differences}
        assert max(distances) <= endpoint and not distances & reserved
        reserved.update(distances)
        for x in distances:
            classes[point_colour[x]].remove(x)
            classes[colour].add(x)
            point_colour[x] = colour

        for step in steps:
            assert dilation % step == 0
            indices = [j * (dilation // step) for j in graph_labels]
            cycle = zip(indices, indices[1:] + indices[:1])
            assert all(step * abs(i - j) in classes[colour] for i, j in cycle)

    # Scan for an exact Schur triple in each final class. Every smaller
    # summand of a triple in the interval is at most half its endpoint.
    assert sum(map(len, classes)) == endpoint
    for colour, values in enumerate(classes):
        packed = bytearray(endpoint // 8 + 1)
        for x in values:
            assert point_colour[x] == colour
            packed[x // 8] |= 1 << (x % 8)
        bits = int.from_bytes(packed, "little")
        assert all(not ((bits << x) & bits) for x in values if 2 * x <= endpoint)
    print(f"{total_count} sum-free classes cover [1,{endpoint}]; "
          f"{len(reserved)} reserved distances and {total_count * len(steps)} five-cycle embeddings checked.")


if __name__ == "__main__":
    check()
