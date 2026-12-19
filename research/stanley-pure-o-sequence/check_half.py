"""Exact finite checks of the closure estimate's conclusions. Standard library."""

from itertools import combinations, combinations_with_replacement, product
from math import comb

from check_cogirth import quotient_size, require, roots

PRIME = 2521


def check(name, n, q, circuits, scales=None, forms=None, boundary=False):
    # Independent sets are those of a uniform truncation with the listed
    # additional forbidden sets. Check augmentation on the actual faces.
    ground = range(n)
    blocked = list(map(frozenset, circuits))
    valid = lambda word: all(not c.issubset(word) for c in blocked)
    faces = [[w for w in combinations(ground, s) if valid(w)] for s in range(q + 1)]
    for layer, next_layer in zip(faces, faces[1:]):
        for word in layer:
            possible = {i for i in ground if i not in word and valid(word + (i,))}
            require(all(possible.intersection(w) for w in next_layer), name, word)
    require(all(any(i not in w for w in faces[q]) for i in ground), name)

    k = forms or (q + 1)
    scale = scales or [1] * n
    # Complex Fourier rows with antipodal columns of equal weight give
    # orthogonality for the two-row case. All longer prefixes use equal scales.
    if scales is not None:
        require(forms is None and n % 2 == 0 and scale[:n//2] == scale[n//2:], name)
    weights = [x*x for x in scale]
    total = sum(weights)
    largest = 0
    for s, layer in enumerate(faces[:-1]):
        closures = {}
        for word in layer:
            flat = frozenset(i for i in ground if i in word or not valid(word + (i,)))
            closures.setdefault(flat, []).append(set(word))
        for flat, bases in closures.items():
            cyclic = flat - set.intersection(*bases)
            largest = max(largest, sum(weights[i] for i in cyclic))
            if forms is not None:
                require(k * sum(weights[i] for i in flat) < total, name, s, flat)
    require(2 * max(weights) < total, name)
    require(2 * largest == total if boundary else 2 * largest < total, name, largest)

    points = roots(n, PRIME)
    coeff = [[scale[i] * pow(points[i], b, PRIME) % PRIME for i in ground]
             for b in range(k)]
    dims = [1]
    for s in range(1, q + 1):
        expected = sum((-1)**(s-j) * comb(k-j, s-j) * len(faces[j])
                       for j in range(s+1))
        words = [[w for w in combinations_with_replacement(ground, m) if valid(w)]
                 for m in (s-1, s)]
        index = {w: j for j, w in enumerate(words[1])}

        def relations():
            for word, row in product(words[0], coeff):
                yield {index[z]: row[i] for i in ground
                       if (z := tuple(sorted(word + (i,)))) in index}

        actual = quotient_size(relations(), len(index), PRIME)
        dims.append(actual)
        if boundary and s == q:
            require(expected == -1 and actual == 0, name, dims)
            break
        require(actual == expected, name, s, actual, expected)
        if forms is None and s < q:
            continue
        # Compute every differential of the projected exterior complex.
        d = k + 1 - s
        previous = None
        for a in range(s+1):
            basis = list(product(faces[s-a], combinations_with_replacement(range(d), a)))
            if previous is not None:
                def images():
                    for face, power in basis:
                        row = {}
                        for b in set(power):
                            reduced = list(power)
                            reduced.remove(b)
                            for i in ground:
                                if i in face:
                                    continue
                                target = tuple(sorted(face + (i,)))
                                j = previous.get((target, tuple(reduced)))
                                if j is not None:
                                    val = (-1)**target.index(i) * power.count(b) * coeff[b][i]
                                    row[j] = (row.get(j, 0) + val) % PRIME
                        yield {j: v for j, v in row.items() if v}
                rank = len(previous) - quotient_size(images(), len(previous), PRIME)
                require(rank == needed, name, s, a, rank, needed)
            needed = len(basis) - (expected if a == 0 else rank)
            previous = {w: j for j, w in enumerate(basis)}
        require(needed == 0, name, s)
    print(name, dims)


if __name__ == "__main__":
    check("Fano plane", 7, 3, [w for w in combinations(range(7), 3)
                               if (w[0]+1) ^ (w[1]+1) ^ (w[2]+1) == 0])
    check("parallel pair", 6, 4, [(0, 1)])
    check("weighted line", 8, 3, combinations((0, 1, 4, 5), 3), [1, 1, 2, 2]*2)
    check("four forms with a loop", 9, 2, [(0,)], forms=4)
    check("four forms in rank three", 9, 3, [], forms=4)
    check("two parallel pairs at equality", 4, 2, [(0, 1), (2, 3)], boundary=True)
