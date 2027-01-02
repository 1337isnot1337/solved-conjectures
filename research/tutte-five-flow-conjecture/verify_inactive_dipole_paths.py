"""Check exact inactive-end interpolation on a cubic path and a disjoint sink."""

from collections import defaultdict
from itertools import permutations, product
from pathlib import Path
import json

UNITS = (1, 2, 3, 4)


def permutations_of_ports(length):
    patch = length + 3
    for flip, left, right in product((0, 1), repeat=3):
        path = (left, 1 - left, *range(2, patch - 2), patch - 2 + right, patch - 1 - right)
        if flip:
            path = tuple(patch - 1 - i for i in path)
        for sink in permutations(range(patch, patch + 3)):
            yield path + sink


def canonical(word, length):
    patch = length + 3
    def key(w):
        return (tuple(sorted(w[:2])) + tuple(w[2:patch-2])
                + tuple(sorted(w[patch-2:patch])) + tuple(sorted(w[patch:])))
    def choices():
        for c in UNITS:
            w = tuple(c * a % 5 for a in word)
            yield key(w)
            yield key(tuple(reversed(w[:patch])) + w[patch:])
    return min(choices())


def gate(star):
    if 0 in star:
        return None
    if sum(star) % 5 == 0:
        return 'O'
    if len(set(star)) == 1:
        return 'C'
    if any(star.count(a) == 2 and 2*a % 5 in star for a in star):
        return 'R'
    return None


def path_gates(word, source, length):
    patch = length + 3
    flux = sum(word[:patch]) % 5
    inputs = [word[:2]] + [(c,) for c in word[2:patch-2]] + [word[patch-2:patch]]
    current = 0
    result = []
    for i, arms in enumerate(inputs):
        new = (current - sum(arms) + (flux if i == source else 0)) % 5
        left = () if i == 0 else (-current % 5,)
        right = () if i == length else (new,)
        result.append(gate(left + tuple(arms) + right))
        current = new
    assert current == 0
    return result


def endpoint_forbids(word, length):
    assert sum(word) % 5 == 0
    sink = gate(word[-3:])
    if sink == 'O':
        return path_gates(word, 0, length) == ['O'] * (length + 1)
    if sink in ('C', 'R'):
        for end in (0, length):
            states = path_gates(word, end, length)
            if states[end] in ('C', 'R') and all(s == 'O' for i, s in enumerate(states) if i != end):
                return True
    return False


def coherent_sources(length):
    # Start with the coherent source. Each outward branch is a path whose
    # ordinary sites split the one known incoming current in three ways.
    def branch(number, incoming):
        for a in UNITS:
            b = (-incoming - a) % 5
            if not b:
                continue
            if number == 1:
                yield (a, b)
            else:
                for tail in branch(number - 1, -b % 5):
                    yield (a,) + tail
    words = set()
    for i in range(1, length):
        for left, right in product(branch(i, 4), branch(length-i, 4)):
            w = tuple(reversed(left)) + (1,) + right + (4, 4, 4)
            x = canonical(w, length)
            if not endpoint_forbids(x, length):
                words.add(x)
    return words


def partitions(n):
    if n == 0:
        yield ()
        return
    bit = 1 << (n-1)
    for p in partitions(n-1):
        yield p + (bit,)
        for i, block in enumerate(p):
            yield p[:i] + (block | bit,) + p[i+1:]


def orbit_representatives(n, permutations_):
    all_parts = {tuple(sorted(p)) for p in partitions(n) if all(b & (b-1) for b in p)}
    maps = []
    for sigma in permutations_:
        masks = [0] * (1 << n)
        for m in range(1, len(masks)):
            bit = m & -m
            masks[m] = masks[m ^ bit] | 1 << sigma[bit.bit_length()-1]
        maps.append(masks)
    while all_parts:
        p = all_parts.pop()
        for renumber in maps:
            all_parts.discard(tuple(sorted(renumber[b] for b in p)))
        yield p


def check(length, cert):
    n = length + 6
    ports = list(permutations_of_ports(length))
    target = coherent_sources(length)
    base = {w: -cert['scale'] for w in target}
    for word, weight in cert['zero']:
        w = tuple(map(int, word))
        assert len(w) == n and all(c in UNITS for c in w)
        assert w == canonical(w, length) and endpoint_forbids(w, length)
        assert w not in base
        base[w] = weight
    assert target and cert['scale'] > 0

    # Expand the positional symmetries on words. Scalar multiples have equal
    # partition columns, so each scalar orbit can use one representative.
    weights = defaultdict(int)
    for w, c in base.items():
        for sigma in ports:
            weights[tuple(w[i] for i in sigma)] += c
    words = list(weights)
    mask = (1 << len(words)) - 1
    entries = []
    for i in range(n):
        entry = [0] * 5
        for j, w in enumerate(words):
            entry[w[i]] |= 1 << j
        entries.append(entry)
    classes = [(mask, 0, 0, 0, 0)]
    for m in range(1, 1 << n):
        bit = m & -m
        previous = classes[m ^ bit]
        entry = entries[bit.bit_length()-1]
        classes.append(tuple(sum(previous[(j-a) % 5] & entry[a] for a in UNITS)
                             for j in range(5)))

    # Binary digits of the integer row coefficients permit exact dot products.
    digits = []
    for h in range(max(abs(x) for x in weights.values()).bit_length()):
        pos = neg = 0
        for j, w in enumerate(words):
            c = weights[w]
            if (abs(c) >> h) & 1:
                if c > 0:
                    pos |= 1 << j
                else:
                    neg |= 1 << j
        digits.append((pos, neg))
    count = 0
    for p in orbit_representatives(n, ports):
        select = mask
        for block in p:
            select &= classes[block][0]
        value = sum((((a & select).bit_count() - (b & select).bit_count()) << j)
                    for j, (a, b) in enumerate(digits))
        assert value == 0, (length, p, value)
        count += 1
    print(f'{length} edges: {count} partition orbits, {len(target)} target words, '
          f'{len(cert["zero"])} zero words')


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('inactive_path_dipole_certificates.json').read_text())
    for length in (2, 3, 4):
        check(length, data[str(length)])
