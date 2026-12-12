"""Integer cross-checks for the six-term binomial construction."""
from itertools import product
from random import Random


def parameters(u, length):
    size = 5**u
    v = (size - 1).bit_length()
    bases = (16 * 5**length,) * u + (16 * 4**length,) * v
    return size, bases


def expand(value, bases):
    digits = []
    for base in bases:
        value, digit = divmod(value, base)
        digits.append(digit)
    assert value == 0
    return digits


def encode(word, u):
    size, bases = parameters(u, len(word))
    v = len(bases) - u
    tracks = [0] * len(bases)
    for letter in reversed(word):
        assert 0 <= letter < size
        for i in range(u):
            tracks[i] = 5 * tracks[i] + (letter // 5**i) % 5
        for i in range(v):
            tracks[u + i] = 4 * tracks[u + i] + ((letter >> i) & 1)
    result = 0
    for digit, base in reversed(list(zip(tracks, bases))):
        assert 16 * digit < base
        result = result * base + digit
    return result + 1


def decode(value, u, length):
    size, bases = parameters(u, length)
    tracks = expand(value - 16, bases)
    a, b = tracks[:u], tracks[u:]
    out = [[], [], []]
    for _ in range(length):
        x = sum((digit % 5) * 5**i for i, digit in enumerate(a))
        pairs = [(digit - ((x >> i) & 1)) % 4 for i, digit in enumerate(b)]
        y = sum((pair % 2) << i for i, pair in enumerate(pairs))
        z = sum((pair // 2) << i for i, pair in enumerate(pairs))
        for target, letter in zip(out, (x, y, z)):
            assert 0 <= letter < size
            target.append(letter)
        for digits, radix, base in [(a, 5, 5), (b, 2, 4)]:
            for i, total in enumerate(digits):
                piece = sum(c * ((w // radix**i) % radix)
                            for c, w in zip((1, 5, 10), (x, y, z)))
                digits[i], rem = divmod(total - piece, base)
                assert digits[i] >= 0 and rem == 0
    assert not any(a + b)
    return tuple(map(tuple, out))


def check(u, length, sample=0):
    size, _ = parameters(u, length)
    if sample:
        rng = Random(610)
        def word():
            return tuple(rng.randrange(size) for _ in range(length))
        triples = ((word(), word(), word()) for _ in range(sample))
    else:
        words = list(product(range(size), repeat=length))
        triples = product(words, repeat=3)
        values = set()
    count = 0
    for triple in triples:
        x, y, z = (encode(w, u) for w in triple)
        value = x + 5 * y + 10 * z
        if not sample:
            assert value not in values
            values.add(value)
        assert decode(value, u, length) == triple
        count += 1
    assert count == (sample or size**(3 * length))
    print(f"u={u}, length={length}: {count} {'sampled' if sample else 'exhaustive'} triples passed")


def ten_terms():
    # Build three successive layers from the binary form (2,3).
    alphabet = [0, 1]
    for p, length, weights in [(7, 2, (6, 14, 21)),
                               (2, 1, (3, 12, 28, 42)),
                               (3, 2, (1, 9, 36, 84, 126))]:
        width = 1
        while p**width < len(alphabet):
            width += 1
        total = sum(weights)
        base = total * (max(alphabet) + 1)
        larger = []
        for letters in product(range(len(alphabet)), repeat=length):
            code = sum(alphabet[j] * base**t for t, j in enumerate(letters))
            place = base**length
            for i in range(width):
                track = sum(((j // p**i) % p) * p**t for t, j in enumerate(letters))
                code += place * track
                place *= total * p**length
            larger.append(code)
        alphabet = larger
    assert len(set(alphabet)) == 16
    # An exact difference test checks the whole product of two sumsets.
    left = [x + 9*y for x, y in product(alphabet, repeat=2)]
    right = [36*z + 84*t + 126*w for z, t, w in product(alphabet, repeat=3)]
    assert len(set(left)) == len(left) and len(set(right)) == len(right)
    left_differences = {x - y for x, y in product(left, repeat=2) if x > y}
    right.sort()
    for i, x in enumerate(right):
        for j in range(i):
            assert x - right[j] not in left_differences
    print(f"ten terms: {len(left) * len(right)} tuples separated")


if __name__ == "__main__":
    assert len({a + 5*b + 10*c for a, b, c in product(range(2), repeat=3)}) == 8
    check(1, 2)
    check(2, 1)
    check(6, 9, sample=200)
    ten_terms()
