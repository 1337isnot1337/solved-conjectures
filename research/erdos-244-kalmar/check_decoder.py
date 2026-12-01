"""Check the forward decoder against exact floors of rational powers."""

from fractions import Fraction


def integer_root(value, degree):
    """Return the largest m with m**degree <= value, using integer Newton steps."""
    guess = 1 << ((value.bit_length() + degree - 1) // degree)
    while True:
        update = ((degree - 1) * guess + value // guess ** (degree - 1)) // degree
        if update >= guess:
            assert guess**degree <= value < (guess + 1) ** degree
            return guess
        guess = update


def continuations(index, floor, jump):
    exponent = index + jump
    lower = integer_root(floor**exponent, index)
    upper = integer_root((floor + 1) ** exponent - 1, index)
    return lower, upper


def replay(base, cutoff, dictionary):
    # All test bases lie in [5/4, 2]. For B=2 the jump length is floor(log_4 d).
    floors = [base.numerator**k // base.denominator**k for k in range(cutoff + 1)]
    jumps = [(d, r, (d.bit_length() - 1) // 2) for d, r in dictionary]
    largest = max((length for _, _, length in jumps), default=1)
    steps = []
    index = cutoff
    while index > 2 * largest:
        for modulus, residue, length in jumps:
            if floors[index] % modulus == residue:
                steps.append((length, modulus, residue))
                index -= length
                break
        else:
            lo, hi = continuations(index - 1, floors[index - 1], 1)
            assert lo <= floors[index] <= hi
            steps.append((1, 0, floors[index] - lo))
            index -= 1

    # The decoder uses only the start, dictionary symbols and free-step ranks.
    value = floors[index]
    for length, modulus, symbol in reversed(steps):
        lo, hi = continuations(index, value, length)
        if modulus:
            assert hi - lo < modulus
            value = lo + (symbol - lo) % modulus
        else:
            value = lo + symbol
        assert lo <= value <= hi
        index += length
        assert value == floors[index]
    assert index == cutoff
    return sum(bool(d) for _, d, _ in steps), sum(not d for _, d, _ in steps)


def main():
    constrained = free = cases = 0
    for base in (Fraction(5, 4), Fraction(3, 2), Fraction(9, 5), Fraction(2)):
        for cutoff in (48, 73, 96):
            values = [base.numerator**k // base.denominator**k for k in range(cutoff + 1)]
            moduli = (31, 67, 257, 1031)
            mixed = [(d, values[k] % d) for k in range(9, cutoff + 1, 5)
                     for d in [moduli[k % 4]]]
            for dictionary in ([], mixed, [(67, r) for r in range(67)]):
                c, f = replay(base, cutoff, dictionary)
                constrained += c
                free += f
                cases += 1
    assert constrained and free
    print(f"{cases} exact round trips, {constrained} constrained and {free} free jumps")


if __name__ == "__main__":
    main()
