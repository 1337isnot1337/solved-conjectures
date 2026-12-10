#!/usr/bin/env python3
"""Exact plateau exchanges for Erdős #36. Only the Python standard library is used."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations


def require(ok, message):
    if not ok:
        raise ValueError(message)


def pairs(red, blue, k):
    if k < 0:
        return (blue & (red >> -k)).bit_count()
    return (red & (blue >> k)).bit_count()


def moves(red, blue, s):
    # A red endpoint gives mass, a blue endpoint receives it, in each orientation.
    return (blue & (red << s), blue & (red >> s)), (red & (blue >> s), red & (blue << s))


def derivative(red, blue, k, positive, negative):
    def at(mask):
        return pairs(mask, blue, k) - pairs(red, mask, k)
    return sum(at(mask) for mask in positive) - sum(at(mask) for mask in negative)


def weights(rows):
    """Find nonnegative integer coefficients making every contact slope negative."""
    count = len(rows[0])
    for j in range(count):
        if all(row[j] < 0 for row in rows):
            return [int(i == j) for i in range(count)]
    if all(sum(row) < 0 for row in rows):
        return [1] * count
    coeff = [0] * count
    for _ in range(5000):
        for row in rows:
            if sum(x*y for x, y in zip(row, coeff)) >= 0:
                coeff = [max(0, x-y) for x, y in zip(coeff, row)]
                break
        else:
            return coeff
    raise ValueError("no strict witness within the search budget")


def correlate_heights(red, denominator):
    """All exact signed overlaps of the rational step profile, in numerator units."""
    length = len(red)
    bits = (length * denominator**2).bit_length()
    mask = (1 << bits) - 1
    forward = backward = 0
    for left, right in zip(red, reversed(red)):
        forward = (forward << bits) + left
        backward = (backward << bits) + denominator - right
    product = forward * backward
    out = []
    for _ in range(2*length-1):
        out.append(product & mask)
        product >>= bits
    require(product == 0, "carry outside the correlation coefficients")
    return out


def verify_move(red, length, peak, shifts, coeff, denominator=None):
    word = [(red >> i) & 1 for i in range(length)]
    direction = [0] * length
    for s, weight in zip(shifts, coeff):
        if weight:
            for i in range(length-s):
                amount = weight * (word[i+s] - word[i])
                direction[i] += amount
                direction[i+s] -= amount
    if denominator is None:
        denominator = 4*length*(1 + max(map(abs, direction)))**2
    heights = [denominator*x+y for x, y in zip(word, direction)]
    require(min(heights) >= 0 and max(heights) <= denominator, "box constraint")
    require(2*sum(heights) == length*denominator, "balance")
    counts = correlate_heights(heights, denominator)
    require(max(counts) < peak*denominator**2, "full signed peak failed to decrease")
    return counts, heights


def check_identities(red, blue, length, counts, active):
    word = [(red >> i) & 1 for i in range(length)]
    direct = [sum(word[i] * (1-word[i+k]) for i in range(length) if 0 <= i+k < length)
              for k in range(-length+1, length)]
    require(direct == correlate_heights(word, 1) == counts[1:-1], "lag orientation")
    for k in active:
        positive, negative = moves(red, blue, abs(k))
        # Keep only the transfer from red at i to blue at i+k.
        side = 0 if k > 0 else 1
        loss = derivative(red, blue, k, [positive[side]], [negative[side]])
        twice = counts[length+2*k] if abs(2*k) <= length else 0
        require(loss == twice-2*counts[length+k], "directed two-step identity")
        require(derivative(red, blue, k, positive, negative) <= loss, "reverse transfer")
    for s in sorted(set(map(abs, active))):
        pos, neg = moves(red, blue, s)
        for k in active:
            neighbors = sum(counts[length+j] for j in (k-s, k+s) if abs(j) <= length)
            require(derivative(red, blue, k, pos, neg) <= 2*(neighbors-2*counts[length+k])+2*s,
                    "missing neighbors at the board ends")


def enumerate_words(max_half):
    outcomes = Counter()
    for n in range(1, max_half+1):
        length = 2*n
        full = (1 << length)-1
        for red_places in combinations(range(1, length), n-1):
            red = 1 + sum(1 << i for i in red_places)
            blue = full ^ red
            counts = [pairs(red, blue, k) for k in range(-length,length+1)]
            peak = max(counts)
            active = [i-length for i,x in enumerate(counts) if x == peak]
            if n <= 5:
                check_identities(red, blue, length, counts, active)
            if active[0] >= 0 or active[-1] <= 0:
                continue
            if not any(u+2 == v for u,v in zip(active, active[2:])):
                continue
            shifts = sorted({abs(k) for k in active})
            endpoints = [moves(red, blue, s) for s in shifts]
            rows = [[derivative(red, blue, k, *ends) for ends in endpoints] for k in active]
            coeff = weights(rows)
            require(all(sum(x*y for x,y in zip(row, coeff)) < 0 for row in rows),
                    "contact certificate")
            verify_move(red, length, peak, shifts, coeff)
            # Complementation exchanges the signs of all lags and negates the direction.
            outcomes[n] += 2
        known = (0, 0, 0, 14, 0, 84, 132, 622, 2202, 6586, 25460, 78188, 316774)
        if n <= len(known):
            require(outcomes[n] == known[n-1], "qualifying word count")
        print(f"{length} cells: {outcomes[n]} tied plateau words improved", flush=True)
    return sum(outcomes.values())


def examples():
    for w, shifts, coeff, den, expected, peak_lags in [
            ("11000011", [2], [1], 4, 26, [-2, 2]),
            ("11100100000111", [2, 8], [1, 2], 12, 408, [-3])]:
        red = sum((ch == '1') << i for i,ch in enumerate(w))
        n = len(w)//2
        blue = ((1 << (2*n))-1)^red
        peak = max(pairs(red, blue, k) for k in range(-2*n, 2*n+1))
        values, heights = verify_move(red, 2*n, peak, shifts, coeff, den)
        direct = [sum(heights[i]*(den-heights[i+k]) for i in range(2*n) if 0 <= i+k < 2*n)
                  for k in range(1-2*n, 2*n)]
        require(direct == values, "direct arithmetic disagrees")
        require(max(values) == expected, "example peak")
        require([j+1-2*n for j,c in enumerate(values) if c == expected] == peak_lags,
                "example signed maximizers")
        if n == 7:
            fine = [int(ch) for ch in w for _ in range(2)]
            rounded = [x+y for x,y in zip([fine[0]]+fine[:-1], fine[1:]+[fine[-1]])]
            halves = correlate_heights(rounded, 2)
            require(max(halves[:4*n]) == max(halves[4*n-1:]) == 25, "half-cell control")
            active = [k for k in range(-2*n,2*n+1) if pairs(red, blue, k) == peak]
            require(active == [-5, -4, -3, -2, 2, 3, 4, 5, 6, 7, 8], "source plateau")
            slopes = [[derivative(red, blue, k, *moves(red, blue, s)) for k in active]
                      for s in sorted(set(map(abs, active)))]
            require(min(map(max, slopes)) == 0 and max(map(sum, zip(*slopes))) == 3,
                    "single distance and equal-weight controls")
            stress = [(3, Fraction(3,4)), (-5, Fraction(1,4))]
            two_steps = sum(x*y*pairs(red, blue, k+h) for k,x in stress for h,y in stress)
            require(two_steps == Fraction(23,8) > Fraction(18,7), "pair-sum control")
        print(f"{w}: normalized peak {expected}/{n*den**2} from {peak}/{n}")


def incidence_examples():
    for w, expected in [
            ("1111100000100001001111", (5, 11, 11, 4, 4)),
            ("1111010100000100100111", (5, 9, 11, 5, 5)),
            ("111000001101", (3, 6, 6, 3, 2))]:
        a = [int(x) for x in w]
        length = len(a)
        cuts = {k: [(i,i+k) for i in range(length)
                    if 0 <= i+k < length and a[i] and not a[i+k]]
                for k in range(-length,length+1)}
        m = max(map(len, cuts.values()))
        active = [k for k,p in cuts.items() if len(p) == m]
        red = {i for k in active for i,_ in cuts[k]}
        blue = {j for k in active for _,j in cuts[k]}
        same = max(len(cuts.get(k+h, [])) for k in active for h in active if k*h > 0)
        opposite = max(len(cuts.get(k+h, [])) for k in active for h in active if k*h < 0)
        require((m, len(red), len(blue), same, opposite) == expected, "incidence example")
        rho = Fraction(m, length)
        bound = max((1-q)*same+q*opposite for q in [2*rho*(1-rho), Fraction(1,2)])
        squares = Fraction(m*m, len(red)) + Fraction(m*m, len(blue))
        require(bound < squares, "maximizing-shift sum obstruction")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-half", type=int, default=9)
    args = parser.parse_args()
    require(args.max_half >= 1, "the half-size must be positive")
    examples()
    incidence_examples()
    print(f"Improved {enumerate_words(args.max_half)} tied plateau words in total.")
