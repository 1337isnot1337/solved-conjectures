#!/usr/bin/env python3
"""Check the finite examples for the extremizer obstructions in Erdős #36."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations


def require(condition, message):
    if not condition:
        raise ValueError(message)


def overlaps(red, denominator=1):
    """All signed counts for integer heights red / denominator, without scaling."""
    blue = [denominator - value for value in red]
    length = len(red)
    return [sum(a*b for a, b in zip(red[max(0, -k):], blue[max(0, k):]))
            for k in range(-length, length+1)]


def check_half_step(word, counts):
    length = len(word)
    fine = [a for a in word for _ in range(2)]
    smooth = [a+b for a, b in zip([fine[0]]+fine[:-1], fine[1:]+[fine[-1]])]
    actual = overlaps(smooth, 2)  # One unit of area has eight integer units.
    require(sum(smooth) == len(smooth), "half-step mass")

    def c(k):
        return counts[length+k] if abs(k) <= length else 0

    def jump(i):
        return word[i]-word[i-1] if 0 < i < length else 0

    def boundary(k):
        d = abs(k)
        if k >= 0:
            return word[0]*jump(d) + (1-word[-1])*jump(length-d)
        return -(1-word[0])*jump(d) - word[-1]*jump(length-d)

    def endpoints(k):
        if k == length:
            return word[0]*(1-word[-1])
        if k == -length:
            return word[-1]*(1-word[0])
        return 0

    for half_lag in range(-2*length, 2*length+1):
        k = half_lag//2
        if half_lag % 2:
            expected = (c(k-1)+3*c(k)+3*c(k+1)+c(k+2) - boundary(k)-boundary(k+1)
                        - endpoints(k)-endpoints(k+1))
        else:
            expected = 2*(c(k-1)+2*c(k)+c(k+1)-endpoints(k))
        require(expected == actual[2*length+half_lag], "half-step boundary identity")
    return max(actual[:2*length+1]), max(actual[2*length:])


def check_binary_words():
    count = padded = isolated = tied_isolated = no_triple = 0
    triple_control = None
    for length in range(2, 11, 2):
        for places in combinations(range(length), length//2):
            word = [0]*length
            for index in places:
                word[index] = 1
            counts = overlaps(word)
            peak = max(counts)
            positive = max(counts[length:])
            negative = max(counts[:length+1])
            gap = abs(positive-negative)
            if gap:
                # Orient the large peak towards blue on the left and red on the right.
                ordered = word if positive > negative else word[::-1]
                padded_word = [0]*gap + [a for a in ordered for _ in range(2)] + [1]*gap
                new_counts = overlaps(padded_word)
                require(2*sum(padded_word) == len(padded_word), "unbalanced padding")
                require(max(new_counts[len(padded_word):]) == 2*peak and
                        max(new_counts) == 2*peak, "signed padding estimate")
                padded += 1

            has_plateau = any(a == b == peak for a, b in zip(counts, counts[1:]))
            half_peaks = check_half_step(word, counts)
            has_triple = any(a == b == c == peak for a, b, c in
                             zip(counts, counts[1:], counts[2:]))
            if not has_triple:
                require(max(half_peaks) <= 8*peak and min(half_peaks) <= 8*peak-1,
                        "three consecutive lags criterion")
                no_triple += 1
            elif min(half_peaks) >= 8*peak and triple_control is None:
                triple_control = ("".join(map(str, word)), half_peaks, peak)
            if not has_plateau:
                require(max(half_peaks) <= 8*peak-2, "quarter-unit isolated bound")
                isolated += 1
                tied_isolated += (positive == negative)
            count += 1
    require(count == 350 and padded > 0 and tied_isolated > 0
            and triple_control is not None,
            "lost a case or a rejection control")
    print(f"{count} balanced words; {padded} signed improvements; {isolated} isolated-peak bounds")
    print(f"{tied_isolated} isolated cases had equal signed peaks.")
    print(f"{no_triple} three-lag checks. Half-step three-lag control: {triple_control}")


# The board is [0,2]. The base profile is |x-1|. Its two maxima are at ±2/3.
# Two copies of (+1,-2,+1) on pieces of width 1/36 preserve mass and first moment.
WIDTH = Q(1, 36)
LEFT = (6, 30)
BREAKS = sorted({Q(0), Q(1), Q(2)} | {WIDTH*(a+j) for a in LEFT for j in range(4)})
PEAK = Q(11, 27)
CAP = PEAK - Q(1, 30000)


def detail(x):
    for left in LEFT:
        j = (x-left*WIDTH)//WIDTH
        if 0 <= j < 3:
            return (1, -2, 1)[j]
    return 0


def height(x, epsilon):
    return abs(x-1)+epsilon*detail(x)


@cache
def correlation(t, epsilon):
    """Integrate affine pieces using their midpoints, slopes and exact boundaries."""
    lo = max(Q(0), -t)
    hi = min(Q(2), 2-t)
    if hi <= lo:
        return Q(0)
    cuts = sorted({lo, hi} | {a for a in BREAKS if lo < a < hi}
                  | {a-t for a in BREAKS if lo < a-t < hi})
    total = Q(0)
    for a, b in zip(cuts, cuts[1:]):
        x = (a+b)/2
        slope_red = 1 if x > 1 else -1
        slope_blue = -1 if x+t > 1 else 1
        total += ((b-a)*height(x, epsilon)*(1-height(x+t, epsilon))
                  + (b-a)**3*slope_red*slope_blue/12)
    return total


def check_cubics(epsilon):
    # Between differences of breakpoints, both integration bounds are affine in
    # the shift and each integrated product has total degree at most three.
    knots = sorted({a-b for a in BREAKS for b in BREAKS})
    todo = [(a, b, 0) for a, b in zip(knots, knots[1:])]
    cells = 0
    depth_used = 0
    while todo:
        a, b, depth = todo.pop()
        v0, v1, v2, v3 = [correlation(a+(b-a)*j/3, epsilon) for j in range(4)]
        u = 27*v1-8*v0-v3
        v = 27*v2-v0-8*v3
        bernstein = (v0, (2*u-v)/18, (2*v-u)/18, v3)
        if max(bernstein) <= CAP:
            cells += 1
            depth_used = max(depth_used, depth)
            continue
        require(depth < 14, f"could not certify cubic on [{a}, {b}]")
        mid = (a+b)/2
        todo.extend(((a, mid, depth+1), (mid, b, depth+1)))
    return cells, depth_used


def check_fractional_profile():
    knots = sorted({a-b for a in BREAKS for b in BREAKS} | {Q(2, 3), -Q(2, 3)})
    for t in knots:
        r = abs(t)
        base = (Q(1, 3)+r*r/2-r**3/2 if r <= 1 else (2-r)**2/2-(2-r)**3/6)
        require(correlation(t, Q(0)) == base, "wrong unperturbed overlap")
    for epsilon in (Q(1, 64), -Q(1, 64)):
        mass = first = Q(0)
        for a, b in zip(BREAKS, BREAKS[1:]):
            x = (a+b)/2
            y = height(x, epsilon)
            require(0 <= y-(b-a)/2 and y+(b-a)/2 <= 1, "profile leaves its box")
            mass += (b-a)*detail(x)
            first += (b-a)*x*detail(x)
        require(mass == first == 0, "template lost a moment")
        for t in (Q(2, 3), -Q(2, 3)):
            require(correlation(t, epsilon) == PEAK-epsilon**2/6, "wrong contact reduction")
        cells, depth = check_cubics(epsilon)
        print(f"epsilon {epsilon}: peak <= {CAP} on {cells} cubic intervals, split depth {depth}")


if __name__ == "__main__":
    check_binary_words()
    check_fractional_profile()
