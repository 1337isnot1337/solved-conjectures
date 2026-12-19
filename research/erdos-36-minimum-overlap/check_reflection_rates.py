#!/usr/bin/env python3
"""Exact checks for the two reflection rates and paired Erdős 36 plateaus."""

from fractions import Fraction
from itertools import combinations, product
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_adjacent_contacts import autocorrelation, dot, midpoint_row, odd_column
from check_cell_transfers import check_implementation, columns, eliminate, expansions, gradients, slopes
from check_end_depths import data, dilate, endpoint_counts, moved_peak
from check_plateau_exchanges import require


def reflection_parts(word):
    opposite = word[::-1]
    return ([1-x-y for x, y in zip(word, opposite)],
            [y-x for x, y in zip(word, opposite)])


def overlap(profile, k):
    return sum(x * (1-profile[i+k]) for i, x in enumerate(profile)
               if 0 <= i+k < len(profile))


def incidence(profile):
    n = len(profile) // 2
    prefix = 0
    p = []
    for i, x in enumerate(profile):
        p.append(prefix + (n-i)*x)
        prefix += x
    return p, [n-2*x for x in p]


def check_fractional_identities():
    binary_count = 0
    for length in (2, 4, 6, 8):
        for red in combinations(range(length), length // 2):
            word = [int(i in red) for i in range(length)]
            v, w = reflection_parts(word)
            require(sum(v) == sum(w) == 0 and all(abs(s)+abs(t) == 1 for s,t in zip(v,w)),
                    "balanced reflection supports")
            for x, y in [(Fraction(2, 7), Fraction(3, 8)), (Fraction(1, 8), Fraction(1, 2))]:
                f = [a+x*s+y*t for a,s,t in zip(word,v,w)]
                for k in range(1-length, length):
                    exact = ((1-y)*overlap(word,k) + y*overlap(word,-k)
                             + x*(1-x)*autocorrelation(v,k) + y*(1-y)*autocorrelation(w,k))
                    require(overlap(f,k) == exact, "two independent reflection rates")
                    if y == Fraction(1, 2):
                        require(exact == Fraction(length-abs(k), 4)
                                + (x*(1-x)-Fraction(1,4))*autocorrelation(v,k),
                                "symmetric slice")
            binary_count += 1

    fractional_count = 0
    for heights in product((1, 2, 3), repeat=6):
        if sum(heights) != 12:
            continue
        f = [Fraction(h, 4) for h in heights]
        p, D = incidence(f)
        q = [3-x for x in p]
        require(incidence(f[::-1])[0][::-1] == q, "fractional reflected prefix")
        for j in range(6):
            pos, neg = midpoint_row(f,j), midpoint_row(f,-j-1)
            require(dot(pos,p) == j*overlap(f,j+1)-(j+1)*overlap(f,j),
                    "fractional positive incidence")
            require(-dot(neg,q) == j*overlap(f,-j-1)-(j+1)*overlap(f,-j),
                    "fractional negative incidence")
            require(sum(pos) == -(1-f[j]+f[-1-j]) and sum(neg) == 1+f[j]-f[-1-j],
                    "boundary coefficients")
            for row, near, far, boundary in [(pos,j,j+1,-sum(pos)), (neg,-j,-j-1,sum(neg))]:
                if overlap(f, near) == overlap(f, far):
                    require(dot(row,D) == 2*overlap(f,near)-3*boundary, "fractional flat edge")
        fractional_count += 1
    return binary_count, fractional_count


def check_positive_autocorrelations(length, wanted):
    """Construct the proof's rational covariance, or its residue-class obstruction."""
    missing = sorted(set(range(1, length)) - set(wanted))
    divisor = gcd(*missing) if missing else length
    if divisor > 1:
        weights = [k for k in wanted if k % divisor]
        require(weights and all(k % divisor == 0 for k in missing), "obstruction support")
        # Values on basis vectors and their pairwise sums determine a quadratic form.
        for a in range(length-1):
            for b in range(a, length-1):
                z = [0] * length
                z[a] += 1
                z[b] += 1
                z[-1] = -2
                sums = [sum(z[r::divisor]) for r in range(divisor)]
                require(2*sum(autocorrelation(z,k) for k in weights) == -dot(sums,sums),
                        "residue-class obstruction")
        return False

    bases = [(i, i+d) for d in missing for i in range(length-d)]
    rows = []
    for k in wanted:
        row = []
        for i, j in bases:
            def entry(t):
                return int(abs(t-i) == k) - int(abs(t-j) == k)
            row.extend(entry(t)-entry(length-1) for t in range(length-1))
        rows.append(row + [1])
    variables = len(bases)*(length-1)
    table, pivots = eliminate(rows, variables)
    require(len(pivots) == len(wanted), "surjective balanced perturbations")
    coeff = [0]*variables
    for p, row in zip(pivots, table):
        coeff[p] = row[-1]
    changes = []
    for index in range(len(bases)):
        u = coeff[index*(length-1):(index+1)*(length-1)]
        changes.append([*u, -sum(u)])
    scale = 1 + max(abs(sum(autocorrelation(u,k) for u in changes)) for k in wanted)
    vectors = []
    for (i, j), u in zip(bases, changes):
        z = u.copy()
        z[i] += scale
        z[j] -= scale
        require(sum(z) == 0, "balanced covariance vector")
        vectors.append(z)
    require(all(sum(autocorrelation(z,k) for z in vectors) > 0 for k in wanted),
            "simultaneous strict autocorrelation")
    return True


def check_forced_three():
    a = list(map(int, "110100100010000111101110001011"))
    v, w = reflection_parts(a)
    _, _, m, pos, neg = data(a)
    K = pos + [-k for k in neg]
    require((m,pos,neg) == (7,[1,2,3,4,7,8],[1,2,3,4,8,9,13])
            and endpoint_counts(a,K) == (15,15), "original contacts and endpoint test")
    native, odd = columns(a), [odd_column(a,j) for j in range(1,len(a))]
    require(expansions(native,[w])[0] == expansions(odd,[])[0] == 27, "two deficient ranks")
    ev, od = slopes(gradients(a,K),v), slopes(gradients(a,K),w)
    require((ev[0],od[0],ev[2],od[2]) == (-2,3,2,-3)
            and max(3*s+2*t for s,t in zip(ev,od)) == 0, "singleton rate 3/2")
    D = list(map(sum,zip(*odd)))
    require(D == incidence(a)[1], "binary odd incidence representation")
    u = [h-2*o for h,o in zip(D,odd[23])]
    require([autocorrelation(u,k) for k in [1,2,3]] == [23,144,297]
            and [autocorrelation(native[4],k) for k in [1,2,3]] == [3,3,2],
            "positive aligned autocorrelations")
    denominator = 865
    parent = [denominator*bit+49*s+32*t for bit,s,t in zip(a,v,w)]
    f = [Fraction(z,denominator) for z in parent]
    require(2*49*(865-49) == 3*32*(865-32), "exact ratio on curved path")
    require(moved_peak(parent,denominator) == (Fraction(7,15),[-3,-2,-1,1,2,3]),
            "surviving three on both signs")
    for k in [-3,-2,1,2]:
        require(dot(midpoint_row(f,k),u) == Fraction(-869,865), "strict half-cell slope")
    double = dilate(a,2)
    mean_change = [98*s+64*t for s,t in zip(v,w)]
    change = [z+dz for z,h in zip(mean_change,u) for dz in [-h,h]]
    _, (coeff,) = expansions(columns(double),[change])
    peak = Fraction(20950277,44893500)
    check_implementation(double,change,coeff,1730,peak,[-2,2])
    require(Fraction(7,15)-peak == Fraction(23,44893500), "strict normalized decrease")

    for e in [1, 2, 3, 5, 8]:
        repeated = dilate(a,e)
        expected = [k for k in range(-3*e,3*e+1) if e <= abs(k) <= 3*e]
        require(moved_peak(dilate(parent,e),denominator) == (Fraction(7,15),expected),
                "2e+1 surviving native knots per sign")
        require(all(k in data(repeated)[3] and k in data(repeated)[4]
                    for k in range(e,4*e+1)), "old maximizing runs on both signs")
        expanded_u, expanded_f = dilate(u,e), dilate(f,e)
        for k in expected:
            require(autocorrelation(expanded_u,k)>0, "positive repeated native autocorrelation")
            if k+1 in expected:
                require(dot(midpoint_row(expanded_f,k),expanded_u) == Fraction(-869,865),
                        "split inside every repeated cell")
        improved = [1730*bit+z for bit,z in zip(double,change)]
        require(moved_peak(dilate(improved,e),1730) == (peak,[-2*e,2*e]), "dilated exact peak")


def check_symmetric_and_failed_rate():
    heights = [2,1,1,2,2,1,1,2]
    f = [Fraction(h,3) for h in heights]
    require(moved_peak(heights,3) == (Fraction(4,9),[-1,0,1]), "symmetric plateau")
    D = incidence(f)[1]
    fine = [64*h + int(3*d)*sign + 3*q for h,d in zip(heights,D)
            for sign,q in zip((-1,-1,1,1),(1,-1,-1,1))]
    require(fine == fine[::-1] and all(sum(fine[i:i+4]) == 256*heights[i//4]
            for i in range(0,len(fine),4)), "preserved reflection and each mean")
    require(moved_peak(fine,192) == (Fraction(262057,589824),[-1,1]),
            "exact symmetric descent")

    a = list(map(int,"1100000101000110111101111101001000"))
    v, w = reflection_parts(a)
    _, _, m, pos, neg = data(a)
    require(m == 8 and pos == [1,2,3,4,10] and neg == [10,11,12,13,15]
            and endpoint_counts(a,pos+[-k for k in neg]) == (17,17), "four knots on both signs")
    require(expansions(columns(a),[w])[0] == 33, "full native rank")
    row = gradients(a,[1,4])
    require(slopes(row,v) == [3,-2] and slopes(row,w) == [-1,1], "incompatible rates")
    competitor = [8*h+s+4*t for h,s,t in zip(a,v,w)]
    require(competitor == competitor[::-1] and
            moved_peak(competitor,8) == (Fraction(501,1088),[-1,1]), "finite symmetric comparison")

    palindrome = list(map(int,"1110111000001001000001110111"))
    native = columns(palindrome)
    odd = [odd_column(palindrome,j) for j in range(1,28)]
    _, _, peak, pos, neg = data(palindrome)
    require(palindrome == palindrome[::-1] and peak == 6 and pos == neg == [2,3,5,7,8,9,12]
            and endpoint_counts(palindrome,pos+[-j for j in neg]) == (14,14),
            "palindromic three-knot runs and all endpoints")
    sigma, w = reflection_parts(palindrome)
    require(not any(w) and autocorrelation(sigma,2) == 2, "positive curvature on whole chord")
    require(expansions(native,[])[0] == 13 and expansions(odd,[])[0] == 14, "full parity spaces")
    step = [s+t for s,t in zip(native[0],native[2])]
    require(slopes(gradients(palindrome,pos),step) == [-3,-14,-4,-4,-2,-5,-12],
            "strict decrease at every old magnitude")
    require(moved_peak([4*a+h for a,h in zip(palindrome,step)],4)
            == (Fraction(93,224),[-5,5]), "ordinary distances one and three")


if __name__ == "__main__":
    binary, fractional = check_fractional_identities()
    positive = obstructed = 0
    for length in range(2, 8):
        for size in range(1, length):
            for wanted in combinations(range(1,length),size):
                if check_positive_autocorrelations(length,wanted):
                    positive += 1
                else:
                    obstructed += 1
    check_forced_three()
    check_symmetric_and_failed_rate()
    print(f"Reflection identity on {binary} binary words and incidence on {fractional} fractional parents.")
    print(f"Constructed {positive} rational covariance certificates and {obstructed} residue obstructions.")
    print("Verified the 30-cell ordinary exchange and five dilations, symmetric descent, and obstructions to infinitesimal and finite reflection mixing.")
