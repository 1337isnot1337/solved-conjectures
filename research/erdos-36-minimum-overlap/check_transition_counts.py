#!/usr/bin/env python3
"""Check the transition-count bounds for Erdős #36 using exact rational arithmetic."""

import argparse
import hashlib
import re
import sys
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_offset_bound as previous


TARGET = Q("0.380636249")
TRIAL = Q("0.38063625")
CAP = Q("0.381")
TIP_ALLOWANCE = Q(1, 50)
LEAF_SHA256 = "91a2db75e58d625072d6ae7d9c782b95eddb3e3da5221048e0e5074fc34f0955"
require = previous.require


def source_coefficients(path):
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == LEAF_SHA256, "unexpected Samar leaf")
    source = raw.decode()
    spec = source.split("def spec : LeafSpec := {", 1)[1].split("}", 1)[0]

    def number(field):
        return int(re.search(r"\b" + field + r" := (\d+)", spec)[1])

    def sequence(name):
        rows = re.findall(r"^def " + name + r"C_(\d+) : List (?:Nat|Int) := \[([^\]]*)\]$",
                          source, re.MULTILINE)
        require([int(i) for i, _ in rows] == list(range(len(rows))), "unordered chunks")
        return [int(token.replace("(", "").replace(" : Int)", ""))
                for _, row in rows for token in row.split(", ")]

    n = number("n")
    mu = sequence("mu")
    half = sequence("lam")
    lam = half + half[-2::-1]
    alpha, beta = number("alpNat"), number("betInt")
    theta = number("thetaNat")
    xl = re.search(r"xLags := \[([^\]]+)\]", spec)[1]
    xlags = [(int(j), int(w)) for j, w in re.findall(r"\((\d+), (\d+)\)", xl)]
    cut_cost = int(re.search(r"def cutCost6 : Nat := (\d+)", source)[1])
    pair = re.findall(r"^\s*\.bnd true 0 500 \(-1 : Int\) (\d+),", source, re.MULTILINE)
    require(len(pair) == 1, "wrong signed end row")
    pair_weight = int(pair[0])
    h_hi = Q(number("hHiNum"), number("hHiDen"))
    require(n == 500 and len(lam) == n+1 and len(mu) == 2*n+1 and
            number("hLoNum") == 0 and h_hi == Q(3, 8000), "wrong interval")
    require(min(lam) >= theta >= 0 and alpha > 0 and mu[0] < 0 and mu[-1] < 0,
            "unexpected diagonal or outer lag sign")
    mass = sum(max(0, v) * (Q(1, 2) if i in (0, 2*n) else 1) for i, v in enumerate(mu))
    pairs = [max(0, min(mu[n-j], mu[n+j])) for j in range(n+1)]
    neg = max(-mu[n], 0)
    X = sum(w for _, w in xlags)
    require(len(dict(xlags)) == len(xlags) and all(0 < w <= pairs[j] for j, w in xlags)
            and sum(6*j*w for j, w in xlags) <= Q(n*theta, 2)+neg,
            "source lag budget fails")
    tr = ((6*n-2)*2*mu[n] + 2*(mu[0]+mu[-1])
          + sum(12*(n-j)*(mu[n+j]+mu[n-j]) for j in range(1, n)))
    base_num = (2*n*tr - 12*n*n*number("g0Nat") - n*n*number("g2Nat")
                - 8*n*n*lam[0] - 12*n*n*sum(lam[1:-1]) - 8*alpha - 2*n*n*cut_cost)
    base = min(Q(base_num, 48*n**2) + (beta*h-alpha*h*h)/4 for h in (Q(0), h_hi))
    require(mass > 2*X, "nonpositive source denominator")
    floor = base/(mass-2*X)
    require(Q("0.3806362324168986") < floor < Q("0.3806362324168987"), "source endpoint")
    return n, mu, lam, alpha, theta, pair_weight, mass, pairs, neg, X, base, floor


def check_certificates(leaf, earlier):
    n, mu, lam, alpha, theta, pair_weight, mass, pairs, neg, X, base, floor = source_coefficients(leaf)
    old = previous.verify(earlier)
    require(old["leaves"][0]["h_lo_fr"] == 0 and old["leaves"][0]["h_hi_fr"] == Q(3, 8000),
            "the two source intervals do not match")
    require(min(row["cert_v4_exact_fr"] for row in old["leaves"][1:]) > TRIAL,
            "another interval needs a new proof")
    delta = Q(2, n)
    budget = 4*(mass-2*X)*(TRIAL-floor)
    require(0 < budget < (lam[1]-theta)/400, "terminal cell minorities not below 1/20")
    require(budget < pair_weight*(Q(1, 3)-Q(1, 10)), "ends may differ")
    require(Q(5, 3)*budget/(lam[0]-theta) < TIP_ALLOWANCE, "too much extension mass")

    left = (24-TIP_ALLOWANCE)/(3*n)
    right = Q("0.01603")
    high = Q("0.0172")

    def baseline(P, s):
        d = 2*s
        gain = d*(2-d)/(3*n*n)
        return ((base - mass*P + (alpha*gain+2*n*min(lam)*s)/4
                 + neg*s + pairs[1]*(2*P-6*s))/mass)

    def arc(P, lo, hi, extra=Q(0)):
        # Baseline is concave in s. Extra is a uniform normalized recovery.
        return min(baseline(P, lo), baseline(P, hi))+extra

    def ninth(P):
        # Integral of the unit tent over [8, 8+1/4] is 1/32.
        return pairs[9]/mass * (2*P-delta*(22*Q(33, 4)+2))/32

    lower_checks = [arc(TARGET, Q(0), left, ninth(TARGET)), arc(TARGET, left, CAP)]
    require(min(lower_checks) > Q(19, 10**11), "unrestricted floor failed")
    require(3*n*right + TIP_ALLOWANCE >= 24 + Q(13, 200) and
            3*n*high + TIP_ALLOWANCE < 26, "wrong parity band")
    x_min = Q(13, 1200)
    def p(x):
        return 4*x-6*x*x+Q(7, 3)*x**3
    first = pairs[1]/mass*delta*(min(p(x_min), p(Q(1)))-TIP_ALLOWANCE)
    inverse_checks = [arc(TRIAL, Q(0), left, ninth(TRIAL)), arc(TRIAL, right, high, first),
                      arc(TRIAL, high, CAP)]
    require(min(inverse_checks) > Q(46, 10**11), "central-overlap exclusion failed")
    require(n-Q(1, 2)-3*n*right == Q("475.455"), "mean-norm conversion")
    # All same-grid scalar lag recoveries without the transition-count theorem still
    # admit the binding witness value of s. This tests the need for extra information.
    s = TARGET/27
    scalar = baseline(TARGET, s) + sum(pairs[j]/mass * max(0, 2*TARGET-6*j*s)
                                       for j in range(2, n+1))
    require(scalar < 0 and baseline(TRIAL, Q("0.016")) < 0, "rejection control failed")
    print("Source endpoint agrees. The other 18 intervals exceed the trial peak.")
    print("Unrestricted lower bound:", "0.380636249", "(minimum normalized margin > 1.9e-10).")
    print("At peak <= 0.38063625:", left, "< S_0 <", right, "and squared mean norm > 475.455.")
    print("Both rejection controls passed.")


def check_sampling():
    """Integrate disagreement for step probabilities with both choices of tail parity."""
    cases = 0
    sharp = 0
    for row in product((Q(0), Q(1, 2), Q(1)), repeat=4):
        for tail in (Q(0), Q(1)):
            def f(i):
                return Q(0) if i < 0 else row[i] if i < len(row) else tail
            def at(k):
                return sum(f(i)*(1-f(i+k))+(1-f(i))*f(i+k) for i in range(-k,len(row)))
            knots = [at(k) for k in range(7)]
            def stats(t):
                k = int(t)
                D = knots[k]+(t-k)*(knots[k+1]-knots[k])
                area = first = 0
                for j in range(k+1):
                    h = min(1,t-j)
                    slope = knots[j+1]-knots[j]
                    seg = h*knots[j]+h*h*slope/2
                    area += seg
                    first += j*seg+h*h*knots[j]/2+h**3*slope/3
                return D, 2*area/t**2, 6*(t*area-first)/t**3
            # Fractional lengths and both extension parities test the kernel normalizations.
            for d in (Q(1, 2), Q(1), Q(4, 3), Q(2)):
                _, _, B = stats(d)
                parity = int(tail)
                q = parity+2*((B-parity)//2)
                require(q >= parity and q <= B < q+2, "wrong budget parity")
                for t in (d, d+Q(1, 3), d+1, d+2):
                    D,Fval,_ = stats(t)
                    m = D/t
                    k = parity+2*((m-parity)//2)
                    r = m-k
                    require(Fval >= m+r*(2-r)/2, "two-sample inequality")
                    if D > q*t:
                        length = (D-q*t)/2
                        need = q+2-2*(1-length/d)**3
                        require(length < d and B >= need, "inter-scale envelope")
                        if B == need and t>d:
                            sharp += 1
                    cases += 1
    require(cases == 2592 and sharp > 0, "lost sharp or sampling tests")
    print(f"Checked {cases} exact step-profile comparisons, including {sharp} sharp inter-scale cases.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("samar_leaf0", type=Path)
    parser.add_argument("samar_v4", type=Path)
    args = parser.parse_args()
    check_sampling()
    check_certificates(args.samar_leaf0, args.samar_v4.resolve())
