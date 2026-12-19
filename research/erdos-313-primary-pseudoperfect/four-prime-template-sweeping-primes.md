# Finite-field obstructions to repeating width-four templates

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This is a prime-output obstruction complementary to the [integrality survivor bound](four-prime-nested-local-contraction.md), not a result on all extensions or a resolution of #313.

A template (d,h,c) maps seed t to W=t times the four candidate factors. For a prime ell not dividing dhc, the template and all its candidates reduce to polynomials over F_ell. In particular, W(0)=0 and the four candidates at 0 are d,h/d,c/h,1/c, all nonzero. For t≠0 mod ell, at least one candidate vanishes mod ell exactly when W(t)=0 mod ell. For a genuine extension at t≥ell, a vanishing candidate is impossible: all new prime factors must exceed t, since their reciprocals are positive and their sum is strictly less than 1/t.

Call ell a sweeping prime of a template if the directed graph of W over F_ell has no nonzero cycle. Then every start not divisible by ell and at least ell fails to generate new primes within the maximum depth to zero. For a finite library and arbitrary switches, make a graph with one labeled edge per template and residue. A positive-length path staying off zero is locally permissible at ell, and such a path can be continued infinitely if and only if it can reach a nonzero directed cycle. In particular, if the nonzero graph is acyclic and t≥ell is not divisible by ell, the longest path to zero is an unconditional upper bound on attempts at continuous genuine prime steps from t. For several good primes, the same cycle criterion holds on the product graph, requiring a common template label in every coordinate at each step. Coordinates starting at zero impose no restriction. This is an exact local test for any specified finite set of good primes; it does not make passing the test sufficient for prime values.

## Two examples

The two [locally admissible non-prefix examples](four-prime-single-quadratic-nested-chain.md) and nearby templates illustrate the distinction:
- A=(3,53,1347), which gives four primes at the non-PPN seed 14, has sweeping prime ell=13 with maximum depth 3. The actual trajectory from t=14 has residues 1,10,0, so it cannot repeat this template for a second prime-producing step.
- B=(5,569,25), which gives four primes at the non-PPN seed 36, has sweeping prime ell=7 with depth 2. Its trajectory from 36 has residues 1,5,0, so it also fails on the second step.

In fact 7 sweeps the whole two-template library A,B with maximum depth 4, even though their p-adic gap contraction tests need not share a prime. Their successor arrays at residues 0 through 6 are respectively

    A: 0, 4, 0, 4, 0, 3, 3
    B: 0, 5, 0, 0, 0, 0, 0.

The potential [0,4,1,2,1,3,3] strictly decreases along every edge out of a nonzero vertex. Thus any seed t≥7 allowing four genuine successive steps from this library must be divisible by 7 initially, even if the template can change each time.

## Exact sweep enumeration

For each of four templates, the pairs (ell,maximum depth) at primes ell≤10,000 not dividing dhc were:
- (3,53,1347): (2,1), (7,3), (13,3), (23,4), (71,7), (131,12), (373,14), (491,19), (839,27), (2137,75).
- (5,569,25): (2,1), (7,2), (2617,124).
- (1,1,1): (2,1), (3,1), (7,1).
- (5,49,1): (2,1), (3,1), (31,6), (463,34), (619,34), (1217,33).

For reproducibility, this is an integer-arithmetic enumeration by reverse reachability:

~~~python
from math import isqrt
from collections import deque

def sweep(ell, d, h, c):
    a,b,f = [pow(k, -1, ell) for k in (d,h,c)]
    pred = [[] for t in range(ell)]
    for t in range(ell):
        D = t*(t+d) % ell
        V = D*(D+h)*a % ell
        Z = V*(V+c)*b % ell
        W = Z*(Z+1)*f % ell
        pred[W].append(t)
    depth = [-1]*ell
    depth[0] = 0
    todo = deque([0])
    while todo:
        W = todo.popleft()
        for t in pred[W]:
            if depth[t] < 0:
                depth[t] = depth[W]+1
                todo.append(t)
    return max(depth) if min(depth) == 0 else None

for d,h,c in [(3,53,1347), (5,569,25), (1,1,1), (5,49,1)]:
    found = []
    for ell in range(2,10001):
        if d*h*c % ell == 0 or any(ell % j == 0 for j in range(2,isqrt(ell)+1)):
            continue
        k = sweep(ell,d,h,c)
        if k is not None:
            found.append((ell,k))
    print((d,h,c),found)
~~~

An unbounded set of sweeping primes for a fixed template would not by itself prove no integer orbit, since each such prime not in the seed would need to enter as an actual prime at a later step, possibly before the seed exceeds it. A sufficient quantitative strengthening would be arbitrarily many sweeping primes whose depths and simultaneous size bounds force more prime admissions than there are available candidate slots. No such bound, and no full exclusion for all integer starts, is claimed here.
