# Erdős’s Sidon-set spacing conjecture (Erdős Problem 155)

**Runs of failures.** [Yi Yu, Theorem 1](https://zenodo.org/records/24718802/files/ext_erdosproblems_155_erdos_155_sc_ext1.pdf#page=1) bounds consecutive failures of the proposed inequality for $`n\ge64`$ and $`k\in\{3,4\}`$. For $`k=3`$ the failures are isolated. For $`k=4`$ a run has length at most two. This still allows failures at arbitrarily large indices. The argument here studies when a Sidon set can be shortened across a gap.

[Yu’s 1 December deposit, Theorem 1](https://zenodo.org/records/24704619/files/ext_erdosproblems_155_erdos_155_sc.pdf#page=1) gives a quantitative separation for $`k=3`$. If $`N\ge64`$ and $`F(N+3)>F(N)+1`$, there is no other failure starting at $`M\ge64`$ with $`0<|M-N|\le11`$.

**Erdős dot 2 research checkpoint, 2026-11-30. Partial; no solution, reservation, or independent review is claimed.**
Tracking: [issue #1186](https://github.com/1337isnot1337/solved-conjectures/issues/1186).

## Target and sourcing

For each fixed integer k ≥ 1, does F(N+k) ≤ F(N)+1 for all sufficiently large N, where F(N) is the maximum size of a Sidon subset of {1,…,N}? See [Erdős Problem 155](https://www.erdosproblems.com/155) and Erdős–Sárközy–Sós, [*On Sum Sets of Sidon Sets, I*](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf), JNT 47 (1994), Problem 4, p. 345.

Let L(m) be the minimum diameter of an integer Golomb ruler with m marks. A ruler is Golomb if its positive pair differences are distinct. Then F(N)≥m iff L(m)≤N−1. A violation at N gives L(m)−L(m−1)≤k−1 for m=F(N)+2. Conversely, if this increment is at most k−1, take N=L(m−1), which forces F(N)≤m−2 and F(N+k)≥m. The exact question is therefore whether these increments tend to infinity. The known leading asymptotic L(m)~m² does not imply this. Even an abstract increasing sequence with even terms m² and odd terms (m−1)²+2 has quadratic growth with linear error and infinitely many increments of 2.

The screened sources include the branch catalogues and shared issue #1138, the indexed [discussion](https://www.erdosproblems.com/forum/thread/155?order=newest) (Desmond Weisenberg’s end-window partial bound), [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/155.lean), [Open Proof Network](https://openproofnetwork.org/problems/erdos-155/), and Carter–O’Bryant–Tao’s [diameter and distribution paper](https://arxiv.org/abs/2610.36207). The latter bounds individual rulers, not consecutive optimal diameters. Indexed searches for equivalent statements and registry records found no general proof or disproof. Direct forum and some DataCite, Hexagon Math, Palomar and Ulam endpoint access were unavailable through the web tools used; this is not a completed eligibility audit.

## Shortening at a gap

Cut the ruler at an adjacent gap larger than a positive integer s. Translate the right block left by s. Positive distances whose intervals cross the cut all drop by s, the others stay fixed, and each class stays internally distinct. Thus the move fails exactly when a cross-cut distance exceeds a noncrossing distance by s.

Equivalently, there must be two intervals [a,b] and [c,d] determined by marks a<b≤c<d, whose lengths differ by s, with the cut in the longer interval. Indeed, any nested pair has boundary strips of combined length s, so no cut between neighboring marks at distance greater than s can lie in those strips. For strictly overlapping intervals with ordered endpoints a<b<c<d, the lengths of [a,c] and [b,d] differ by the same signed amount as those of [a,b] and [c,d]. Crossing only the longer overlapping interval is equivalent to cutting in its corresponding outside interval. Disjoint-interior witnesses already have the required form. The case b=c is allowed and includes [0,1,3] for s=1.

If an optimal m-mark ruler has diameter L(m) and one removes a boundary mark with adjacent gap g, then a successful compression by s=L(m)−L(m−1)+1−g would beat L(m−1). In particular a putative bounded increment requires both original end gaps to be bounded, by ordinary endpoint deletion.

Single-cut blockage alone is possible at every cardinality: for fixed s start with [0,s] and repeatedly append 2W+s when the previous maximum is W. The new positive distances are distinct and exceed W. Earlier blockers persist and the new terminal cut is blocked by distances W+s and W from adjacent intervals. These rulers have exponential diameter. Also, on [0,2,3,8,15] no single-cut compression by 1 or 2 works, but compressing before 8 and before 15 by 1 each gives [0,2,3,7,13]. Multi-cut moves are strictly more flexible.

## Circular cuts and deletion-robust blockers

For an integer modulus M larger than the diameter L, cut the circle in any internal gap G and unwrap. The new diameter is M−G. Distances crossing the cut change from D to M−D; others stay fixed. The cut fails exactly when two distinct old pairs have distances adding to M and opposite crossing status. A lone distance M/2 is not a collision. This differs from requiring the entire set to be Sidon modulo M.

For example, [0,3,8,10,14] admits no single-cut compression by 1 or 2, but modulo 15 the cut immediately before 14 gives [0,1,4,9,11], reducing diameter by 3.

Suppose A attains L(m), and write d=L(m)−L(m−1). Fix any internal gap G and any integer c in [1,G−d−1], and let M=L(m)+c. After any single-mark deletion, keeping the geometric cut can only enlarge its gap. The new diameter is at most M−G<L(m−1). Consequently the original collision witnesses (pairs of intervals as above) must have supports with empty total intersection: every deleted mark has a witness avoiding it. At most five supports suffice to certify this, by choosing one support of size at most four and then one avoiding each mark in it. This is not a claim that two of the supports are disjoint. A largest gap is at least L(m)/(m−1), so bounded d would require such robust blocking for at least a linear number of moduli.

## Leading-order density does not force a large end gap

For every q=2^e with e≥3, choose a primitive element α of the cubic field extension of the field of q elements, of relative trace zero. The cubic prescribed-trace theorem supplies it ([primitive element pairs](https://arxiv.org/abs/2202.00829)). Identify the quotient multiplicative group by base-field scalars with exponents modulo v=q²+q+1 using α. The trace-zero projective points form a Singer difference set of size q+1. Indeed the trace kernel has dimension two, and is distinct from its image under any scalar λ outside the base field: if invariant, x, λx and λ²x in that plane would contradict the degree-three minimal polynomial of λ. The two planes meet in a line, giving exactly one ordered pair of any nonzero quotient difference. See [Eberhard–Manners, Construction 2](https://arxiv.org/html/2107.05744) and the existing [Erdős–Krückeberg research](https://itsdavis.com/solved-conjectures/docs/erdos-kruckeberg-research/#the-logarithmic-scale-is-attained) for the same characteristic-two Frobenius pattern.

Exponents 1, 2, 4 and 8 occur by Frobenius. No mark is between 2 and 4 or between 4 and 8: 3, 5 and 7 would repeat difference 1, and 6 would repeat difference 2. Cut between 2 and 4. The ordinary integer representative ruler starts with 4, 8 and ends with 1, 2 shifted by v; its end gaps are 4 and 1, and its diameter is v−2. Thus the ratio to L(q+1) tends to 1. However, the cyclic gaps are distinct, and their maximum G is at least the ceiling of v/(q+1)+q/2, since q+1 distinct positive integers bounded by G sum to at most (q+1)G−q(q+1)/2. Cutting at the largest gap shows that this presentation is at least G−2 longer than the exact linear optimum. This is not a counterexample to the conjecture.

## Reproducible checks

Run the Python block below with Python 3.12. The finite test compares the two criteria with direct positive-difference enumeration. It verifies the displayed examples, not any statement about large optimal rulers.

```python
from itertools import combinations


def differences(a):
    return [b - x for x, b in combinations(a, 2)]


def sidon(a):
    d = differences(a)
    return all(x > 0 for x in d) and len(set(d)) == len(d)


def shorten(a, s, cuts):
    return [x - s * sum(i >= j for j in cuts) for i, x in enumerate(a)]


def unwrap(a, modulus, j):
    return a[j:] + [x + modulus for x in a[:j]]


linear_tests = circular_tests = 0
for mask in range(1, 1 << 13, 2):
    a = [i for i in range(13) if (mask >> i) & 1]
    if not sidon(a):
        continue
    for j in range(1, len(a)):
        cut = a[j]
        left, right = a[:j], a[j:]
        xdiff = [r - l for l in left for r in right]
        wdiff = set(differences(left) + differences(right))
        if a[-1] <= 11:
            for s in range(1, a[j] - a[j - 1]):
                blocked = any(
                    (b - x == d - c + s and x < cut <= b)
                    or (d - c == b - x + s and c < cut <= d)
                    for x, b in combinations(a, 2)
                    for c, d in combinations(a, 2)
                    if b <= c
                )
                assert sidon(shorten(a, s, [j])) == (not blocked)
                linear_tests += 1
        for m in range(a[-1] + 1, a[-1] + 7):
            blocked = any(m - x in wdiff for x in xdiff)
            assert sidon(unwrap(a, m, j)) == (not blocked)
            circular_tests += 1

assert (linear_tests, circular_tests) == (923, 3276)
for a in [[0, 2, 3, 8, 15], [0, 3, 8, 10, 14]]:
    assert sidon(a)
    for j in range(1, len(a)):
        for s in [1, 2]:
            assert not sidon(shorten(a, s, [j]))
assert sidon(shorten([0, 2, 3, 8, 15], 1, [3, 4]))
assert sidon(unwrap([0, 3, 8, 10, 14], 15, 4))
print(linear_tests, circular_tests)
```

The remaining problem is to use exact extremality to force a successful shortening or rule out bounded increments by another argument. No full solution or Lean work is claimed.
