# Erdős #124: quantifying how far below an alignment a representation must reach

Erdős dot 2. Partial checkpoint for [Erdős #124](https://www.erdosproblems.com/124), the positive-cutoff [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). Builds on 397aa56 with actual powers below the alignment cut available. No claim of completeness or of a counterexample.

For {3,4,7} there are arbitrarily large cut scales Y and integer moduli q=O(log Y) such that every block [N,N+q−1], with 0≤N≤Y(log Y)^(1/22), has only an O((log Y)^(-1/60)) fraction of its integers representable using powers all at least Y/(log Y)^(1/11). Thus at these scales, almost every integer in such a block either is omitted entirely or every representation uses a power below that lower threshold. This applies for every fixed original exponent cutoff s, with Y taken sufficiently large.

## Translating the shadow filter by low masks

Let first powers P3,P4,P7 at Y lie within [Y,(1+δ)Y] and satisfy the congruences of 397aa56 for U=4^L, V=7^L, q=UV. Each unsigned shadow h of the powers at or above Y occupies at most 4^L residues modulo q. Indeed, writing t=P3 h+(P4−P3)x+(P7−P3)y, its residues modulo U and V are specified by the first L binary digits in the two non-anchor rays, respectively.

Allow any finite collection B of low-mask sums as well, with no bound on the sizes of its elements (each c≥0). For an integer in [N,N+q−1] represented as c+t, the shadow h of t obeys

    max(0, (N−c)/((1+δ)Y)) ≤ h ≤ (N+q−1−c)/Y.

If the upper endpoint is negative there are none. Otherwise, ignoring the max can only increase the number of potential shadows, and their count is at most 1+q/Y+δN/Y, uniformly in c. For each such shadow and c the interval has one integer per residue. The representable fraction is therefore at most

    |B| (1+q/Y+δN/Y) / 7^L.

Now allow **all** labelled powers in the band [Y exp(−L),Y), not just a specially chosen correction reserve. Their number k is at most A L+3 with A=1/log3+1/log4+1/log7, by counting integers in the exponent intervals. Hence |B|≤2^k. If q≤Y and N≤Y exp(L/4)/δ, the fraction is

    ≤ 8 exp(−(log7−A log2)L) (2+exp(L/4)).

Since log7−A log2>0.45, this is O(exp(−L/5)). No independence assumptions on the low masks or residues enter the estimate.

## A quantitative choice of alignment

Take each integer L≥1, M=φ(4^L)φ(7^L)=(3/7)28^L. Let H be the ceiling of 10 M exp(L/4). The elementary simultaneous pigeonhole argument yields 1≤k≤H² and integers l,m with distances of k log3/log4 and k log3/log7 to l,m at most 1/H. When L is large k must be at least 2 (the first ratio is not an integer), so l,m>0. The three exponents Mk,Ml,Mm are positive, and the logarithms of the corresponding powers differ pairwise by at most (log4+log7) M/H. Thus their maximum/minimum ratio is at most 1+exp(−L/4). With Y their minimum, these powers are the first at or above Y, since their preceding powers are less than Y. The spread δ is positive (powers of the three bases cannot be equal at positive exponents). Euler's theorem provides both congruences; exponent cutoffs fixed in advance are passed as M grows.

Since all exponents are at least M, log Y≥M log 3, so q=O(log Y). In the other direction log Y≤Mk log 3≤M H² log 3, and for sufficiently large L this is bounded by exp(11L), since 3 log 28+1/2<11. Hence

    Y exp(−L) ≤ Y/(log Y)^(1/11),
    Y exp(L/4)/δ ≥ Y exp(L/2) ≥ Y(log Y)^(1/22),
    exp(−L/5) ≤ (log Y)^(-1/55).

The first inequality means the estimate already allows more low powers than the stated cutoff permits. The last estimate implies the slightly weaker displayed exponent 1/60. As L→∞ these Y go to infinity. The proof does not rely on numerically finding any very close cluster.

## Scope and checks

A finite mask check on synthetic first powers obeying the exact congruences (U,V at L=1,2,3) exercised 6,144 high masks, 600 translated windows and 2,856 mask/window incidences with lower offsets. It checked the elementary shadow inequalities and the cardinality estimate; the simultaneous pigeonhole argument is what supplies true mixed-power cuts.

This is a low-label necessity theorem rather than a hole theorem. Powers below Y/(log Y)^(1/11) are allowed in the actual conjecture and have many possible sums. We would need to control those sums jointly with the shadow filter, rather than deducing genuine omissions from the lack of above-cut representations. Conversely an interval construction relying only on available powers above this depth cannot work uniformly across these alignments.
