# Kelly–Ulam: ordinary smaller-deck overlap, consolidated checkpoint

**2026-12-18, #1643. Research only.** The ordinary Kelly–Ulam conjecture asks whether the full ordinary vertex-deleted multiset determines every finite simple graph on at least three vertices. No proof or counterexample to that statement is claimed here. The results quantify *proper* overlap for an explicit family of connected nonisomorphic graphs. The family is not shown to maximize overlap.

## Current theorem stack

For all sufficiently large parent orders n choose t≡0 mod 4 at most log₂ n−(3/2)log₂ log₂ n by downward rounding, and use the [universal-clique parity selector](MARKER-CLIQUE-EDGE-WINDOW.md). Put K=binom(t,2), S=floor(binom(t,t/2)/(t/2+1)) and let D_r count unmatched r-deletion occurrences in either ordinary deck.

1. The ordinary one-deletion deficit is exactly b+m+q for bare order b, smallest load m and marker padding q. Its first two asymptotic terms are n/log₂ n and (3/2)n log₂ log₂ n/(log₂ n)². Parity-based near-full one-deletion overlap is prior to this campaign and due to [Ivanov](https://arxiv.org/abs/2608.11930v1) for a separate extremal conjecture.
2. The [exact determinant and marker factor](MARKER-CLIQUE-EDGE-WINDOW.md#3-exact-overlap-with-the-marker-clique) give all ordinary overlap counts through r≤S, not just leaf deletions. A single surviving exchange path between complementary supports distinguishes the two parity assignments. The [star-column inequality](STAR-COLUMN-OVERLAP-BOUND.md#2-eliminate-the-starred-column-by-an-ordinary-column-sum) bounds the one-omitted-port contribution by t times the preceding no-port contribution.
3. For each fixed r the unmatched fraction is asymptotic to I_r/(log₂ n)^r, where I_r counts involutions. The [critical law](MARKER-CLIQUE-EDGE-WINDOW.md#4-the-right-and-left-sides-of-the-critical-window) at r=t²/4+s t^(4/3)+o(t^(4/3)) has the GOE Tracy–Widom factor F₁(−2^(4/3)s), using [Baik–Rains (3.20)](https://arxiv.org/pdf/math/9905084v4#page=16). Both signs of s are covered. At fixed supercritical r/t²→ρ>1/4, the [logarithmic correction](SUPERCRITICAL-DECK-LARGE-DEVIATION.md) at the normalization I_r/t^r has rate −H₀(ρ^(−1/2)−2) per deleted vertex, using the [Deuschel–Zeitouni lower tail](https://arxiv.org/abs/math/9803035).
4. The high-deletion estimate below closes the gap between the quadratic and exponential scales:

       log(D_r/binom(n,r)) = −(K/2) log(r/t²) + O(t²),    t²≤r≤S.

   This extends the [previous range](SHARPENED-HYPERGEOMETRIC-DECK-RATE.md) starting at t³. At r=S the leading log deficit is −(log 2)t³/4.

## Revised high-deletion audit: a pointwise entropy bound

Use A=m+t−1, M=tA−K, v=d+K, and μ=v/t. In the [exact hypergeometric factorization](HYPERGEOMETRIC-DECK-LOG-RATE.md#exact-hypergeometric-identity-for-the-port-only-part), X counts group sizes in a uniform v-subset of t equal groups of size A. The normalized port-leaf deficit F_d/binom(M,d) is a prefactor times E[Δ(X) 1_(X strictly decreasing)]. The prefactor has logarithm K log t−K log d+O(K²/d+t³/A). We prove the estimate for d≥t²/3 and d≤S, to include the no-port mixture with r≥t² and its use at r−1.

Write z_i=x_i−μ, u_i=|z_i|/√d for a possible group-count vector x. Stirling applied to the allocation probability gives

    log Pr(X=x) = −A∑_i D(x_i/A || μ/A) + O(t log(tA)),

where D is binary relative entropy. The equality follows by summing the binary entropy terms and using ∑x_i=v. It holds uniformly also at endpoints by the convention 0 log 0=0. Here log(tA)=O(t). The inequality a log(a/b)≥a−b on the failure part gives

    A D(x_i/A || μ/A) ≥ x_i log(x_i/μ)+μ−x_i
                      ≥ (x_i−μ)²/(2 max(x_i,μ)).

The last bound integrates the second derivative 1/x along the segment to μ, with the endpoint zero handled by continuity. Since d≥t²/3, μ=(d+K)/t=O(d/t) and √d=O(d/t); hence the right side is at least c t u_i²/(1+u_i) for an absolute c>0. Meanwhile every Vandermonde difference is bounded by √d(1+u_i)(1+u_j). Therefore the log of the contribution of any decreasing vector, after dividing by d^(K/2), is at most

    O(t²) + ∑_i [ (t−1)log(1+u_i) − c t u_i²/(1+u_i) ] = O(t²).

The scalar supremum is finite because the negative term is linear at infinity. There are at most (v+1)^t=exp(O(t²)) vectors in the entire range. This gives log expectation at most (K/2)log d+O(t²) without a small exponential-tilt requirement.

For the lower bound take integer gap g=max(1,floor(√d/t)). Give coordinate i the value floor((v−gK)/t)+g(t−i), then allocate the remainder one each in the first positions. It has sum v, and gaps at least g(j−i) for i<j. All coordinates stay within O(√d) of μ and are bounded below by a fixed positive fraction of μ for large t. Indeed if g=1 the smallest is floor(d/t) and d≥t²/3; if g≥2, the downward offset is at most √d/2+1≤d/(2t)+1. The maximum is o(A) because v/(tA)=o(1). The same relative-entropy expression now has magnitude at most O(t²), by the quadratic upper bound about μ/A and comparability of every coordinate to μ. Thus this vector has probability exp(−O(t²)). Since g is comparable to √d/t, summing log gaps gives

    log Δ(x) ≥ K log g + ∑_(k=1)^(t−1)(t−k)log k
              ≥ (K/2)log d−O(t²)

by Stirling. The matching expectation bounds and the prefactor prove log(F_d/binom(M,d))=−(K/2)log(d/t²)+O(t²).

For the full no-port convolution, condition a uniform r-subset on omitting no port vertex. Its number d of port-leaf deletions falls below r/2 with probability exp(−Ω(r log t)), as in the [earlier hypergeometric tail argument](HYPERGEOMETRIC-DECK-LOG-RATE.md#restore-all-ordinary-deletions). This tail is negligible against exp(−O(t²(1+log(r/t²)))) for r≥t²; indeed x log t/(1+log x) grows uniformly for x=r/t²≥1. Elsewhere replacing d by r in the log estimate costs O(t²). The conditioning has probability tending to one, and the one-port contribution is at most tr/(n−r+1) times the normalized no-port contribution at r−1. Its retained interval still has d≥t²/3 for large t. All other buckets match. The claimed range and uniform error follow.

## Prior art, verification and publication status

For adjacent matters see [Groenland et al.](https://arxiv.org/abs/2103.13359) on smaller-deck reconstruction and [Dufresne et al.](https://arxiv.org/abs/2604.16567) on invariant-theoretic reconstruction. The determinant reflection is classical [Gessel–Zeilberger](https://doi.org/10.1090/S0002-9939-1992-1092920-8). The limiting laws and their underlying large-deviation rates are not priority claims. Current source checks did not establish an accepted ordinary Kelly–Ulam resolution or the same overlap profile in the literature; the separate existing full-proof claims are not adjudicated by this calculation.

Verified by direct written audit only, without independent review or formal verification. These notes are intermediate campaign work on a restricted construction, not a candidate full resolution or a catalogue publication. The open bottleneck remains to go from structured proper overlap to a proof or obstruction for general identical full decks. No main PR, check run or merge is represented by this checkpoint.
