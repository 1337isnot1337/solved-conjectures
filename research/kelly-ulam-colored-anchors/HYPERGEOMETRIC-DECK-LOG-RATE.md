# Kelly–Ulam: exact hypergeometric reduction removes the small-sample restriction

**2026-12-18, #1643. Family-specific research.** In the [universal-clique selector](MARKER-CLIQUE-EDGE-WINDOW.md), use consecutive port loads and the all-orders choice of t. Write K=binom(t,2), S=floor(binom(t,t/2)/(t/2+1)). Uniformly for t⁵≤r≤S,

    log(D_r/binom(n,r)) = −(K/2) log r + O(t² log t).

In particular whenever log₂ r/t→β>0 in the exact range, the limit of the left side divided by t³ is −β log 2/4, now including β=1 at r=S. This improves the [previous cubic-log rate](EXPONENTIAL-DELETION-LOG-RATE.md), which required β<1/2. It concerns this particular family, not the optimum over graph pairs or ordinary Kelly–Ulam.

## Exact hypergeometric identity for the port-only part

Set A=m+t−1, a_i=m+i−1 and M=∑a_i=tA−K. Let F_d be the no-port-omission deficit contribution from d deletions among the M port leaves, with no other deletions. From the earlier determinant formula and reflection argument, it is the sum of det[binom(a_i,y_j)] over increasing, nonnegative endpoints y with ∑y_i=M−d. The terms are nonnegative. Endpoints with y_t>A contribute zero. Substituting x_j=A−y_j gives strictly decreasing x between 0 and A with sum v=d+K, and the falling-polynomial Vandermonde factorization gives

    det[binom(a_i,y_j)] = κ Δ(x) ∏_j binom(A,x_j),
    κ = (∏_i a_i!)/(A!)^t,
    Δ(x)=∏_(i<j)(x_i−x_j).

Indeed each reciprocal factorial 1/(a_i−y_j)! is (x_j)_(t−i)/x_j!, with zero at negative arguments. Multiplying by the remaining factorials yields the displayed identity. Let X count group sizes in a uniform v-subset of t equal groups of size A. Then

    F_d/binom(M,d) = κ (tA)_K/(d+K)_K · E[Δ(X) 1_(X strictly decreasing)].

Here (·)_K is a falling factorial, and the prefactor follows from exact cancellation of the two binomial coefficients. In particular there is no replacement approximation and no error of order d²/m. Factoring powers of A and tA from the relevant falling factorials gives log κ=−K log A+O(t³/A) and log(tA)_K=K log(tA)+O(K²/(tA)). Thus the prefactor has logarithm K log t−K log d+O(K²/d+t³/A).

## Uniform estimate of the expectation

For r as stated and r/2≤d≤r, set μ=v/t. Then μ→∞, v/(tA)=o(1), log A=O(t), and log d=O(t). These follow from m∼n/t, n=Θ(2^t t^(3/2)), and S=O(2^t/t^(3/2)).

For an upper bound, all coordinates lie within √d·t² of μ except with probability at most 2t exp(−Ω(t⁴)), using [Hoeffding's inequality for sampling without replacement](https://doi.org/10.1080/01621459.1963.10500830) on each group indicator. On this high-probability event Δ in the decreasing chamber is at most (2√d·t²)^K. On its complement it is at most (d+K)^K=exp(O(t³)), so that complement contributes negligibly.

For a lower bound, put g=floor(√d/t²), which tends to infinity uniformly. Choose x by starting all entries at floor(μ), adding (t+1−2i)g to entry i, and adding one to each of the first v mod t entries. The resulting vector has the right sum, valid entries between 0 and A, and gaps at least g. Every coordinate differs from μ by O(√d/t). Its probability is at least exp(−O(t²)). To see this, apply Stirling to the probability ∏binom(A,x_i)/binom(tA,v). The total log-factorial error is O(t log(tA))=O(t²). Writing H(p)=−p log p−(1−p)log(1−p), the remaining difference is A∑H(x_i/A)−tA H(μ/A). Its first-order terms sum to zero; the second-order loss is O(∑(x_i−μ)²/μ)=O(1), since throughout the expansion interval p is comparable to μ/A=o(1). This one vector contributes at least g^K exp(−O(t²)). Combining the bounds yields

    log(F_d/binom(M,d)) = −(K/2) log d + O(t² log t)

uniformly. The same proof works with r starting at t⁵/2 when needed to compare r−1.

## Restore all ordinary deletions

The exact no-port convolution is ∑_c binom(B,c) F_(r−c), with B=b−t+q and M+B=n−t. Thus after normalization it equals binom(n−t,r)/binom(n,r) times the expectation of F_d/binom(M,d), where d is the number of selected port leaves in an r-subset conditioned on not selecting a port vertex. The binomial ratio tends to one, since rt/n=O(1/t²). The probability d<r/2 is bounded by 2^r (B/(n−t))^ceil(r/2)=exp(−Ω(r log t)): label the r draw positions and union bound over those occupied by nonport vertices, using sampling without replacement. On this tail use 0≤F_d/binom(M,d)≤1, valid because the numerator is a deficit for a subdeck of that size. For the rest of the expectation log d differs from log r by at most log 2, and the tail is negligible compared with exp(−O(t³)). This proves the estimate for the no-port term.

The one-port term normalized by binom(n,r) is at most t r/(n−r+1) times the no-port term at r−1, by the [star-column bound](STAR-COLUMN-OVERLAP-BOUND.md#2-eliminate-the-starred-column-by-an-ordinary-column-sum). This prefactor is bounded throughout, and the same log estimate holds at r−1. All remaining buckets have zero deficit. The upper and lower bounds therefore hold for D_r.

## Attribution and audit

The binomial determinant factorization follows from the classical [Gessel–Zeilberger reflection framework](https://doi.org/10.1090/S0002-9939-1992-1092920-8), related to [Gessel–Viennot](https://doi.org/10.1016/0001-8708(85)90121-5). The earlier one-deletion parity mechanism is due to [Ivanov](https://arxiv.org/abs/2608.11930v1) in a separate extremal problem. Targeted primary-source checks did not establish a prior identical family-specific estimate or an accepted resolution of ordinary Kelly–Ulam. Self-audit checked the sample-size K shift in the hypergeometric law, the exact normalization ratio, and the support of the lower-bound vector. No priority claim, independent review, formal verification or main publication.
