# Kelly–Ulam: cubic-log deficit at exponentially many deletions

**2026-12-18, #1643. Family-specific research.** In the [universal-clique selector](MARKER-CLIQUE-EDGE-WINDOW.md), with the same consecutive loads and all-orders choice of t, let r satisfy log r/t→β log 2 for fixed 0<β<1/2. Then

    log(D_r/binom(n,r)) = −(β log 2 / 4 + o(1)) t³.

All logarithms in this note are natural unless a base is shown. The range is a growing family of ordinary smaller decks; the result is not an extremal upper bound on common decks, and does not resolve ordinary Kelly–Ulam. The proof estimates the existing exact formula far above its quadratic Tracy–Widom regime.

## 1. Consecutive starts reduce to a multinomial Vandermonde

Let A_(d,t) be the number of d-step coordinate-decrement words keeping the t initially consecutive loads strictly increasing, ignoring their nonnegative lower boundary. Equivalently it is the sum of f^λ over shapes with at most t rows. Put K=binom(t,2) and a_i=m+i−1. For an increasing endpoint vector y, put x_j=a_t−y_j, so x is strictly decreasing and has sum d+K. Every endpoint of a valid path has x_t≥0. The [reflection determinant](SMALLER-DECK-INVOLUTION-RATE.md#1-exact-contribution-when-every-port-survives) can be factored as

    det[1/(a_i−y_j)!] = det[(x_j)_(t−i)] / ∏x_j!
                      = Δ(x) / ∏x_j!,
    Δ(x)=∏_(i<j)(x_i−x_j).

The first identity uses zero reciprocal factorial at negative arguments; the second uses monic falling factorials of descending degrees. Conversely all nonnegative strictly decreasing x with sum d+K can be included in the sum, with determinant zero automatically for unreachable endpoints by reflection. Let X be multinomial with d+K trials and t equal probabilities. Then

    A_(d,t)/t^d = (d! t^K/(d+K)!) · E[Δ(X) 1_(X strictly decreasing)].

## 2. Estimate uniformly on d between r/2 and r

Here log d=βt log 2+o(t) uniformly. Thus the logarithm of the prefactor is −K log d+O(K log t+K²/d).

For an upper bound, on the event that all coordinates lie within √d·t² of their common mean, Δ on the decreasing chamber is at most (2√d·t²)^K. The complement has probability at most 2t exp(−Ω(t⁴)) by applying [Hoeffding's inequality](https://doi.org/10.1080/01621459.1963.10500830) to each coordinate. Its contribution is negligible even with the bound (d+K)^K=exp(O(t³)) on Δ.

For a lower bound, fix one strictly decreasing integer vector with sum d+K as follows. Take each coordinate initially floor((d+K)/t), add the offsets (t+1−2i)g with g=floor(√d/t²), and allocate the remaining units, one each, to the first coordinates. All entries are positive for large t and gaps are at least g. Every entry is within O(√d/t) of the mean. Stirling's bounds give this vector multinomial probability at least exp(−O(t log d)): in the logarithm, the deviation term is at most O(∑(x_i−μ)²/μ)=O(1), by Taylor expansion around μ=(d+K)/t, and factorial rounding costs O(t log d). Therefore its alone contribution to the expectation is at least g^K exp(−O(t log d)). Together the estimates give

    log(A_(d,t)/t^d) = −(K/2) log d + O(t² log t+t log d),

and hence equal the claimed cubic exponent uniformly in this interval.

## 3. Pass from walks to ordinary card multiplicities

Let B=b−t+q be the number of nonport vertices. The exact no-port convolution is now written, by the tableau expansion, as

    D_r^(0) = (1+o(1)) ∑_(c=0)^r binom(B,c) (m^(r−c)/(r−c)!) A_(r−c,t).

Indeed the omitted nonnegative boundary is unreachable since r≪m. Every falling-factor product differs from m^(r−c) by multiplicative exp(O(r(t+r)/m))=1+o(1), using β<1/2. This compares nonnegative terms and is not an additive approximation to a small probability.

Here B=Θ(2^t/√t) and m grows like n/t. Because r²/B=o(1), the binomial factors can be replaced by B^c/c! uniformly, and binom(n,r) by n^r/r!, each with relative error o(1). Put M=tm+B=n−t−K. The ratio (M/n)^r=1+o(1). Rewriting the normalized convolution therefore gives, up to 1+o(1), the average of A_(d,t)/t^d over d distributed as Binomial(r,tm/M). The probability that d<r/2 is at most 2^r(B/M)^(r/2)=exp(−Ω(r log t)), since B/M=O(1/t²). On that tail use the bound A_(d,t)≤t^d. Everywhere else section 2 gives the uniform cubic-log exponent, and the mass of that interval tends to one. This proves the result for D_r^(0).

For D_r^(1), apply the [star-column bound](STAR-COLUMN-OVERLAP-BOUND.md#2-eliminate-the-starred-column-by-an-ordinary-column-sum), which still holds for the marker clique. Thus D_r^(1)/binom(n,r) is at most the corresponding no-port ratio at r−1 times t r/(n−r+1), a bounded factor. The same exponent applies at r−1, and buckets with two or more missing ports have zero deficit. Finally r falls in the exact range since its exponential base is strictly smaller than two.

## Attribution and checks

The reflection framework is [Gessel–Zeilberger](https://doi.org/10.1090/S0002-9939-1992-1092920-8), with related binomial determinant methods in [Gessel–Viennot](https://doi.org/10.1016/0001-8708(85)90121-5). [Ivanov](https://arxiv.org/abs/2608.11930v1) supplies the earlier near-full one-card parity mechanism for a separate conjecture. Current checks did not establish a prior identical family-specific estimate or an accepted resolution of ordinary Kelly–Ulam. Self-audit checked the sign of the descending Vandermonde, the rare multinomial tail versus the cubic-log scale, and relative errors in the exponentially small deficit. No priority claim, independent review, formal verification, or promotion to main.
