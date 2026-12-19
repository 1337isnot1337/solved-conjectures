# Scope, self-review and reproducibility

## Status on 11 December 2026

This is the two-factor case and general lower bounds for [Erdős and Graham, p. 77](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=73). The original question is for all fixed $k\ge2$. The two constants are determined for $k=2$. For larger fixed $k$ the general lower bounds leave a gap to the known upper bound. This package is listed as a partial result.

The following is a self-review. There was no independent review. The [temporary owner exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies to this publication. The research record includes the [general bounds](https://github.com/1337isnot1337/solved-conjectures/commit/05f54cad4d7331038cefbe18a2902c5880defeea) and the [two-factor argument](https://github.com/1337isnot1337/solved-conjectures/commit/22557f9bd337f655bbadf9bf82ef507975cf55c1). The [source review](SOURCES.md) includes a correction to the initial comparison with earlier lower bounds after finding Jacob Branch's drafts.

## Two-factor audit

1. **Carry orientation.** In subtraction from $T=n+m$, the strict inequality $`a\bmod p^j>T\bmod p^j`$ supplies one unit. A strict comparison of truncated words survives all following digits. Ties are discarded. The one forced 1 opposite a target zero in the last $w$ binary positions gives the comparisons above it.
2. **Direction of the two recursions.** The carry law generates physical digits from the right. The Fourier calculation reads balanced frequency labels from their least significant end, paired with physical digits from the left. The direct transform test evaluates the probabilities by suffix arithmetic, including the two choices of a boundary carry and a nonzero phase. The normalization $p^{-N/2}$ makes squared amplitudes a probability law.
3. **Conditional entropy.** The predictor may use future target digits because the full target is conditioned on. Its inputs exclude the current and future frequency labels. Summing the latter uses orthogonality before averaging the target suffix. The error from replacing the right boundary by its stationary law is a summable geometric sequence. The interval computation bounds the interpolated matrix operator, and (E6) supplies the error to the true operator including all 16 iterations.
4. **Compression.** The frequencies retained are those of the square root of the density. The information bound applies to every low-frequency prefix, which is needed to count close differences after squaring. The spare digits make the representations unique, including in the integrals with one score inserted. The cell margin in the score is independent of the length of the large scale block, once the shorter word size has been fixed.
5. **Possible resonances.** The proof does not assume rational independence of three reciprocal logarithms. It integrates along an integral direction on the orbit closure. At most three nonconstant odd-base frequencies enter any one error estimate. The loss here is essential. The exponent 0.333 is strictly less than $1/3$ and exceeds $`0.2992+0.0328=0.332`$. At low frequencies the extra consecutive multiples give a separate geometric-sum estimate.
6. **Ordering of limits.** Fix the desired deficit and the sizes of the outer unused ranges. Fix the prime cutoff, then the approximation tolerances and short word sizes. At fixed large scale-block length, average first over targets and block indices as $X$ tends to infinity. Only then let that block length increase in the bad-block estimate. The argument permits an arbitrarily small limiting exceptional proportion for each fixed deficit. It makes no quantitative exceptional-set estimate at the sharp coefficient.
7. **Nested choices.** The errors in (T5) are bounded by absolute values independently of the starting multiple in a parent. Conditional expectations are therefore valid after earlier choices. Orthogonality is used for centered martingale increments, with no independence assumption across different blocks of the same target. Each prime is counted on disjoint positions. The last interval is large enough for the remaining primes, with a bound uniform in its position.
8. **Average.** The pointwise upper bound gives uniform boundedness after division by $\log_2 x$ on $n\le x$, so convergence in probability here suffices for the mean. A lower bound for the normalized sum alone would not give the typical conclusion.

## General lower bounds

The comparison of moments is used only within a single base at a time. Nonnegative covariances give the variance lower bound and the two outer gaps in an ordered four-point correlation suffice for summability. The resulting gain of order $\sqrt L$ per block dominates the $O(\log L)$ cost of restoring digit margins. Adding the target fraction to the score in (1) removes the target dependence from the mean for the unchosen prime. Replacing the typical digit sum by the worst-case bound loses one argument in the coefficient. For growing primes the proof accounts separately for high valuations and counts the extra units on overlapping levels only after subtracting the first unit.

## Verification record

Run from the root of the repository with assertions enabled.

```sh
python3 -m pip install --only-binary=:all: python-flint==0.9.0
python3 -I -B results/erdos-400-factorial-excess/two-factors/verify.py
python3 -I -B results/erdos-400-factorial-excess/check.py
```

The certificate uses [FLINT ball arithmetic](https://flintlib.org/doc/issues.html). Strict comparisons use enclosures. The numerical choice of the code weights is outside the trusted calculation. Every row is checked for positivity and normalized by its actual sum. The verifier uses all 2,187 ternary rows and all 625 quinary rows, 32 interpolation nodes per base and every length-12 binary mask. At 240 bits, Python 3.12 and 3.14 gave the same reported enclosures. The direct transform tests covered 2,708 amplitudes. The general checks use only integer and rational arithmetic. See [the source and check record](SOURCES.md) for the numerical margins and counts.
