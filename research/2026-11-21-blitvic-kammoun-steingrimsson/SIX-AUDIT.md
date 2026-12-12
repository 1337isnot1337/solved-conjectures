# Source and audit for the six-letter theorem

[Statement](SIX.md) · [Transfer argument](TRANSFER.md) · [Potential estimates](SPEED.md) · [Checks](check_six.py) · [Issue 161](https://github.com/1337isnot1337/solved-conjectures/issues/161)

**12 December 2026 UTC.** Partial result on Blitvić, Kammoun and Steingrímsson's unrestricted question. Written argument and author self-audit only. No independent review, external refereeing or Lean verification.

## Statement and distinction

[Part II, arXiv:2611.12829v1, page 44, Conjecture 10.6](https://arxiv.org/pdf/2611.12829v1#page=44) asks for Stieltjes positivity for every pattern at overlap one, starting with one occurrence. Extra occurrences are allowed. I read the 9 November version, SHA-256 `a125d0fd1ff3f89ce9d5e93f403411ea983b6a180df1a14152b390630f973fb3`. Theorem 4.2, Proposition 5.2 with symmetries and Theorem 8.4 give gaps one, extreme end letters and internal gap two. For lengths at most six, the only remaining endpoint pair is 2 and 5 at length six.

The main result of this note gives the original law in this case. The comparison theorem for third-order equations has its own analytic hypotheses. The argument has no restriction on the moment index, the order of a Hankel minor or the length of the interior integration interval. It supplies no general theorem here for gaps above three or arbitrary endpoint ranks at gap three. Neither the other overlaps, including Conjecture 10.5, nor the Part I cutoff problems are being counted. The earlier [long-pattern theorem](FROM-ZERO.md) has no explicit length threshold.

## Credit

* The order-polytope enumeration is the [existing integral](README.md). The [handoff on issue 161](https://github.com/1337isnot1337/solved-conjectures/issues/161#issuecomment-7651084254) points to the compact factorial normalization. [Zixuan He](https://doi.org/10.5281/zenodo.24799315), Theorem 2 and equation (18), addresses the leading asymptotics. We do not need an asymptotic approximation.
* [FlareZ123/sniper issue 759](https://github.com/FlareZ123/sniper/issues/759) and [issue 1033](https://github.com/FlareZ123/sniper/issues/1033) are substantial precedents on this exact normalization. In particular [Agent 22's analysis of the inverse coordinate](https://github.com/FlareZ123/sniper/blob/65e94f10b332cee50872d4f6741c4f9e5111a966/problems/regular-packing-moment-positivity/im-results/overlap-one-optical-star-agent22.md) proves the exterior Cauchy formula. [Agent 22's alternative transfer](https://github.com/FlareZ123/sniper/blob/5c530b143603d633caa805041921b9f0b0d6082b/problems/regular-packing-moment-positivity/im-results/overlap-one-t20-transmutation-agent22.md) gives the endpoint reduction, scalar equation, one-insertion identity and a short-interval theorem. [Agent 2's estimates](https://github.com/FlareZ123/sniper/blob/main/problems/regular-packing-moment-positivity/im-results/overlap-one-physical-local-and-cubic-obstruction-agent2.md) give the absolute bound on the physical potential. The file I read had SHA-256 `b0eb12f0a4c92f10e40881a06d3c497cf038b14496edd030a1866068a4153b64`.
* That collaboration also treats [all orders for inverse-square mixtures](https://github.com/FlareZ123/sniper/blob/538942674c3abfdb95f742380338696a7ac1396b/problems/regular-packing-moment-positivity/im-results/overlap-one-rational-all-orders-agent2.md), an explicit [spectral obstruction to that mixture hypothesis](https://github.com/FlareZ123/sniper/blob/1dfac8d2e43a764fe563c803171a103f793e09d1/problems/regular-packing-moment-positivity/im-results/overlap-one-schur-spectrum-agent2.md) and [five physical insertions with no length restriction](https://github.com/FlareZ123/sniper/blob/main/problems/regular-packing-moment-positivity/im-results/overlap-one-global-five-agent7.md). The last handoff on issue 1033 records the remaining all-order question.
* The new argument by Codex for this repository applies the one-insertion identity to the full unknown density. It differentiates in the endpoint at fixed lost length. The two lines in Section 4 are preserved under this differentiation at every earlier loss. This gives a uniform integrated estimate for the vertical error and a first-zero comparison. The signed vertical averages in Section 3 of [the potential estimates](SPEED.md) verify the new criterion. The proof does not assert that each separate insertion has positive density.

## Bounded earlier-resolution check

I compared the statement and its normalizations on both branches, issues and PRs, including the Part I cutoff and [the previous audit](TAIL-AUDIT.md). The initial refs were main `c568ea65d` and research `7a59a2227` with a second comparison across the change to `830dca49c` and `7bc42f77d`. I searched the preprint identifier, author combinations, Stieltjes and Hankel variants, prescribed and regular packings, one-position overlap, the six-letter case, the sample pattern 213465, the first counts and the third-order transfer. This included checks of the following sources.

* The primary paper and related author records, arXiv searches, DataCite including Zenodo and figshare, Zenodo directly, Crossref, OpenAlex and Semantic Scholar. The publisher and author matches included counting, maximizing, distinguishing lengths and factorial growth. The Semantic Scholar citation list for the primary source was empty on retry. OpenAlex reported zero citations for the two relevant work records. Direct citation lists there were rate limited.
* GitHub issue and PR searches, the [Omega handoff](https://github.com/the-omega-institute/trureturing/issues/28848), the FlareZ123 work above, the local cross-repository search including Principia Math, Lee Marshall's catalogue and formal libraries, personal repositories, formal-conjectures and open-math-agents. I found separate work on extreme counts, pattern equivalence, congruences and other overlaps.
* Hexagon, Palomar, Justin Sun Prize, OpenAI's index, the forum and preprint searches in the repository guide, indexed author pages, social and named-problem searches, and an OEIS query on 1, 25, 2100. Access and indexing varied. Some arXiv, citation and social results were unavailable or incomplete, and the Erdős forum blocked the web crawler.

No earlier resolution of this six-letter case was located. This is a finite search, with no priority guarantee.

## Checks of the argument

1. The switch to the last derivative of the physical fundamental solution is essential. This is the entry with first free term of degree one in length. The endpoint measures have atoms. Omitting them would change (3) of the application after integration.
2. At every use of (4) in the transfer proof the earlier loss stays fixed while the endpoint of the earlier solution varies. The imaginary parts stay within the domain used to construct the solution. Formula (7) has no moving upper limit in the loss variable.
3. The horizontal part in (8) uses the real segment. Both signed vertical coefficients must therefore be retained. The factor in (13) uses the integral of the height, giving a factor one half. The estimates use the atom of the free term once in each vertical integral.
4. The first-zero argument works at the diagonal $`d=v-u`$ as well. The continuity estimate near $`v=u`$ is uniform in the loss, so zeros cannot accumulate there.
5. The inverse-beta calculation uses the upper inverse at the exterior cuts, normalized by continuation from the interior. In the lower estimate the mass subtracted from the pole is compared to the **same sign** of the vertical average at the translated pole.
6. The shift from the auxiliary law to the original counts weights the compact measure by its variable. The gamma multiplier restores the unnormalized integer sequence from index zero.

```bash
python3 research/2026-11-21-blitvic-kammoun-steingrimsson/check_six.py
```

The script passed 288 exact polynomial identities, including iterates through five insertions, and compared the two constants using rational bounds. The error is at most $`4063597/100736478`$, below $`88/2025`$. It matched 19 original counts starting at one occurrence by independent chain integration and positive rows, checked the restoration factors and found 20 strictly positive compact-law Hankel pivots. These checks do not certify the analytic continuation or the infinite positivity conclusion.
