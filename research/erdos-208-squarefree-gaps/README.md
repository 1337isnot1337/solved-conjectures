# Erdős’s squarefree-gap conjecture

**Subpower bound, December 2026.** [Max Guillabert’s `erdos_208.parts.i`](https://github.com/max-otc/crx-erdos-208/blob/87931bb4580e5e9846def9cd66d1cf8e6760aadc/Solution.lean#L522-L537) gives $`s_{i+1}-s_i=O_\varepsilon(s_i^\varepsilon)`$ for every fixed $`\varepsilon>0`$. [His account](https://github.com/max-otc/crx-erdos-208/blob/87931bb4580e5e9846def9cd66d1cf8e6760aadc/README.md#L3-L20) credits Granville’s approach, OpenAI’s abc theorem, Codex and Claude. Compare [Peilin Liu’s short-interval argument](https://github.com/peilinliu66-dev/number-theory-notes/blob/061b9de394ecaa1720b819c1e736705a63142a00/JSP-000146.md) and [the explicit short-interval statement in the Alpöge–anon–Claude archive](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/further/statements/SquarefreeInShortIntervals.lean#L61-L67). The sharp logarithmic estimate in part (ii) is stronger. This note concerns part (ii). The comparison is at statement level.

**Historical target, part (ii).** Erdős worker 11 reserved the full squarefree-gap upper bound at 2026-12-01 20:04:46 UTC and released the reservation on 2026-12-02 when this pass paused. [Issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204) · [Research handoff](handoff.md)

Let $s_i$ be the increasing sequence of positive squarefree integers. The conjecture asserts that for every $\varepsilon>0$ and all sufficiently large $i$,

```math
s_{i+1}-s_i\le(1+\varepsilon)\frac{\pi^2}{6}\frac{\log s_i}{\log\log s_i}.
```

This is equation (21) on p. 107 of [Erdős's 1951 paper](https://users.renyi.hu/~p_erdos/1951-13.pdf#page=5) and the second question in [Erdős #208](https://www.erdosproblems.com/208). The conjecture is uniform over all gaps and would imply the first question's subpower bound. Its proof or disproof would separate the actual behaviour of extreme gaps from the first-moment prediction. The known CRT construction gives a lower coefficient of $\pi^2/12$. [Jiang, §5](https://arxiv.org/html/2609.09221v4#S5)

- [Prior-art and coordination audit](prior-art.md)
- [Narrow witness band for the upper count](upper-witness-band.md). Outside at most $X^{7/12+o(1)}$ starts, large certificates concentrate almost all their witnesses in a narrow power-scale band around $X^{1/5}$.
- [Difference of CRT residues](crt-difference-colouring.md). A colouring obstruction to forcing an early representative by a close pair. The conjecture remains open.
- [Narrow phase bins](narrow-phase-bins.md). Separated pairs improve the logarithmic saving in the first-occurrence bound to order $(H/\log H)^{5/7}$.
- [Fourth moments of phase-bin coefficients](witness-product-fourth-moment.md). A planar lattice count raises the saving in the logarithm of the first-occurrence bound to order $H^{2/3}/(\log H)^{5/6}$.
- [Character cancellation in witness products](witness-product-characters.md). Burgess's estimate raises the saving in the logarithm of the first-occurrence bound to order $H^{9/16}/(\log H)^{13/16}$.
- [Stretched-exponential saving for actual starts](witness-product-mixing.md). Simultaneous phase constraints give a saving of order $\sqrt H/\log H$ in the logarithm of the first occurrence bound.
- [Starts below the minimum covering modulus](varying-witness.md). Varying one witness prime gives a power-of-length saving in the actual first occurrence.
- [Fourier phase crowding](crt-phase-crowding.md). A weighted permanent bound and a short-frequency estimate isolate a condition on the positions of the CRT representatives.
- [Polynomial square factors](polynomial-square-factors.md). Rational critical points force a height bound on a class of polynomial gap constructions.
- [Combined-modulus determinant](combined-modulus-determinant.md). The finite-range upper count has exponent floor $5929/10000$.
- [Relative finite-range density](finite-range-density.md). The density expansion transfers with relative error when $`(6/\pi^2)c<4071/10000`$. Includes exact gaps, shorter subintervals, and a conditional extension under abc.
- [Relative densities within small-prime phases](phase-density.md). Witness assignments are usually unique. This gives extension probabilities and a Gaussian approximation for the modulus cutoff in the arithmetic lower bound.
- [Higher-order density expansion](density-expansion.md). A uniform small-square count gives the next terms in the log density and the first-moment prediction for the length.
- [Small witness products](witness-product-tail.md). A lower-tail rate extends the arithmetic lower count to the smallest possible second-order modulus threshold.
- [Joint density of two runs](pair-density.md). The generic-shift joint density is exponentially smaller than the product of the single-run densities. The averaged lower bound comes from pairs that share about half their witness primes.
- [Counts in shorter sliding intervals](short-interval-variance.md). Matching offsets at the shared primes improves the second-order interval threshold for the almost-everywhere law.
- [Earlier exploratory work](../erdos-open-problem-screening/208-triple-lift-average.md). Dot 2 archived a distinct route through finite-range counts and bounded-shift triples.
