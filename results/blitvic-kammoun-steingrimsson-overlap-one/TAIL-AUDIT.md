# Source and scope audit for the overlap-one continuation

**12 December 2026.** This is an author-side check for [issue #161](https://github.com/1337isnot1337/solved-conjectures/issues/161#issuecomment-7649241629). No independent review or Lean verification is claimed. The [positive recurrence](ROWS.md), [contour estimate](CONTOUR.md) and [Hankel and tail results](TAIL.md) are partial. They use the same trunk integral as the earlier work here. All moments refer to the original integer counts.

## Exact target and distinctions

[Blitvić, Kammoun and Steingrímsson, Part II v1, p. 44, Conjecture 10.6](https://arxiv.org/pdf/2611.12829v1#page=44) asks for Stieltjes positivity of the sequence starting with one prescribed occurrence, for every permutation of length at least two at overlap one. Other occurrences are allowed. The two internal endpoints at gaps at least three are the focus here. The authors already give the adjacent and gap-two laws, and the rooted cases are covered. Their shifted-grid Conjecture 10.5 and their counterexamples at other overlaps concern different statements.

The [existing cutoff result](https://github.com/1337isnot1337/solved-conjectures/tree/8b9b4119de0c37e8c9ba796abcba3d46a1f369ea/results/blitvic-kammoun-steingrimsson-packing-cutoff) answers the question of an absolute distinguishing length in Part I. Maximizing the number of permutations at one length is also distinct from finding a single representing law over all lengths. [Omega issue 28848](https://github.com/the-omega-institute/trureturing/issues/28848) records no all-order correspondence. The previous [normalization checks](https://github.com/1337isnot1337/solved-conjectures/blob/6df811cf2db3066ff03a58d29b6738dd83edd4f7/research/2026-11-21-blitvic-kammoun-steingrimsson/MOMENT-EXPERIMENT-161.md) in this package are exploratory.

## External dependencies

* [Zixuan He, Prescribed permutation packings with one-position overlap, Theorem 2](https://doi.org/10.5281/zenodo.24799315) is used for its leading asymptotic at fixed endpoint ranks. I checked equation (7) in the December 3 file, SHA-256 `ef77f8970054fb36566e70d58f8490052318599c6166b71e978d3c7e7d63f5d7`. The [archived PDF](https://worldresearchstate.com/research/papers/WRS-P002432/v/1/paper.pdf#page=4) has the same SHA-256. Its $j$ is $n+1$ here, $K=d+1$, the factorial in the numerator is $\Gamma(dn+d+2)$, and its beta integral $I$ is $L(a!b!)^{1/c}$. Its positive constant and the extra factor $I$ are absorbed in $C_2$ in the contour argument. We need no rate for the relative error. [The related growth paper](https://doi.org/10.5281/zenodo.24799302) concerns the growth of periodic packings.
* The [Fekete–Schoenberg criterion](https://math.iisc.ac.in/~khare/teaching/Math341-notes.pdf) is used only for **strict** positivity of all contiguous minors up to the desired order. Nonnegative contiguous minors alone would not suffice.
* The gamma integration and the order-two statement are independent of the leading asymptotic. The sine factor in the moving-radius calculation comes from the two distinct endpoint values of the integrand. Dropping that term would incorrectly turn the approximate moments into exact ones.

## Limits and checks on the inference

1. The estimate on the negative axis uses the cyclic matrix and $|\theta|\le\pi$. The real-axis coefficient asymptotic alone would not provide it.
2. The contour identity is exact for each fixed radius. The radius giving the positive density grows with the integration variable. The error bound compares it separately to the exact radius for each moment.
3. In the linear order bound the lower bound on the quadratic form deteriorates exponentially in the degree. This is why a positive order fraction is chosen after the error exponent. There is no uniform conclusion for arbitrary degrees at a fixed starting index by that argument.
4. The tail proof requires the strict inequality in (1). At equality the estimated correction series need not converge, and for $p=2$ the uniform envelope for $g_j$ does not decay exponentially. The construction preserves moments at and above its cutoff only. In particular, no step supplies a backward extension to the original sequence.

Run the [finite checks](check_tail.py) with Python 3 from this directory.

```sh
python3 -I -O -B check_tail.py
```

The positive rows reproduced 2,112 original counts from the earlier [alternating recurrence](diagnostics.py) using integer arithmetic. Likelihood-ratio order, row sums and the ratio inequalities were checked in the same loop. Floating-point checks used 3,724 angular parameter pairs and 12 numerical derivatives for the moving-radius identity with a finite Taylor polynomial. Only these last checks use approximate arithmetic. The numerical results are consistency checks and do not prove eventual positivity.

## Search boundaries

I checked both branch catalogues and matching research paths at `8b9b4119d` and `85211daf8`, old and new GitHub claims, source versions, author and talk records, the original and companion preprints, Semantic Scholar citations by arXiv identifier, recent arXiv work, Crossref, DataCite including Zenodo, figshare, ResearchGate and Valency, the Omega tracker and problem records, Principia, Lee Marshall's releases, personal repositories, formal-conjectures, Mathlib and related registry searches, open-math-agents, the Justin Sun Prize, Palomar, Hexagon, aiXiv, MathDiscoveries and the OpenAI manuscript index. Terms included `2611.12829`, author and spelling variants, pattern packings, overlap one, Hankel and Stieltjes moments, log-convexity, and related production-matrix and moment results. The Semantic Scholar DOI lookup and a Crossref identifier lookup failed. OpenAlex rate limited the citation and keyword searches. I found no full proof or counterexample in this bounded search. It is not a priority certification for each intermediate result.

## Uniform result from the first occurrence

The [range theorem](FROM-ZERO.md) strengthens the tail theorem for large lengths. Its hypothesis is $p\ge C c^3\log^2(2c)$, for an unspecified absolute $C$, with $p=K-1-c$. Thus there is no numerical threshold here for a particular pair $(p,c)$. In the complementary range even an entire Stieltjes tail leaves a genuine question about the initial moments. The original conjecture remains open in this work.

* The new argument uses **fixed** outside anchors. The [bordered determinant](KERNEL.md) for that problem has a nonnegative spectrum on every finite mesh. This uses the classical total positivity argument via exterior powers, supplied in the proof. No claim of real zeros of the mixture over anchors is needed. For background see Allan Pinkus, *Totally Positive Matrices*, §5.2.
* The new argument does not use He's asymptotic, which has parameters fixed. Uniformity now comes from the ODE norm bounds, the comparison from below on the central interval and the tilt estimates. The angular decay, the gamma factor and the two separate radii in [the integral](UNIFORM.md) are all needed. In particular with $R=(cq)^c$ Fourier extraction contributes $c^{cn}G_n$, with a **positive** exponent, in (5).
* [Coefficient extraction](COEFFICIENTS.md) bounds the cost of testing a polynomial of any degree. The cutoff $\lceil\sqrt{pc}\rceil$ balances early off-diagonal loss against late moment error. The proof tests both shifts $s=0$ and $s=1$. It does not assemble a law by separately fitting two different sequences of moments.
* As a warning about more aggressive gamma cancellations, for $a=b=1,c=3$ the leading three-by-three Hankel determinant of $M_n/(2n+1)!$ is $-38875/254016$. The unmodified counts begin $1,25,2100,373500,114435000$. This is only a counterexample to that particular normalization.

In addition to the earlier replay run the [range checks](check_range.py).

```sh
python3 -I -O -B check_range.py
```

The replay checked 13,724 grid minors at gaps 3, 4, 5 and 7 with integer arithmetic, including 508 principal identities. It also compared 270 exact moment normalizations for monomial weights and found 270 positive rational Hankel pivots for the two shifts in those examples. Finally, 18 numerical checks used tilted weights for constant and nonconstant monomials to compare two angular mesh sizes and two evaluations of the minimum boundary exponent. The proof for all degrees and the asymptotic regime is analytic.

On the repeated screen the given branches were at `8b9b4119d` and `c7ad6b8a7`, with a further refresh to `bd250c241` on research. I checked the same primary statement, related Part I work, citations, current catalogue, issue and PR records and the earlier venue set. I also looked for the fixed-gap and sufficiently-long-pattern formulations and for the total positivity and Green kernel route. The classical spectral fact is used as a tool. I found no earlier answer for this range of the packing question. This is a bounded search, subject to the earlier limitations. The new results have author checks only.

## Publication check

The [original integral and alternating recurrence](https://github.com/1337isnot1337/solved-conjectures/blob/6df811cf2db3066ff03a58d29b6738dd83edd4f7/research/2026-11-21-blitvic-kammoun-steingrimsson/README.md) and the accompanying `diagnostics.py` precede this continuation. The landing page includes their integral and recurrence, and the replay uses that earlier implementation without changes. The previous normalization experiment remains on research.

The repeated catalogue screen on `8b9b4119d` found the Part I cutoff question and no existing result for the Part II moment question. See [the tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/161) for the latest checks. Under the [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) this is an author-checked written partial result without independent review.
