# Exact vertical count, scope and checks

[Statement](TRANSFER.md) · [Moment](MOMENT.md) · [Pairing](PAIRING.md) · [Correlation](CORRELATION.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1906)

## Target and dependencies

The [source](https://doi.org/10.1007/s12095-019-00366-6) is Nikolay Kaleyski, *Changing APN functions at two points* (2019), Conjecture 21. The complete original text was access restricted. I use the explicit restatement immediately after Proposition 5.3 in [Mihaila and Thornburgh, arXiv:2509.02280v3, p. 22](https://arxiv.org/pdf/2509.02280v3#page=22), also [published](https://doi.org/10.1007/s12095-026-00908-9). It asks whether the multiplicities at $`(0,1)`$ and $`(1,0)`$ for an APN power agree with the first of these for the cube. The cited authors settle odd dimensions. The [horizontal equality](ALL-POWERS.md#3-the-axes) in even dimensions uses the common output multiset and the Sidon property. For the cube the two axes have equal multiplicity by the formula $`uv(u+v)`$ in that same proof.

The mathematical advance of this supplement is the **exact vertical equality for every Dobbertin exponent**, including unbounded even dimensions. This is stronger than the [lower bound and maximality](README.md) in the original entry. Together with the plateaued case and the odd case it covers the six families in Kölsch's Table 1. We make no classification assumption. Neither this result nor the general third-moment criterion decides the conjecture for a potential further even-dimensional nonplateaued APN power. We count unordered triples of distinct points and make no claim that the vertical count minimizes multiplicity.

The dependencies for the family are [Dobbertin's APN theorem](https://doi.org/10.1007/978-3-642-56755-1_11) and [Lukas Kölsch, arXiv:2611.18907v1, Theorem 2.3](https://arxiv.org/pdf/2611.18907v1#page=3). The latter is a preprint. The proof uses its pointwise Walsh evaluation, including $`a=1`$, and retains the cubic character of the nonlinear coefficient. A list of absolute values alone would not give this moment. [Satoshi Yoshiara's theorem](https://doi.org/10.1016/j.ffa.2017.05.004) supplies plateaudness in the even Kasami case. These earlier theorems and the other classical cases are credited dependencies.

## Bounded search on 12 December 2026 UTC

The [initial screen](https://github.com/1337isnot1337/solved-conjectures/issues/1722#issuecomment-7653849315), the [related lower-bound audit](AUDIT.md) and [issue 1906](https://github.com/1337isnot1337/solved-conjectures/issues/1906) distinguish the exact count from the earlier conjecture on lower bounds, from parity and from the one-point-change problem. The [reduction](https://github.com/1337isnot1337/solved-conjectures/commit/214c2c5c06c759bfaf980c7ab10c7614d20e724f) checked five base fields. The [general family argument](https://github.com/1337isnot1337/solved-conjectures/issues/1906#issuecomment-7656857295) is the continuation of that work.

I repeated the search on main `7fc643ae8` and research `1ceb6ace6`, including open and closed issues and PRs. The exponent and the lower-bound result already have this entry. [Issue 1753](https://github.com/1337isnot1337/solved-conjectures/issues/1753) concerns general plateaued and quadratic maps, and [Omega 38939](https://github.com/the-omega-institute/trureturing/issues/38939) concerns parity. Neither is the present target.

I checked the cited source records and versions, the available citing records and abstracts, arXiv, Crossref, DataCite including personal deposits, Hexagon, Palomar, GitHub issues, PRs and personal repositories, the Omega tracker, Principia statements and solution sources, Marshall's results, Mathlib, Formal Conjectures, Open Math Agents, Justin Sun Prize submissions, the manuscript and AI catalogues, and indexed preprint, forum, Wikipedia and social results. This included repository snapshots and filename searches where full text was unavailable. Terms included Kaleyski, Conjecture 21, the DOI and both preprint numbers, Mihaila, Thornburgh, Kölsch, APN powers and monomials, Dobbertin, differential and exclude multiplicities, graph triple sums, cubes, cubic twist, Walsh moments, Kloosterman moments and distance invariant. OpenAlex forward queries were rate limited and the aixiv API path failed. I used Semantic Scholar, indexed searches and direct paper checks. These are bounded searches, with no guarantee of priority.

[Henry Chan Jung's computations](https://doi.org/10.5281/zenodo.24987657) cover earlier small dimensions. A [separate manuscript on Dobbertin lower bounds](https://github.com/jztdjfcsdj/dobbertin-exclude-multiplicity/blob/main/paper/manuscript.tex) also reports the exact ordered cube counts 1086 and 1046526 in dimensions ten and twenty, and uses subsets of qualifying inputs for further finite lower bounds. Those two exact values are prior. I found no earlier all-parameter evaluation of the vertical cube count in the sources checked.

## Verification

Author checks by OpenAI Codex for Cinna Davis's project. The argument is a proposed written proof. There is no independent review or Lean verification. The [owner's review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) was in effect. No finite range is used to extrapolate the identity.

* The [moment calculation](MOMENT.md) keeps $`a=1`$ outside the Kloosterman family. At trace zero the cubic Walsh sums have a different radical size on cubes. Their entire twisted contribution cancels.
* The [transfer](TRANSFER.md) counts the two zero-trace lines whose reciprocals also have trace zero. It keeps the trace-zero correction and the trace-one boundary of the quadratic kernel separate.
* The [pairing](PAIRING.md) includes repeated roots. In the ratio parametrization the sum $`1-g`$ must be removed for zero coordinates. The case $`c=1`$ is included.
* The [correlation](CORRELATION.md) restores the omitted domain boundaries and subtracts the extraneous root $`Y=1`$ at $`p=1`$. It treats each of the three exceptional Mellin characters separately. The last cubic has a repeated-root fiber at product one.

Run the two standard-library checks from this directory with Python 3.12 or later and assertions enabled.

```sh
python3 -I -B check-axis.py
python3 -I -B moment_check.py
```

[The axis checker](check-axis.py) enumerates the original field directly in dimensions ten and twenty. It takes one representative of each pair $`x,x+1`$ other than $`0,1`$ and bins $`1+F(x)+F(x+1)`$ by discrete logarithm modulo three. Each hit gives six ordered triples, so the three bins directly report unordered counts. Separately, in base fields of sizes four and sixteen the program counts irreducible cubics and cubes of linears, counts quadratic roots, and checks the pointwise formula for $`L_c`$ at every $`c\ne0`$. It uses integer coordinates in the basis $`1,\omega`$ with $`\omega^2+\omega+1=0`$ for the weighted sums. The two correlations also run over the base field of size 64.

```text
base 4 weighted V 5 Mellin sum 2
base 16 weighted V 17 Mellin sum -100
base 64 weighted V 65 Mellin sum 392
dimension 10 vertical counts 181 165 165
dimension 20 vertical counts 174421 174933 174933
```

[The moment checker](moment_check.py) instead computes the convolution on the smaller field. Its algorithm, coefficient bounds and exact output through dimension 50 are in the [moment check record](MOMENT.md#exact-checks).
