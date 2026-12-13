# Source and prior work

## Exact question

Imre Z. Ruzsa, [*Solving a linear equation in a set of integers II*](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7248.pdf#page=6), Acta Arithmetica **72** (1995), 385–397, [DOI](https://doi.org/10.4064/aa-72-4-385-397). On p. 390, displays (2.7) and (2.8) define the supremum over all moduli $m\gt1$ of the fraction of residue classes that can be chosen with no solution of

```math
 a_1x_1+\cdots+a_t x_t\equiv b\pmod m.
```

Problem 2.8 asks when that supremum is a maximum. The congruence there forbids all solutions. Ruzsa separately discusses the distinct-variable convention. In his general noninvariant setting $b$ and the coefficient sum do not vanish simultaneously.

We determine the supremum and give an attaining modulus for the coefficients $`(1,1,-k)`$ and $b=0$, for every positive integer $k$. In particular, none of the noninvariant members of this family shares the nonattainment behavior of $x=2y$ in the source. For arbitrary coefficients and constant term see the [separate analytic criterion](criterion.md). The even cases are the substance of the result. The parity construction for odd $k$ is immediate and is included for completeness.

## Results checked for overlap

* [Tomasz Schoen (2000)](https://matwbn.icm.edu.pl/ksiazki/aa/aa93/aa9325.pdf) distinguishes Ruzsa's extremal densities and treats other problems from the paper. [Schoen (2012)](https://doi.org/10.1007/s10474-012-0202-y) addresses distinct variables and small extremal densities for noninvariant equations.
* [L. G. Lucht (2003)](https://ac.inf.elte.hu/Vol_022_2003/doi/253_22.pdf) compares upper asymptotic density and maximum finite interval proportions for $ax+by=cz$ under hypotheses on the coefficients. [Hancock and Treglown](https://web.mat.bham.ac.uk/A.Treglown/solutionfreeFINISHED.pdf) consider finite intervals, in particular $px+qy=z$. A periodic set avoiding the congruence gives an integer construction, but an extremal subset of an interval need not survive reduction modulo its length.
* [Candela and Sisask](https://arxiv.org/abs/1109.2934) study limits along primes. [Candela, González-Sánchez and Grynkiewicz](https://arxiv.org/abs/1909.07967) study $m$-sum-free sets for the equation in this note over a prime field. [Hegarty and Ognissanti, v1](https://arxiv.org/pdf/2611.41617v1#page=2) work on symmetric intervals and use a prime limit in their modular comparison (1.3). A [December 2026 deposit on sumsets of dilates and stability](https://doi.org/10.5281/zenodo.24731715) also concerns the interval and continuous questions. Here the small prime factors of a composite modulus can be essential. For instance, when $k=10$ and the prime modulus exceeds $10$, the Cauchy–Davenport bound gives at most $(p+1)/3$ residues, whereas the all-modulus optimum has density $57/125$.
* [Bajnok and Matzke](https://arxiv.org/abs/1809.01767) and the compact-group literature on $`(k,\ell)`$-sum-free sets use independent summands on each side. Requiring the same element $z$ in each of $k$ summands gives a different exclusion. The distinction matters for noninvertible dilations.

## Search record

The [claim and progress reports](https://github.com/1337isnot1337/solved-conjectures/issues/1621) began on 11 December 2026. I checked the journal source and the related work above. The initial and 12 December repeat screens included the following.

* Title, DOI, author, problem number, equation variants such as $x+y=mz$, and phrases including *solution-free congruences*, *cyclic groups*, *modular density*, *periodic constructions*, *residue classes*, *k-sum-free*, *m-sum-free*, *maximum density* and *supremum*. I checked the [forward citation records](https://api.opencitations.net/index/v2/citations/doi:10.4064/aa-72-4-385-397) for Ruzsa II, with 33 entries in both pulls, and looked up titles and available abstracts. I also checked citations to the prime-field work, arXiv, Crossref, zbMATH, DataCite including Zenodo, figshare, ResearchGate and the Valency Hub prefix, and web results.
* GitHub searches and inventories covered both branches here, issues and PRs including closed work, the coordination thread, personal proof repositories, the Omega tracker including the dev problem records, Principia, Lee Marshall's results and releases, Formal Conjectures, Mathlib, Open Math Agents and Justin Sun Prize entries. [Ruzsa's 1989 Problem 2.8](https://github.com/1337isnot1337/solved-conjectures/issues/1559) is about representation functions. [The Klotz question](https://github.com/1337isnot1337/solved-conjectures/issues/1564) involves logarithmic density in the positive integers. Ben Green's problem 16 in Formal Conjectures refers to Ruzsa I and an invariant four-variable equation with distinct inputs.
* I also checked the available lists and searches from the [venue guide](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md), including Hexagon, Palomar, OpenAI's manuscript list, mathdiscoveries, the graph-theory and open-problem catalogues, count-ex-machina, forum and preprint indexes. The branch comparison on 12 December used main `68cd93d75` and research `c6646cfe2`. I found no earlier determination of this family over all moduli and no broader theorem settling the same statement.
* This is a bounded search. Some citation records lacked abstracts. OpenAlex rate-limited the forward query and Semantic Scholar did not resolve the DOI lookup. Two large GitHub tree responses were truncated, so I also searched issues, PRs and the local Omega problem records. The generic Erdős site search endpoint failed. This is a journal question without an Erdős problem number. Informal posts, recent material and unindexed manuscripts may be missed.

## Theorems used

The main inputs are Kneser's addition theorem, the Kemperman–Scherk inequality and Kemperman's structure theorem. See Vsevolod Lev, [*Critical pairs in abelian groups and Kemperman's structure theorem*](https://arxiv.org/pdf/math/0508179), Theorems A, B and C. The last projection argument uses the elementary pair types in that source. These results are used with attribution. No independent contribution is claimed for them.
