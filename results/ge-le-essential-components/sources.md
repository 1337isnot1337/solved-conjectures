# Sources and scope

## The polynomial question

Zhenchao Ge and Thái Hoàng Lê, [*Essential components in vector spaces over finite fields*](https://doi.org/10.2140/moscow.2021.10.149), Moscow Journal of Combinatorics and Number Theory 10 (2021), no. 2, 149–165. References to page numbers below use [the authors' manuscript](https://home.olemiss.edu/~leth/papers/essential_components.pdf). The publisher record confirms the title, authors, issue and pagination.

* [Page 2](https://home.olemiss.edu/~leth/papers/essential_components.pdf#page=2) defines $G_n$ by degree less than $n$. The required increase concerns the lower limit of $|A_n+H_n|/p^n$. The authors separately discuss how a sum from outside $G_n$ can end up in $G_n$.
* [Page 16](https://home.olemiss.edu/~leth/papers/essential_components.pdf#page=16) asks about products of powers of $t$ and $t+1$ over the two-element field. The [negative answer](polynomial.md) includes every such product and works also if the exponents must be positive, or zero is added to the set.
* [Theorem 5](https://home.olemiss.edu/~leth/papers/essential_components.pdf#page=3) excludes sets with counting function smaller than $n^{1+\epsilon}$ infinitely often for each $\epsilon>0$. The displayed example in their Problem has $n(n+1)/2$ elements in $G_n$ with nonnegative exponents, by unique factorization. Thus the earlier size criterion does not decide it. The proof here uses its multiplicative structure.
* The authors' earlier [*On theorems of Wirsing and Sanders*](https://home.olemiss.edu/~leth/papers/Wirsing-Sanders3.pdf) treats finite expansion by special coordinate sets. Here the shift family contains all products of prescribed generators, and the same infinite witness works for every finite list of generators.

## The explicitness question

Imre Z. Ruzsa, [*Essential Components*](https://doi.org/10.1112/plms/s3-54.1.38), Proc. London Math. Soc. (3) 54 (1987), 38–56, already established the existence and the obstruction at the limiting exponent. See also [Ruzsa's discussion of deterministic constructions and computational cost](https://www.numdam.org/article/AST_1987__147-148__173_0.pdf#page=2). The pure existence result is prior work.

[Ge and Lê, pages 2–3](https://home.olemiss.edu/~leth/papers/essential_components.pdf#page=2) identify a gap for deterministic integer constructions. They also give probabilistic examples in prime-field vector spaces at each fixed exponent above one, and an explicit cubic construction. Their [Section 5](https://home.olemiss.edu/~leth/papers/essential_components.pdf#page=14) explains why a small finite list at each dimension does not by itself control the size of an infinite union. The [integer](deterministic.md) and [vector](vector.md) constructions here place finite lists at controlled heights, with a bounded number of them sufficient at each cutoff. They use polynomial time in the bit length of the integer cutoff or in the vector-space dimension, for fixed parameters.

The finite ingredients belong to the literature on small bias, codes and expansion. See [Jalan and Moshkovitz, Sections 1.4–1.5](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.24) and the references there. The proofs include the elementary list constructions and all parameter estimates. The arguments need only a one-sided gap, with multiplicities permitted.

## Two different Erdős questions

[Erdős #38](https://www.erdosproblems.com/38) asks for a nonbasis with a positive density gain from just one translate at every cutoff. This existence question has an earlier solution. See the [25 April 2026 manuscript, Theorem 1](https://github.com/spicylemonade/erdos-38/blob/bcb7d915ebdde042e443760d1b26c1f9fdb24a45/38.pdf) and the [discussion](https://www.erdosproblems.com/forum/thread/38) for its origin with gebyjaff and GPT-5.5 Pro, the edited PDF by Liam Price, and Thomas Bloom's separate probabilistic sketch. The manuscript gives a sixth-power logarithmic count and a gain involving an exponentially small term. The [single-shift consequence](deterministic.md#a-single-shift-suffices) here gives order $\alpha(1-\alpha)$ together with deterministic enumeration at every fixed exponent above one. We do not count #38 as a new resolution.

[Erdős #1146](https://www.erdosproblems.com/1146) concerns the particular integers $2^i3^j$. See [Ruzsa, *Erdős and the integers*, page 147](https://doi.org/10.1006/jnth.1999.2395) and the [discussion of the zero convention](https://www.erdosproblems.com/forum/thread/1146). Neither the polynomial obstruction nor the freely chosen integer shifts give an answer for this specific set. Follow [the separate issue](https://github.com/1337isnot1337/solved-conjectures/issues/73).

## Bounded prior-resolution check, 11 December 2026

The searches used combinations of the authors' names, DOI, the article title, *thin essential components*, *polynomial semigroup*, *essential component*, *deterministic*, *Wirsing*, *Ruzsa*, *single shift*, *Schnirelmann* and the relevant Erdős numbers. They included the lists of [Ge](https://sites.google.com/site/zhenchaoge/) and [Lê](https://home.olemiss.edu/~leth/), publisher metadata, Crossref, OpenAlex and Semantic Scholar records, arXiv and indexed preprints. Both permanent branches and tracker history were checked. The related integer thread and its digit-change theorem have a different target.

The check also covered DataCite deposits including Zenodo, figshare, ResearchGate and Valency Hub, Hexagon, Palomar, the Omega tracker, Principia Math, the Justin Sun Prize register, the OpenAI index, Mathlib, formal-conjectures, open-math-agents, other public Lean repositories and Lee Marshall's releases. Additional checks used the Erdős pages and forums for 37, 38 and 1146, available problem reports, mathdiscoveries, graph-theory-AI, the open-problem catalogue, count-ex-machina, Wikipedia, indexed AI preprints and social results. Many of these checks were by title, file path, abstract or tracker metadata. The Ulam report for 38 returned 404. Some citation and GitHub searches were rate limited or empty. The journal link supplied metadata rather than accessible full text.

I found no earlier solution of the polynomial Problem or matching efficient construction in this search. The search cannot certify priority.
