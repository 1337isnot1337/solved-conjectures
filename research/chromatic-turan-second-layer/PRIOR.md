# Source, scope and earlier work

## What is being answered

[Yinfen Zhu and Huiqiu Lin, arXiv:2605.14627v1, page 3](https://arxiv.org/pdf/2605.14627v1#page=3) ask for the graph $`G(r,s)`$ of order $`n`$ with largest adjacency spectral radius under $`\omega(G)\le r`$ and $`\chi(G)\ge s`$. The question occurs immediately before their Theorem 1.4. See also the [journal record](https://doi.org/10.1016/j.disc.2026.115414). We use the preprint for page and theorem numbers.

The ordinary spectral Turán theorem covers $`s\le r`$. Lin, Ning and Wu treated $`(2,3)`$, and Li and Peng established the case $`s=r+1`$. Zhu and Lin's Theorem 1.4 treats $`(2,4)`$, identifying a blow-up of the Grötzsch graph for sufficiently large orders. They credit [Ren, Wang, Wang and Yang](https://arxiv.org/abs/2404.07486) for the corresponding edge characterization.

Here we give an explicit unique graph for all fixed $`s=r+k`$, $`k\ge2`$, $`r\ge\lceil4k/3\rceil`$, at all sufficiently large orders. This includes the entire remaining range at $`s=r+2`$. The theorem also gives the exact edge number and proves simultaneous extremality for the described graph. A separate finite procedure determines the eventual list of spectral winners for every fixed $`r,s`$. A finite procedure need not give a convenient closed formula, and the proof gives no small uniform threshold.

## The edge problem and the method

- [Mykhaylo Tyomkyn and Andrew Uzzell, *Strong Turán Stability*, arXiv:1409.8665v1](https://arxiv.org/pdf/1409.8665v1) and [published article](https://doi.org/10.37236/4717). We use the preprint numbering. Theorem 1.4 gives the earlier Simonovits structure result for edges. Corollary 3.10 gives the abundance of twins in saturated graphs at the density used here. Section 4 defines the linear charge $`\Lambda_r`$ used here as $`L`$ with a distinguished clique. Theorem 4.3 gives the linear loss for edges. Remark 4.6 explicitly records the existence of an algorithm for the exact edge maximum and credits Simonovits for $`r=2`$. Theorem 4.8 gives the answer up to bounded error for $`s=r+2`$, and Lemma 4.12 constructs a three-part witness of charge two. We claim no priority for any of these.
- The [2013 MathOverflow question](https://mathoverflow.net/questions/145451) motivates the edge problem. The distinction here is the exact constant and rounding, the larger range of color requirements and the characterization for spectral radius. We do not count the already answered asymptotic question as a new resolution.
- The proof uses the classical Mycielski construction, symmetrization, the Motzkin–Straus inequality and elementary Perron theory. The [finite reductions](FINITE.md) give a direct quantitative argument for the needed twin bound and a realization of admissible costs. The effective comparison at the end of the [structure theorem](STRUCTURE.md) uses the standard quantifier elimination theorem for real closed fields. No test over finitely many orders is used to infer a large-order assertion.

## The leading loss and the further parameter range

The [extension](PATHS.md) gives the exact range of equality in Tyomkyn and Uzzell’s Lemma 4.11 and a general realization by rooted subtrees. Their Theorem 4.8 treats two additional colors up to bounded error. Their Lemma 4.12 supplies an example on three parts. The additional comparison here treats a four-part path and determines the exact constant and the spectral classification also when $`4k\le3r`$ and $`2r\lt3k`$. A follow-up search for the charge parameter, the authors, the clique and chromatic restrictions and later work citing *Strong Turán stability* found no earlier proof of this range.

## Nearby spectral statements

The [reduction principle for nonpartite spectral problems](https://arxiv.org/abs/2607.00561) addresses the chromatic requirement $`r+1`$ with variable forbidden graph. The [counterexample of Wu and Lu](https://arxiv.org/abs/2609.37208) concerns the Fang–Lin question for that different regime. The [cycle problem under chromatic constraints](https://arxiv.org/abs/2612.08777) fixes the number of edges and forbids a cycle. These results do not decide the adjacency problem here with fixed order, a forbidden clique and at least two additional colors.

## Bounded priority check, 11 December 2026

The search combined the preprint identifiers, journal DOI, author names, theorem labels and variants of *chromatic Turán*, *clique-free*, *spectral extremal*, *twin classes*, *pentagon join* and *chromatic number at least r+k*. The records examined included the following.

- The primary papers, later arXiv titles and abstracts, author and bibliographic results, MathOverflow, DataCite including Zenodo, figshare and ResearchGate, Hexagon and Palomar.
- The repository catalogues and research paths on both permanent branches, issue and PR searches, the Omega Institute tracker and its dev problem tree, Principia's Lean and TeX collection, Lee Marshall's releases, Formal Conjectures, mathlib, personal proof repositories, Open Math Agents and Justin Sun Prize submissions.
- The OpenAI manuscript index, graph problem and AI result catalogues and the related Erdős #1011 records. [The six-color study](https://github.com/1337isnot1337/solved-conjectures/issues/1344) concerns the triangle-free **edge** maximum, outside the explicit family here.

No prior determination of this explicit family or general spectral procedure was identified in those searches. Some searches were at title, path or index level.

## Citation check at publication

On 11 December a second search of [Semantic Scholar by arXiv identifier](https://api.semanticscholar.org/graph/v1/paper/arXiv:2605.14627/citations?fields=title,year) and [by journal DOI](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/j.disc.2026.115414/citations?fields=title,year) found the same single citing paper. [Wu and Lu, Theorem 1.1](https://arxiv.org/abs/2609.37208) separate spectral and edge extremizers with the join of a vertex and the Mycielskian of a triangle as the forbidden graph. Their citation of Zhu and Lin concerns the earlier triangle-free case. Their forbidden graph and chromatic requirement differ from the ones here. [Wang and Shu](https://arxiv.org/abs/2612.08777) fix the number of edges and forbid cycles. Neither result supplies the spectral classification here.

The [OpenAlex record](https://openalex.org/W7161232064) reported a citation. Repeated requests for that citing record were rate limited, so its identity could not be confirmed directly on OpenAlex. The repeat search of the records above, including both repository branches, the named authors, the article identifiers and the related Turán problems, found no prior resolution of the stated target. This remains a bounded priority search.
