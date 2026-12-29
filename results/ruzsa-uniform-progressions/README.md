# Ruzsa’s question on progressions in uniform sets

**Lean verified, 13 December 2026.** Ruzsa asked whether Fourier-uniform sets of small fixed density $`\alpha`$ can have fewer than $`\alpha^b N^2`$ four-term arithmetic progressions for **every fixed power** $`b`$. The answer is yes. The proof starts with a coloring that makes almost every color on a short progression distinct.

## The two theorems

* **Coloring.** For every fixed $`H\ge3`$, one can color $`[1,N]`$ with at most $`\exp(C_H\log N/\log\log N)`$ colors for large $`N`$ so that among the terms of any nonconstant progression of length $`H+1`$ in the interval, **at most one unordered pair** has equal colors. The property holds even when only a subset of the terms lies in the interval. This proves the symmetric coloring conjectures of [Deng, Tidor and Zhao](https://doi.org/10.1017/S0305004125000106) and gives a subpolynomial upper bound for [Erdős 160](https://www.erdosproblems.com/160). The precise growth rate in that problem remains open.
* **Density.** Fix $`k\ge4`$ and a finite nonempty family $`\mathcal A`$ of increasing integer $`k`$-tuples. For every sufficiently small fixed $`\alpha>0`$, there are sets in the cyclic groups of order $`N`$ of size $`\lceil\alpha N\rceil`$ with centered $`U^{k-2}`$ norm tending to zero. The limit superior of the largest pattern density in the family is at most $`\alpha^{c_{\mathcal A}\log\log(1/\alpha)}`$, for some $`c_{\mathcal A}>0`$. This settles [Ruzsa’s Problem 3.2](https://ecroot.math.gatech.edu/E2S-01-11.pdf) and rules out the lower bound in [Green’s Problem 13](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9).

## Four-term progression bounds

For [Erdős 160](https://www.erdosproblems.com/160), let $`h(N)`$ be the minimum palette giving every four-term nonconstant progression at least three colors. Ahraz Arifuddin and Cinna Davis's constructions give the written bound $`\log h(N)=O((\log N)^{13/14}\log\log N)`$ by [minimizing block energy over safe cuts](erdos-160/colouring.md). The [finite constructions](erdos-160/finite.md) give $`h(98)\le8`$ and $`h(N)\le3(N/4)^{\log_{21727}102}`$ for every positive integer $N$. The precise growth rate remains open.

**Quantitative refinement.** [Danil Pokulevskii’s 13 December research note](https://github.com/555tery/quandle-orbit-series/issues/135#issuecomment-7682550265) gives $`\log h(N)=O((\log N)^{3/4}(\log\log N)^{1/4})`$. His [Palomar record](https://data.palomar-registry.org/entries/PALOMAR-2026-12-18-000083-v1.json) credits the digit argument in [Section 2 of our coloring proof](coloring.md). The check is dated 14 December and registration 18 December. The [formal statement](https://github.com/555tery/palomar-formalization/blob/3bba89d23510420d35233921c1bc1a0ac5fd8077/erdos160-upper/Challenge.lean) concerns four terms. The last paragraph of the research note proposes the same improvement for every fixed span. It excludes two repeated unordered color pairs even on a subset of the progression and applies the density transfer above. Pokulevskii credits both the digit labels and the transfer to the Davis–Codex argument. He describes the broader statements as candidates awaiting independent review and formalization.

## Lean verification

The [Lean development](../../lean/Conjectures/RuzsaUniform.lean) proves `Conjectures.Ruzsa.coloring`, `Conjectures.Ruzsa.uniformProgressions` and `Conjectures.Ruzsa.ruzsa`. The [audit and reproduction command](audit.md#lean-verification) cover the full proof, including the sum over all nonzero Fourier frequencies. [Verification receipt](../../docs/verification/ruzsa-uniform-20261213/receipt.json).

## Where to start

1. The [coloring proof](coloring.md) assigns small sets of coordinates to the vertices of the Boolean lattice. Two comparable vertices far apart must differ on a coordinate chosen by one of them. Squared norms turn two equal-color pairs on a progression into just such an ordered comparison.
2. The [density proof](density.md) uses four choices of cuts to bound the possible steps, then chooses a polynomial coefficient at each cyclic order to obtain uniformity.
3. The [source comparison](sources.md) gives statement numbers, historical bounds and the limits of the literature search. The [audit](audit.md) describes the checks and their scope. Run `python3 -I -B check.py` here to reproduce the [finite examples](check.py).

The project’s [earlier sixth-power construction](proof.md) gives a different direct argument with a fixed exponent. We reuse its interpolation weights. That historical proof is separate from this Lean verification. The [four-term version](four-term.md), [original audit](review.md) and [original checker](verify.py) accompany it. Run `python3 -I -B verify.py` for those checks. See also the [research thread](https://github.com/1337isnot1337/solved-conjectures/issues/1360).

OpenAI Codex developed these arguments in Cinna Davis’s project, building on work of Mingyang Deng, Jonathan Tidor, Yufei Zhao, Ruizhe Shi and Yiqi Dong. Claude contributed the Lean coloring statement, selection lemma and digit argument. Codex integrated them, formalized the block construction and density and Fourier arguments, and revised the written proofs. There has been no independent mathematical review.

If you use this result, please credit its authors and the cited ingredients, and cite both [Cinna Davis’s site](https://itsdavis.com/) and the specific [coloring proof](coloring.md) or [density proof](density.md) you used. Where author context helps, link [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
