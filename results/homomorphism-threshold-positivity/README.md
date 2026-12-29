# Gishboliner–Huang–Liu on positive homomorphism thresholds

Claude and Cinna Davis · 27 December 2026

The *homomorphism threshold* $`\delta_{\hom}(H)`$ is the smallest number with the following property. For every $`\alpha`$ above it there is one $`H`$-free graph to which all $`H`$-free graphs $`G`$ with minimum degree at least $`\alpha|G|`$ have a homomorphism.

**Question.** Gishboliner, Huang and Liu ([Problem 8.1](https://arxiv.org/pdf/2608.24623#page=28)) ask whether $`\delta_{\hom}(H)>0`$ for every graph $`H`$ with chromatic number at least 3.

**Answer.** Yes. The [proof](PROOF.md) also shows two more things.

- Let $`g`$ be the length of the shortest odd cycle in $`H`$, and let $`\ell\ge3`$ be odd. Dense graphs without odd cycles of length at most $`\ell`$ can avoid all bounded $`H`$-free images exactly if $`\ell\le g+2`$.
- The threshold stays positive if only graphs of VC-dimension at most 4 are considered.

**What was known.** The answer was known when $`\chi(H)\ge4`$ and for all $`H`$ that are not near-acyclic, since $`\delta_{\hom}(H)`$ is at least the [chromatic threshold](https://arxiv.org/abs/1108.1746). [Sankar](https://arxiv.org/abs/2206.07525) proved it for odd cycles. A theorem of [Bourneuf, Steiner, Thomassé and Wigderson](https://arxiv.org/abs/2609.25390) implies it when the shortest odd cycle of $`H`$ has length 3 or 5. The dense graphs in the proof are theirs and those of [Wang, Wang and Xu](https://arxiv.org/abs/2609.20237). The "only if" part of the first point is a theorem of [Gishboliner, Hurley and Wigderson](https://arxiv.org/abs/2502.20278). New is the template graph in Lemma 4, which works for every $`H`$.

**Bounded VC-dimension.** [Huang, Liu, Rong and Xu, Theorem 1.1](https://arxiv.org/pdf/2502.09576v1#page=3) already determine the interpolating thresholds for $`K_s`$-free inputs of bounded VC-dimension and $`K_t`$-free targets for $`t\ge s\ge3`$. The positivity assertion here treats arbitrary forbidden graphs of chromatic number at least three and imposes a fixed VC-dimension bound of four.

[Review](REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3360)

**Lean status:** full. All three theorems are [formalized in Lean](FORMALIZATION.md).

## How the proof works

A template is a graph $`T`$ without odd cycles shorter than $`g`$ such that every homomorphic image of $`T`$ contains $`H`$. To build one, take a hypergraph without short cycles in which every colouring of the vertices has an edge with all colours equal or all colours different. Put a copy of $`H`$ on every edge. A homomorphism is a colouring that gives adjacent vertices different colours, so some copy of $`H`$ is mapped injectively.

The known constructions turn a template into dense graphs $`G`$ without short odd cycles. If $`G`$ has a bounded homomorphic image, this image also contains an image of $`T`$, and therefore $`H`$.

## Checks

[check_host.py](check_host.py) computes the shortest odd cycle of the dense graphs in three small cases. It needs Python and numpy. It ends with `OK`, and a mismatch gives exit status 1, also under `python -O`. The proof does not depend on it.
