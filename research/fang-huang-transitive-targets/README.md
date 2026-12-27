# Fang–Huang Question 7.1 on intersecting families for vertex-transitive targets

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3644)

**Status.** Complete written proof, awaiting independent review.

[Fang and Huang](https://arxiv.org/pdf/2611.27793v1#page=21) ask whether, for connected $`H`$, the maximum density of an $`H`$-intersecting family of graphs on $`[n]`$ is $`2^{-e(H)}`$ for every $`n\ge\lvert V(H)\rvert`$ if and only if $`H`$ is vertex-transitive.

**Answer: no.** Let $`H_m`$ be the complement of the prism $`C_m\mathbin{\square}K_2`$. It is connected and vertex-transitive. For every $`m\ge7`$ and $`n\ge2m`$, the graphs on $`[n]`$ whose restriction to a fixed set of $`2m`$ vertices is the complement of a matching form an $`H_m`$-intersecting family of density larger than $`2^{-e(H_m)}`$. The smallest example $`H_7`$ has 14 vertices and 70 edges. The reason is that the union of any two matchings on $`2m`$ vertices is a subgraph of the prism, and there are more than $`2^{3m}`$ matchings.

- [Proof](PROOF.md)
- [check.py](check.py) tests the 14-vertex example, the embedding lemma up to 18 vertices and random pairs in the family. The proof does not depend on it.

The other implication, including the case of $`C_4`$ and the existence of a connected target that is not vertex-transitive, is not settled here.
