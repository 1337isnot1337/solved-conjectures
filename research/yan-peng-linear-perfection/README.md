# Lagrangian perfection for linear hypergraphs

**Transversal lemma for linear constraints, research candidate.** The [conditional-pair argument](PAIR.md) seeks the matching input for general uniformity. It treats lists of possible assignments with fixed slack and small conditional probabilities on pairs, even if fixing more assignments nearly forces a violation. The passage from an arbitrary spare host with a positive minimum pair degree to such lists is a separate step.

**Exact triple case, research candidate.** The [new argument](EXACT.md) gives the exact density for every sufficiently large linear triple system, including the exact ordinary Turán density for Steiner triple systems. It reduces the full conjecture to a robust embedding theorem in each uniformity. The triple input is [available](ROBUST.md). The higher-uniformity input remains open here. [Source and self-audit](EXACT-AUDIT.md).

**Exact bound for a restricted range.** For each fixed $`r\ge3`$ there is $`c_r>0`$ such that every sufficiently large linear $`r`$-graph on $`t`$ vertices with at most $`c_r t^2`$ edges is Lagrangian-perfect. The same holds if each pair is in at most $`k`$ edges, with the constant also allowed to depend on the fixed integer $`k`$.

**Leading term for all linear triple systems.** Uniformly over every linear 3-graph on $`t`$ vertices we obtain $`\pi_\lambda(F)=1-(3+o(1))/t`$. The same estimate holds for ordinary Turán density of every Steiner triple system of order $`t`$. There is no edge-count restriction in this estimate.

[Asymptotic proof](ASYMPTOTIC.md) · [Embedding theorem](ROBUST.md) · [Quadratic edge bound](QUADRATIC.md) · [Sources and checks](AUDIT.md) · [Issue 1648](https://github.com/1337isnot1337/solved-conjectures/issues/1648)

[Yan and Peng’s Conjecture 1.5(1)](https://arxiv.org/pdf/1810.13077v1#page=4) asks for every sufficiently large linear hypergraph. Linear means that two different edges have at most one vertex in common. Perfection means that for any host avoiding the pattern, the probability that $`r`$ independent draws from a common distribution form an edge is at most the corresponding uniform probability in a clique of order $`t-1`$. The clique itself attains the bound.

The [earlier sparse theorem](../yan-peng-sparse-perfection/PROOF.md) handles arbitrary overlap up to order $`t^{r/(r-1)}`$ edges, which is best possible without further assumptions. Here we reach quadratic size by using the disjointness of the edges around each vertex after removing that vertex. We control how exposed images can constrain future choices even if the maximum degree is large.

The constant does not cover the full possible $`t(t-1)/(r(r-1))`$ edges of a linear pattern. The leading-term argument instead uses spare vertices and a fixed positive lower bound on pair completion probabilities. See the [exact triple candidate](EXACT.md) for the additional argument at the exact threshold. No independent review or Lean verification.
