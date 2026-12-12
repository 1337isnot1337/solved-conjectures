# Yan–Peng Lagrangian perfection for linear hypergraphs

**Full written candidate for Conjecture 1.5(1).** For every fixed uniformity at least three and all sufficiently large orders, the normalized Lagrangian density of each linear system equals that of the clique on one fewer vertex. This also gives the ordinary Turán density of every sufficiently large Steiner system with one block through each pair.

Start with the [theorem and proof](GENERAL.md) and [audit](GENERAL-AUDIT.md). The new [transversal lemma](PAIR.md) and [embedding with spare vertices](SPARE.md) provide the missing hypothesis of the [all-uniformity reduction](EXACT.md#reduction-in-all-uniformities). The earlier triple case and quadratic range are stages of this result. The separate disjoint-union question, Conjecture 1.5(2), is outside this claim.

This is an author-checked research candidate. There is no independent review, external refereeing or Lean verification. The [issue](https://github.com/1337isnot1337/solved-conjectures/issues/1648) tracks publication.

## Earlier stages

**Exact bound for a restricted range.** For each fixed $`r\ge3`$ there is $`c_r>0`$ such that every sufficiently large linear $`r`$-graph on $`t`$ vertices with at most $`c_r t^2`$ edges is Lagrangian-perfect. The same holds if each pair is in at most $`k`$ edges, with the constant also allowed to depend on the fixed integer $`k`$.

**Leading term for all linear triple systems.** Uniformly over every linear 3-graph on $`t`$ vertices we obtain $`\pi_\lambda(F)=1-(3+o(1))/t`$. The same estimate holds for ordinary Turán density of every Steiner triple system of order $`t`$. There is no edge-count restriction in this estimate.

[Asymptotic proof](ASYMPTOTIC.md) · [Embedding theorem](ROBUST.md) · [Quadratic edge bound](QUADRATIC.md) · [Sources and checks](AUDIT.md) · [Issue 1648](https://github.com/1337isnot1337/solved-conjectures/issues/1648)

[Yan and Peng’s Conjecture 1.5(1)](https://arxiv.org/pdf/1810.13077v1#page=4) asks for every sufficiently large linear hypergraph. Linear means that two different edges have at most one vertex in common. Perfection means that for any host avoiding the pattern, the probability that $`r`$ independent draws from a common distribution form an edge is at most the corresponding uniform probability in a clique of order $`t-1`$. The clique itself attains the bound.

The [earlier sparse theorem](../yan-peng-sparse-perfection/PROOF.md) handles arbitrary overlap up to order $`t^{r/(r-1)}`$ edges, which is best possible without further assumptions. Here we reach quadratic size by using the disjointness of the edges around each vertex after removing that vertex. We control how exposed images can constrain future choices even if the maximum degree is large.

That earlier constant does not cover the full possible $`t(t-1)/(r(r-1))`$ edges of a linear pattern. The leading-term argument instead uses spare vertices and a fixed positive lower bound on pair completion probabilities. The [exact reduction](EXACT.md) and [general embedding](SPARE.md) remove both restrictions. No independent review or Lean verification.
