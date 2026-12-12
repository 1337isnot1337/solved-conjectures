# Lagrangian perfection for linear hypergraphs

**Partial result.** For each fixed $`r\ge3`$ there is $`c_r>0`$ such that every sufficiently large linear $`r`$-graph on $`t`$ vertices with at most $`c_r t^2`$ edges is Lagrangian-perfect. The same holds if each pair is in at most $`k`$ edges, with the constant also allowed to depend on the fixed integer $`k`$.

[Quadratic edge bound](QUADRATIC.md) · [Sources and checks](AUDIT.md) · [Issue 1648](https://github.com/1337isnot1337/solved-conjectures/issues/1648)

[Yan and Peng’s Conjecture 1.5(1)](https://arxiv.org/pdf/1810.13077v1#page=4) asks for every sufficiently large linear hypergraph. Linear means that two different edges have at most one vertex in common. Perfection means that for any host avoiding the pattern, the probability that $`r`$ independent draws from a common distribution form an edge is at most the corresponding uniform probability in a clique of order $`t-1`$. The clique itself attains the bound.

The [earlier sparse theorem](../yan-peng-sparse-perfection/PROOF.md) handles arbitrary overlap up to order $`t^{r/(r-1)}`$ edges, which is best possible without further assumptions. Here we reach quadratic size by using the disjointness of the edges around each vertex after removing that vertex. We control how exposed images can constrain future choices even if the maximum degree is large.

The constant does not cover the full possible $`t(t-1)/(r(r-1))`$ edges of a linear pattern. In particular the case where every pair is covered remains unresolved here. No independent review or Lean verification.
