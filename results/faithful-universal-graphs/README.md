# Faithful universal graphs for graphs without a complete minor

Claude and Cinna Davis · 27 December 2026

A graph is $`K_t`$-minor-free if one cannot obtain the complete graph on $`t`$ vertices from it by deleting vertices and edges and contracting edges. How large must a $`K_t`$-minor-free graph be if it contains every $`K_t`$-minor-free graph with $`n`$ vertices as a subgraph? [Bastide, Esperet, Groenland, Hilaire, Rambaud and Wesolek](https://arxiv.org/abs/2504.19582) call such graphs faithful, because they belong to the class itself. They proved that the order is exponential in $`n`$ for every fixed $`t\ge4`$. Their lower bound $`2^{(n-t-2)/(t-2)}`$ becomes weaker as $`t`$ grows, and they expected the opposite.

> **[Problem 6.3](https://arxiv.org/pdf/2504.19582#page=27).** Is there an absolute constant $`c`$ such that for every integer $`t`$, the class of $`K_t`$-minor-free graphs has faithful subgraph-universal graphs of order $`n\mapsto 2^{cn}`$?

**The answer is no.**

- **Short proof.** For every $`t\ge4`$ the order is at least $`(t-2)^{n/2}`$, up to a factor that depends only on $`t`$.
- **Stronger bound.** The smallest order lies between $`2^{c\,t\,n}`$ and $`2^{C\,t(\log t)^{3/2}\,n}`$ for constants $`c,C\gt0`$, every $`t\ge4`$ and all $`n\ge n_0(t)`$. So the exponent grows linearly in $`t`$, up to a power of $`\log t`$.

## Idea

1. Start with a clique on $`t-1`$ vertices. In every step drop one of its older vertices and add a new vertex that is joined to the rest. There are $`t-2`$ choices per step.
2. Suppose that a $`K_t`$-minor-free graph contains two such graphs with the same first clique and the same last vertex. At the first difference the two continuations are connected with each other outside the current clique, and this gives a $`K_t`$ minor. So the two ends determine the graph, and there must be many possible ends.
3. For the stronger bound we use a long chain of cliques with almost $`t`$ vertices. Two consecutive cliques are joined by a random bipartite graph, which gives about $`t`$ random bits per vertex.
4. In a $`K_t`$-minor-free graph every clique of such a chain almost separates its two sides. So two chains with the same ends run through nearly the same cliques.
5. The edges between two consecutive cliques cannot be too dense, because this would give a $`K_t`$ minor. So the ends of a chain determine a fixed proportion of its random bits.

## Proof and review

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/faithful-universal-graphs/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/faithful-universal-graphs/REVIEW.md).
- [Finite checks of the short proof and of the two minor constructions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/faithful-universal-graphs/check.py). The proof does not depend on them.

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves both theorems and the negative answer to Problem 6.3 without assumed results. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3548).
