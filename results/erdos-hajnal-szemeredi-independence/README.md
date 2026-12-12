# Erdős–Hajnal–Szemerédi independence-ratio problem

**Lean status:** none.

The [1982 question, Problem 2 on page 120](https://users.renyi.hu/~p_erdos/1982-11.pdf#page=4) asks for a graph of order and chromatic number $\aleph_1$ with a uniform positive independence fraction on all finite vertex sets.

If Baire space contains a nonmeager set of size $\aleph_1$, the [Baire tree construction](baire.md) gives both required cardinals and an independent set of size at least $(n+1)/3$ in each nonempty induced subgraph on $n$ vertices. The assumption holds under CH and in some models with larger continuum. Every finite induced subgraph in the construction is a Burling graph. Under the Proper Forcing Axiom the [pseudotree argument](special.md) excludes even graphs whose finite subgraphs merely embed as subgraphs of finite Burling graphs.

The [original tree construction](continuum-tree.md) always gives order the continuum and chromatic number $\aleph_1$. The unrestricted ZFC question at order $\aleph_1$ remains open here.

## Necessary conditions

A graph of cardinality at most the continuum is countably colorable if its finite subgraphs have bounded vector chromatic number. Finite graphs can have bounded Hall ratio and arbitrarily large vector chromatic number.

The finite separation uses Hall ratio at most $`4+\varepsilon`$ and a vector chromatic lower bound of order $`\sqrt{\log\log n}`$. [Erdős, Hajnal and Szemerédi](https://users.renyi.hu/~p_erdos/1982-11.pdf)

## Proofs

- [The countable-coloring criterion](PROOF.md)
- [Separation of Hall ratio and vector chromatic number](vector-hall.md)
- [Obstructions for finite order-type constructions](order-types.md)

- [Monotone weights on a tree of separators](ordered-weights.md)
- [Ordered repetitions and the graph on free ultrafilters](repetitions.md)

[Scope, attribution and author checks](tree-audit.md) · [Finite tree checks](check_trees.py) · [Finite repetition checks](check_repetitions.py)

**Review record.** Independent proof review is pending. [Discussion and checks](https://github.com/1337isnot1337/solved-conjectures/issues/836) · [Original research files](https://github.com/1337isnot1337/solved-conjectures/tree/17fbd24838da0aff7b8081d6338b5e03d601893b/research/erdos-hajnal-szemeredi-independence).

If you use these results, please credit the authors of the original problem and the proof you use, and cite [Cinna Davis’s site](https://itsdavis.com/) and [the specific proof in this repository](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hajnal-szemeredi-independence/PROOF.md).
