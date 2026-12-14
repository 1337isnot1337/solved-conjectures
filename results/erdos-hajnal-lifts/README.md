# Erdős–Hajnal and iterated lifts

[Universal lift theorem](iterated-lifts.md) · [Sparse criterion and forest proof](sparse-reduction.md) · [Sources and audit](AUDIT.md) · [Issue 332](https://github.com/1337isnot1337/solved-conjectures/issues/332)

**Partial result on [ProofAtlas rank 93](https://www.proofatlas.ai/open-problems/#problem-erdos-hajnal-conjecture), [Erdős problem 61](https://www.erdosproblems.com/61).** The conjecture asks whether for every fixed finite simple graph $H$ there is a constant $c>0$ such that every nonempty graph on $n$ vertices with no induced $H$ has a clique or a stable set of size at least $n^c$. Here are two results toward that question.

- Every sufficiently long sequence of [two-labeled lifts](iterated-lifts.md) contains any fixed induced graph. This holds for every choice of the optional edges, with a uniform bound on the number of levels depending only on the target.
- For a graph with a leaf whose deletion has the Erdős–Hajnal property, the property is **equivalent to Nguyen’s purity condition**. Hence the conjecture for all forests is equivalent to purity for all forests.

In the purity condition an induced-$`H`$-free graph must have many disjoint blocks of polynomial relative size. Between each pair the cross degrees must be small in the graph or in its complement. The choice can vary with the pair. The [precise statement](sparse-reduction.md#equivalence-for-purity) specifies the uniform exponents and graph size threshold.

## Why iteration helps

In one lift each vertex has two children. Only one kind of pair of children from different vertices can lose an old edge. Track a tuple long enough to distinguish edges that must survive from edges that can still be erased individually. A finite strategy then builds the target directly or finds a clique in which any unwanted edges can be erased.

To transfer the result back to the conjecture, consider the graphs that can be lifted into a given hereditary class. Repeating this construction runs out of nonempty graphs after finitely many steps. Induction back through these classes replaces the separate wonderfulness hypothesis in the reduction of Huang, Ju and Zhou.

## Status

The general conjecture and the purity of all forests remain open in this investigation. The proofs use published results and cited preprints, including Nguyen’s Lemma 2.8. Written author checks only, without independent review or Lean verification.
