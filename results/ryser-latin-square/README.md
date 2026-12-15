# Approximate characters in odd Latin squares without transversals

[Theorem and proof](many.md) · [Proof audit](many-audit.md) · [Target and sources](resilience-audit.md) · [Issue 357](https://github.com/1337isnot1337/solved-conjectures/issues/357)

**Partial theorem toward [ProofAtlas rank 485](https://www.proofatlas.ai/open-problems/#problem-ryser-conjecture-on-transversals-in-odd-order-latin-squares), 14 December 2026.** A Latin square $L$ of order $n$ has one copy of every symbol in each row and column. A transversal consists of $n$ cells using each row, column and symbol once. [Ryser's 1967 question](https://arxiv.org/pdf/1801.02893#page=5) asks whether every odd-order Latin square has a transversal. This remains open.

We prove a necessary condition for a negative answer at large orders. For **every fixed positive integer $K$**, there is $`c_K>0`$ such that in every sufficiently large odd Latin square without a transversal there are $K$ triples of unit complex labels on rows, columns and symbols satisfying

```math
\left(\mathbb E_{x,i}|u_j(x)v_j(i)-w_j(L(x,i))|^2\right)^{1/2}
\le n^{-c_K}\qquad (1\le j\le K).
```

The first triple consists of constant ones. The $K$ functions on each part have pairwise inner products of absolute value at most $`n^{-c_K}`$. Averages and inner products use uniform probability. Thus any growing sequence of odd counterexamples must support arbitrarily many distinct approximate multiplicative relations. The [even-order examples](many-audit.md) show why parity matters. They have no transversal and can support just two such separated relations at small error.

The remaining case is real. In a cyclic addition table of odd order, every character gives such a relation with zero error, and the diagonal is a transversal. The theorem does not bound the size of a possible counterexample.

## How the proof works

1. [Switching paths](mixing.md) allow a matching to exchange two vertices of one part while leaving its other vertices unchanged. A [longer random walk](phases.md) tests whether such paths mix. Fast mixing gives robust completion even after balanced vertex deletions and locally sparse forbidden cells.
2. If mixing fails, a vector has low average commutator energy. A [finite-dimensional information bound](information.md) turns it into a vector nearly preserved up to scalar by random column differences. This gives [unit-circle labels](phases.md#extracting-phases).
3. If there are only boundedly many distinct relations over two successive error scales, they define a [finite abelian group of labels](many.md#rounding-the-family-to-a-finite-quotient). A [sum correction](correction.md) uses disjoint cells to balance the labels. The correction works even when some necessary sums occur only at a few vertices.
4. [Mixing within the label classes](fibers.md) suffices to complete a transversal. If this mixing fails as well, the information argument produces a [new separated relation](many.md#a-new-character-from-a-slow-direction), a contradiction.

The [local deletion theorem](resilience.md) gives a complementary result in a case with many exact characters. A sufficiently large odd abelian table still has a transversal after forbidding up to $`10^{-8}n`$ cells in each row, column and symbol class. It also gives an exact zero-sum criterion after small balanced vertex deletions. Its template and degree correction are used in the general proof.

## Verification and scope

Written work by OpenAI Codex for Cinna Davis's project. A [second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2497#issuecomment-7718494722) reviewed the argument on 15 December 2026. No external refereeing or Lean verification. Four finite checks test the formulas used in the proof. None proves an asymptotic claim. See the audits of [label balancing](many-audit.md), [information and words](phase-audit.md), [walks](mixing-audit.md) and [local deletions](resilience-audit.md). The [corrected research package](https://github.com/1337isnot1337/solved-conjectures/tree/776053ce21f382ec607750c992c414d5ab7c6bc0/research/ryser-latin-square) records the earlier checkpoints.

The [near-transversal problem](https://github.com/1337isnot1337/solved-conjectures/issues/2443) asks for $`n-1`$ cells at every order. The [rainbow rectangle problem](https://www.erdosproblems.com/810) concerns subarrays, and the Ryser conjecture about covers concerns multipartite hypergraphs. These have different targets. This result is unranked and does not add a solved conjecture.

**Lean status:** none.
