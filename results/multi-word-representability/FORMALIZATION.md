# Lean formalization of the results on multi-word-representability

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3912) with Claude Opus 5.6. Claude and Cinna Davis wrote the proof.

The module [MultiWordRepresentability.lean](../../lean/Conjectures/MultiWordRepresentability.lean) and its submodules prove Theorem 1, Theorem 2 and every part of Corollary 3 of the [written proof](PROOF.md). No published theorem is assumed. The axioms are `propext`, `Classical.choice` and `Quot.sound`. All names below are in the namespace `MultiWordRepresentability`.

## Definitions

- `IsWordRep G` says that there is a word over the vertices in which two letters alternate exactly when they are adjacent. This is `WordRepresentable` from [SimplifiedDeBruijn.lean](../../lean/Conjectures/SimplifiedDeBruijn.lean). The written proof uses semi-transitive orientations instead. That module also proves the theorem of Halldórsson, Kitaev and Pyatkin that both definitions agree for finite graphs.
- `IsComparability G` says that the edges of the graph are the comparable pairs of a partial order on its vertices.
- `mu G` is $`\mu(G)`$ and `cc G` is $`c(G)`$. Each is the least $`k`$ such that $`G`$ is the union of $`k`$ subgraphs with the property. The subgraphs may have fewer vertices than $`G`$. For the graph without vertices both numbers are 0. All theorems below concern graphs with at least one vertex.
- `chif G` is the fractional chromatic number `FractionalErdosHajnal.fracChromaticNumber`, the infimum of the total weight of a fractional colouring.
- `IsMinimalNonWordRep G` says that $`G`$ is not word-representable and that all its proper induced subgraphs are. By `isMinimalNonWordRep_iff` it is enough to delete single vertices.
- `lex G₁ G₂` is the lexicographic product, `lexPi F` the lexicographic product of a finite family, and `corona G₁ G₂` the corona product.
- `CoverWithComparability k G` says that $`G`$ is the union of $`k`$ word-representable graphs one of which is a comparability graph.

The index of a family starts at 0 in Lean and at 1 in the written proof.

## Main theorems

| Written statement | Lean theorem |
| --- | --- |
| Theorem 1 | `exists_minimal_nonWordRep` |
| Theorem 2, first part | `not_coverWithComparability_lexPi` |
| Theorem 2, second part | `mu_lexPi` |
| Question 1, the sum | `question_one_sum` |
| Question 1, the maximum | `question_one_max` |
| Question 1, no formula in three numbers | `question_one_same_numbers`, `question_one_not_determined` |
| Question 2 | `question_two` |
| Question 3 | `question_three` |
| Question 4 | `question_four` |
| Corona products | `corona_products` |

- `exists_minimal_nonWordRep`: for every real $`K`$ there is a finite triangle-free minimal non-word-representable graph with fractional chromatic number at least $`K`$.
- `not_coverWithComparability_lexPi` and `mu_lexPi`: let $`k\ge1`$ and let $`F_1,\dots,F_k`$ be finite nonempty triangle-free graphs that satisfy the bound of Theorem 2, with the written constants. Their product is not the union of $`k`$ word-representable graphs one of which is a comparability graph. If all $`F_j`$ are word-representable, then $`\mu`$ of the product is $`k`$.
- `question_one_sum`: for all $`a,b\ge1`$ and every $`C`$ there are graphs with $`\mu(G_1)=a`$, $`\mu(G_2)=b`$, $`\mu(G_1\circ G_2)=a+b`$, $`c(G_2)\gt\max\{a,b\}`$ and $`c(G_2)\ge C`$. For $`a=1`$ or $`b=1`$ the sum is the maximum plus one.
- `question_one_max`: for every $`b\ge2`$ and every $`C`$ there are graphs with $`\mu(G_1)=1`$, $`\mu(G_2)=b`$, $`\mu(G_1\circ G_2)=b`$, $`c(G_2)\gt b`$ and $`c(G_2)\ge C`$.
- `question_one_same_numbers`: for every $`b\ge2`$ there are $`G_1`$, $`G_2`$ and $`G_2'`$ with $`\mu(G_1)=1`$, $`\mu(G_2)=\mu(G_2')=b`$ and $`c(G_2)=c(G_2')\gt b`$ for which $`\mu(G_1\circ G_2)=b+1`$ and $`\mu(G_1\circ G_2')=b`$. So no function of $`\mu(G_1)`$, $`\mu(G_2)`$ and $`c(G_2)`$ gives $`\mu(G_1\circ G_2)`$, which is `question_one_not_determined`.
- `question_one_parts`: with a maximum of at least two and $`c(G_2)`$ above it, the maximum, the maximum plus one and the sum all occur, as asked in Question 1.
- `question_two`: for every $`C`$ there is a minimal non-word-representable graph $`M`$ with $`c(M)\ge C`$.
- `question_three`: for every finite minimal non-word-representable $`G_1`$ there is a finite minimal non-word-representable $`G_2`$ with $`\mu(G_1\circ G_2)=3`$. `question_three_exists` is the question as asked.
- `question_four`: for every $`k\ge2`$ there is a graph with $`\mu(G)=k`$ that is not the union of $`k`$ word-representable graphs one of which is a comparability graph.
- `corona_products`: for every $`k\ge1`$ there is a $`G_2`$ with $`\mu(G_2)=k`$ such that $`\mu(G_1\odot G_2)=k+1`$ for every finite nonempty $`G_1`$ with $`\mu(G_1)\le k`$.

**Lean excerpt**

```lean
theorem question_three {V : Type u} [Finite V] (G₁ : SimpleGraph V)
    (h₁ : IsMinimalNonWordRep G₁) : ∃ (W : Type) (_ : Finite W) (G₂ : SimpleGraph W),
      IsMinimalNonWordRep G₂ ∧ mu (lex G₁ G₂) = 3
```

## Lemmas and results of other authors

Lemma A, Lemma B and Proposition C are `lemma_A`, `lemma_B` and `prop_C`. A $`k`$-level graph is modelled by the inductive predicate `IsLevel`, up to isomorphism.

The bounds of Kenkireth, Sajith and Sasidharan are proved for finite nonempty graphs. These are `max_mu_le_mu_lex`, `mu_lex_le_add`, `mu_lex_eq_max` (equality on the left when $`c(G_2)\le\max\{\mu(G_1),\mu(G_2)\}`$), `max_mu_le_mu_corona` and `mu_corona_le`. The facts (F1) to (F7) are proved as well, including the theorem of Kitaev and Pyatkin on neighbourhoods and the duality for the fractional chromatic number. The duality comes from the finite minimax theorem in [SampleCompressionVotes.lean](../../lean/Conjectures/SampleCompressionVotes.lean).

## Differences from the written proof

- **Theorem 1.** Lemma 4 and Lemma 5 are not formalized as written. The Lean proof also uses a random graph, but with other parameters: for a large integer $`t`$ it has $`D=t^8`$, $`\tau=t^2`$, $`n=16D^{2\tau+1}`$ and edge probability $`D/n`$. One property replaces (R2) and (R3): any two disjoint sets of $`tn/D`$ vertices are joined by an edge. For sparse sets the Lean proof bounds the minimum degree instead of the number of edges. The theorem `not_semi_of_edgeDense` takes the place of Lemma 5. It deletes a largest set with few neighbours from every layer and lets the remaining sets grow by a fixed factor.
- **Building blocks.** The word-representable graphs of large fractional chromatic number are the graphs $`M-v`$ with $`M`$ from Theorem 1. The written proof names this choice as an alternative to the graphs of Suk and Tomon, whose theorem is not formalized.
- **Question 3.** In the covering by three graphs all copies of $`M-v`$ are in the third graph.

The remarks in Section 5 of the written proof are not formalized. As in the written result, the general value of $`\mu(G_1\circ G_2)`$ is left open.
