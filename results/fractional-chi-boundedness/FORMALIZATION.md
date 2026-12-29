# Lean formalization: a small fractional chromatic number does not make a χ-bounded class polynomially χ-bounded

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3779) with Claude Opus 5.6.

Theorem 1, Corollaries 2 and 3 and the claims of the remark "All χ-bounding functions" of the written proof are proved in Lean without assumptions. So are the negative answers to both questions of Nguyen. The proof in Lean uses other graphs than the written proof and needs no topology.

Sources: [main file](../../lean/Conjectures/FractionalChiBoundedness.lean), [definitions](../../lean/Conjectures/FractionalChiBoundedness/Basic.lean), [graded orders and their graphs](../../lean/Conjectures/FractionalChiBoundedness/Graded.lean), [shift graphs with levels](../../lean/Conjectures/FractionalChiBoundedness/Shift.lean), [primes](../../lean/Conjectures/FractionalChiBoundedness/Primes.lean).

## Definitions

- `FinGraph` is a finite simple graph. `omega`, `chi` and `chif` are its clique number, chromatic number and fractional chromatic number. The first two are those of Mathlib. The third is `FractionalErdosHajnal.fracChromaticNumber`, the infimum of the total weight of nonnegative weights on independent sets that give every vertex weight at least one.
- `G.Induced H` says that $`G`$ is isomorphic to an induced subgraph of $`H`$.
- `IsHereditary`, `IsChiBounded`, `IsPolyChiBounded`, `IsFracChiBounded` and `IsPolyFracChiBounded` are the properties of a class of finite graphs in the written proof. A polynomial bound may use any real polynomial.
- `inducedClosure` is the class of all induced subgraphs of the graphs of a family.
- `Question1`, `Question2` and `Question2Poly` are the two questions of Nguyen, the second in its plain and its polynomial form.

## Theorems

- `theorem_1` is Theorem 1. For a prime $`p`$, an integer $`k\ge p`$ and a real $`\varepsilon\gt0`$ there is a finite graph $`H`$ with $`\omega(H)=p`$, $`\chi(H)\gt k`$ and $`\chi_f(H)\le p+\varepsilon`$, and $`\chi(G)\le\binom{m+2}3`$ for every induced subgraph $`G`$ with clique number $`m\lt p`$.
- `corollary_2` is Corollary 2, for any choice of the graphs $`H_p`$ from Theorem 1 with $`k=2^p`$ and $`\varepsilon=1`$. `exists_class_question1` states that such a class exists, and `not_question1` that the answer to question 1 is no.
- `corollary_3` is Corollary 3, for any choice of the graphs $`H_{3,k}`$. `exists_class_question2` states that such a class exists. `not_question2` and `not_question2_poly` state that the answer to both forms of question 2 is no.
- `exists_graph` says that for $`k\ge n\ge2`$ there is a finite graph with clique number $`n`$, chromatic number $`k`$ and $`\chi_f\le3n`$ in which every induced subgraph with clique number $`m\lt n`$ has chromatic number at most $`\binom{3m+1}3`$.
- `exists_class_with_bounding_function` is the claim of the first remark. Let $`f`$ take values in the natural numbers and infinity, with $`f(1)=1`$ and $`f(n)\ge\binom{3n+1}3`$ for $`n\ge2`$. Then there is a hereditary class with $`\chi_f(G)\le\binom{3\omega(G)+1}3`$ for all its graphs in which, for every $`n\ge1`$, the supremum of $`\chi(G)`$ over the graphs with $`\omega(G)=n`$ is $`f(n)`$.
- `Theorem1Graph.le_chif`: the graphs of Theorem 1 have $`\chi_f(H)\ge p`$, so the bound $`p+\varepsilon`$ is sharp up to $`\varepsilon`$. It follows from `FinGraph.omega_le_chif`, which says that $`\omega\le\chi_f`$ for every finite graph.

**Lean excerpt**

```lean
theorem theorem_1 {p k : ℕ} (hp : p.Prime) (hk : p ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : FinGraph, H.omega = p ∧ k < H.chi ∧ H.chif ≤ p + ε ∧
      ∀ G : FinGraph, G.Induced H → G.omega < p → G.chi ≤ (G.omega + 2).choose 3
```

The inequalities $`\chi_f(G)\le\omega(G)^3`$ and $`\chi_f(G)\le\omega(G)^2`$ of the corollaries hold in Lean for the empty graph as well.

## The proof in Lean

Lemma 1 of the written proof uses only that the lengths of directed paths are additive. `Graded` is a strict order with such a length function, and `Graded.cliqueNum_le` and `Graded.colorable` are Lemma 1 for finite graded orders. `Graded.cliqueNum_near_le` and `Graded.colorable_near` are the corresponding statements for clique numbers that need not be prime. They follow Lemmas 7 to 9 of [Briański, Davies and Walczak](https://arxiv.org/abs/2201.08814).

The vertices of the new digraph are the pairs $`(A,s)`$ of an increasing $`r`$-tuple $`A`$ of numbers below $`N`$ and a level $`s\in\{0,\dots,k\}`$, where $`k\lt r`$. An arc goes from $`(A,s)`$ to $`(B,t)`$ if $`s\lt t`$ and $`B`$ arises from $`A`$ by deleting the first entry and adding a new last entry.

1. All directed paths between two given vertices have the same length, since this length is the position in $`A`$ of the first entry of $`B`$. So the order is graded, and the partite construction of Lemma 6 is not needed.
2. For large $`N`$ the chromatic number is larger than $`k`$. This is the argument of Lemma 3, with Ramsey's theorem for increasing tuples in place of Dold's theorem. Ramsey's theorem is reused from `HomomorphismThresholdPositivity`.
3. Let $`r=2k+qp`$ and order the numbers below $`N`$ at random. Take the pairs $`(A,s)`$ in which the position of the entry of $`A`$ that is largest in the random order, counted from $`0`$, is one of $`k,k+p,\dots,k+(q-1)p`$. If a directed path joins two such pairs, both tuples have the same largest entry in this order, so $`p`$ divides the length of the path. The set is independent and contains each vertex with probability $`q/r`$. So $`\chi_f\le r/q=p+2k/q`$, which is at most $`p+\varepsilon`$ for large $`q`$.

The remark also needs a prime between $`2n`$ and $`3n`$ for every $`n\ge2`$. This is proved in `exists_prime_two_mul_three_mul`.

## What is not covered

The digraph on the sphere and Lemmas 2 to 6 of the written proof are not formalized. The theorems above do not depend on them. The remark on classes defined by excluding a forest has no formal counterpart. The graphs of the remark on $`p=2`$ are the case $`p=2`$ of `theorem_1`.

All theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
