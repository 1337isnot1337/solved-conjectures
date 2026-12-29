# Lean formalization: PS ear decompositions and pure O-sequences

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3803) contributed the Lean formalization with Claude Opus 5.6. The written proof is by OpenAI Codex and Cinna Davis.

The Lean development proves the theorems of [PROOF.md](PROOF.md), [SPHERE.md](SPHERE.md), [THRESHOLDS.md](THRESHOLDS.md) and [VARIABLES.md](VARIABLES.md). It disproves Conjecture 10 of Klee and Nugent in every dimension at least five. No published theorem is assumed.

Source: [main file](../../lean/Conjectures/PsEarPurity.lean) and [definitions](../../lean/Conjectures/PsEarPurity/Defs.lean). All names below are in the namespace `PsEarPurity`.

## Definitions

The definitions follow Sections 1.1 to 1.3 of [Klee and Nugent's preprint](https://arxiv.org/abs/1811.04059v1). Throughout, $`d`$ is the dimension of the complex plus one.

* A simplicial complex is the finite set of its faces, a `Finset (Finset V)`, and contains the empty face.
* `IsPSSphere d S` says that $`S`$ is a join of boundaries of simplices on disjoint nonempty vertex sets, and that every facet has $`d`$ vertices. The boundary of a simplex with one vertex is the complex whose only face is the empty set.
* `IsPSBall d E bd` says that $`E`$ is the join of a simplex on a nonempty set with such a sphere, that `bd` is obtained by replacing the simplex by its boundary, and that every facet of $`E`$ has $`d`$ vertices. The lemma `IsPSBall.boundary_unique` shows that the ball determines `bd`.
* `HasEars d t Δ` says that $`\Delta`$ is a PS sphere followed by exactly $`t`$ PS balls, where each ball meets the union of the earlier pieces exactly in its boundary. `IsPSEarDecomposable d Δ` says that this holds for some $`t`$.
* `hVector d Δ j` is the h-number given by the usual alternating sum of face numbers.
* `IsPureOSequence d h` says that $`(h_0,\ldots,h_d)`$ counts by degree the monomials of a nonempty finite set in finitely many variables that is closed under divisors and whose maximal members all have degree $`d`$.
* `CircuitElimination Δ` is the circuit elimination property for the minimal nonfaces of $`\Delta`$ on its vertex set.

## Counterexamples

* `not_kleeNugentConjecture`: the statement `KleeNugentConjecture`, that every PS ear-decomposable complex has a pure h-vector, is false.
* `exists_counterexample`: for every $`d\ge6`$ there is a complex with $`d+4`$ vertices and an ear decomposition with two balls whose h-vector is not a pure O-sequence. The theorem also gives $`h_0,h_1,h_2=1,4,9`$ and $`h_{d-3},\ldots,h_d=11,10,6,3`$ for $`d=6`$ and $`12,10,6,3`$ for $`d\ge7`$, and the failure of circuit elimination.
* `exists_counterexample_six`: for $`d=6`$ the complex has ten vertices and the h-vector is $`(1,4,9,11,10,6,3)`$.
* `exists_counterexample_three_variables`: for every $`d\ge7`$ there is such a complex with $`d+3`$ vertices and two balls. Its h-vector begins with $`1,3,6,7,8`$ and ends with $`7,5,3`$. Circuit elimination fails here too.
* `exists_counterexample_seven`: for $`d=7`$ the complex has ten vertices and the h-vector is $`(1,3,6,7,8,7,5,3)`$.

The complexes are those of the written proofs, on the vertices $`0,1,2,\ldots`$. The h-polynomials are proved in `hVector_exampleFour` and `hVector_exampleThree`.

The two purity obstructions are separate theorems about arbitrary vectors, `not_isPureOSequence_four` and `not_isPureOSequence_three`.

**Lean excerpt**

```lean
theorem not_isPureOSequence_four {d : ℕ} (hd : 6 ≤ d) {h : ℕ → ℤ} (h1 : h 1 = 4) (h2 : h 2 = 9)
    (hc : h (d - 3) ≤ 11 ∨ 7 ≤ d ∧ h (d - 3) ≤ 12) (hb : h (d - 2) = 10) (ha : h (d - 1) = 6)
    (ht : h d = 3) : ¬ IsPureOSequence d h
```

Their proof differs from the written one. It uses the same facts about three monomials of degree $`d`$: two of them share at most one divisor of degree $`d-1`$, and a monomial with $`k`$ new divisors of that degree has a bounded number of new divisors of degree $`d-2`$. The case distinction over supports is replaced by a finite check over exponents cut off at two or four, which the kernel evaluates. For four variables the check leaves the remaining possibilities of the written proof, and the count in degree $`d-3`$ then follows as there.

## Positive results

* `isPureOSequence_of_boundaries_in_sphere`: if the boundary of every ball lies in the initial sphere, the h-vector is a pure O-sequence, for any number of balls.
* `HasEars.isPureOSequence_of_le_one` and `two_le_of_not_isPureOSequence`: with at most one ball the h-vector is pure, so a counterexample needs at least two.
* `isPureOSequence_of_card_vertices_le`: if there are at most $`d+2`$ vertices, the h-vector is pure, for any number of balls. By `add_three_le_of_not_isPureOSequence` a counterexample has at least $`d+3`$ vertices.
* `exists_multipartite_of_card_vertices_eq`: with exactly $`n=d+2`$ vertices, the vertex set has a partition into $`r\ge2`$ parts $`B_1,\ldots,B_r`$ such that the faces are the sets of vertices whose complement lies in no part, and

```math
(1-t)^2\sum_{j=0}^d h_jt^j=1-\sum_{i=1}^r t^{n-|B_i|}+(r-1)t^n.
```

* `exists_matroid_of_card_vertices_eq`: a complex with exactly $`d+2`$ vertices is the complex of independent sets of a matroid on its vertex set whose dual has rank two.
* `HasEars.isPureOSequence_of_two`: with exactly two balls the h-vector is pure if $`d\le5`$ or if there are at most nine vertices.
* `sharp_thresholds`: every counterexample with exactly two balls has $`d\ge6`$ and at least ten vertices, and there is one with $`d=6`$ and ten vertices.

The threshold theorem follows the structural reduction of the written proof (`two_balls_cases`). The remaining numerical profiles are enumerated in Lean and matched with 207 of the 225 published triples of monomials. The other 18 triples have two variables. They are not needed because the theorem on at most $`d+2`$ vertices covers that case. As in the written proof, there is no claim about size thresholds for three or more balls.

## Checks and scope

All finite checks are evaluated by the Lean kernel. The theorems named above depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

Not formalized: the Python programs. Stanley's conjecture on matroids is not addressed.
