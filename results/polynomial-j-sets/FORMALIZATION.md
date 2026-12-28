# Lean formalization of the polynomial J-set results

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3665) with Claude Opus 5.6.

The Lean development proves every theorem of the [two-color proof](PROOF.md) and of the [splitting proof](SPLITTING.md), with no hypothesis taken from the literature. It also proves the positive statement quoted there, that every finite coloring of the whole semigroup has a $`J_p`$ cell. The main module is [PolynomialJSets.lean](../../lean/Conjectures/PolynomialJSets.lean), and all names below are in the namespace `PolynomialJSets`.

## Definitions

* `IsJpNat A` is the $`J_p`$ condition of Goswami, Luperi Baglini and Patra for a set `A` of naturals. The tests use finite nonempty families of sequences of positive integers and of polynomials with nonnegative integer coefficients and zero constant term. The shift is positive and the index set is finite and nonempty. The zero polynomial is allowed, as in the written proof. For polynomials from the positive integers to themselves, which excludes it, use `countable_splitting` with that class; this is `nonzero_splitting`.
* `IsJSetNat A` is the ordinary J-set condition, with the single polynomial $`X`$.
* `IsAmbient S` is Zhang's setting for a subset `S` of a commutative ring `D`. The set is closed under addition, does not contain zero, and every element of `D` is a difference of two elements of `S`. Cancellation is automatic inside a ring.
* `IsJp S A` is Zhang's condition. The sequences and the shift lie in `S`, and all polynomials over `D` with zero constant term are allowed. `IsJpWith S Cf A` is the same condition with the polynomials taken from a class `Cf`. The theorem `isJpNat_iff` identifies `IsJpNat` with the class of nonnegative coefficients over the positive integers.

## The two-coloring

`exists_jp_split` gives a set $`A`$ of positive integers and a subset of it, the red points. The set $`A`$ is a $`J_p`$-set in both conventions. The red points and the remaining points are both J-sets, and neither is a $`J_p`$-set in either convention. The sequence $`2^{(j+1)!}`$, $`j\ge1`$, and the polynomials $`X,2X,X+X^2`$ witness the failure for both colors. In Lean the sequence is `M i = 2 ^ (i + 2)!` with `i` starting at zero.

`not_strongly_partition_regular` is the literal negative answer to Question 17.

## Splitting

* `countable_splitting`: let `S` be countably infinite in Zhang's setting. Every $`J_p`$-set is a disjoint union of a sequence of $`J_p`$-sets, and it contains a family of exactly $`2^{\aleph_0}`$ infinite $`J_p`$-sets with pairwise finite intersections. The polynomials may be restricted to any class containing $`X`$.
* `nat_splitting`: the same two statements for `IsJpNat`. `posInts_splitting` is the version over the positive integers with all integer coefficients.
* `uncountable_counterexample`: there are an integral domain, a semigroup `S` in Zhang's setting with $`\aleph_2`$ elements, and a $`J_p`$-set $`A\subseteq S`$ with $`\aleph_2`$ elements, such that no uncountable family of $`J_p`$-subsets of $`A`$ is pairwise disjoint, and none has pairwise intersections of cardinality less than $`\aleph_2`$. Every $`J_p`$-subset of $`A`$ has $`\aleph_2`$ elements.
* `exists_jp_meets_slices`: over any infinite set of variables there is a $`J_p`$-set such that each of its $`J_p`$-subsets meets every one of a family of pairwise disjoint countable sets, one for each variable.
* `exists_disjoint_subsets`: a set of size $`\aleph_2`$ contains $`\aleph_2`$ disjoint subsets of size $`\aleph_2`$. So the transfer asked for in the second part of Zhang's Question 5.10 fails for this cardinal.
* `exists_jp_cell` and `exists_nat_jp_cell`: every finite coloring of a semigroup in Zhang's setting, or of the positive integers, has a color class that is a $`J_p`$-set.

**Lean excerpt**

```lean
theorem uncountable_counterexample : ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (S A : Set D),
    IsAmbient S ∧ #S = ℵ_ 2 ∧ A ⊆ S ∧ #A = ℵ_ 2 ∧ IsJp S A ∧
    (∀ C ⊆ A, IsJp S C → #C = ℵ_ 2) ∧
    (¬ ∃ U : Set (Set D), ℵ₀ < #U ∧ (∀ C ∈ U, C ⊆ A ∧ IsJp S C) ∧
      ∀ C ∈ U, ∀ C' ∈ U, C ≠ C' → Disjoint C C') ∧
    ¬ ∃ U : Set (Set D), ℵ₀ < #U ∧ (∀ C ∈ U, C ⊆ A ∧ IsJp S C) ∧
      ∀ C ∈ U, ∀ C' ∈ U, C ≠ C' → #(C ∩ C' : Set D) < ℵ_ 2
```

## Where the Lean proof differs from the written one

* The syndetic case in the countable theorem cites Zhang's Theorem 4.3 in the written proof. Lean proves the needed polynomial van der Waerden theorem along finite sums, `poly_vdw`, by color focusing. The finite unions theorem comes from Mathlib's version of Hindman's theorem.
* Two polynomials have the same type in Lean when their nonconstant parts agree up to some permutation of the variables. The written proof renames the variables in their order.
* The lemma of Section 3 of the splitting proof is `rename_bound`. The written proof counts critical values over an algebraic closure. Lean replaces all variables but one by complex numbers and bounds the critical values with Cauchy's root bound.
* After the number of variables is bounded, the written proof fixes the renamings with a second use of the finite unions theorem. In `no_match`, Lean multiplies the finitely many possible identities instead.

The formalization covers these mathematical statements. It does not address the literature claims or the attribution of the questions.
