# Lean formalization of the small Davenport disproof

The module [ExtraspecialDavenport.lean](../../lean/Conjectures/ExtraspecialDavenport.lean) proves in Lean that [Volkmann’s formula (1)](https://arxiv.org/pdf/2609.37262v1#page=1), $`d(E_2\times C_3^r)=2r+10`$ for all $`r\ge0`$, is false. It constructs a list of 3,357 elements at rank 1,673 and checks the finite certificate in the Lean kernel. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

Andreas Volkmann independently disproved his own formula. His [rank-31 certificates](https://doi.org/10.5281/zenodo.25222814) give failure at a much smaller rank. They are not part of this module.

## Main theorems

All names are in the namespace `ExtraspecialDavenport`.

**Lean excerpt**

```lean
theorem volkmann_formula_false : ¬ ∀ r : ℕ, smallDavenport (Grp 2 r) = 2 * r + 10

theorem exists_productOneFree_3357 :
    ∃ S : Multiset (Grp 2 1673), S.card = 3357 ∧ ProductOneFree S

theorem smallDavenport_ge_3357 : 3357 ≤ smallDavenport (Grp 2 1673)

theorem volkmann_formula_fails_of_ge (r : ℕ) (hr : 1673 ≤ r) :
    2 * r + 10 < smallDavenport (Grp 2 r)

theorem smallDavenport_lower_bound (s r : ℕ) (hs : 2 ≤ s) (hsr : 1675 ≤ s + r) :
    4 * s + 2 * r + 3 ≤ smallDavenport (Grp s r)

theorem smallDavenport_extraspecial_lower_bound (s : ℕ) (hs : 1675 ≤ s) :
    4 * s + 3 ≤ smallDavenport (Extraspecial s)

theorem smallDavenport_eq_of_volkmann_upper_bound (s r : ℕ) (hs : 2 ≤ s) (hsr : 1675 ≤ s + r)
    (volkmann_upper : smallDavenport (Grp s r) ≤ 4 * s + 2 * r + 3) :
    smallDavenport (Grp s r) = 4 * s + 2 * r + 3
```

The last theorem is conditional. Its hypothesis `volkmann_upper` is [Volkmann’s Theorem 1](https://arxiv.org/pdf/2611.31324v1#page=1), $`d(E_s\times C_3^r)\le4s+2r+3`$ for $`s\ge1`$ and $`r\ge0`$, at the given pair $`(s,r)`$. That bound is not proved in Lean, so the exact formula is not fully formalized. The disproof and the lower bounds do not use it.

## Definitions

* `Extraspecial s` is the set of pairs $`(v,h)`$ with $`v\in(\mathbf F_3^2)^s`$ and $`h\in\mathbf F_3`$. The product adds coordinates and adds $`2\omega(v,w)`$ to the height, where $`\omega`$ is the standard alternating form. The module proves that this is a group of order $`3^{2s+1}`$ (`Extraspecial.card_eq`), of exponent three (`Extraspecial.exponent_eq`), with centre of order three (`Extraspecial.card_center`), and that the centre equals the commutator subgroup for $`s\ge1`$ (`Extraspecial.commutator_eq_center`).
* `Grp s r` is the direct product of `Extraspecial s` with the multiplicative form of $`\mathbf F_3^r`$.
* `ProductOneFree S`, for a multiset `S`, says that every nonempty list whose terms form a submultiset of `S` has product different from the identity. Repeated terms are separate occurrences, and all orders of all selections are covered.
* `smallDavenport G` is the supremum of the lengths of product-one-free multisets. For a finite group this set of lengths is bounded (`smallDavenport_bddAbove`) and the supremum is attained (`exists_card_eq_smallDavenport`).

## The certificate

The proof follows sections 1–4 of [PROOF.md](PROOF.md). `transfer` turns columns with allowed labels into group elements. `witness` is the resulting list, with 62 noncentral and 3,295 central terms.

The solution enumeration is replaced by one calculation on all solutions at once. The 3,739 solutions are numbered along their branching tree, so each solution that splits at some equation corresponds to an interval of numbers. The vector of the differences $`y-z`$ for an equation is stored as two bit masks. The kernel evaluates the 1,646 equations on these masks and checks that no earlier vector changes inside a splitting interval. The lemma `Cert.complete` then shows by induction that every Boolean solution is in the list. The solutions are partitioned by their labels with the same bit masks. For each label, entries commuting with all others are removed and all orders of the remaining terms, at most three, are tested.

Compared with [equations.txt](equations.txt), the equations are rewritten in terms of the three free variables and the differences $`y-z`$. In 116 equations an earlier variable occurs without its partner. There $`y`$ or $`z`$ was replaced using the earlier equation $`y+z=f`$. This changes the coefficient columns by an invertible linear map of the quotient space and keeps the same Boolean solutions, types and labels. The Lean list can therefore differ in its radical coordinates from the output of `check.py --emit`. The Lean proof starts from its own rewritten equations and does not depend on this comparison.

## Scope

* Complete: the disproof of the all-rank formula, the lower bound at rank 1,673, both propagation steps and the lower bound for all $`s\ge2`$ with $`s+r\ge1675`$.
* Conditional: the exact value, which needs Volkmann’s upper bound.
* Not covered: the [realization theorem](REALIZATION.md), Volkmann’s rank-31 certificates and the resulting range $`s+r\ge33`$, and the least rank at which the formula fails.
