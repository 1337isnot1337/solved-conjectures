# Lean formalization of typical deletion orders in groups

The module [`GrekosGroupOrders`](../../lean/Conjectures/GrekosGroupOrders.lean) formalizes the upper bound of the [main theorem](README.md) in every infinite abelian group and the lower bound under both hypotheses of the [symmetric construction](proof.md). The [prime-field construction](sharp.md) and the [reduction and lifting argument](uniform.md) are not formalized. The module therefore proves the exact formula $S_G(h)=2h-1$ for a precisely stated class of groups and not yet for every infinite abelian group. No result about translatable semigroups that are not groups is formalized.

## Definitions

All definitions are for an arbitrary additive commutative group `G`.

* `Cof X` means that the complement of `X` is finite.
* `Sums A k` is the set of sums of exactly $k$ elements of $A$, repetitions allowed, as multisets. The lemma `nsmul_eq_sums` identifies it with Mathlib's pointwise `k • A`.
* `order A` is the least positive $h$ with `h • A` cofinite, or `⊤` in `ℕ∞` if there is none.
* `typicalOrder A` is the least $k$ in `ℕ∞` such that `order (A \ {a}) ≤ k` for all but finitely many $a$ in $A$.
* `S G h` is the supremum of `typicalOrder A` over all `A : Set G` with `order A ≤ h`. This is the least bound valid after all but finitely many singleton deletions for every basis of order at most $h$, as in the source.
* `DilFull G B` states that the image of multiplication by $d$ has the cardinality of `G` for every $1\le d\le B$. With $B=2h-1$ this is the first hypothesis of the symmetric construction.

## Main theorems

**Lean excerpt**

```lean
theorem S_le [Infinite G] (h : ℕ) (h2 : 2 ≤ h) : S G h ≤ ((2 * h - 1 : ℕ) : ℕ∞)

theorem main [Infinite G] {h : ℕ} (h2 : 2 ≤ h) :
    S G h ≤ ((2 * h - 1 : ℕ) : ℕ∞) ∧
      (DilFull G (2 * h - 1) ∨ (∀ g : G, g + g = 0) → S G h = ((2 * h - 1 : ℕ) : ℕ∞))
```

* `S_le`: in every infinite abelian group, $S_G(h)\le 2h-1$ for $h\ge2$. This formalizes the array argument of [issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620) in the group setting described in the [self-review](REVIEW.md): the bound "larger than every variable element" is replaced by avoiding the finite set of sums of variable elements. The proof uses reflection, the added negative variable, a Ramsey lemma for finite products, growth of the arrays and the final grid with a line free of its mark. The finiteness statement `bad_finite` holds for every set with `(m + 1) • A` cofinite, for every $m \ge 1$ (hypothesis `hm : 1 ≤ m`); it is applied with $m = h - 1$, so $2m + 1 = 2h - 1$.
* `S_eq_of_dilFull`: if `DilFull G (2 * h - 1)`, then $S_G(h)=2h-1$, for groups of every cardinality.
* `S_eq_of_exponent_two`: if $g+g=0$ for all $g$, then $S_G(h)=2h-1$.
* `S_eq_of_torsionFree`, `S_eq_of_divisible` and `S_int`: corollaries for all infinite torsion-free groups, all infinite divisible groups and $\mathbb Z$.

The lower bounds come from `symmetric_construction` and `exponent_two_construction`. Each gives an infinite set $A$ with $hA=G$ such that for **every** $b$ in $A$ the complement of $`(2h-2)(A\setminus\{b\})`$ is infinite. The step `le_S_of_construction` converts this into $2h-1\le S_G(h)$.

## What the proof formalizes

* **Invariant.** `Inv h E M` records that $E$ is symmetric and contains zero, that every zero-sum word from $E$ of even length at most $2h-2$ is of the form $t+(-t)$ as a multiset, and that each marked pair $(b,y)$ is an omission with $y,-y$ different from $b$.
* **Choosing group elements.** `avoid_dilates` is the one-variable argument of the proof, including noninjective multiplication maps, for sets of cardinality less than that of `G`. The lemma `generic` chooses the variables in order. In exponent two, `generic2` gives the corresponding statement modulo two.
* **Operations.** `op1` (respectively `op1_two`) adjoins a representation of an element missing from $hE$ by $h$ new terms. `op3` (respectively `op3_two`) adjoins $\pm y$ and marks $(b,y)$ for every old $b$. Each proof decomposes an arbitrary word into old terms and new symbols and treats the constant and nonconstant coefficient cases as in the written proof.
* **Iteration.** `construction_of_stage` iterates along a well-order of `G` of minimal order type. Each stage adds at most $2h+2$ elements, so every stage starts from a set of smaller cardinality, also for singular cardinals. All conditions pass to directed unions (`inv_iUnion`).

The operation giving fresh representations of length $2h-1$ is not needed for the typical order and is not formalized. Consequently the stronger statement about deleting any set of size less than $\lvert G\rvert$ in [proof.md](proof.md) is not formalized.

## What is not covered

* Groups in which some dilate $d\cdot G$ with $1\le d\le 2h-1$ has smaller cardinality than $G$ and which do not have exponent two. Examples are infinite direct sums of copies of $\mathbb Z/3$ and, for $h\ge3$, of $\mathbb Z/4$. These cases need the [prime-field construction](sharp.md), including its collision lemma for odd primes, and the quotient lifting in [uniform.md](uniform.md).
* The bounds $2h-2\le S_T(h)\le 2h-1$ and the values at two and three for translatable semigroups that are not groups.
* The finite-deletion, bounded-exponent, face and boundary results.

## Verification

The module uses no `sorry`, no custom axioms and no native computation. `lake build Conjectures.GrekosGroupOrders` succeeds under the default lakefile. The final `#print axioms` lines report only `propext`, `Classical.choice` and `Quot.sound` for `S_le`, `symmetric_construction`, `S_eq_of_dilFull`, `S_eq_of_exponent_two`, `S_int` and `main`.
