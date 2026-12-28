# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3766) with Claude Opus 5.6.

Both results of the [written proof](PROOF.md) are proved in Lean 4 without assumed theorems. The main file is [PureOTypeFive.lean](../../lean/Conjectures/PureOTypeFive.lean), with supporting files in [PureOTypeFive](../../lean/Conjectures/PureOTypeFive).

## Definitions

A monomial in $`n`$ variables is its exponent function `Fin n → ℕ`, and divisibility is the componentwise order. The file [Sequence.lean](../../lean/Conjectures/PureOTypeFive/Sequence.lean) defines:

* `IsPureOrderIdeal Γ t e`: the finite set `Γ` is closed under divisors, all its maximal members have degree $`e`$, and there are exactly $`t`$ of them.
* `count Γ l`: the number of members of degree $`l`$.
* `IsPureOSequence n t h`: the sequence `h` equals `count Γ` for a pure order ideal of type $`t`$ in $`n`$ variables.
* `Unimodal h`: for some index $`k`$ the sequence does not decrease up to $`k`$ and does not increase from $`k`$ on.

Level algebras and their Hilbert functions are those of [ZanelloLevelInterval](../../lean/Conjectures/ZanelloLevelInterval/Defs.lean): quotients of a polynomial ring by a homogeneous ideal that have finite dimension and whose socle is exactly the graded piece of degree $`e`$, which is not zero. Codimension three means three variables and $`h_1=3`$. The type is $`h_e`$.

## Theorem 1

**Lean excerpt**

```lean
theorem type_five_unimodal {n : ℕ} (hn : n ≤ 3) {h : ℕ → ℕ} (hh : IsPureOSequence n 5 h) :
    Unimodal h

theorem type_le_five_unimodal {n t : ℕ} (hn : n ≤ 3) (ht : t ≤ 5) {h : ℕ → ℕ}
    (hh : IsPureOSequence n t h) : Unimodal h
```

Every pure O-sequence of type five in at most three variables is unimodal. The second theorem includes the smaller types.

## Corollary 2

**Lean excerpt**

```lean
def PureForces (t : ℕ) : Prop :=
  ∀ h : ℕ → ℕ, IsPureOSequence 3 t h → h 1 = 3 → Unimodal h

def LevelForces (K : Type*) [Field K] (t : ℕ) : Prop :=
  ∀ (I : Ideal (MvPolynomial (Fin 3) K)) (e : ℕ), IsLevelAlgebra I e → hilbertFunction I 1 = 3 →
    hilbertFunction I e = t → Unimodal (hilbertFunction I)

theorem not_levelForces (K : Type*) [Field K] [Infinite K] {t : ℕ} (ht : 5 ≤ t) :
    ¬ LevelForces K t

theorem question_9_1_b (K : Type*) [Field K] [Infinite K] :
    ¬ ∃ t, IsGreatest {t | PureForces t} t ∧ IsGreatest {t | LevelForces K t} t

theorem question_9_1_b_initial (K : Type*) [Field K] [Infinite K] :
    ¬ ∃ t, IsGreatest {t | ∀ u ≤ t, PureForces u} t ∧
      IsGreatest {t | ∀ u ≤ t, LevelForces K u} t
```

Over an infinite field no type $`t\ge5`$ forces unimodality for level algebras of codimension three, while `pureForces_of_le` shows that each type up to five does so for pure O-sequences. So no number is the largest type for both classes. `exists_greatest_levelForces` shows that the largest type for level algebras exists and is at most four. The last theorem reads "largest type" as the end of the initial range of types that force unimodality.

The written proof cites Weiss for the level algebras. The theorem `exists_level` in [Weiss.lean](../../lean/Conjectures/PureOTypeFive/Weiss.lean) constructs them over every infinite field, in every characteristic. Its algebras have socle degree $`3c`$ with $`c=t+30`$, and their Hilbert functions satisfy $`h_{2c}\gt h_{2c+1}\lt h_{2c+3}`$.

## The steps of the proof

* **Section 2.** The written proof quotes three inequalities from the theorem on level algebras. The theorem `fall_rise_bound` in [Bound.lean](../../lean/Conjectures/PureOTypeFive/Bound.lean) proves them for order ideals of monomials whose maximal members have the same degree, which is the case that is used. The argument works directly with functions on monomials. In place of Green's restriction theorem it uses `phi_le_card` in [Restriction.lean](../../lean/Conjectures/PureOTypeFive/Restriction.lean), which bounds the support of a space of functions that satisfy one linear relation. The statement for general level algebras is not formalized here.
* **Lemma 3** is `Gen.rise_le`, and the count (2) is `Gen.card_add_bad` as an inequality, both in [Five.lean](../../lean/Conjectures/PureOTypeFive/Five.lean).
* **Lemma 4** is `bad_bound`. For $`j\ge2`$ it follows from `triangle_bound` in [Triangle.lean](../../lean/Conjectures/PureOTypeFive/Triangle.lean). That proof counts row by row, using that each row of a union of $`k`$ corners has at most $`k`$ points fewer than the row above, instead of splitting the top row into disjoint intervals.
* **Section 5** is `Gen.no_fall`.
* The remark that a pure O-sequence is the Hilbert function of the quotient by the monomials outside the order ideal is `outsideIdeal_isLevelAlgebra` in [MonomialAlgebra.lean](../../lean/Conjectures/PureOTypeFive/MonomialAlgebra.lean). The order ideal has to be nonempty.

## Not covered

The written page also mentions two results from other sources that its proofs do not need. These are not formalized here:

* [Types up to four](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-unimodality/PROOF.md) force unimodality for all level algebras of codimension three over an infinite field, so that the largest type there is exactly four.
* Adrián Vázquez Velasco’s Kiwi collection gives non-unimodal pure O-sequences in three variables for every type from thirteen onward. This gives the upper bound twelve. The [audit](AUDIT.md) retains the original reference. GitHub returned 404 for the cited revision on 28 December 2026.

Here is the type thirteen example from the archived text of *Positive density of nonunimodal pure O-sequences at fixed type*. Take the monomials with exponent triples $`(25i-1,172-25i,21)`$ and $`(21i-1,146-21i,47)`$ for $`1\le i\le6`$, together with $`(48,48,96)`$. All thirteen have degree 192. Counting distinct divisors in degrees 144 through 147 gives 7,057, 7,056, 7,056 and 7,057, so a fall precedes a rise.

The theorems `exists_level`, `not_levelForces`, `question_9_1_b`, `question_9_1_b_initial` and `exists_greatest_levelForces` assume that the field is infinite, as the source paper does. `outsideIdeal_isLevelAlgebra` holds over every field. All theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
