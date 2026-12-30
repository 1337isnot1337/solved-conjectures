# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3921) with Claude Opus 5.6. Claude found and wrote the proof for Cinna Davis’s project.

The [theorem on socle degree four](PROOF.md) is proved in Lean 4 without assumed theorems. So are the entries of the [table for Problem 3](CODIMENSION.md) for every codimension $`r`$ except $`3,4,5`$, and all nonunimodal examples. The entries for $`r=3,4,5`$ are proved from explicit hypotheses, which are listed below. The main file is [PureOUnimodality.lean](../../lean/Conjectures/PureOUnimodality.lean), with supporting files in [PureOUnimodality](../../lean/Conjectures/PureOUnimodality).

## Definitions

A monomial in $`n`$ variables is its exponent function `Fin n → ℕ`. Pure order ideals, the counting function `count` and `Unimodal` are those of [PureOTypeFive](../../lean/Conjectures/PureOTypeFive/Sequence.lean).

**Lean excerpt**

```lean
def IsPureO (r e : ℕ) (h : ℕ → ℕ) : Prop :=
  ∃ (n t : ℕ) (Γ : Finset (Fin n → ℕ)), Γ.Nonempty ∧ IsPureOrderIdeal Γ t e ∧
    (∀ l, h l = count Γ l) ∧ h 1 = r

def Forces (r e : ℕ) : Prop := ∀ h, IsPureO r e h → Unimodal h
```

* `IsPureO r e h` says that `h` is a pure O-sequence of codimension $`r`$ and socle degree $`e`$. There is a finite nonempty set of monomials that is closed under divisors, all its maximal members have degree $`e`$, it has `h l` members of degree $`l`$, and $`h_1=r`$. The ambient number of variables $`n`$ is arbitrary.
* `Forces r e` says that all pure O-sequences of codimension $`r`$ and socle degree $`e`$ are unimodal. So its negation says that a nonunimodal one exists.

## Problem 4

**Lean excerpt**

```lean
theorem exists_nonunimodal_four_iff (r : ℕ) :
    (∃ h, IsPureO r 4 h ∧ ¬ Unimodal h) ↔ 13 ≤ r

theorem example_thirteen : IsPureO 13 4 fun l => [1, 13, 75, 74, 77].getD l 0
```

A nonunimodal pure O-sequence of socle degree four and codimension $`r`$ exists if and only if $`r\ge13`$. The second theorem is the example of Section 1. `isLeast_nonunimodal_four` is Problem 4 in the form of the source: 13 is the smallest codimension. The theorem `not_unimodal_four_iff` says that nonunimodal means $`h_3\lt h_2`$ and $`h_3\lt h_4`$ here, and `quartics13_remark` proves the numbers $`72`$ and $`34`$ of Section 8 for the set of the example.

## Problem 3

**Lean excerpt**

```lean
theorem forces_of_le_two {r : ℕ} (hr : r ≤ 2) (e : ℕ) : Forces r e

theorem forces_iff_of_thirteen_le {r : ℕ} (hr : 13 ≤ r) (e : ℕ) : Forces r e ↔ e ≤ 3

theorem forces_iff_of_six_le {r : ℕ} (h6 : 6 ≤ r) (h12 : r ≤ 12) (e : ℕ) :
    Forces r e ↔ e ≤ 4

theorem forces_five_iff (search : Forces 5 5) (e : ℕ) : Forces 5 e ↔ e ≤ 5

theorem forces_four_iff (search : Forces 5 5) (chuang : Forces 4 6) (e : ℕ) :
    Forces 4 e ↔ e ≤ 6

theorem forces_three_iff (boyle : ∀ e ≤ 9, Forces 3 e) (ten : Forces 3 10) (eleven : Forces 3 11)
    (e : ℕ) : Forces 3 e ↔ e ≤ 11
```

Each equivalence gives both parts of a table entry: unimodality up to the stated socle degree, and a nonunimodal example in every larger one.

The hypotheses are:

* `search`: the proposition for five variables and socle degree five, which the program `five_variables.cpp` establishes. For four variables the same statement gives socle degree five.
* `chuang`: Chuang's computation for four variables and socle degree six.
* `boyle`: Boyle's theorem for three variables and socle degree at most nine.
* `ten`, `eleven`: the computations of alinamuliak for three variables and the socle degrees ten and eleven.

The theorem `forces_three_iff'` needs Boyle's theorem only for socle degrees five to nine, and `forces_three_iff_of_search` takes degree five from `search` and needs it only for six to nine.

Only the unimodal side depends on them. The nonunimodal examples are proved without hypotheses.

* `not_forces_three`: three variables, every $`e\ge12`$. The set consists of the monomials of degree $`e`$ in $`x,y,z`$ in which $`z`$ has exponent at most two, and of $`x^3y^3z^{e-6}`$. It has $`h_{e-3}=3e+1`$, $`h_{e-2}=3e`$ and $`h_e=3e+1`$. This replaces the citation of Boij and Zanello.
* `not_forces_four`: four variables, every $`e\ge7`$. There are explicit sets for $`7\le e\le11`$, and larger degrees come from three variables. This replaces the citation of Boyle.
* `not_forces_five`: five variables, every $`e\ge6`$. The sequence $`(1,5,14,25,29,28,30)`$ is `example_five`.
* `not_forces_six`: six or more variables, every $`e\ge5`$. The sequence $`(1,6,16,23,22,23)`$ is `example_six`.

The step from $`r`$ to $`r+1`$ variables is `IsPureO.add_var`.

## The steps of the proof

Inside the proof a monomial is a multiset of variables, and `sh G` is the set $`\partial G`$. The theorem `exists_gen_of_isPureO` in [Sequences.lean](../../lean/Conjectures/PureOUnimodality/Sequences.lean) passes from a pure O-sequence to a set of generators. The weights $`\omega`$ and $`q`$ of the text are doubled.

* **Section 1.** The divisors of the example are counted by the kernel, in [Examples.lean](../../lean/Conjectures/PureOUnimodality/Examples.lean).
* **Lemma 1 and Lemma 3** are `lam_mono`, `om_le_erase` and `om_le_of_peelable` in [Local.lean](../../lean/Conjectures/PureOUnimodality/Local.lean). Table 1 is checked by the kernel.
* **Lemma 2** is `hOne_of_card`, and inequality (1) is `charge`, both in [FiveVariables.lean](../../lean/Conjectures/PureOUnimodality/FiveVariables.lean).
* **Lemma 5** is `exists_core` in [Core.lean](../../lean/Conjectures/PureOUnimodality/Core.lean). **Lemma 6** is in [Small.lean](../../lean/Conjectures/PureOUnimodality/Small.lean).
* **Sections 5 and 6** are in [Links.lean](../../lean/Conjectures/PureOUnimodality/Links.lean).
* **Section 7** is in [Variables.lean](../../lean/Conjectures/PureOUnimodality/Variables.lean) and [Positive.lean](../../lean/Conjectures/PureOUnimodality/Positive.lean). **Proposition 4** is `om_bound`.
* The theorem follows from Proposition 4 in `no_dip` in [Twelve.lean](../../lean/Conjectures/PureOUnimodality/Twelve.lean).
* Of Hibi's inequalities only $`h_1\le h_2`$ for $`e\ge3`$ is needed. It is `IsPureO.one_le_two` in [General.lean](../../lean/Conjectures/PureOUnimodality/General.lean), proved by counting. That file also proves unimodality in at most two variables and in socle degree at most three.

## Not covered

* The hypotheses above are not proved. In particular the search program for five variables and socle degree five, and the argument that its search is complete, are not formalized.
* Hibi's inequalities are not proved in general.
