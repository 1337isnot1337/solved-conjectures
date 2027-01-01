# Lean formalization of the maximal triangle-free colouring results

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3935) with Claude Sonnet 5.6.

**Status: partial.** Lean proves the bounds in Theorem 1 of [COLUMNS.md](COLUMNS.md) without additional hypotheses. The construction in Theorem 2 assumes the continuum hypothesis (CH). The separate extension theorem for Problem 5.5 assumes $`\aleph_1\lt\mathrm{cov}(\mathcal M)`$. Lean does not formalize the Sacks model of [SACKS.md](SACKS.md) or any consistency statement. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/MaximalTriangleFreeColourings.lean), with the parts in [lean/Conjectures/MaximalTriangleFreeColourings](../../lean/Conjectures/MaximalTriangleFreeColourings).

## Main statements

All names are in the namespace `TriangleFreeColourings`.

**Lean excerpt**

```lean
theorem maximal_bounds :
    (∀ (X : Type) (c : X → X → ℕ), IsMaximal c → covMeagre ≤ #X) ∧
      ∃ (X : Type) (c : X → X → ℕ), IsMaximal c ∧ #X = 𝔠

theorem exists_isMaximal_of_continuum_eq (CH : (𝔠 : Cardinal.{0}) = ℵ_ 1) :
    ∃ (X : Type) (c : X → X → ℕ), IsMaximal c ∧ #X = ℵ_ 1

theorem exists_isMaximal_without_labels (CH : (𝔠 : Cardinal.{0}) = ℵ_ 1) :
    ∃ c : Omega1 → Omega1 → ℕ, IsMaximal c ∧ ColumnBound c 3 ∧
      ∀ X : Set Omega1, ¬X.Countable → ¬HasLabels c X

theorem exists_extension_of_aleph_one_lt_covMeagre {X : Type} {c : X → X → ℕ}
    (hs : ∀ x y, c x y = c y x) (hf : TriangleFree c) (hX : #X ≤ ℵ_ 1) (h : ℵ_ 1 < covMeagre) :
    ∃ d : X → ℕ, TriangleFree (extend c d)
```

A colouring is a symmetric function `c : X → X → ℕ`; values on the diagonal are not used. `IsMaximal c` says that `c` is triangle-free and that every `d : X → ℕ` creates a monochromatic triangle on a new vertex; `triangleFree_extend_iff` connects this to extensions by one vertex. `covMeagre` is the least number of meagre subsets of `ℕ → ℕ` covering it. `Omega1` is the set of countable ordinals. `HasLabels c X` says that `X` carries binary labels as in (1) of the written text, which is the same as a restriction isomorphic to a δ-colouring.

## The written proof, step by step

| COLUMNS.md | Lean name |
|---|---|
| The infinite Ramsey step | `finite_of_palette` |
| The countable set of centres | `exists_centres` |
| Theorem 1, lower bound | `covMeagre_le_mk` |
| Theorem 1, upper bound | `isMaximal_delta` |
| Problem 5.3 under CH | `exists_isMaximal_of_continuum_eq` |
| Problem 5.5 | `exists_extension_of_aleph_one_lt_covMeagre` |
| Filling one column | `exists_goodColumn` |
| Requests and tests, and the schedule | `Request`, `Test`, `mk_request`, `mk_test`, `exists_schedule` |
| Verifying maximality | `isMaximal_colouring` |
| Verifying the tests | `exists_test_of_labels`, `exists_isMaximal_without_labels` |
| Two earlier neighbours suffice | `exists_isMaximal_columnBound_two` |
| One earlier neighbour does not | `not_isMaximal_of_columnBound_one` |

Where Lean differs from the written text:

- A request stores the set `R` of colours with infinitely many preimages under `f` without requiring `R` to be all of them. The verification of maximality uses `R` as in the text.
- Martin's axiom is not stated. Problem 5.5 is proved from $`\aleph_1\lt\mathrm{cov}(\mathcal M)`$, which is the only consequence of $`\mathrm{MA}_{\aleph_1}`$ that the written proof uses.
- The optimality of two is stated for every symmetric colouring of the countable ordinals with at most one earlier neighbour of each colour.

## What is not formalized

- The independence statements of Problem 5.3, which also need the relative consistency of CH and of Martin's axiom.
- The model of [SACKS.md](SACKS.md) with $`m=\aleph_1\lt 2^{\aleph_0}`$.
