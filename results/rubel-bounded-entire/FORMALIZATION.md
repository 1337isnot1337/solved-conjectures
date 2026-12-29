# Lean formalization of the answer to Rubel’s question

This formalizes the sector and shrinking discs used in the [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rubel-bounded-entire/PROOF.md). [Sakari Toppila, Theorem 2 (1983)](https://www.acadsci.fi/mathematica/Vol08/vol08pp369-370.pdf#page=1) solved the original question using the positive real axis and unit discs.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3745) with Claude Opus 5.6.

The [written theorem](PROOF.md) is proved in Lean 4 with Mathlib without extra hypotheses. The main statement is `RubelBoundedEntire.rubel_counterexample`. The negative answer to the question itself is `RubelBoundedEntire.rubel_question_false`.

## Statements

`rubel_counterexample` says that the explicit set $`E`$ below is closed and that

1. some transcendental entire function is bounded on $`E`$;
2. some transcendental entire function is bounded away from 0 on $`\mathbb C\setminus E`$;
3. every entire function that is bounded on $`E`$ and bounded away from 0 on $`\mathbb C\setminus E`$ is constant.

**Lean excerpt**

```lean
theorem rubel_counterexample :
    IsClosed E ∧
    (∃ f, TranscendentalEntire f ∧ BoundedOn f E) ∧
    (∃ g, TranscendentalEntire g ∧ BoundedAwayFromZeroOn g Eᶜ) ∧
    ∀ h, Differentiable ℂ h → BoundedOn h E → BoundedAwayFromZeroOn h Eᶜ → ∃ c, ∀ z, h z = c
```

`rubel_question_false` denies the general statement of the question: it is not true that for every closed set with a function as in 1 and a function as in 2 there is one transcendental entire function with both properties.

**Lean excerpt**

```lean
theorem rubel_question_false :
    ¬ ∀ A : Set ℂ, IsClosed A →
      (∃ f, TranscendentalEntire f ∧ BoundedOn f A) →
      (∃ g, TranscendentalEntire g ∧ BoundedAwayFromZeroOn g Aᶜ) →
      ∃ h, TranscendentalEntire h ∧ BoundedOn h A ∧ BoundedAwayFromZeroOn h Aᶜ
```

## Definitions

`E` is the set of the written proof:

```math
E=\{0\}\cup\{z:|\arg(-z)|\le\pi/4\}\cup\bigcup_{n\ge1}\{z:|z-4^n|\le\exp(-(4^n)^n)\}.
```

By `E_eq` this is the set of all $`z=x+iy`$ with $`|y|\le-x`$ or $`|z-4^n|\le\exp(-4^{n^2})`$ for some $`n\ge1`$. The discs are disjoint from each other and from the sector (`disjoint_discs`, `disjoint_sector_disc`).

- `TranscendentalEntire f` means that `f` is complex differentiable on the whole plane and that no complex polynomial has the same values as `f`.
- `BoundedOn f A` means that there is a real $`C`$ with $`|f(z)|\le C`$ for all $`z\in A`$.
- `BoundedAwayFromZeroOn f A` means that there is a real $`c\gt0`$ with $`|f(z)|\ge c`$ for all $`z\in A`$.

## Differences from the written proof

The set and the theorem are the same. Some steps of the proof are different.

- *The two separate functions.* The written proof uses two infinite products. The Lean proof uses $`\exp(-z^2)`$, which has absolute value at most 1 on $`E`$, and the entire function $`\cosh\sqrt z`$, which has absolute value at least $`\frac15`$ off $`E`$. The theorem only asserts that such functions exist. The bounds for the two products are not formalized.
- *Step 1* (`exists_no_zeros`). In place of Jensen’s formula, the proof divides the normalised function by one linear factor and applies the maximum principle. If $`n\ge2`$ and there is a zero in the disc around $`4^n`$, this gives a point on the circle $`|z-4^n|=4^n/2`$ at which the function has absolute value at least $`\exp((4^n)^n)`$. Harnack’s inequality on explicit chains of discs then gives a contradiction for large $`n`$.
- *Step 2* (`Tame.constant`). In place of the Poisson representation in a half-plane, Harnack’s inequality on discs carries the bound at the points $`4^n`$ to all large points of the closed right half-plane. Near the boundary rays of the sector it bounds the logarithm of the absolute value by a constant times $`|z|`$ divided by the distance to the ray. A maximum principle on a triangle with a side on the ray (`norm_le_of_base_of_height`) turns this into a uniform bound. Liouville’s theorem finishes the proof.

Harnack’s inequality on discs (`harnack`) is proved from Mathlib’s Poisson integral formula.

## Not covered

The remarks at the end of the written proof are not formalized. In particular, the second remark, on a single function for the sector alone, is not covered.

## Sources

- [Main theorem and Step 2](../../lean/Conjectures/RubelBoundedEntire.lean)
- [The set and the two separate functions](../../lean/Conjectures/RubelBoundedEntire/Set.lean)
- [Step 1](../../lean/Conjectures/RubelBoundedEntire/NoZeros.lean)
- [Harnack’s inequality and the triangle lemma](../../lean/Conjectures/RubelBoundedEntire/Analysis.lean)

The two theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
