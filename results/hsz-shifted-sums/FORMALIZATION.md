# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3403) with Claude Sonnet 5.6.

Source: [HszShiftedSums.lean](../../lean/Conjectures/HszShiftedSums.lean), namespace `HszShiftedSums`.

**The formalization is partial.** The counterexamples and the degree-four theorem in the [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hsz-shifted-sums/PROOF.md) use only `propext`, `Classical.choice` and `Quot.sound`. The statement that five is the first failing degree for a principal second input takes Theorem 3.9 of Hà, Stokes and Zanello as an explicit hypothesis.

## Model

A monomial in $`n`$ variables is its exponent vector `Fin n → ℕ`, and divisibility is the pointwise order. An order ideal (`IsOrderIdeal`) is a finite nonempty set closed under divisors. It is pure (`IsPureOrderIdeal`) when all its maximal monomials have the same degree. `IsOSequence h` and `IsPureOSequence h` say that `h : ℕ → ℕ` counts such a set by degree, in any finite number of variables. `HasSocleDegree h e` says that $`h_e`$ is nonzero and all later entries vanish.

`Conjecture31 e` is Conjecture 3.1 of Hà, Stokes and Zanello in socle degree $`e`$, with first differences compared through $`\lceil e/2\rceil`$ and coefficients through $`e-1`$. `Principal31 e` restricts the second input to the divisors `Iic w` of one monomial $`w`$ of degree $`e-1`$.

## Counterexamples in every degree from five on

**Lean excerpt**

```lean
theorem conjecture31_false (e : ℕ) (he : 5 ≤ e) : ¬ Conjecture31 e
theorem principal31_false (e : ℕ) (he : 5 ≤ e) : ¬ Principal31 e
theorem counterexample (k : ℕ) :
    IsPureOSequence (famP k) ∧ HasSocleDegree (famP k) (k + 5) ∧
    IsPureOSequence (famQ k) ∧ HasSocleDegree (famQ k) (k + 5 - 1) ∧
    Dominated (k + 5) (famP k) (famQ k) ∧ ¬ IsPureOSequence (shiftedSum (famP k) (famQ k))
```

Here $`e=k+5`$. The sequence `famP k` counts the divisors of the squarefree monomial `uP (k + 5)` of degree $`e`$, and `famQ k` counts the divisors of `uQ k`, which is $`x^2y^2`$ times $`k`$ further variables. `example_five` checks the degree-five sum $`(1,6,12,13,7,2)`$. The theorem `shiftedSum_family_not_pure` excludes every pure realization in any number of variables, so it includes the finite search over pairs of quintics in the Python checker.

## Degree four

**Lean excerpt**

```lean
theorem degree_four_cubic (h : ℕ → ℕ) (hh : IsPureOSequence h) (hs : HasSocleDegree h 4)
    {m : ℕ} (w : Mono m) (hw : deg w = 3) (h1 : count (Iic w) 1 ≤ h 1) :
    IsPureOSequence (shiftedSum h (count (Iic w)))
theorem principal_four : Principal31 4
theorem least_principal_failure (thm39 : ∀ e, 1 ≤ e → e ≤ 3 → Conjecture31 e) :
    IsLeast {e | 1 ≤ e ∧ ¬ Principal31 e} 5
```

Only domination of the linear coefficients is used. The statement that five is the first failing degree for a principal second input is conditional: `thm39` is Theorem 3.9 of Hà, Stokes and Zanello, a published result that is not proved in Lean here.

## Differentiability and the earlier example

**Lean excerpt**

```lean
theorem family_unimodal (k : ℕ) : ∃ m, (∀ i < m, famH k i ≤ famH k (i + 1)) ∧
    ∀ i, m ≤ i → famH k (i + 1) ≤ famH k i
theorem family_differentiable (k m : ℕ) (hm : ∀ i < m, famH k i ≤ famH k (i + 1)) :
    ∃ d : ℕ → ℕ, IsOSequence d ∧ ∀ i, (d i : ℤ) = if i ≤ m then firstDiff (famH k) i else 0
theorem no_dominated_inputs_136 (h h' : ℕ → ℕ) (hh : IsOSequence h) (h'0 : h' 0 = 1)
    (dom : h' 1 ≤ h 1) : ¬ (shiftedSum h h' 1 = 3 ∧ shiftedSum h h' 2 = 6)
```

The last theorem is the remark in the [audit](AUDIT.md) that inputs dominated as in Conjecture 3.1 cannot produce a shifted sum beginning $`(1,3,6)`$.

## Not covered

The audit's remark that the sums are not matroid h-vectors relies on a published theorem about matroids of small type and is not formalized. The earlier disproof of assumption (b) by another author is cited, not reproduced. The degree-four question for general second inputs is open, as is Stanley's matroid conjecture.
