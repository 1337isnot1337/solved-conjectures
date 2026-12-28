# Lean formalization of the torus spine theorem

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3674) with Claude Opus 5.6.

Everything stated as a theorem in the [written proof](PROOF.md) is proved in Lean 4 with Mathlib: Theorem 1, Corollary 2 with both bounds, Proposition 3, and the negative answer to Alon's question. No published result is assumed. Alon's upper bound is proved in Lean too, for every side $`m\ge3`$, odd or even. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

The main file is [AlonTorusSpine.lean](../../lean/Conjectures/AlonTorusSpine.lean). The definitions are in [Defs.lean](../../lean/Conjectures/AlonTorusSpine/Defs.lean).

## Definitions

- `torus m d` is the graph on `Fin d → ZMod m` in which two distinct vertices are adjacent when one coordinate changes by $`+1`$ or $`-1`$ and all others agree. `lattice d` is the same graph on `Fin d → ℤ`.
- `IsLift w c` says that the lattice walk `w` reduces modulo $`m`$, vertex by vertex, to the torus walk `c`.
- `IsNontrivial c` says that the closed walk `c` has a lift that is not closed. For $`m\ge3`$ every walk has a lift from every starting point above its first vertex (`exists_lift`), and all lifts have the same displacement (`IsLift.displacement_unique`). So it does not matter which lift is used (`isNontrivial_iff_forall`).
- `IsSpine m d S` says that the finite set `S` meets every cycle (Mathlib's `IsCycle`) that is nontrivial.
- `spineNumber m d` is the least size of such a set, written $`S_1(m,d)`$ in the text. `exists_minimal_spine` shows that the minimum is attained.

## Theorems

**Theorem 1.** For all $`m\ge3`$ and $`d\ge1`$,

```math
S_1(m,d)\ \ge\ \frac{\log(2d+1)}{4+(10d+2)\frac{\log(2d+1)}m}\ m^{d-1}.
```

**Lean excerpt**

```lean
theorem theorem_one {m d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d) :
    Real.log (2 * d + 1) / (4 + (10 * d + 2) * (Real.log (2 * d + 1) / m)) * (m : ℝ) ^ (d - 1)
      ≤ spineNumber m d
```

`theorem_one_large_side` is the bound $`S_1(m,d)\ge\frac15\log(2d+1)\,m^{d-1}`$ for $`m\ge(10d+2)\log(2d+1)`$. Both are in [Lower.lean](../../lean/Conjectures/AlonTorusSpine/Lower.lean).

**Corollary 2.** `corollary_two_lower` gives the lower bound for all $`m\ge3`$ and $`d\ge2`$ with the constant $`c'=\frac1{200}`$. `corollary_two_order` gives the exact order: for every $`\varepsilon\gt0`$ there are positive constants $`c`$ and $`C`$ that work for all $`m\ge3`$ and $`d\ge2`$ with $`m\ge d^\varepsilon`$.

**Lean excerpt**

```lean
theorem corollary_two_lower {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d) :
    1 / 200 * Real.log (min m d : ℕ) * (m : ℝ) ^ (d - 1) ≤ spineNumber m d

theorem corollary_two_order (ε : ℝ) (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m d : ℕ, 3 ≤ m → 2 ≤ d → (d : ℝ) ^ ε ≤ m →
      c * Real.log d * (m : ℝ) ^ (d - 1) ≤ spineNumber m d ∧
      (spineNumber m d : ℝ) ≤ C * Real.log d * (m : ℝ) ^ (d - 1)
```

**Alon's upper bound.** `spineNumber_upper` in [Upper.lean](../../lean/Conjectures/AlonTorusSpine/Upper.lean) proves $`S_1(m,d)\le24\,(\log d)\,m^{d-1}`$ for all $`m\ge3`$ and $`d\ge2`$. The theorem is Alon's.

**Lean excerpt**

```lean
theorem spineNumber_upper {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d) :
    (spineNumber m d : ℝ) ≤ 24 * Real.log d * (m : ℝ) ^ (d - 1)
```

**Alon's question.** His torus $`G(n,d)`$ has side $`2n`$ with $`n\gt2`$. No absolute constant bounds the size of the smallest spine divided by $`(2n)^{d-1}`$. `exceeds_every_constant` says more: for every constant there is a dimension in which the bound fails for all large sides.

**Lean excerpt**

```lean
theorem alon_question :
    ¬ ∃ C : ℝ, ∀ n d : ℕ, 3 ≤ n → 2 ≤ d →
      (spineNumber (2 * n) d : ℝ) ≤ C * ((2 * n : ℕ) : ℝ) ^ (d - 1)
```

The simple bound $`S_1(m,d)\ge m^{d-1}`$ from the landing page is `pow_le_spineNumber`, for $`m\ge3`$ and $`d\ge1`$. The trivial bound $`S_1(m,d)\le m^d`$ is `spineNumber_le_pow`. `exists_nontrivial_cycle` shows that nontrivial cycles exist, so the condition on spines is not empty.

## How the proof follows the text

- **Step 1**, in [Isoperimetry.lean](../../lean/Conjectures/AlonTorusSpine/Isoperimetry.lean). `plunnecke_petridis` is the Fact, derived from Mathlib's Plünnecke–Petridis inequality. `isoperimetry` and `log_div_le_growth` are Proposition 3.
- **Step 2**, in [Lift.lean](../../lean/Conjectures/AlonTorusSpine/Lift.lean). Instead of decomposing a closed walk into cycles, the Lean proof uses induction on the length of a lattice walk that avoids the spine and whose ends have the same image. The set $`D`$ is a union of components of the preimage of the complement, one from each class under translation by $`m\mathbb Z^d`$.
- **Step 3**, in [Kernel.lean](../../lean/Conjectures/AlonTorusSpine/Kernel.lean), [Level.lean](../../lean/Conjectures/AlonTorusSpine/Level.lean) and [Lower.lean](../../lean/Conjectures/AlonTorusSpine/Lower.lean). The distribution $`K`$ is a product measure. The integral over the levels becomes the choice of one level that is at least as good as the average. The path from $`x_0+z`$ to $`x_0+z'`$ is any walk of length $`\sum_i\lvert z_i-z_i'\rvert`$, and the bound for $`q(y)`$ comes from one suitable $`z`$ instead of the sum of squares.
- **Slicing**, in [Slice.lean](../../lean/Conjectures/AlonTorusSpine/Slice.lean). `pow_mul_spineNumber_le` is the inequality $`S_1(m,d)\ge m^{d-d'}S_1(m,d')`$.
- **Upper bound.** The text cites Alon for even sides and passes to odd sides by contracting an edge. The Lean proof treats all sides at once. It uses a level set of a product function, as in Section 4.2 of Alon's paper but with a simpler weight, and removes translates of this set one after the other. Each translate is chosen by averaging, in place of Alon's random sequence.

## Not covered

The inequality $`S_1(m,d)/m^d\le S_1(m-1,d)/(m-1)^d`$ for odd $`m\ge7`$, a step in the text's proof of the upper bound, is not formalized because the Lean proof does not need it. The statements about earlier work and the numerical test are outside the formalization.
