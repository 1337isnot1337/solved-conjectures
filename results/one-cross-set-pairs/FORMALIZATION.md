# Lean formalization of the bound for 1-cross intersecting set pair systems

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3675) with Claude Opus 5.6.

The module [`Conjectures.OneCrossSetPairs`](../../lean/Conjectures/OneCrossSetPairs.lean) proves the results of [the written proof](PROOF.md): Theorem 1 with its consequence for the limit, and Corollary 5. No published theorem is assumed. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Main statement

There is an absolute $`\varepsilon\gt0`$ such that every 1-cross intersecting set pair system with set sizes at most $`a`$ and $`b`$ has at most $`e^{(1-\varepsilon)\sqrt{ab}}`$ pairs.

**Lean excerpt**

```lean
theorem exists_rate : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ (ι : Type*) (α : Type*) [Fintype ι]
    [DecidableEq α] (a b : ℕ) (A B : ι → Finset α), OneCross a b A B →
    (Fintype.card ι : ℝ) ≤ Real.exp ((1 - ε) * √((a : ℝ) * b))
```

The statement also covers $`a=0`$ and $`b=0`$, where the bound is 1.

## Definitions

**Lean excerpt**

```lean
structure OneCross {ι α : Type*} [DecidableEq α] (a b : ℕ) (A B : ι → Finset α) : Prop where
  card_left : ∀ i, (A i).card ≤ a
  card_right : ∀ i, (B i).card ≤ b
  self : ∀ i, (A i ∩ B i).card = 0
  cross : ∀ i j, i ≠ j → (A i ∩ B j).card = 1

def HasSystem (m a b : ℕ) : Prop := ∃ A B : Fin m → Finset ℕ, OneCross a b A B

noncomputable def maxSize (a b : ℕ) : ℕ := sSup {m | HasSystem m a b}
```

- `maxSize a b` is $`m(a,b,1)`$. By `maxSize_isGreatest` the maximum is attained, so the supremum has its usual meaning.
- `HasSystem` uses the ground set `ℕ`. By `hasSystem_of` every system over another ground set and a finite index set gives such a system of the same size.

## Other results

| Lean theorem | Statement |
| --- | --- |
| `maxSize_le_const_mul_exp` | Theorem 1: there are absolute constants $`\varepsilon\gt0`$ and $`C`$ with $`m(a,b,1)\le Ce^{(1-\varepsilon)\sqrt{ab}}`$ for all $`a,b`$ |
| `maxSize_le_exp` | Corollary 5: there is an absolute $`\varepsilon\gt0`$ with $`m(a,b,1)\le e^{(1-\varepsilon)\sqrt{ab}}`$ for all $`a,b`$ |
| `maxSize_le_exp_of_const`, `limit_le_of_const` | Every $`\varepsilon`$ that is valid in Theorem 1 with some constant $`C`$ is valid without the constant, and gives the limit bound $`e^{1-\varepsilon}`$ |
| `maxSize_le_exp_sqrt` | The bound $`m(a,b,1)\le e^{\sqrt{ab}}`$ of King, Van Magnan and Palmer |
| `maxSize_zero_left`, `maxSize_one_one` | The small cases $`m(0,b,1)=1`$ and $`m(1,1,1)=2`$ |
| `maxSize_mul_le` | $`m(a,b,1)\,m(a',b',1)\le m(a+a',b+b',1)`$, by the product construction of Füredi, Gyárfás and Király |
| `tendsto_growth` | The sequence $`m(n,n,1)^{1/n}`$ converges |
| `exists_limit` | For some $`\varepsilon\gt0`$ the limit $`L`$ satisfies $`\sqrt5\le L\le e^{1-\varepsilon}\lt e`$ |
| `limit_lt_e` | For some $`\varepsilon\gt0`$ the limit is at most $`e-\varepsilon`$. This answers Problem 6 of King, Van Magnan and Palmer |

The lower bound $`\sqrt5`$ is the known one. It comes from powers of a system of five pairs on a pentagon.

## How the proof is organized

| Part | Lean file |
| --- | --- |
| The matrix of the orthogonal projection onto a column space | [`Projection.lean`](../../lean/Conjectures/OneCrossSetPairs/Projection.lean) |
| Lemma 2, and the mean square deviation of the column sums | [`ZeroOne.lean`](../../lean/Conjectures/OneCrossSetPairs/ZeroOne.lean) |
| Proposition 3 | [`TwoScales.lean`](../../lean/Conjectures/OneCrossSetPairs/TwoScales.lean) |
| The inequality of Karamata type and the tent functions | [`Comparison.lean`](../../lean/Conjectures/OneCrossSetPairs/Comparison.lean) |
| The gain on every scale | [`Scales.lean`](../../lean/Conjectures/OneCrossSetPairs/Scales.lean) |
| The passage from systems to matrices | [`System.lean`](../../lean/Conjectures/OneCrossSetPairs/System.lean) |
| The product construction, the limit and the final theorems | [`OneCrossSetPairs.lean`](../../lean/Conjectures/OneCrossSetPairs.lean) |

## Differences from the written proof

- **Proposition 3** is proved for ranks at most $`3q`$ and $`4q`$ with the explicit value $`\delta_0=5000^{-2}`$. The projection in Lemma 2 has trace at most $`r`$ instead of rank exactly $`r`$. So Lemma 2 becomes an upper bound for $`\|C_r-s\Pi\|^2`$, which is enough. The exceptional indices are found from one estimate: the numbers $`x_i=\sqrt{s\pi_i}`$ and $`y_i=\sqrt{c_i/s}`$ satisfy $`x_iy_i\ge1`$, and this gives

```math
\sum_i\left((x_i-1)^2+(y_i-1)^2\right)\le\delta m .
```

- **Section 4** does not use a smooth function. The comparison sequence is $`m^2/(\ell(\ell+1))`$ plus the differences of one small tent function for every scale $`4^j`$. In Lean all weights are divided by $`m^2`$. The Karamata step needs only that the weights $`w_\ell`$ are nonincreasing, so the comparison sequence need not be monotone. Lemma 4 is therefore not stated in Lean in its written form with a convex function $`g`$.
- **Order of the points.** Lean numbers the points and the matrices from 0.

## Coverage

Theorem 1, its consequence for the limit and Corollary 5 are fully proved. The Lean statements only assert that $`\varepsilon`$ exists and give no value for it. The exact value of the limit stays open. The [finite check](check_matrices.py) is not part of the formalization.
