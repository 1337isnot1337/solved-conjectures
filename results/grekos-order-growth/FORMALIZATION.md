# Lean formalization of the typical deletion order bounds

The written theorem says $`2h-2\le S(h)\le 2h-1`$ for $`h\ge3`$. The module `GrekosOrderGrowth` proves the upper bound $`S(h)\le 2h-1`$ for every $`h\ge2`$ with no conditions. It reduces the lower bound to the existence of one suitable basis. It also proves the [cyclic group lemma](cover.md), the first step of the lower-bound construction. The [digit construction](blocks.md) and the [omission construction](construction.md), which produce the basis, are **not** formalized. So the lower bound is proved only conditionally, and the formalization is **partial**.

## Definitions

Sets are subsets of $`\mathbb Z`$, and $`k\bullet A`$ is Mathlib's pointwise $`k`$-fold sumset. `Cof X` means $`X`$ contains every sufficiently large integer.

- `order A` models $`G(A)`$. It is the infimum in $`\mathbb N\cup\{\infty\}`$ of the positive $`h`$ with `Cof (h • A)`, and it is $`\infty`$ when there is no such $`h`$.
- `typicalOrder A` is `limsup (fun a => order (A \ {a})) (atTop ⊓ 𝓟 A)`, that is, $`\limsup_{a\to\infty,\,a\in A}G(A\setminus\{a\})`$.
- `S h` is the supremum of `typicalOrder A` over sets $`A`$ that are bounded below and satisfy `order A ≤ h`. An upper bound on this supremum bounds the maximum in the written definition. A lower bound given by one explicit $`A`$ shows the maximum reaches that value.

**Lean excerpt**

```lean
noncomputable def order (A : Set ℤ) : ℕ∞ :=
  ⨅ (h : ℕ) (_ : 0 < h ∧ Cof (h • A)), (h : ℕ∞)

noncomputable def typicalOrder (A : Set ℤ) : ℕ∞ :=
  limsup (fun a => order (A \ {a})) (atTop ⊓ 𝓟 A)

noncomputable def S (h : ℕ) : ℕ∞ :=
  ⨆ (A : Set ℤ) (_ : BddBelow A) (_ : order A ≤ h), typicalOrder A
```

## Proved theorems

`GrekosOrderGrowth.bad_finite` is the core of the [upper bound](upper.md). If $`m\ge1`$ and $`(m+1)A`$ contains every large integer, then only finitely many $`c\in A`$ make $`(2m+1)(A\setminus\{c\})`$ fail to contain every large integer. The proof follows the written argument: reflection, an added negative variable, the product Ramsey step, the iterated shift sets, the grid count and the final repair.

`GrekosOrderGrowth.typicalOrder_le` and `GrekosOrderGrowth.S_le` give the upper bound.

**Lean excerpt**

```lean
theorem typicalOrder_le {A : Set ℤ} {h : ℕ} (h2 : 2 ≤ h) (hA : order A ≤ h) :
    typicalOrder A ≤ ((2 * h - 1 : ℕ) : ℕ∞)

theorem S_le (h : ℕ) (h2 : 2 ≤ h) : S h ≤ ((2 * h - 1 : ℕ) : ℕ∞)
```

`GrekosOrderGrowth.le_S_of_basis` reduces the lower bound to one basis. Let $`A`$ be bounded below with $`G(A)\le h`$. Suppose infinitely many $`b\in A`$ leave a set $`A\setminus\{b\}`$ whose $`(2h-3)`$-fold sumset misses arbitrarily large integers. Then $`S(h)\ge 2h-2`$. `GrekosOrderGrowth.LowerConstruction h` states that such an $`A`$ exists. `GrekosOrderGrowth.bounds_of_construction` gives both bounds under that hypothesis.

**Lean excerpt**

```lean
def LowerConstruction (h : ℕ) : Prop :=
  ∃ A : Set ℤ, BddBelow A ∧ order A ≤ h ∧
    {b | b ∈ A ∧ ¬ Cof ((2 * h - 3) • (A \ {b}))}.Infinite

theorem bounds_of_construction (h : ℕ) (h3 : 3 ≤ h) (hc : LowerConstruction h) :
    ((2 * h - 2 : ℕ) : ℕ∞) ≤ S h ∧ S h ≤ ((2 * h - 1 : ℕ) : ℕ∞)
```

`GrekosOrderGrowth.cyclic` is the [cyclic group lemma](cover.md) with $`v=h-1`$. There are $`M>8h`$ and a set $`B`$ of residues containing $`0`$ such that $`vB=\mathbb Z/M\mathbb Z`$ and $`\big((v-1)B-(v-1)B\big)\cap[2h,6h]=\varnothing`$. The proof uses the Haight–Ruzsa induction on prime coordinates and the Chinese remainder theorem. It lives in the submodule `Conjectures.GrekosOrderGrowth.Cyclic`.

**Lean excerpt**

```lean
theorem cyclic (h : ℕ) (h3 : 3 ≤ h) :
    ∃ M : ℕ, 8 * h < M ∧ ∃ B : Finset ℕ, (∀ β ∈ B, β < M) ∧ 0 ∈ B ∧
      (∀ t : ℕ, ∃ β : Fin (h - 1) → ℕ, (∀ k, β k ∈ B) ∧ (∑ k, β k) % M = t % M) ∧
      (∀ x y : Fin (h - 2) → ℕ, (∀ k, x k ∈ B) → (∀ k, y k ∈ B) → ∀ t : ℤ,
        2 * h ≤ t → t ≤ 6 * h → ¬ ((∑ k, (x k : ℤ)) - ∑ k, (y k : ℤ) ≡ t [ZMOD M]))
```

## Coverage

- The upper bound $`S(h)\le 2h-1`$ is fully formalized, for $`h\ge2`$.
- The lower bound $`S(h)\ge 2h-2`$ is formalized only conditionally, through the hypothesis `LowerConstruction h`. The cyclic group lemma is proved. Still missing: the block digits and marks of [blocks.md](blocks.md), the stage invariant and omission operation of [construction.md](construction.md), and the limit set. Together these would discharge `LowerConstruction h`.
- The stronger statement that prescribes deletion orders for all index sets $`J`$ is not formalized.

## Checks

`lake build Conjectures.GrekosOrderGrowth` succeeds. Both files also compile with `lake env lean -DwarningAsError=true`. Every `#print axioms` line at the end of the module reports only `propext`, `Classical.choice` and `Quot.sound`. The module has no `sorry` and declares no axioms. It is not yet imported by `lean/Conjectures.lean`.

[Lean source](../../lean/Conjectures/GrekosOrderGrowth.lean), [cyclic lemma source](../../lean/Conjectures/GrekosOrderGrowth/Cyclic.lean)
