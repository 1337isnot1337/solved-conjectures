# Lean formalization of the typical deletion order bounds

The [Lean theorems](../../lean/Conjectures/GrekosGrowthEstimate.lean) `S_bounds` and `S_limit` give $`2h-2\le S(h)\le 2h-1`$ for $`h\ge3`$ and $`S(h)/h\to 2`$. The lower bound comes from a single basis on which one can prescribe the orders after deleting any subset of a sequence of marks. The proof leaves open [which endpoint occurs for each order](https://github.com/1337isnot1337/solved-conjectures/issues/1620).

## Definitions

Sets are subsets of $`\mathbb Z`$, and $`k\bullet A`$ is Mathlib's pointwise $`k`$-fold sumset. `Cof X` means $`X`$ contains every sufficiently large integer.

- `order A` models $`G(A)`$. It is the infimum in $`\mathbb N\cup\{\infty\}`$ of the positive $`h`$ with `Cof (h • A)`, and it is $`\infty`$ when there is no such $`h`$.
- `typicalOrder A` is `limsup (fun a => order (A \ {a})) (atTop ⊓ 𝓟 A)`, that is, $`\limsup_{a\to\infty,\,a\in A}G(A\setminus\{a\})`$.
- `S h` is the supremum of `typicalOrder A` over sets $`A`$ that are bounded below and satisfy `order A ≤ h`. For $`h\ge3`$, `GrekosOrderGrowth.S_attained` proves that some basis attains this supremum. This justifies the maximum in the written definition.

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

`GrekosOrderGrowth.bad_finite` is the core of the [upper bound](upper.md). If $`m\ge1`$ and $`(m+1)A`$ contains every large integer, then only finitely many $`c\in A`$ make $`(2m+1)(A\setminus\{c\})`$ fail to contain every large integer. The [Lean proof](../../lean/Conjectures/GrekosOrderGrowth.lean) uses reflection and a product Ramsey argument to construct the grid that repairs an exceptional deletion.

`GrekosOrderGrowth.typicalOrder_le` and `GrekosOrderGrowth.S_le` give the upper bound.

**Lean excerpt**

```lean
theorem typicalOrder_le {A : Set ℤ} {h : ℕ} (h2 : 2 ≤ h) (hA : order A ≤ h) :
    typicalOrder A ≤ ((2 * h - 1 : ℕ) : ℕ∞)

theorem S_le (h : ℕ) (h2 : 2 ≤ h) : S h ≤ ((2 * h - 1 : ℕ) : ℕ∞)
```

`GrekosOrderGrowth.le_S_of_basis` reduces the lower bound to one basis. Let $`A`$ be bounded below with $`G(A)\le h`$. Suppose infinitely many $`b\in A`$ leave a set $`A\setminus\{b\}`$ whose $`(2h-3)`$-fold sumset misses arbitrarily large integers. Then $`S(h)\ge 2h-2`$. `GrekosOrderGrowth.LowerConstruction h` states that such an $`A`$ exists. The [construction theorem](../../lean/Conjectures/GrekosGrowthEstimate.lean) `lower_construction` proves this assertion for every $`h\ge3`$. Applying `bounds_of_construction` then gives both bounds.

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

## One basis for every subset of the marks

The [block lemma](../../lean/Conjectures/GrekosGrowthGroups.lean) `new_block` introduces the next mark. The [omission step](../../lean/Conjectures/GrekosGrowthConstruction.lean) `make_gap` constructs a target that loses its short representations when the designated mark is removed. The [limit argument](../../lean/Conjectures/GrekosGrowthLimit.lean) uses the fact that a sum of nonnegative integers representing a target can use only terms at most that target. Once the construction fixes this initial segment, later stages preserve the omission.

The [natural-number construction](../../lean/Conjectures/GrekosGrowthInfinite.lean) gives `prescribed_nat`. Its integer version `prescribed_order` uses indices starting at zero. The basis and the strictly increasing sequence of positive marks are chosen before the deletion set $`J`$, which can be empty, finite or infinite. The set of prescribed orders together with $`h`$ is nonempty and bounded in $`\mathbb N`$, so its supremum is its maximum. At that order the sumset contains every nonnegative integer.

**Lean excerpt**

```lean
theorem prescribed_order {h : ℕ} (hh : 3 ≤ h) (k : ℕ → ℕ)
    (hk : ∀ i, h ≤ k i ∧ k i ≤ 2*h-2) :
    ∃ A : Set ℤ, ∃ b : ℕ → ℤ,
      A ⊆ Set.Ici (0:ℤ) ∧ 0 ∈ A ∧ StrictMono b ∧ (∀ i, 0 < b i ∧ b i ∈ A) ∧
      ∀ J : Set ℕ,
        let l := sSup (insert h (k '' J))
        order (A \ b '' J) = (l : ℕ∞) ∧ l • (A \ b '' J) = Set.Ici (0:ℤ)
```

Taking every prescribed order equal to $`2h-2`$ gives infinitely many single deletions of that order in one basis. For $`h\ge3`$, [`real_bounds`](../../lean/Conjectures/GrekosGrowthReal.lean) shows that $`S(h)`$ is finite, so the conversion to a natural number in `S_limit` preserves its value.

## Uniform exceptional-set bound

For each $`h\ge2`$, [`GrekosOrderGrowth.Uniform.uniform_bound`](../../lean/Conjectures/GrekosUniformBound.lean) provides a constant $`K_h`$ independent of the abelian group and the sets $`T,A`$. Assume that every translate of $`T`$ differs from it by finitely many elements and that $`T\setminus hA`$ is finite. Then at most $`K_h`$ elements $`a\in A`$ make $`T\setminus (2h-1)(A\setminus\{a\})`$ infinite.

The semigroup specialization [`semigroup_bound`](../../lean/Conjectures/GrekosUniformBound.lean) takes $`T`$ as an additively closed subset of an abelian group $`G`$ with $`T-T=G`$. It assumes $`T\setminus(T+a)`$ is finite for each $`a\in T`$. The [translation lemma](../../lean/Conjectures/GrekosGrowthTranslatable.lean) passes from these translations to all differences. This gives the [exceptional-set bound](extension.md) in the group of differences.

## Checks

The [construction and limit report](https://github.com/1337isnot1337/solved-conjectures/issues/1597#issuecomment-7879828404) and the [uniform extension commit](https://github.com/1337isnot1337/solved-conjectures/commit/896420975016107c9d5d5761eec7ac3f0ee8989c) record successful Lean elaboration with warnings treated as errors. The [finite checks](REVIEW.md) concern the written construction.
