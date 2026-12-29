# Lean formalization of the depth of flats in the stretched grid

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3851) contributed the Lean formalization with Claude Opus 5.6. The written proof is by Claude and Cinna Davis.

Both theorems of the [written proof](PROOF.md) are proved in Lean 4 with Mathlib, together with its gluing lemma and its proposition on families of affine functions. No published theorem is assumed. The axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Main Lean source](../../lean/Conjectures/StretchedGridFlats.lean)

## Definitions

- `IsFlat k F`: the affine subspace $`F`$ of $`\mathbb R^d`$ is nonempty and its direction has dimension $`k`$.
- `IsClosedHalfspace γ`: the set $`\gamma`$ is $`\{x : c\le f(x)\}`$ for a nonzero linear functional $`f`$ and a real number $`c`$.
- `depth S F`: the smallest number of points of the finite set $`S`$ in a closed halfspace that contains $`F`$. For $`k\lt d`$ the theorem `exists_halfspace_eq_depth` shows that some halfspace attains it.
- `gridScale d m`: the numbers $`K_1=2d`$ and $`K_{b+1}=K_b^m`$, indexed from zero.
- `stretchedGrid d m`: the set of the points $`(K_1^{a_1},\dots,K_d^{a_d})`$ with $`0\le a_b\le m-1`$. By `card_stretchedGrid` it has $`m^d`$ points.

## Theorems

**Theorem 1** is `depth_stretchedGrid_le`. For $`0\le k\le d-1`$ and $`\varepsilon\gt0`$ there is an $`m_0`$ such that for all $`m\ge m_0`$ every $`k`$-flat has depth at most the following number in the stretched grid.

```math
\Bigl(\frac{k+1}{k+d+1}+\varepsilon\Bigr)m^d
```

**Lean excerpt**

```lean
theorem depth_stretchedGrid_le {d k : ℕ} (hk : k < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ F : AffineSubspace ℝ (Fin d → ℝ), IsFlat k F →
      (depth (stretchedGrid d m) F : ℝ) ≤ ((k + 1 : ℝ) / (k + d + 1) + ε) * (m : ℝ) ^ d
```

**Theorem 2** is `exists_points`. For $`d\ge1`$ and every $`n`$ there is a set of $`n`$ points in $`\mathbb R^d`$ in which every $`k`$-flat with $`0\le k\lt d`$ has depth at most the following number.

```math
\frac{k+1}{k+d+1}\,n+2^d-1
```

The Lean statement is slightly stronger than the written one: one set works for all $`k\lt d`$, and the error is $`2^d-1`$ instead of $`2^d`$.

**Lean excerpt**

```lean
theorem exists_points {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∃ S : Finset (Fin d → ℝ), #S = n ∧ ∀ k < d, ∀ F : AffineSubspace ℝ (Fin d → ℝ), IsFlat k F →
      (depth S F : ℝ) ≤ (k + 1 : ℝ) / (k + d + 1) * n + (2 ^ d - 1)
```

The consequence for the centerflat conjecture is `centerflat_constant_le`: if every finite set $`S`$ in $`\mathbb R^d`$ has a $`k`$-flat of depth at least $`c\,|S|-C`$, then $`c\le\frac{k+1}{k+d+1}`$.

**Lemma 3** is `gluing_lemma`, and **Proposition 4** is `exists_family`, both in the [file with these statements](../../lean/Conjectures/StretchedGridFlats/Statements.lean). They hold over every ordered field, not only over real closed fields.

- In the lemma the norm is the maximum norm of a basis. The assumptions $`\Delta\ge1`$, and $`\Delta''=0`$ for $`U=0`$, are not needed.
- In the proposition the structure `GoodSystem` is the good scaled system of the text. The numbers $`\Delta_{k,d}`$ and $`\Gamma_{k,d}`$ are `dep d r` and `siz d r`, where $`r=d-k`$ is the dimension of the space of functions. The theorems `dep_siz_eq` and `dep_siz_boundary` give their values. A pair in the finite set `E` stands for one exceptional layer.

## How the proof differs from the text

- The text reduces a scaled system to a residue field. The Lean proof stays in one ordered field and shows by induction that all margins and their inverses lie in the given convex subrings ([induction step](../../lean/Conjectures/StretchedGridFlats/Step.lean), [induction](../../lean/Conjectures/StretchedGridFlats/Induction.lean)).
- The gluing lemma has [explicit margins](../../lean/Conjectures/StretchedGridFlats/Glue.lean), so it needs neither compactness nor Tarski's theorem. Farkas' lemma, reused from another module of the package, gives the version without margins.
- The passage to the real numbers uses [germs of real sequences](../../lean/Conjectures/StretchedGridFlats/Transfer.lean) along an ultrafilter. For Theorem 2 the point sets are real from the start, so Tarski's theorem is not needed there either.

## Not covered

The reduction of a scaled system to its residue field in Section 2 of the text is not formalized, since the Lean proof does not use it. The existence of a $`k`$-flat of this depth in every point set is not claimed. It is known for $`k\in\{0,d-2,d-1\}`$ and open for $`1\le k\le d-3`$.
