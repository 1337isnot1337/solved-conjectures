# Lean formalization of the results on interleaving points

Farzan Ahmed Hossain contributed this Lean formalization with Claude Opus 5.6. It covers the constant 13 and the lower bound on the moment curve. The later bound with constant 6 remains outside this development.

All numbered results of the [written proof](PROOF.md) are proved in Lean 4 with Mathlib: the Lemma of Section 1, Theorems 1, 2 and 3, and Corollaries 4 and 5. No theorem has an unproved result as a hypothesis. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

**Earlier work.** The linear bound was first proved by Infinilux, and that author also published a [Lean proof](https://github.com/Infinilux/xiaoti-kuangzuo/blob/91cba26b4065aa9e30a14266a05f8ec37e453b7a/adjacent-math/alternating-tverberg/lean/Tverberg32.lean) of a theorem on blocks with the constant 32 on 27 December 2026. The [review record](REVIEW.md#earlier-answer) gives the dates. The Lean files here were written from our written proof, without opening or using that code. They have the constant 13.

## Definitions

| Lean name | Meaning |
| --- | --- |
| `signChanges a` | number of sign changes of a finite real sequence, zeros left out: the pairs of positions with values of opposite sign and only zeros in between |
| `OrderAtMost q x` | along the finite sequence `x` of points every affine function changes sign at most `q` times |
| `CurveOfOrder q T γ` | `γ` is continuous and injective on the interval `T`, and every hyperplane contains at most `q` points of the curve |
| `IsConvexCurve d T γ` | the case `q = d` for curves in `EuclideanSpace ℝ (Fin d)` |
| `Interleaving T γ A B` | `A` and `B` are sets on the curve, and strictly between any two points of one of them there is a point of the other |
| `MeetsArcs T γ A B` | `B` has a point in every open arc between consecutive points of `A` |
| `MeetsAllArcs γ A B` | the same for all arcs into which `A` cuts a curve with parameter set the real line, also the two outer ones |
| `IsWeakNet r S N` | `N` meets the convex hull of every subset of `S` with at least `S.card / r` points |
| `invAckermann` | the function `α` of Section 4, the least `k ≥ 2` with `α_k x ≤ 3`. The source also allows `k = 1`, which changes the value only for `x ≤ 6` |
| `OrderTypeHomogeneous x` | all increasing `(d + 1)`-tuples of the sequence have the same nonzero orientation, given by a determinant |
| `tverbergNumber d r t` | the number `c_t(d, r)`, where at most `t` points are removed. For `n ≥ t` this is the same as removing exactly `t` points (`forcesAlternating_iff_card_eq`) |

`alpha k` is $`\alpha_{k+2}`$. It is defined as a number of iterations, and `alpha_succ` proves the recursion of the written text. `momentCurve_isConvexCurve` proves that the moment curve is a convex curve, and `momentCurve_orderTypeHomogeneous` that points in order along it are order-type homogeneous.

## Theorems

**The Lemma.** `sign_lemma` is the Lemma of Section 1 for a nonempty family of independent standard Cauchy variables, with the exact constant $`\delta`$. `delta_gt` proves $`\delta\gt0.0798`$.

**Theorem 3.** Let $`q\ge1`$ and let $`m\ge13q`$. If a sequence of order at most $`q`$ is divided into $`m`$ consecutive blocks, the convex hulls of all subfamilies with an index from every block have a common point. The monotone map `β` gives the block of an index.

**Lean excerpt**

```lean
theorem blocks_common_point {n m q : ℕ} (hq : 1 ≤ q) (x : Fin n → E) (hx : OrderAtMost q x)
    (β : Fin n → Fin m) (hβ : Monotone β) (hm : 13 * q ≤ m) :
    ∃ p : E, ∀ B : Set (Fin n), (∀ k, ∃ i ∈ B, β i = k) → p ∈ convexHull ℝ (x '' B)
```

**Theorem 1.** For a set $`A`$ of $`13d+1`$ points on a convex curve in $`\mathbb R^d`$ there is a point of the convex hull of $`A`$ that lies in the convex hull of every $`B`$ on the curve with a point in each arc between consecutive points of $`A`$.

**Lean excerpt**

```lean
theorem convex_curve_common_point {d : ℕ} (hd : 1 ≤ d) {T : Set ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (h : IsConvexCurve d T γ)
    (A : Finset (EuclideanSpace ℝ (Fin d))) (hA : (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ γ '' T)
    (hcard : A.card = 13 * d + 1) :
    ∃ x ∈ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d))),
      ∀ B ⊆ γ '' T, MeetsArcs T γ A B → x ∈ convexHull ℝ B
```

`convex_curve_interleaving` is the same conclusion for every set `B` interleaving with `A`, finite or not. `moment_curve_interleaving` states it for the moment curve, the setting of the question. `CurveOfOrder.exists_common_point` is the version for curves in a finite-dimensional real normed space that meet every hyperplane in at most $`q\ge1`$ points, with $`13q+1`$ points (Remark 1). Theorem 1 assumes $`d\ge1`$. For $`d=0`$, $`B=\varnothing`$ meets the arc condition but has empty convex hull.

**Theorem 2.** `moment_curve_lower_bound` gives, for every $`d\ge1`$, a set $`A`$ of $`\lfloor3d/2\rfloor-1`$ points on the moment curve and three sets of $`\lfloor3d/2\rfloor`$ points. Each of them interleaves with $`A`$ and has a point in every arc into which $`A`$ cuts the curve, and the three convex hulls have no common point. `moment_curve_lower_bound_param` states this with the parameters, with exactly one point in each arc.

**Lean excerpt**

```lean
theorem moment_curve_lower_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ (A : Finset (EuclideanSpace ℝ (Fin d))) (B : Fin 3 → Finset (EuclideanSpace ℝ (Fin d))),
      A.card = 3 * d / 2 - 1 ∧ (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ range (momentCurve d) ∧
      (∀ i, (B i).card = 3 * d / 2 ∧ Interleaving univ (momentCurve d) A (B i) ∧
        MeetsAllArcs (momentCurve d) A (B i)) ∧
      ⋂ i, convexHull ℝ (B i : Set (EuclideanSpace ℝ (Fin d))) = ∅
```

`no_common_point_succ` and `no_common_point_same` are the remarks after Theorem 2. For $`j=\lfloor3d/2\rfloor-1`$ there is a set $`A`$ of $`j`$ points on the moment curve such that no point lies in the convex hulls of all sets of size $`j+1`$ interleaving with $`A`$. The same holds with size $`j`$ in place of $`j+1`$.

**Corollary 4.** For each $`d\ge1`$ there is a constant $`C`$ that depends only on $`d`$ such that every finite nonempty set on a convex curve in $`\mathbb R^d`$ has, for every real $`r\ge1`$, a weak $`\frac1r`$-net of size at most $`r\cdot2^{C\alpha(r)^s\log_2\alpha(r)}`$ with $`s=\lfloor(J-2)/2\rfloor`$ and $`J=13d+1`$. In Lean $`\alpha`$ is taken at $`\lceil r\rceil`$.

**Lean excerpt**

```lean
theorem convex_curve_weak_net (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (T : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin d)), IsConvexCurve d T γ →
      ∀ S : Finset (EuclideanSpace ℝ (Fin d)), S.Nonempty →
        (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ γ '' T → ∀ r : ℝ, 1 ≤ r →
        ∃ N : Finset (EuclideanSpace ℝ (Fin d)), IsWeakNet r S N ∧
          (N.card : ℝ) ≤ r * 2 ^ (C * (invAckermann ⌈r⌉₊ : ℝ) ^ ((13 * d + 1 - 2) / 2) *
            Real.logb 2 (invAckermann ⌈r⌉₊))
```

**Corollary 5.** `tverbergNumber_zero_le` and `tverbergNumber_le` prove $`c_0(d,r)\le13dr`$ and $`c_t(d,r)\le r(t+13d)`$ for $`d,r\ge1`$ and $`t\ge0`$. The underlying statement holds for every length $`n\ge r(t+13d)`$. `OrderTypeHomogeneous.orderAtMost` proves that a homogeneous sequence has order at most $`d`$.

**Lean excerpt**

```lean
theorem alternating_tverberg {d r t n : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hn : r * (t + 13 * d) ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hx : OrderTypeHomogeneous x) (R : Finset (Fin n))
    (hR : R.card ≤ t) :
    ∃ p, ∀ j < r, p ∈ convexHull ℝ (x '' {i | (i : ℕ) % r = j ∧ i ∉ R})
```

## Differences from the written proof

- Corollary 4 uses Theorem 1.5 of [Alon, Kaplan, Nivasch, Sharir and Smorodinsky](https://doi.org/10.1145/1455248.1455252) on interval chains. The Lean proof does not assume it. It proves another bound, `stab_bound`, which is enough here. For sets of at least `thr m j` separators in $`\{0,\dots,N-1\}`$ it gives a small family of $`j`$-point sets that split all of them, where $`N`$ is bounded by a value of an Ackermann hierarchy. The net points come directly from Theorem 3 with $`j=13d-1`$, without separators on the curve.
- In Step 2 of the Lemma a union bound over all coordinates replaces the choice of the smallest index.

## Not covered

- The quoted results of other authors: the earlier bounds, the lower bounds of Bukh, Matoušek and Nivasch for weak nets, and the lower bound for $`c_0(d,r)`$ of Roldán-Pensado.
- Remark 2 on the later constant 6 and Remark 3 on random signs and Gaussian variables.

## Source

The main file is [InterleavingConvexCurves.lean](../../lean/Conjectures/InterleavingConvexCurves.lean). It imports these files.

- [Cauchy.lean](../../lean/Conjectures/InterleavingConvexCurves/Cauchy.lean): sums of independent Cauchy variables and the constant of the Lemma. It uses the characteristic function of the Cauchy distribution from [Poisson.lean](../../lean/Conjectures/HadamardGapDeficiency/Poisson.lean).
- [SignLemma.lean](../../lean/Conjectures/InterleavingConvexCurves/SignLemma.lean): the Lemma.
- [Blocks.lean](../../lean/Conjectures/InterleavingConvexCurves/Blocks.lean): sign changes, separation and Theorem 3.
- [Curves.lean](../../lean/Conjectures/InterleavingConvexCurves/Curves.lean): Theorem 1.
- [MomentCurve.lean](../../lean/Conjectures/InterleavingConvexCurves/MomentCurve.lean): Theorem 2.
- [Tverberg.lean](../../lean/Conjectures/InterleavingConvexCurves/Tverberg.lean): Corollary 5.
- [Stabbing.lean](../../lean/Conjectures/InterleavingConvexCurves/Stabbing.lean) and [Ackermann.lean](../../lean/Conjectures/InterleavingConvexCurves/Ackermann.lean): the combinatorial part of Corollary 4.
- [WeakNets.lean](../../lean/Conjectures/InterleavingConvexCurves/WeakNets.lean): Corollary 4.
