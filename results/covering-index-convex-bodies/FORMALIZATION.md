# Lean formalization of the covering index results

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3721) with Claude Opus 5.6.

Both theorems of the [written proof](PROOF.md) are proved in Lean, with no assumed results. The transitive axioms are `propext`, `Classical.choice` and `Quot.sound`.

Everything is in the namespace `CoveringIndexConvexBodies`. The [main module](../../lean/Conjectures/CoveringIndexConvexBodies.lean) has Theorem 2, and [TheoremOne](../../lean/Conjectures/CoveringIndexConvexBodies/TheoremOne.lean) has Theorem 1.

## Definitions

- `covNum l K` is $`N_\lambda(K)`$, the least size of a finite set of vectors $`c`$ such that the translates $`c+\lambda K`$ cover $`K`$. For convex bodies and $`\lambda\ne0`$ such a finite set exists (`exists_cover`).
- `coin K` is the infimum of $`N_\lambda(K)/(1-\lambda)`$ over $`0\lt\lambda\le1/2`$. It is invariant under invertible affine maps, also between different spaces (`coin_affine_image`).
- `Euc d` is `EuclideanSpace ℝ (Fin d)`. A convex body in it is an element of Mathlib's `ConvexBody (Euc d)`, and each theorem also asks for interior points.
- `plane` is the plane $`x_1+x_2+x_3=0`$ in $`\mathbb R^3`$. `hexH` and `hexK s` are the hexagons $`H`$ and $`K_s`$ in it, and `cube m` is $`[-1,1]^m`$.
- `bmDist K L` is the Banach–Mazur distance: the infimum of all $`r\ge1`$ with $`L-b\subset T(K-a)\subset r(L-b)`$ for some $`a\in K`$, $`b\in L`$ and some invertible linear $`T`$. For bodies with interior points it is at least 1 (`IsBody.one_le_bmDist`), and it is 1 between a body and itself (`IsBody.bmDist_self`).
- `discPow k` is $`D^k`$ for the unit disc $`D`$ of the Euclidean plane, and `discPow k ×ˢ cube 1` is $`D^k\times[-1,1]`$.

## Theorem 1

- `coin_hexH_prod_cube_le`: $`\mathop{\mathrm{coin}}(H\times[-1,1]^m)\le12\cdot2^m`$ for every $`m\ge0`$.
- `le_coin_hexK_prod_cube`: $`\mathop{\mathrm{coin}}(K_s\times[-1,1]^m)\ge\frac{49}4\cdot2^m`$ for every $`m\ge0`$ and $`0\lt s\lt1/21`$.
- `coin_jump_banachMazur`: for every $`d\ge2`$ there is a convex body in $`\mathbb R^d`$ with covering index at most $`12\cdot2^{d-2}`$ that has convex bodies with covering index at least $`\frac{49}4\cdot2^{d-2}`$ at Banach–Mazur distance below any given $`\delta\gt1`$, in either order of the arguments.
- `not_upperSemicontinuous_banachMazur` and `not_upperSemicontinuousOn_hausdorff`: for every $`d\ge2`$ the index is not upper semicontinuous on the convex bodies with interior points in $`\mathbb R^d`$. The first uses the Banach–Mazur distance, written with $`\delta\gt1`$. The second uses Mathlib's `UpperSemicontinuousOn` and the Hausdorff distance, which the written theorem does not mention.
- `exists_coin_add_neg_lt`: for every $`d\ge2`$ there is a convex body $`K`$ in $`\mathbb R^d`$ with $`\mathop{\mathrm{coin}}(K+(-K))\lt\mathop{\mathrm{coin}}(K)=\mathop{\mathrm{coin}}(-K)`$. So $`\mathop{\mathrm{coin}}(K)\le\mathop{\mathrm{coin}}(K-K)`$ is false in general (`not_forall_coin_le_coin_sub`).
- `exists_coin_sum_lt`: for every $`d\ge2`$ and $`n\ge2`$ there are $`n`$ convex bodies in $`\mathbb R^d`$ whose Minkowski sum has a smaller covering index than each of them.

**Lean excerpt**

```lean
theorem exists_coin_sum_lt {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    ∃ K : Fin n → ConvexBody (Euc d),
      (∀ i, (interior (K i : Set (Euc d))).Nonempty) ∧
      ∀ i, coin ((∑ j, K j : ConvexBody (Euc d)) :
        Set (Euc d)) < coin (K i : Set (Euc d))
```

## Theorem 2

- `coin_discPow` and `coin_discPow_prod_interval`: $`\mathop{\mathrm{coin}}(D^k)=2\cdot7^k`$ and $`\mathop{\mathrm{coin}}(D^k\times[-1,1])=4\cdot7^k`$ for $`k\ge2`$.
- `coin_ball_lt_coin_discPow` and `coin_ball_lt_coin_discPow_prod`: for $`d\ge26`$ the unit ball of $`\mathbb R^d`$ has a smaller covering index than $`D^k`$ if $`d=2k`$, and than $`D^k\times[-1,1]`$ if $`d=2k+1`$.
- `ball_not_maximizer`: for every $`d\ge26`$ some convex body with interior points in $`\mathbb R^d`$ itself has a larger covering index than the unit ball.
- `quotient_growth_even` and `quotient_growth_odd`: for every $`0\lt\varepsilon\lt\sqrt7/2`$ the quotient of the two sides is at least $`(\sqrt7/2-\varepsilon)^d`$ for all large $`d`$ of the given parity.

**Lean excerpt**

```lean
theorem ball_not_maximizer {d : ℕ} (hd : 26 ≤ d) :
    ∃ K : ConvexBody (Euc d), (interior (K : Set (Euc d))).Nonempty ∧
      coin (closedBall (0 : Euc d) 1) < coin (K : Set (Euc d))
```

## The steps of the written proof

- [Basic](../../lean/Conjectures/CoveringIndexConvexBodies/Basic.lean): monotonicity, affine invariance and Lemma 5.
- [Bodies](../../lean/Conjectures/CoveringIndexConvexBodies/Bodies.lean): convex bodies with interior points and the Banach–Mazur distance.
- [Hexagon](../../lean/Conjectures/CoveringIndexConvexBodies/Hexagon.lean): Lemmas 1 to 3 and Proposition 4.
- [Disc](../../lean/Conjectures/CoveringIndexConvexBodies/Disc.lean): Lemmas 6 and 8 and Proposition 7. The Lean versions of Lemma 6 and Proposition 7 allow a cube $`[-1,1]^r`$ of any dimension as the last factor.
- [Cap](../../lean/Conjectures/CoveringIndexConvexBodies/Cap.lean): the formula for the normalized surface measure of a spherical cap (`sphMeasure_cap`). The surface measure is Mathlib's `Measure.toSphere`.
- [SphereCover](../../lean/Conjectures/CoveringIndexConvexBodies/SphereCover.lean): Lemmas 9 and 10. Lemma 9 chooses the first caps one after the other by averaging, in place of independent random centres, and gets the same bound.
- [BallBound](../../lean/Conjectures/CoveringIndexConvexBodies/BallBound.lean): Proposition 11 with the same explicit bound $`U(d)`$ (`coin_ball_le`, `ballBound_lt`).

## Not covered

The remarks in Section 5 of the written proof are not formalized, in particular the exact value $`\mathop{\mathrm{coin}}(H)=12`$ of Bezdek and Khan. Neither theorem uses it. Their value $`\mathop{\mathrm{coin}}([-1,1]^m)=2^{m+1}`$ for $`m\ge1`$ is proved as a check of the definitions (`coin_cube`).
