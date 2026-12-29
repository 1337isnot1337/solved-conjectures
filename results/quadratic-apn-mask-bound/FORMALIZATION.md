# Lean formalization of the non-bent component bound (partial)

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3840) contributed the Lean formalization with Claude Opus 5.6. Cinna Davis directed the research. Codex developed and checked the written argument.

**Status: partial.** The Lean files prove Section 1 of the [main proof](PROOF.md), apart from the reduction to a sequence with $`C=o(m)`$. They also prove equation (1) of the [matrix argument](MATRICES.md). The main theorem, which says that $`|N_F|\ge 2^{-21}m2^m`$, is only stated, as the proposition `QuadraticApnMaskBound.MainTheoremStatement`, and is not proved. The weaker bound of Section 5 of the matrix argument, with $`m/\log_2(2m)`$ in place of $`2^{-21}m`$, is stated as `QuadraticApnMaskBound.ElementaryVariantStatement` and is not proved either. The development uses no hypotheses for published theorems. Its theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

Lean source: [main module](../../lean/Conjectures/QuadraticApnMaskBound.lean), with the submodules [Degree](../../lean/Conjectures/QuadraticApnMaskBound/Degree.lean), [Masks](../../lean/Conjectures/QuadraticApnMaskBound/Masks.lean), [Pfaffian](../../lean/Conjectures/QuadraticApnMaskBound/Pfaffian.lean) and [Kernel](../../lean/Conjectures/QuadraticApnMaskBound/Kernel.lean).

## Definitions

Here `V` and `Y` are finite `ZMod 2`-modules, and masks are elements of `Module.Dual (ZMod 2) Y`.

* `polarMap F x z` is $`F(x+z)+F(x)+F(z)+F(0)`$. `IsQuadratic F` says that this map is additive in $`x`$. It is then biadditive by symmetry. The condition is equivalent to the vanishing of all third derivatives of $`F`$, that is, to algebraic degree at most two. This equivalence is standard and is not formalized.
* `IsAPN F`: for each $`x\ne0`$ and each $`y`$, at most two $`z`$ satisfy $`F(z+x)+F(z)=y`$.
* `form F b x z` is the alternating form $`A_b(x,z)`$, `rad F b` is its radical $`K_b`$ (as a finite set), and `maskSet F` is the set $`E`$ of masks with $`K_b\ne0`$.
* `walsh f a` is the unnormalized Walsh coefficient $`\sum_x(-1)^{f(x)+a(x)}`$ for a linear functional $`a`$. `IsBent m f` says that every Walsh coefficient has absolute value $`2^m`$. `nonBent m F` is the set $`N_F`$ of nonzero masks $`b`$ for which the component `fun x => b (F x)` is not bent.
* `DegLE j f` says that a binary function has degree at most $`j`$. The definition is recursive: degree at most $`0`$ means constant, and degree at most $`j+1`$ means that every derivative $`x\mapsto f(x+e)+f(x)`$ has degree at most $`j`$.

## Theorems proved

From Section 1 of the main proof:

* `walsh_sq`: for quadratic $`F`$, the square of $`W_{b\circ F}(a)`$ is $`|V|`$ times $`\sum_{x\in K_b}(-1)^{b(F(x)+F(0))+a(x)}`$.
* `isBent_iff`: if $`|V|=2^{2m}`$, then $`b\circ F`$ is bent exactly when $`K_b=\{0\}`$. As a consequence, `nonBent_eq` shows that $`N_F=E\setminus\{0\}`$.
* `existsUnique_rad`, `rad_disjoint` and `sum_rad_card`: equation (1). For quadratic APN $`F`$ with $`|V|=|Y|`$, each nonzero $`x`$ lies in $`K_b`$ for exactly one nonzero mask $`b`$. Radicals of distinct nonzero masks meet only in $`0`$. Finally $`\sum_{b\in E\setminus\{0\}}(|K_b|-1)=|V|-1`$.
* `det_eq_sum_fpfInv` and `degLE_maskSet_indicator`: the indicator of $`E`$ has degree at most $`m`$ when $`V`$ has a basis indexed by `Fin (2 * m)`. The first theorem expands the determinant of a symmetric zero-diagonal binary matrix over fixed-point-free involutions. The second writes the indicator as $`1+\det`$ of the matrix of $`A_b`$, and each term of the expansion as a product of $`m`$ entries that are linear in $`b`$.
* `min_weight`: the minimum weight bound. On a binary space with $`2^s`$ elements, a nonzero function of degree at most $`j`$ is nonzero at no fewer than $`2^{s-j}`$ points. With the degree bound it gives `card_maskSet_ge`, the bound $`|E|\ge2^m`$ for $`m\ge1`$ and quadratic $`F`$ with $`\dim V=\dim Y=2m`$.
* `rad_card_add_two_le`: for $`m\ge2`$ and every $`b\in E\setminus\{0\}`$, $`|K_b|+2\le|E|`$. In particular $`d_b\le m+\log_2C`$.
* `card_S_bound`: for $`m\ge2`$, let $`S`$ be the set of $`b\in E\setminus\{0\}`$ with $`4|E|\,|K_b|\ge M^2`$, where $`M=2^m`$. Then $`M^2\le 2|S|\,|E|`$. With $`C=|E|/M`$, the condition on $`b`$ is $`d_b\ge m-\log_2(4C)`$ and the conclusion is $`|S|\ge M/(2C)`$.
* `card_nonBent_ge`: $`|N_F|\ge 2^m-1`$ for every quadratic $`F`$ (not necessarily APN) with $`\dim V=\dim Y=2m`$ and $`m\ge1`$.

From the matrix argument:

* `finrank_ker_add_le`: for symmetric bilinear forms $`B_1,B_2`$ on a finite-dimensional binary space whose kernels meet in $`0`$, $`\dim\ker(B_1+B_2)+\dim\ker B_1+\dim\ker B_2\le\dim V`$.
* `card_rad_add_mul_le`: equation (1) of the matrix argument in the APN setting. For distinct nonzero masks $`b,c`$, $`|K_{b+c}|\,|K_b|\,|K_c|\le|V|`$.

**Lean excerpt**

```lean
theorem card_nonBent_ge {m : ℕ} (hm : 1 ≤ m) (hV : Module.finrank (ZMod 2) V = 2 * m)
    (hY : Module.finrank (ZMod 2) Y = 2 * m) : 2 ^ m - 1 ≤ (nonBent m F).card
```

In this excerpt `V` and `Y` are section variables of type `Type`, and `hq : IsQuadratic F` is included from the section.

## Not covered

* Section 2 of the main proof, the additive energy estimate (3), and the reduction to a sequence with $`C=o(m)`$ in Section 1.
* Section 3 of the main proof. It uses the Balog–Szemerédi–Gowers theorem of Reiher and Schoen and the theorem of Gowers, Green, Manners and Tao. Neither is in Mathlib, and neither is assumed here.
* Section 4 of the main proof (the explicit constant), which uses Lampert's estimate for trilinear forms.
* The matrix lemma apart from its equation (1): normalization of a pair of forms, the subspaces of Section 2, the counting of Section 3 including (4)–(6), and the two estimates of Section 4.
* Section 5 of the matrix argument: the dense sums fact and the lemma on spaces of matrices of bounded rank. The variant also needs Sections 2 and 3 of the main proof, so it is not covered.

Because these steps are missing, neither the main theorem nor the Section 5 variant is proved. Their statements in the module are definitions of propositions and carry no proof.
