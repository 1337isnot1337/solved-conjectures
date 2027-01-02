# Lean formalization of the finite-box bracket

The target is the [box theorem](README.md) in its simpler, fully explicit form, proved in Sections 1–3 of the note. The module proves it in every dimension $d\ge1$ and at every width $w\ge1$, which includes the stated range $d\ge2$, $w\ge2$. The entropy endpoint $U_w$ of Section 4, the rate $`\log(U_w/b_w)=o(\log w/w)`$ of Section 5 and the [locality theorem](LOCALITY.md) are not formalized. The status is **partial**.

[Lean source](../../lean/Conjectures/SquareLatticeSaw.lean)

## Statements

Lattice points are functions `Fin d → ℤ`. A self-avoiding walk from $p$ is a duplicate-free list that starts at $p$ and whose consecutive entries differ by one signed unit vector. Its length $\lvert\gamma\rvert$ counts edges. The count $c_n$ is `sawCount d n`, and $`\mu=\lim c_n^{1/n}`$ is `mu d`. The limit exists by Fekete's lemma (`tendsto_mu`). For an axis $a$ the tube of width $m$ is $`\{x : 0\le x_j\lt m \text{ for } j\ne a\}`$. `muTube a m` is the growth rate of the maximum over starting vertices of the number of walks that stay in the tube (`tendsto_muTube`).

The weak-bridge polynomial $B_{p,q,i}(z)$ is `bridgePoly m p q i z`. It sums $`z^{\lvert\gamma\rvert}`$ over walks from $p$ to $q$ inside $`Q_m=\{0,\ldots,m-1\}^d`$ whose $i$-coordinates stay in $[p_i,q_i]$. The one-vertex walk and zero span are allowed. `zw d w` is the supremum of the set of $z\in[0,1]$ with $zB_{p,q,i}(z)\le1$ for every test in $Q_{2w}$. This set is closed, so the supremum is its largest element (`zw_mem`). Then `bw d w` is its inverse $b_w$.

**Lean excerpt**

```lean
theorem box_bracket (hd : 1 ≤ d) (a : Fin d) {w : ℕ} (hw : 1 ≤ w) :
    1 ≤ bw d w ∧ bw d w ≤ muTube a (2 * w) ∧ muTube a (2 * w) ≤ mu d ∧
      mu d ≤ bw d w * ((2 * d : ℝ) ^ 2 * (w : ℝ) ^ (2 * d)) ^ ((w : ℝ)⁻¹) ∧ mu d ≤ 2 * d

theorem tendsto_bw (hd : 1 ≤ d) : Tendsto (fun w : ℕ => bw d w) atTop (𝓝 (mu d))
```

Together these say

```math
1\le b_w\le\mu_{2w}\le\mu\le b_w\left[(2d)^2w^{2d}\right]^{1/w},\qquad \mu\le 2d,\qquad b_w\to\mu .
```

## Proof structure

* `Basic.lean` holds walks, boxes and weights. `Growth.lean` proves submultiplicativity of $c_n$ and of the tube counts, the existence of $\mu$ and $\mu_m$, $\mu_m\le\mu$, monotonicity in $m$ and $\mu\le2d$.
* `Bridge.lean` and `Lower.lean` cover Section 1. Alternately reversed and reflected copies of a test are concatenated along the tube axis with one separator step each. The resulting map is injective, so $`(zB_{p,q,i}(z))^{k}`$ is bounded uniformly in $k$ for every $z\lt1/\mu_{2w}$. This gives `bw_le_muTube`.
* `Cell.lean` and `CellBound.lean` cover Section 2. They contain the same-face split at the first rightmost vertex, the perpendicular pairing under the reflection $`(x,y,\mathbf u)\mapsto(2a-x,-1-y,\mathbf u)`$, and reduction to the face $x=0$ by reflections of the cell. The theorem `cell_bound_in` bounds the walks inside the cell whose vertices lie in a set $R\ni p$ by $`\lvert R\rvert z_w^{-2}`$. It specializes to `cell_bound` ($`w^dz_w^{-2}`$) and to `cell_bound_short` ($`(2t+1)^dz_w^{-2}`$ for walks of fewer than $t$ edges).
* `Grid.lean` covers the translated grid of Section 3. A cut edge joins two face vertices of their cells (`onFace_of_cut`). Each edge is cut for at most $w^{d-1}$ of the $w^d$ offsets, so some offset has at most $n/w$ cuts (`exists_offset`).
* `GridBound.lean`, `Upper.lean` and `ShortPieces.lean` finish Section 3. The exit weight at a face entry is at most $B=(2d)^2w^{2d}$ (`exitWeight_le_B`). The pieces with fewer than $t$ edges satisfy the $A_t=(2d)^2(2t+1)^{2d}$ bound (`short_exit_le`). The walks with $K$ cuts weigh at most a constant times $B^K$, with avoidance between pieces dropped (`W_cutSaws_le`). Taking $n$-th roots gives `mu_le_bw_mul_rpow`.

## Not formalized

* **Section 4.** This covers the weighted inequality with the long-piece count $L$, inequality (1) from averaging over offsets, the block-entropy comparison with $M_t(k)$, and the endpoint $U_w$. The consequence $\mu\le U_w$ is therefore not stated. Only the short-piece bound $A_t$, which Section 4 uses, is proved.
* **Section 5 and the little-o rate.** These rest on Section 4 and on the sub-ballisticity theorem of [Duminil-Copin and Hammond](https://arxiv.org/pdf/1205.0401#page=1). No hypothesis for that theorem is introduced, because Section 4 is missing. The module proves only the weaker qualitative statement $b_w\to\mu$.
* **The locality theorem.** Inequality (2), the rate (3) and Sections 1–4 of [the locality note](LOCALITY.md) are not formalized. This includes the covering map, the lower bound $`c_n(G,o)\ge b_w^{n-N}`$ and the locally excluded walks.
* **The strip and cylinder remarks** of the theorem paragraph are not formalized.
* **Algebraicity of $`b_w`$** (and the uniqueness of the positive root of each test equation) is not formalized. `bw d w` is defined as the inverse of the largest admissible $`z`$, and only $`b_w\ge1`$ and its bracket properties are proved.
* **`check.py`.** The exhaustive perpendicular-pairing checks in `check_corners` are special cases of the general Lean lemmas of Section 2, and the cut count in `grid_test` is covered by `card_offsets_cut` (as an inequality) and `exists_offset`. The mark-separation and range assertions of `grid_test` belong to Section 4 and are not formalized. The numerical bisection for $b_2$ on the four-by-four square is not reproduced.

## Checks

Under the pinned toolchain, `lake build Conjectures.SquareLatticeSaw` succeeds. Every module compiles with warnings as errors. `box_bracket`, `tendsto_bw`, `cell_bound_short`, `short_exit_le` and `exitWeight_le_face` depend only on `propext`, `Classical.choice` and `Quot.sound`. The source has no `sorry`, no custom axiom and no native computation.
