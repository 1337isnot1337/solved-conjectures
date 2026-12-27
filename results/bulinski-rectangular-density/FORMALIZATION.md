# Lean formalization of the growth and comparison theorems

The module [BulinskiRectangularDensity.lean](../../lean/Conjectures/BulinskiRectangularDensity.lean) formalizes Theorem 1 (growth) and the inequality of Theorem 2 (comparison) from the [written proof](PROOF.md), in both the finite and the infinite version. Everything lives in the namespace `BulinskiRectangularDensity`.

One published result is assumed rather than proved: Bulinski's truncated Plünnecke inequality (his Theorem 2.1, after Ruzsa). It is the explicit hypothesis `TruncatedPlunnecke` of both growth theorems. No `sorry`, custom axiom or native computation is used. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for all four main theorems.

## Definitions

- `rect n m` is the anchored rectangle $`Q(n,m)=[0,n)\times[0,m)`$ in $`\mathbb N^2`$. `iterSum B j` is the $`j`$-fold sumset $`jB`$ with repetition, where $`0B=\{0\}`$. `count S D` is the number of points of the finite set `D` that lie in `S`.
- Finite version, inside the box $`Q(N+1,M+1)`$. `finRectDensity N M S` is the minimum of $`\lvert S\cap Q(n,m)\rvert/(nm)`$ over $`1\le n\le N+1`$ and $`1\le m\le M+1`$. `finTabDensity N M S` is the minimum of $`\lvert S\cap D\rvert/\lvert D\rvert`$ over all nonempty lower sets `D` of the box, which are exactly the nonempty unions of anchored subrectangles.
- Infinite version. `rectDensity S` is the `liminf` of $`\lvert S\cap Q(n,m)\rvert/(nm)`$ along `atTop` on $`\mathbb N\times\mathbb N`$, so both side lengths tend to infinity independently. `tabDensity S` is the infimum, over $`J\ge1`$ and over sequences of unions of $`J`$ anchored rectangles whose $`2J`$ side lengths all tend to infinity, of the `liminf` of the occupied fraction. This is the lower tableau density of the written proof.
- `Hfun` is $`H(t)=1-(1-t)t^{t/(1-t)}`$ on $`(0,1)`$, with $`H(t)=0`$ for $`t\le0`$ and $`H(t)=1`$ for $`t\ge1`$.
- `plunD A B C n hA` is Bulinski's
```math
D_n(A,B,C)=\min_{\emptyset\ne A'\subseteq A}\frac{\lvert(A'+nB)\setminus(C+(n-1)B)\rvert}{\lvert A'\rvert}.
```

**Lean excerpt**
```lean
def TruncatedPlunnecke : Prop :=
  ∀ (A B C : Finset (ℤ × ℤ)) (hA : A.Nonempty) (n m : ℕ), 1 ≤ n → n ≤ m →
    plunD A B C m hA ^ ((1 : ℝ) / m) ≤ plunD A B C n hA ^ ((1 : ℝ) / n)
```

The hypothesis states that $`D_n^{1/n}`$ decreases in $`n\ge1`$ for finite subsets of the group $`\mathbb Z^2`$. The module transfers it to $`\mathbb N^2`$ through the coordinatewise embedding.

## Main theorems

`finite_growth` is Theorem 1 in the finite version. Let $`0\lt r\lt k`$, $`q=r/k`$, let $`0\in B`$, and write $`\alpha`$ and $`\beta`$ for the finite rectangular densities of $`A`$ and $`kB`$ and $`s`$ for the finite tableau density of $`A`$. If $`0\lt\alpha\lt\beta`$, then
```math
d_R(A+rB)\ \ge\ \alpha+\frac{\beta-\alpha}{\beta-s}\big(s^{1-q}\beta^q-s\big)\ \gt\ \alpha .
```

`infinite_growth` is the same statement for the infinite densities.

**Lean excerpt**
```lean
theorem infinite_growth (hPl : TruncatedPlunnecke) (r k : ℕ) (hr : 0 < r) (hrk : r < k)
    (A B : Set (ℕ × ℕ)) (hB : (0 : ℕ × ℕ) ∈ B)
    (hα : 0 < rectDensity A) (hαβ : rectDensity A < rectDensity (iterSum B k)) :
    rectDensity A + (rectDensity (iterSum B k) - rectDensity A) /
        (rectDensity (iterSum B k) - tabDensity A) *
        (tabDensity A ^ (1 - (r : ℝ) / k) * rectDensity (iterSum B k) ^ ((r : ℝ) / k) -
          tabDensity A)
      ≤ rectDensity (A + iterSum B r) ∧
    rectDensity A <
      rectDensity A + (rectDensity (iterSum B k) - rectDensity A) /
        (rectDensity (iterSum B k) - tabDensity A) *
        (tabDensity A ^ (1 - (r : ℝ) / k) * rectDensity (iterSum B k) ^ ((r : ℝ) / k) -
          tabDensity A)
```

`finite_growth` has the same shape, with `finRectDensity N M` and `finTabDensity N M` in place of `rectDensity` and `tabDensity`.

`finite_comparison` states `finRectDensity N M A ≤ Hfun (finTabDensity N M A)` for every box and every $`A`$. `infinite_comparison` states `rectDensity S ≤ Hfun (tabDensity S)` for every $`S\subseteq\mathbb N^2`$. Together they are the inequality $`\alpha\le H(s)`$ of Theorem 2.

## How the proof differs from the written one

- **Theorem 1.** The written proof integrates the layer bound against $`u^{q-2}\,du`$. The Lean proof uses only two cut values. Put $`L=\beta/s`$, $`e_2=(L^q-1)/(L-1)`$ and $`e_1=1-e_2`$. Concavity of $`z\mapsto z^q`$ gives $`e_1\min(z,1)+e_2\min(z,L)\le z^q`$ for $`z\ge0`$. Combined with the greedy layering cut lemma, the truncated Plünnecke hypothesis and the cut bounds $`m(1)\ge\alpha V`$ and $`m(L)\ge\beta V`$, this yields $`d_R(A+rB)\ge e_1\alpha+e_2\beta`$. That quantity equals the right side of Theorem 1. The bound $`m(L)\ge\beta V`$ uses the strip covering and the tableau bound for the complement of the up-set of a cut.
- **Infinite Theorem 1.** For each $`\delta\in(0,s)`$ the module shows that the occupied fraction of $`A+rB`$ in $`Q(n,m)`$ is eventually at least $`e_1\alpha+e_2\beta-\delta(3+1/s)`$. Thin strips cost $`O(n+m)`$. Each cut is replaced by its lowest point in each of $`J`$ column blocks, which costs at most $`nm/J+m`$. The complement of the up-set is rounded down to a union of at most $`J`$ anchored rectangles, and its thin pieces are discarded. The tableau density bound is then applied uniformly to unions of $`J`$ rectangles whose sides are all large. The facts $`0\lt s\le\alpha`$ follow from `infinite_comparison` and from single rectangles being tableaux.
- **Theorem 2.** The integral comparison is done with interval integrals against $`dx/x`$ and Jensen's inequality for $`t\log t`$, at the choice $`c=\exp(-t\log t/(1-t))`$. The infinite version fills the thin strips and passes to the limit through the continuity and monotonicity of $`\varphi_c(t)=(1-t)(1+\log c)+t\log t`$.

## Not covered

- The [ratio estimate](TENTS.md), [bottom gap theorem](GAPS.md), [midpoint inequality](MIDPOINTS.md) and [shifted-row theorem](SHIFTS.md) are written proofs.

- The [endpoint counts](ENDPOINT-COUNTS.md), [left-edge condition](TWO-ROWS.md), [pair of cuts](paired.md), [diagonal patterns](diagonal.md), [probability actions](actions.md) and [density profiles](profiles.md) added on 27 December are written proofs.
- Bulinski's truncated Plünnecke inequality is a hypothesis and is not proved.
- The sharpness half of Theorem 2 is not formalized. That half states that the infimum of $`d_T(A)`$ subject to $`d_R(A)\ge a`$ equals $`H^{-1}(a)`$.
- The remark that the infinite Theorem 1 holds for nonempty $`B`$ without $`0\in B`$ is not formalized. Neither are the two-row estimates of `ROWS.md`.
- The case $`\beta\le\alpha`$ is not formalized. Both growth theorems assume $`\alpha\lt\beta`$. The remark in `PROOF.md` that for $`\beta\le\alpha`$ the original bound follows from a single translate in the infinite case, and from $`0\in B`$ in the finite case, has no Lean counterpart.

## Integration

The module is imported by `lean/Conjectures.lean`, and the four main theorems are in the axiom audit of `scripts/verify_lean.sh`.

## Check

```sh
cd lean
lake env lean -DwarningAsError=true Conjectures/BulinskiRectangularDensity.lean
lake build Conjectures.BulinskiRectangularDensity
```

Both commands succeed with no errors and no linter warnings. `lake build` reports only the Mathlib module-system advisory notes about plain imports.
