# Lean formalization of the bounded-gap threshold estimate

The module `HHPRestrictedSumsetGaps` formalizes the [written proof](PROOF.md). It proves the lower-bound construction in full and without conditions. It proves the upper bound and the limit $\lim_{h\to\infty}(\log\log k(h))/h=\log 2$ from two external theorems, which enter as explicit, precisely stated hypotheses: a published theorem of Hegyvári, Hennecart and Plagne, and Theorem 1 of Gao's unrefereed manuscript. Neither of them is proved in Lean. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`. The module has no `sorry` and no `native_decide`.

[Lean source](../../lean/Conjectures/HHPRestrictedSumsetGaps.lean)

## Definitions

- `hFoldSums h A` is $hA$: the sums of exactly $h$ members of $A$, with repetition, written as lists of length $h$.
- `distinctSums k A` is $k\times A$: the sums of finite sets $s\subseteq A$ with exactly $k$ elements.
- `restrictedSums K A` is $R_K(A)$: the sums of finite sets $s\subseteq A$ with at most $K$ elements. The empty sum is included.
- `IsCofinite S` means that $S$ contains every integer from some point on. `HasBoundedGaps S` means that there are $L,N$ such that every interval $[y,y+L)$ with $y\ge N$ meets $S$.
- `IsBasisOfOrder h A` means that $A$ consists of positive integers and $hA$ is cofinite.
- `threshold A` is the least $k\ge1$ for which $k\times A$ has bounded gaps, defined as `sInf`. `kHHP h` is the supremum of `threshold A` over all `A` with `IsBasisOfOrder h A`, defined as `sSup` in `ℕ`. Under the hypotheses below, the set of thresholds is bounded and every basis has a threshold. So `kHHP h` is the maximum in the source definition of $k(h)$.
- `lowerDensity S` is $\liminf_N \lvert S\cap[1,N]\rvert/N$ (`Filter.liminf` in `ℝ`). `hhpConstant h` is $h^{-h}\exp(-\pi\sqrt{2h/3})$.

## Unconditional results

**Lean excerpt**

```lean
theorem exists_basis_exact_order_unbounded_gaps (h : ℕ) (hh : 5 ≤ h) :
    ∃ A : Set ℕ, IsBasisOfOrder h A ∧ (∀ j < h, ¬ IsCofinite (hFoldSums j A)) ∧
      ∀ k ≤ 2 ^ (2 ^ (h - 5) + h - 5), ¬ HasBoundedGaps (distinctSums k A)
```

For every $h\ge5$ there is one set $A$ of positive integers with the following properties. The set $hA$ is cofinite, and $jA$ is not cofinite for any $j<h$, so the least ordinary order is exactly $h$. For **every** $k\le 2^{2^{h-5}+h-5}=P/2$, the set $k\times A$ has unbounded gaps. The case $k=0$ is included. `exists_basis_unbounded_gaps` is the same statement without the ordinary-order clause.

The proof follows the written argument.

- The radix list is $[4,4,8,32,512,\ldots]$ of length $d=h-4$. The radices are $u_1=4$ and $u_i=2^{2^{i-2}+1}$, and their product is $P=2^{2^{h-5}+h-4}$ (`radices_prod`). The digit denominations are `digitSet`, and $D$ is $`\{P\}`$ together with them (`denoms`).
- Every $t<4P$ is a sum of at most $h-1$ denominations (`digit_repr`). The total weight $S$ satisfies $2S<7P$ (`radices_weight`), so $S+P/2<4P$.
- The scales are $x_0=h$, $X_n=x_n^2$ and $x_{n+1}=4PX_n+hx_n$. The set is $`A_0=\{0\}\cup\bigcup_n\bigl(x_n+(\{0,\ldots,X_n-1\}\cup X_nD)\bigr)`$, defined as `scale`, `block` and `A0`.
- Every $m\ge h$ is a sum of exactly $h$ members of $A_0$ (`A0_hFoldSums`).
- A sum of $k$ distinct members of $A_0$ below $x_{n+1}$ is at most $kx_n+(S+k)X_n$ (`distinct_sum_bound`). This gives gaps of unbounded length before the scales $x_{n+1}$ (`A0_not_boundedGaps`).
- The minimum number of denominations for $4P-1$ is $h-1$. The proof uses a subadditive cost: the quotient by $P$ plus the number of nonzero mixed-radix digits (`nz_carry`, `cost_add`, `cost_top`). It replaces the written normalization argument and proves the same bound. Consequently no sum of at most $h-1$ members of $A_0$ lies in $`\bigl((4P-1)X_n+(h-1)x_n,\,4PX_n\bigr)`$ (`no_short_sum_in_window`).
- The final set is $A=A_0+1$. Translation preserves cofiniteness of $hA$, and it preserves the failure at each smaller ordinary arity and at each exact distinct arity (`shift_hFoldSums`, `boundedGaps_of_shift`, `shift_A0_not_cofinite`).

`boundedGaps_of_progression` formalizes the padding step. Let $A$ be infinite, and suppose $R_K(A)$ contains every sufficiently large integer in one residue class modulo $g\ge1$. Then $K\times A$ has bounded gaps.

## Hypotheses: the external inputs

**Lean excerpt**

```lean
def HHPDensityTheorem : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → 0 < lowerDensity (hFoldSums h A) →
    hhpConstant h * lowerDensity (hFoldSums h A) ≤ lowerDensity (distinctSums h A)

def GaoRobustProgression (C : ℝ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → ∀ δ : ℝ, 0 < δ → δ < 1 →
    δ < lowerDensity (restrictedSums h A) →
    ∃ K g N0 a : ℕ, 1 ≤ K ∧ 1 ≤ g ∧ 1 ≤ N0 ∧
      (∀ n, N0 ≤ n → n % g = a % g → n ∈ restrictedSums K A) ∧
      Real.log ((K : ℝ) + g) ≤ C * 2 ^ h * (Real.log (1 / δ) + Real.log (2 * h))
```

- `HHPDensityTheorem` is [Hegyvári's dissertation, Theorem 4.8](https://real-d.mtak.hu/1038/7/dc_1260_16_doktori_mu.pdf#page=64), from Hegyvári, Hennecart and Plagne (2003). It states that $`\underline d(h\times A)\ge h^{-h}\exp(-\pi\sqrt{2h/3})\,\underline d(hA)`$ whenever $\underline d(hA)>0$.
- `GaoRobustProgression C` is the case $E=\varnothing$ of [Theorem 1 of Gao's manuscript](https://github.com/Leo66Gao/solved-conjectures/blob/359bf5bf4e310a2fd4de54850ec3e604e6974ee0/erdos-338/sharp-boundedness.tex#L33-L40). The implicit constant $C$ is absolute. The deletion clause is not needed, so it is not assumed. Gao's manuscript is an AI-assisted research manuscript dated 27 November 2026. It has not been refereed, so the upper bound rests on an unrefereed written theorem as well as on the published HHP theorem.

The module proves that $\underline d(hA)=1$ when $hA$ is cofinite (`lowerDensity_cofinite`), and that lower density is monotone (`lowerDensity_mono`). So the density theorem gives $\underline d(R_h(A))\ge c_h>c_h/2=\delta$. The module also proves the estimate $`\log(1/\delta)+\log(2h)\le(3+4/\log 2)\,h\log(2h)`$ (`log_terms_le`).

## Conditional main theorem

**Lean excerpt**

```lean
theorem kHHP_bounds (C : ℝ) (hG : GaoRobustProgression C) (hD : HHPDensityTheorem) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ h : ℕ, 5 ≤ h →
      2 ^ (2 ^ (h - 5) + h - 5) + 1 ≤ kHHP h ∧
        (kHHP h : ℝ) ≤ Real.exp (C' * 2 ^ h * h * Real.log (2 * h))

theorem kHHP_tendsto (C : ℝ) (hG : GaoRobustProgression C) (hD : HHPDensityTheorem) :
    Filter.Tendsto (fun h : ℕ => Real.log (Real.log (kHHP h)) / h) Filter.atTop
      (nhds (Real.log 2))
```

Under the two hypotheses, these are the explicit bounds of the written theorem for $h\ge5$, with $C'=\max(C,0)(3+4/\log 2)+1$. The second theorem is the limit $(\log\log k(h))/h\to\log 2$ with natural logarithms. The hypotheses are used only for the upper bound, for the existence of every basis's threshold and for the boundedness that makes `kHHP h` a genuine maximum. The lower-bound basis itself is unconditional.

## Not formalized

- The HHP density theorem and Gao's robust progression theorem. They are hypotheses, not proofs.
- The alternative finiteness route through Chen, Yang and Zhao, Lemma 4. It is not needed.

Check the module with `lake build Conjectures.HHPRestrictedSumsetGaps`. [ProofAudit](../../lean/ProofAudit.lean) checks that `exists_basis_unbounded_gaps`, `exists_basis_exact_order_unbounded_gaps`, `kHHP_bounds` and `kHHP_tendsto` use only `propext`, `Classical.choice` and `Quot.sound`.
