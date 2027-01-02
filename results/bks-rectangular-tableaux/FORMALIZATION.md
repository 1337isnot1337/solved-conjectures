# Lean formalization of the rectangular tableaux proof

Status: **partial.** The Lean module proves the algebraic part of the [written proof](RECTANGLES.md), its initial comparisons and the reduction to the integral (R2). It also proves the full theorem for every rectangle with area from 31 to 150. The remaining comparisons use **five claims of the written note itself**. These are two exact computations and three analytic estimates, and each enters as an explicit named hypothesis. Other routes were tried first. Extending the kernel computation beyond area 150 grows too quickly to reach area 1,023 (see below), and the saddle-point estimates with their interval certificates are far beyond what this module formalizes. So `near_unimodal_of_claims` is a conditional theorem, not a kernel-checked proof of [Conjecture 8.3(1)](https://arxiv.org/pdf/1905.00975#page=25).

[Lean source](../../lean/Conjectures/BksRectangularTableaux.lean) · [polynomial facts](../../lean/Conjectures/BksRectangularTableaux/Poly.lean) · [initial comparisons](../../lean/Conjectures/BksRectangularTableaux/Initial.lean) · [checker](../../lean/Conjectures/BksRectangularTableaux/Check.lean) · [small areas](../../lean/Conjectures/BksRectangularTableaux/Finite.lean) · [tilt and integral](../../lean/Conjectures/BksRectangularTableaux/Integral.lean)

## Objects

Standard Young tableaux, the major index and the rectangle diagram come from the existing module [BksSkewNormality](../../lean/Conjectures/BksSkewNormality/Defs.lean). A tableau is a bijective filling of the cells by $`0,\dots,n-1`$, increasing along rows and columns (`tabs`). The major index `major` sums $`i+1`$ over labels $`i`$ for which $`i+1`$ lies in a strictly lower row, which is the usual descent set for labels $`1,\dots,n`$. The rectangle with $`d`$ rows and $`L`$ columns is `rect d L`. Its minimum major index is `minMaj d L`, equal to $`\sum_i (i-1)\lambda_i`$ (`minMaj_eq`, `minMaj_le_major`). Then `count d L k` is the number of tableaux with major index `minMaj d L + k`, so it is the coefficient $`f_k`$ of the written proof. Also `topDeg d L` is $`D=n(d-1)(L-1)/2`$ with $`n=dL`$.

The conclusion of the conjecture for one rectangle is:

**Lean excerpt**

```lean
def NearUnimodalAt (d L : ℕ) : Prop :=
  (∀ k ≤ topDeg d L, count d L k = count d L (topDeg d L - k)) ∧
    count d L 0 = 1 ∧ count d L 1 = 0 ∧ count d L 2 = 1 ∧
    ∀ k, 2 ≤ k → k ≤ topDeg d L / 2 → count d L (k - 1) ≤ count d L k
```

## Proved without hypotheses

* **The polynomial (R1).** The existing $`q`$-hook formula `hook_formula_gen` of BksSkewNormality gives the first form of (R1). `shifted_mul_denProd` proves the canceled form

```math
F(q)\prod_{i=1}^{d-1}\prod_{j=1}^{L-1}(1-q^{i+j})=\prod_{a=L+d}^{n}(1-q^a).
```

* **Symmetry and degree.** `natDegree_shifted` gives degree $`D`$. `count_symm` gives $`f_k=f_{D-k}`$ for $`k\le D`$, and `count_eq_zero_of_lt` gives vanishing above $`D`$. Transposition invariance is `count_comm`.
* **First coefficients.** `count_zero` gives $`f_0=1`$. `count_one_two` gives $`f_1=0`$ and $`f_2=1`$ when $`d,L\ge2`$.
* **Initial comparisons.** `count_mono_initial_max` gives $`f_{k-1}\le f_k`$ for $`2\le k\le\max(d,L)`$. The proof follows the colored-partition injection. Through degree $`L`$ the series agrees with $`\prod_{j=2}^{L}(1-q^j)^{1-\min(j,d)}`$, and the injection is written as a coefficient inequality for power series (`coeff_A_mono`).
* **Areas 31 to 150.** `near_unimodal_small` proves `NearUnimodalAt d L` for $`d,L\ge2`$ and $`30\lt dL\le150`$, in both orientations. The checker `check` evaluates (R1) at a base $`B`$ above every coefficient. It takes $`B`$ as the number of tableaux plus one, computed from the hook length formula `eval_one_shifted`. It then compares adjacent base-$`B`$ digits of $`F(B)`$ up to $`\lfloor D/2\rfloor`$. `check_sound` proves the checker correct. Each of the 218 rectangles $`2\le d\le L`$ in this area range has its own theorem, proved by `decide +kernel`. This is kernel reduction with the built-in natural-number acceleration. It is not `native_decide`.
* **Not unimodal.** `not_unimodal` shows the counts have no single peak, because of the values $`1,0,1`$.
* **The reduction (R2).** `exists_tilt` produces $`t\gt0`$ whose tilted mean is $`k-\tfrac12`$, for $`1\le k\le\lfloor D/2\rfloor`$. This uses symmetry, the intermediate value theorem and a large tilt with mean below one half. `integral_M_phi` proves the identity

```math
\int_{-\pi}^{\pi}M(\theta)\phi(\theta)\,d\theta=\frac{2\pi r^k(f_k-f_{k-1})}{(1-r)F(r)},\qquad r=e^{-t},
```

with $`\phi`$ and $`M`$ exactly as in the written proof (`phi`, `Mfac`). `tiltIntegral_eq` is the resulting formula for $`\mathcal I`$ (`tiltIntegral`). `count_lt_of_tiltIntegral_pos` shows that a positive real part of $`\mathcal I`$ gives $`f_{k-1}\lt f_k`$.
* **Two rows.** `qCatalan_eq` identifies MacMahon's polynomial, given by $`C\prod_{j=2}^{L}(1-q^j)=\prod_{j=2}^{L}(1-q^{L+j})`$, with the shifted polynomial of the rectangle with two rows. `qCatalan_small` gives the adjacent comparisons for $`16\le L\le75`$.

## Claims of the note used as hypotheses

These are statements of the written proof, not published theorems. Each is restricted to the case the assembly actually needs, with $`2\le d\le L`$. Here `tau d` is $`\tau_d=\min((d-1)/80,1/7)`$ and `cutoff d` is $`K_d`$ from [the tails](TAILS.md).

1. `FiniteRangeClaim`: $`f_{k-1}\le f_k`$ for $`150\lt dL\le1023`$ and $`L\lt k\le\lfloor D/2\rfloor`$. This is the run of [check_rectangles.cpp](check_rectangles.cpp) above the range proved in Lean.
2. `CentralClaim`: for $`dL\ge1024`$, $`L\lt k\le\lfloor D/2\rfloor`$ and a tilt of mean $`k-\tfrac12`$ with $`s=nt\le8`$, the real part of $`\mathcal I`$ is positive. This is the [central estimate](CENTRAL-ARCS.md) with the [outer estimates](OUTER-ARCS.md) and [check_center.py](check_center.py).
3. `PrefixTiltClaim`: in the same range with $`s\gt8`$ and $`t\gt\tau_d`$, the degree satisfies $`k\le K_d`$. This is the first lemma of [the tails](TAILS.md), which rests on the two integral bounds for the mean.
4. `PrefixClaim`: $`f_{k-1}\le f_k`$ for $`dL\ge1024`$ and $`L\lt k\le K_d`$. This is the run of [check_prefix.cpp](check_prefix.cpp).
5. `TailClaim`: for $`dL\ge1024`$, $`L\lt k\le\lfloor D/2\rfloor`$, $`s\gt8`$ and $`t\le\tau_d`$, the real part of $`\mathcal I`$ is positive. This is [the tails](TAILS.md) with [short rows](SHORT-ROWS.md), [long rows](LONG-ROWS.md) and [check_tail.py](check_tail.py).

`CentralClaim` and `TailClaim` are statements about the integral $`\mathcal I`$ formalized above, so the reduction from the estimates to the comparisons is kernel checked. Because the tilt is any real $`t`$ with the stated mean, the hypotheses do not depend on uniqueness of the tilt.

## Main statements

**Lean excerpt**

```lean
theorem near_unimodal_of_claims (hF : FiniteRangeClaim) (hC : CentralClaim)
    (hPT : PrefixTiltClaim) (hP : PrefixClaim) (hT : TailClaim) {d L : ℕ} (hd : 2 ≤ d)
    (hL : 2 ≤ L) (hn : 30 < d * L) : NearUnimodalAt d L

theorem near_unimodal_small {d L : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L) (hn : 30 < d * L)
    (h150 : d * L ≤ 150) : NearUnimodalAt d L
```

`qCatalan_of_claims` gives the two-row statement of the overview for every $`L\ge16`$ from the same five hypotheses: symmetry about $`L(L-1)/2`$, the values $`1,0,1`$ and weak increase up to the middle. `rect_facts` collects the unconditional facts for every rectangle with both sides at least two.

## What is not covered

* The five claims above. The note reports 200,505,153 comparisons in the finite range and 168,061,622 in the prefix. The Lean checker needs a separate declaration for each rectangle to keep kernel memory bounded. Memory already fails in tests at $`20\times20`$ (area 400) and at $`2\times511`$ (area 1,022), so the finite range cannot be finished this way. The analytic estimates and the interval certificates are not formalized.
* The proof that the tilt is unique. The assembly does not need it.
* The counts reported by the four programs are not reproduced in Lean.

## Checks

The modules use no `sorry`, no custom axioms, no `native_decide` and no `implemented_by` or `extern`. `#print axioms` for `near_unimodal_of_claims`, `near_unimodal_small`, `qCatalan_of_claims`, `qCatalan_small`, `not_unimodal` and `rect_facts` reports only `propext`, `Classical.choice` and `Quot.sound`. `lake build Conjectures.BksRectangularTableaux` succeeds under the pinned toolchain. Each of the six files of kernel checks takes 15 to 27 seconds to build.
