# Lean formalization of the two-quotient theorem

[Lean source](../../lean/Conjectures/XieXuMatroidQuotients.lean) · [Proof](proof.md) · [Statement](README.md) · [Sources and checks](audit.md)

The module `Conjectures.XieXuMatroidQuotients` formalizes the unfiltered case of the main theorem of the [proof](proof.md), with no extra ordinary matroid constraint $K$: inequality (1), together with its binomial form, the normalization of Xie–Xu Conjecture 17, the grouped-pair special case and the additive 2-matroid property. The repository's argument for this unfiltered case is proved in full. The filtered claim with a constraint $K$, and the reduction of every quotient of rank drop at most two to one-marker chains, are not formalized (see [Not formalized](#not-formalized)). **Two published facts about Lorentzian polynomials are not in Mathlib. They enter every main theorem as the explicit hypotheses `IndepPolyLorentzian` and `ComplPolyLorentzian`.** The formalization is therefore conditional on those two inputs and is not an unconditional kernel proof of the theorem. All theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

* Matroids are Mathlib's `Matroid E` on a finite type `E` with $n$ elements, so $n$ is `Fintype.card E`. Loops and parallel elements are allowed.
* `IsElemQuotient P Q` is the source definition of an elementary quotient that allows equality. The two matroids have the same ground set, and $`r_P - r_Q`$ is nondecreasing under inclusion with values at most $1$. It is stated additively with Mathlib's rank `Matroid.eRk`. The lower bound $0$ follows by taking the empty set.
* The markers are `Fin s`, and the points are `E ⊕ Fin s`. `Feasible M N T` says that `T` either has no marker and an `M`-independent ordinary part, or has exactly one marker $`p_i`$ and an ordinary part independent in $`N_i`$. `markerTotal M N w u j` is $`I_j`$, the sum over feasible $j$-sets of the product of the weights: `w` on ordinary points and `u` on markers.
* `IsAdditive2Matroid F` holds when the family contains the empty set and is closed under subsets, and when for feasible $S,T$ with $`|T|\ge|S|+2`$ some $`x\in T\setminus S`$ makes $`S\cup\{x\}`$ feasible. This was checked against the published definition (EJC 33 P4.9, condition $`(*)`$ with $l=2$ before Conjecture 17, page 18; preprint v2, page 15). There a 2-matroid is an independence system, meaning a subset-closed family, that satisfies this augmentation condition with the same inequality $`|T|\ge|S|+2`$. Xie and Xu call these 2-matroids, and the word additive is the repository's. The Lean definition also requires $`\emptyset`$ to be feasible. That excludes only the empty family, so `feasible_isAdditive2Matroid` implies the source property.
* The size $n$ in the inequalities is `Fintype.card E`, the size of the type, not of the Mathlib ground set `M.E`. If `M.E` is a proper subset of the type, the elements outside it behave as loops. The theorem then gives the source statement for the matroid with these loops added, which is a valid instance. When `M.E` is the whole type it is exactly the source statement.

## The two external hypotheses

`AtMostOnePosEigenvalue Q` states that a real $3\times3$ matrix is symmetric and that at most one of its Mathlib eigenvalues (`Matrix.IsHermitian.eigenvalues`) is positive. `hessianAt c m` is the Hessian of the quadratic derivative $`\partial^m F`$ of the trivariate form $`F=\sum_m c(m)x^{m_0}y^{m_1}z^{m_2}`$, with entries $`c(m+e_i+e_j)\,(m+e_i+e_j)!`$. `LorentzianHessians d c` requires `AtMostOnePosEigenvalue (hessianAt c m)` for every $m$ of total degree $d-2$. This is the Hessian clause in Brändén and Huh's definition of a Lorentzian polynomial. `specCoeff` gives the coefficients of the specialization $`X_i\mapsto w_ix`$ or $`X_i\mapsto w_iz`$, with positive weights, of a set family's homogeneous generating polynomial.

* `IndepPolyLorentzian`: for every matroid on a finite set, the specialized polynomial $`\sum_{I\ \mathrm{indep}}X^Iy^{|D|-|I|}`$ satisfies `LorentzianHessians`. This follows from the Brändén–Huh and Anari–Liu–Oveis Gharan–Vinzant theorem that this polynomial is Lorentzian, together with closure under nonnegative linear substitution.
* `ComplPolyLorentzian`: the same statement for the setwise complements of the independent sets, $`\sum_{I\ \mathrm{indep}}X^{D\setminus I}y^{|I|}`$. The proof cites Ardila-Mantilla, Cristancho, Denham, Eur, Huh and Wang, Theorem 1.5, together with Schweitzer, Lemma 1.

Within the hypotheses only the Hessian condition is assumed. The step from eigenvalues to the reverse Cauchy–Schwarz form used in the proof is itself proved, as `atMostOnePositive_of_eig`, by the spectral theorem.

## Main theorems

**Lean excerpt**

```lean
theorem xie_xu_quotient_chain (H1 : IndepPolyLorentzian) (H2 : ComplPolyLorentzian)
    (M H : Matroid E) (N : Fin s → Matroid E)
    (hMH : IsElemQuotient M H) (hHN : ∀ i, IsElemQuotient H (N i))
    (w : E → ℝ) (hw : ∀ x, 0 < w x) (u : Fin s → ℝ) (hu : ∀ i, 0 < u i)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card E) :
    ((k : ℝ) + 1) * ((Fintype.card E : ℝ) + 2 - k) *
        markerTotal M N w u (k - 1) * markerTotal M N w u (k + 1)
      ≤ (k : ℝ) * ((Fintype.card E : ℝ) + 1 - k) * markerTotal M N w u k ^ 2
```

This is inequality (1), $`k(n+1-k)I_k^2\ge(k+1)(n+2-k)I_{k-1}I_{k+1}`$ for $`1\le k\le n`$, for any number $s$ of markers. `xie_xu_quotient_chain_binomial` restates it in binomial form: $`I_j/\binom{n+1}{j}`$ is log-concave at each $`1\le k\le n`$.

**Lean excerpt**

```lean
theorem xie_xu_quotient_chain_conj17_binomial (H1 : IndepPolyLorentzian)
    (H2 : ComplPolyLorentzian) (M H : Matroid E) (N : Fin s → Matroid E)
    (hMH : IsElemQuotient M H) (hHN : ∀ i, IsElemQuotient H (N i))
    (w : E → ℝ) (hw : ∀ x, 0 < w x) (u : Fin s → ℝ) (hu : ∀ i, 0 < u i) (hs : 1 ≤ s)
    (k : ℕ) (hk : 1 ≤ k) (hkN : k + 1 ≤ Fintype.card E + s) :
    (markerTotal M N w u (k - 1) / ((Fintype.card E + s).choose (k - 1) : ℝ))
        * (markerTotal M N w u (k + 1) / ((Fintype.card E + s).choose (k + 1) : ℝ))
      ≤ (markerTotal M N w u k / ((Fintype.card E + s).choose k : ℝ)) ^ 2
```

This is the strongest normalization in Xie–Xu Conjecture 17, by the number $n+s$ of points, at every $`1\le k\le n+s-1`$. The inequality form is `xie_xu_quotient_chain_conj17`. The step from $n+1$ to $n+s$ uses `ulc_mono_normalization`, together with the vanishing of $`I_j`$ for $j>n+1$.

**Lean excerpt**

```lean
theorem xie_xu_grouped_pair_binomial (H1 : IndepPolyLorentzian) (H2 : ComplPolyLorentzian)
    (G : Matroid (E ⊕ Fin 2))
    (hpair : G.Indep ({Sum.inr 0, Sum.inr 1} : Set (E ⊕ Fin 2)))
    (w : E → ℝ) (hw : ∀ x, 0 < w x) (u : ℝ) (hu : 0 < u)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card E) :
    (pairTotal G w u (k - 1) / ((Fintype.card E + 1).choose (k - 1) : ℝ))
        * (pairTotal G w u (k + 1) / ((Fintype.card E + 1).choose (k + 1) : ℝ))
      ≤ (pairTotal G w u k / ((Fintype.card E + 1).choose k : ℝ)) ^ 2
```

This is the README's special case. An ordinary matroid `G` has two specified independent elements, labelled `inr 0` and `inr 1`. The items are the $n$ other elements and the pair, which is chosen whole or not at all and counts as one. `pairTotal` weights item sets by item count, and `expand` gives their underlying elements. The weighted totals divided by $`\binom{n+1}{j}`$ are log-concave. The inequality form is `xie_xu_grouped_pair`. The one-point extensions are the comaps of `G` deleting one element and of `G` contracting `inr 1`.

`feasible_isAdditive2Matroid` proves that the marker system is an additive 2-matroid for every chain $`M\to H\to N_i`$. This theorem uses no external hypothesis.

## Proof structure in Lean

* `quotExt` builds, from an elementary quotient $P\to Q$, a Mathlib matroid on `Option E` whose deletion and contraction of the extra point recover $P$ and $Q$, respectively, up to relabelling and the addition of loops outside the ground set. Its augmentation axiom is proved from the rank conditions in `extIndep_aug`.
* `spec_indep` and `spec_compl` identify the coefficients of polynomial (4) and of its complementary version. In the complementary version the reciprocal weights and the factor `(∏ w)⁻¹` handle the reversal $`(a_j,b_j)\mapsto(b_{n-j},a_{n-j})`$.
* `det_ineq_of_atMostOnePositive` and `comparison_of_hessian` derive (2), multiplied by $k\ell$, from the Hessian with zero corner entry. `comp_indep` and `comp_compl` give (2) and (3) for an extension.
* `ext_main` adds the comparisons with the common ratio from $H$, proves positivity of the middle levels and applies the arithmetic–geometric mean step `ulc_of_comp`. `binomial_form` converts to binomial coefficients.

## Not formalized

* The two Lorentzian facts above remain hypotheses.
* The additional ordinary matroid constraint $K$ (the filtered version, which uses the Ross–Süß–Wannerer operator) is not covered.
* The claim that one-marker chains cover every quotient of rank drop at most two, via $`r_H=\min(r_M,r_N+1)`$, is not formalized. Neither is the converse of the extension description of a quotient. Only the direction from quotient to extension is needed and proved.
* The criterion for the whole conjecture in the final section of the proof, and the examples in the audit, are not formalized.
