# Lean formalization: zeros close to the reals

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof in [#4011](https://github.com/1337isnot1337/solved-conjectures/pull/4011) with Claude Opus 5.6. Claude and Cinna Davis wrote the [original argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/berndtsson-zeros-near-reals/PROOF.md).

The Lean development proves all theorems and corollaries of the [written proof](PROOF.md): Theorem 1 with its addition, Theorem 2, and Corollaries 1, 2 and 3. It also proves the example on a product of half-planes that is described in the [overview](README.md). No published theorem is assumed. The results of Berndtsson, Lelong and Ronkin that the written proof cites are replaced by direct arguments.

[Main module](../../lean/Conjectures/BerndtssonZeros.lean), with its supporting files in [the folder of the same name](../../lean/Conjectures/BerndtssonZeros/Defs.lean). All names below are in the namespace `BerndtssonZeros`.

## Definitions

- Points of $`\mathbb C^n`$ are functions `Fin n → ℂ`. `euc` is the Euclidean length, `Tube K` is $`T(K)=\{x+iy:x\in K\}`$, and `cpx x y` is the point $`x+iy`$.
- `IsOpenConvexCone K` and `WellInside K' K` are the conditions on the two cones. The second one is $`K'\Subset K`$: a nonempty open cone with $`\overline{K'}\setminus\{0\}\subset K`$.
- `PSH u Ω` says that `u`, with values in $`[-\infty,\infty)`$, is upper semicontinuous and satisfies the sub-mean inequality on the boundary circle of every closed complex disc in `Ω`.
- `ClassP K u` is Berndtsson's class $`P(K)`$, with both the growth bound and the boundary condition. `logAbs F` is $`\log|F|`$, with the value $`-\infty`$ at the zeros.
- `IsRieszMeasure u Ω μ` says that $`\mu=\Delta u`$ in the sense of distributions: `u` is finite almost everywhere and locally integrable, $`\mu`$ is finite on compact subsets of `Ω`, and $`\int\varphi\,d\mu=\int u\,\Delta\varphi`$ for all smooth $`\varphi`$ with compact support in `Ω`.
- `Admissible t` are the conditions on $`t`$ in Theorem 1. `convIntegral μ K' t` is the integral below, with values in $`[0,\infty]`$, and `shell μ K' t k` is its part $`s_k`$ with $`2^k\le|x|\lt2^{k+1}`$.

```math
\int_{\{x\in K',\ |x|\ge1,\ |y|\lt t(|x|)\}}\frac{d\mu(z)}{|x|^{n}\,t(|x|)^{n-1}} \tag{1}
```

- `Example K F` says that $`F`$ is analytic in $`T(K)`$ with $`|F|\le1`$, is not identically zero, and is real on $`K`$. By `Example.classP` the function $`\log|F|`$ is then in $`P(K)`$ and has a Riesz measure. `classP_of_bounded` proves this without the assumption that $`F`$ is real on $`K`$.
- `shellCount E k` is the number $`e_k`$ of points of `E` with $`2^k\le|a|\lt2^{k+1}`$. It is a cardinality of a set in Mathlib's convention, with the value zero for infinite sets. The shells are finite for the separated sets to which it is applied.

## Theorems

- **Theorem 1**, `berndtsson_conjecture_false`. Let $`n\ge2`$, let the closure of $`K`$ contain no line, and let $`K'\Subset K`$. There is one $`F`$ as in `Example` for which (1) is infinite for every admissible $`t`$. It vanishes on a set $`E\subset K'`$ with a positive lower bound for the distances and $`\sum_{a\in E}|a|^{-n}=\infty`$. By `admissible_one` this includes $`t\equiv1`$.
- **Half-planes**, `berndtsson_false_half_planes`. For $`K=(0,\infty)^n`$ and some cone $`K'\Subset K`$ (the proof takes a cone around the diagonal) the same holds with distances at least $`1`$, and all coordinates of the points except one fixed coordinate are integers.
- **Theorem 2**, `shells_sq_summable`. For $`u\in P(K)`$ and $`t`$ as in the written statement, $`\sum_k s_k^2\lt\infty`$. The closure of $`K`$ may contain lines. `riesz_measure_exists` gives the existence of $`\mu`$. The case $`u=\log|F|`$, $`t\equiv1`$ is `shells_sq_summable_one`.
- **Addition to Theorem 1**, `shells_lower_bound`. For every sequence $`\kappa_j>0`$ with $`\sum\kappa_j^2\lt\infty`$ there is $`F`$ such that for each admissible $`t`$ there are $`c>0`$ and $`k_1\lt k_2\lt\cdots`$ with $`s_{k_j}\ge c\kappa_j`$ for large $`j`$. The theorem also gives a separated set of real zeros with the same lower bound for the numbers of points in the shells.
- **Sharpness**, `exponent_two_sharp`. One $`F`$ has $`\sum_k s_k^p=\infty`$ for all $`0\lt p\lt2`$ and all admissible $`t`$.
- **Corollary 1**, `zero_of_vanishing_on_separated` and `uniqueness_exponent_sharp`. The first one is the uniqueness statement. The second one gives a single separated set $`E\subset K'`$ with $`\sum_k(2^{-kn}e_k)^p=\infty`$ for all $`0\lt p\lt2`$ that is contained in the zero set of a function as in `Example`.
- **Corollary 2**, `muntz_lattice`. The closed linear span of the monomials is $`C_0`$ in the space of continuous functions on $`[0,1]^2`$, and it is all of $`L^2([0,1]^2)`$. The functions are complex valued.
- **Corollary 3**, `muntz_counterexample`. The same set $`E`$ works for $`C_0`$ and for $`L^2`$. The functions $`x^py^q`$ with real $`q`$ are written `mn p q`, and `mn_real` gives their values.

**Lean excerpt**

```lean
theorem berndtsson_conjecture_false (hn : 2 ≤ n) (hK : IsOpenConvexCone K)
    (hL : ContainsNoLine (closure K)) (hK' : WellInside K' K) :
    ∃ F, Example K F ∧
      (∀ t, Admissible t → ∀ μ, IsRieszMeasure (logAbs F) (Tube K) μ → convIntegral μ K' t = ⊤) ∧
      ∃ E ⊆ K', (∀ a ∈ E, F (cpx a 0) = 0) ∧
        (∃ h > 0, ∀ a ∈ E, ∀ b ∈ E, a ≠ b → h ≤ euc (a - b)) ∧
        ¬ Summable fun a : E => (euc (a : Fin n → ℝ) ^ n)⁻¹
```

**Lean excerpt**

```lean
theorem shells_sq_summable (hK : IsOpenConvexCone K) (hK' : WellInside K' K)
    {u : (Fin n → ℂ) → EReal} (hu : ClassP K u) {μ : Measure (Fin n → ℂ)}
    (hμ : IsRieszMeasure u (Tube K) μ) {t : ℝ → ℝ} (hpos : ∀ r, 1 ≤ r → 0 < t r)
    (hmono : MonotoneOn t (Ici 1)) (hdbl : ∃ D : ℝ, ∀ r, 1 ≤ r → t (2 * r) ≤ D * t r)
    (hint : IntegrableOn (fun r => t r ^ 2 / r ^ 3) (Ici 1)) :
    ∑' k, shell μ K' t k ^ 2 < ⊤
```

## Differences from the written proof

- The function in Theorem 1 is the series of Section 1 of the written proof, with other numerical constants. Its mass near the reals is bounded below by balls around a grid of complex zeros, each with a Lelong lower bound that is proved here (`lelong`). The monotonicity theorem and the Hausdorff measure bound of Berndtsson's paper are not used.
- Theorem 2 uses the same comparison of dyadic scales and also a reduction to smooth functions. Ronkin's theorem, the Riesz decomposition and Herglotz's theorem are replaced by the bound $`u(x+iy)\le C|x|`$ in $`T(K)`$ (`ClassP.growth_re`), which is proved with an estimate in a half-plane, and by Green's formula with explicit test functions. The auxiliary Lemmas 1, 2, 2′ and 3 of the written proof therefore have no exact counterparts in Lean.
- In Corollary 3 the set $`E`$ is the zero set of Section 1 shifted by $`(-1,-1)`$, so that one set serves for $`C_0`$ and $`L^2`$.

## Not covered

The formula (1) is the reading of Berndtsson's conjecture that the written proof explains. Berndtsson did not write it as a formula, and the Lean statement cannot settle that question of interpretation. The description of $`\mu`$ as $`2\pi`$ times the area of the zero set is not formalized. The same holds for the remarks on earlier work: Berndtsson's Example 3.2 and Theorem 3.3, the earlier uniqueness theorems, and Long's theorem for two integer coordinates with its comparison to Corollary 2.
