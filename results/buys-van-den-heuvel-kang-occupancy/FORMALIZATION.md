# Lean formalization of the average-degree occupancy bounds

Conjecture 12 of Buys, van den Heuvel and Kang and its pointwise strengthening, Conjecture 12 redux ([arXiv:2503.10002v2, p. 10](https://arxiv.org/pdf/2503.10002v2#page=10)), are both proved in Lean. There are two modules, and each uses the namespace of its own name.

- [`BuysOccupancyLambert.lean`](../../lean/Conjectures/BuysOccupancyLambert.lean) proves Conjecture 12 redux, the [pointwise theorem](POINTWISE.md).
- [`BuysOccupancyAsymptotic.lean`](../../lean/Conjectures/BuysOccupancyAsymptotic.lean) imports the first module and deduces the [uniform asymptotic theorem](PROOF.md). Conjecture 12 is its case $`t=1`$.

## Definitions

A graph is `G : SimpleGraph V` on a finite type `V`. Triangle-free means Mathlib's `G.CliqueFree 3`, and the average degree is $`d=\sum_v\deg v/|V|`$. The sums $`Z(t)=\sum_I t^{|I|}`$ and $`\mathbb E_t|I|=\sum_I|I|t^{|I|}/Z(t)`$ run over `indepSets G`. `mem_indepSets_iff_isIndepSet` identifies its members with the vertex sets satisfying Mathlib's `G.IsIndepSet`. `expectedSize_eq_logDeriv` proves $`\mathbb E_t|I|=tZ'(t)/Z(t)`$.

Mathlib has no Lambert function. The first module proves the facts it needs about any function $`W`$ with $`W(u)\ge0`$ and $`W(u)e^{W(u)}=u`$ for all $`u\ge0`$: monotonicity and, for $`u\gt0`$, continuity and the derivative $`W'(u)=W(u)/(u(1+W(u)))`$. It also constructs a concrete `lambertW` by the intermediate value theorem.

## The pointwise theorem

`conjecture12_redux`: for every finite nonempty triangle-free graph, every function $`W`$ with the property above and every $`0\lt t\le1`$,

```math
\frac{\mathbb E_t|I|}{|V|}\ge\frac{W(td)-W(2t)}{d-2}\quad(d\ne2),\qquad
\frac{\mathbb E_t|I|}{|V|}\ge\frac{t e^{-W(2t)}}{1+W(2t)}\quad(d=2).
```

**Lean excerpt**

```lean
theorem conjecture12_redux {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (W : ℝ → ℝ) (hW : ∀ u : ℝ, 0 ≤ u → 0 ≤ W u ∧ W u * exp (W u) = u)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let d : ℝ := (∑ v, (G.degree v : ℝ)) / Fintype.card V
    let Z : ℝ := ∑ I ∈ indepSets G, t ^ I.card
    let EI : ℝ := (∑ I ∈ indepSets G, (I.card : ℝ) * t ^ I.card) / Z
    (d ≠ 2 → (W (t * d) - W (2 * t)) / (d - 2) ≤ EI / Fintype.card V) ∧
      (d = 2 → t * exp (-W (2 * t)) / (1 + W (2 * t)) ≤ EI / Fintype.card V)
```

`conjecture12_redux_lambertW` is the same statement for `lambertW`, so the hypothesis on $`W`$ is satisfiable. `tendsto_lambert_quotient`, in the second module, proves that the bound at $`d=2`$ is the limit of the quotient as $`d\to2`$.

## The asymptotic theorem

`uniform_asymptotic`: for every $`\varepsilon\gt0`$ there is $`M\gt0`$ such that every finite nonempty triangle-free graph and every $`0\lt t\le1`$ with $`td\ge M`$ satisfy

```math
\frac{\mathbb E_t|I|}{|V|}\ge(1-\varepsilon)\,\frac{\log(td)}{d}.
```

**Lean excerpt**

```lean
theorem uniform_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ),
        G.CliqueFree 3 → 0 < t → t ≤ 1 →
        let d : ℝ := (∑ v, (G.degree v : ℝ)) / Fintype.card V
        let Z : ℝ := ∑ I ∈ indepSets G, t ^ I.card
        let EI : ℝ := (∑ I ∈ indepSets G, (I.card : ℝ) * t ^ I.card) / Z
        M ≤ t * d → (1 - ε) * log (t * d) / d ≤ EI / Fintype.card V
```

$`M`$ is chosen before the graph and the fugacity, so it depends only on $`\varepsilon`$. `occupancy_ge_of_threshold_le` gives the bound with the explicit value $`M=\max(e,(2/\varepsilon)^{2/\varepsilon})`$.

`conjecture12` is the case $`t=1`$, stated without weights. For every $`\varepsilon\gt0`$ there is $`d_0\gt0`$ such that every finite triangle-free graph of average degree $`d\ge d_0`$ satisfies

```math
\frac{\sum_I|I|}{\sum_I 1}\ge(1-\varepsilon)\,|V|\,\frac{\log d}{d}.
```

**Lean excerpt**

```lean
theorem conjecture12 (ε : ℝ) (hε : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 →
        let d : ℝ := (∑ v, (G.degree v : ℝ)) / Fintype.card V
        d₀ ≤ d →
          (1 - ε) * Fintype.card V * log d / d ≤
            (∑ I ∈ indepSets G, (I.card : ℝ)) / (indepSets G).card
```

The left side of the display is the expected size of a uniformly random independent set. The graph without vertices has average degree 0, as in the source, so $`d\ge d_0`$ excludes it. `conjecture12_logDeriv` states the same theorem with $`Z'(1)/Z(1)`$ on the left, as in the source.

## The Prove2Me mission

The mission `hard-core-average-degree-occupancy` states both theorems with [its own definitions](../../integrations/prove2me/Definitions/Def_Prove2MeAverageDegreeOccupancy.lean). The namespace `BuysOccupancyAsymptotic.Mission` copies those definitions unchanged. `Mission.pointwise` and `Mission.uniform_asymptotic` prove the exact statements of [`goal.lean`](../../integrations/prove2me/missions/hard-core-average-degree-occupancy/goal.lean) and [`uniform-asymptotic.lean`](../../integrations/prove2me/missions/hard-core-average-degree-occupancy/uniform-asymptotic.lean). The definitions agree with the ones above:

- `triangleFree_iff`: the mission's triangle predicate is equivalent to `G.CliqueFree 3`.
- `avgDegree_eq`: the number of ordered adjacent pairs divided by $`|V|`$ is the average degree.
- `independentSets_eq` and `occupancy_eq`: the independent sets and the occupancy fraction are the same.
- `W_eq_lambertW`: for every $`x\ge0`$, the supremum of all $`w\ge0`$ with $`we^w=x`$ is `lambertW x`. For $`x\lt0`$ no such $`w`$ exists, and both functions are 0 by convention.

## The pointwise proof

Every step of the argument in [POINTWISE.md](POINTWISE.md) is proved in the first module.

- `toggle`, `Y_zero`, `sum_wMS` and `sum_wSS` give the single-vertex score identities and the covariance sum over ordered edges.
- `Z_star` decomposes the partition function at a vertex. It is the only step that uses triangle-freeness. `Tv_eq` gives the joint-uncovering sum $`\sum_J t^{|J|}K(J)`$.
- `tangent_ineq` replaces Jensen's inequality with the tangent line of the concave function $`x\mapsto x\log(t(1-x)/x)`$, giving `sum_Tv_le`. Cauchy–Schwarz is applied as the nonnegativity of a quadratic in `variance_alg`. Together they give `variance_bound`: $`\mathop{\mathrm{Var}}_t|I|/n\ge\alpha/(1+t+(t/\log(1+t))z)`$, where $`n=|V|`$, $`\alpha=\mathbb E_t|I|/n`$ and $`z=\log(t(1-\alpha)/\alpha)`$.
- `hasDerivAt_occ` proves $`t\alpha'(t)=\mathop{\mathrm{Var}}_t|I|/n`$. `hA_antitone` shows $`ze^z/(t(2+t))`$ is nonincreasing on $`t\gt0`$, using `stepA_ineq` together with $`1\le t/\log(1+t)\le1+t/2`$. `stepA` takes the limit $`t\to0^+`$ against the bound $`z\le dt/(1-dt/(1+t))`$ from `occ_ge`, which yields $`ze^z\le dt(1+t/2)`$.
- `low_range` covers $`W(td)\le9/4`$ through `exp_le_of_xexp_le` and `I_nonneg`. The inequality $`I(x,y)\ge0`$ of the written proof is shown by a Hermite–Hadamard bound when $`x\le y`$, and when $`x\gt y`$ by monotonicity in $`x`$ and in $`y`$ down to the corner value $`I(9/4,853/1000)\gt0`$. Rational Taylor bounds on $`e^{853/1000}`$ and $`e^{9/4}`$ give $`40/47\lt W(2)\le853/1000`$ and the corner value.
- `occupancy_lambert_bound` covers $`W(td)\gt9/4`$. It applies the first-contact theorem `image_le_of_deriv_right_lt_deriv_boundary'` on $`[t_*,t]`$ with $`W(t_*d)=9/4`$. The contact inequality comes from `Q_bounds` and `contact_ineq`.

## The asymptotic proof

The second module derives the asymptotic theorem from the pointwise bound.

- `log_sub_log_log_le`: $`W(u)\ge\log u-\log\log u`$ for $`u\ge e`$. The number $`x=\log u-\log\log u`$ satisfies $`xe^x=ux/\log u\le u`$, and $`w\mapsto we^w`$ is increasing on $`w\ge0`$.
- `occupancy_ge_log_sub_log_log`: if $`td\ge e`$, the occupancy fraction is at least $`(\log(td)-\log\log(td)-1)/d`$. Here $`d\ge td\gt2`$, so the numerator $`W(td)-W(2t)`$ is nonnegative and the denominator $`d-2`$ can be replaced by $`d`$. Also $`W(2t)\le W(2)\lt1`$.
- `log_log_add_one_le`: $`\log\log u+1\le\varepsilon\log u`$ for $`u\ge\max(e,(2/\varepsilon)^{2/\varepsilon})`$.

## Coverage

The pointwise theorem of [POINTWISE.md](POINTWISE.md) and the uniform asymptotic theorem of [PROOF.md](PROOF.md) are covered in full, with Conjecture 12 and both mission statements. No hypothesis stands for a step of a proof.

PROOF.md proves the asymptotic theorem in another way. It integrates its variance bound to a free-energy inequality and compares the result with the source's theorem on the partition function. This is a second proof of the same statement. Its variance bound is `variance_bound`, and its formula for the derivative of the occupancy is `hasDerivAt_occ`. The free-energy inequality and the comparison with the source's theorem are not formalized. The finite-graph computations in the verifiers are not formalized either.

The modules contain no `sorry` and no custom axioms. Every theorem in them depends only on `propext`, `Classical.choice` and `Quot.sound`.

The contributor first compiled the pointwise module outside the homelab. The integration check on the homelab compiled it with warnings as errors, audited the declarations and replayed the proof with the Lean 4.35.0 kernel. The repository imports that module and checks seven required names. The contributor compiled the asymptotic module with warnings as errors, and replayed both modules with the same kernel, outside the homelab.
