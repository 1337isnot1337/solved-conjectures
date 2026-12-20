# Lean formalization of the pointwise occupancy bound

The target is Conjecture 12 redux of Buys, van den Heuvel and Kang ([arXiv:2503.10002v2, p. 10](https://arxiv.org/pdf/2503.10002v2#page=10)), proved in the [pointwise proof](POINTWISE.md). The final statement is `BuysOccupancyLambert.conjecture12_redux`. It quantifies over every finite type `V` with `Nonempty V`, every `G : SimpleGraph V` with `G.CliqueFree 3`, every function `W` with $`W(u)\ge0`$ and $`W(u)e^{W(u)}=u`$ for all $`u\ge0`$, and every $`0\lt t\le1`$. With $`d`$ the average degree $`\sum_v\deg v/|V|`$, $`Z(t)=\sum_I t^{|I|}`$ and $`\mathbb E_t|I|=\sum_I|I|t^{|I|}/Z(t)`$, where $`I`$ ranges over the vertex sets satisfying Mathlib's `SimpleGraph.IsIndepSet`, the theorem states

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

`mem_indepSets_iff_isIndepSet` identifies `indepSets G` with the sets satisfying `G.IsIndepSet`. `expectedSize_eq_logDeriv` proves $`\mathbb E_t|I|=tZ'(t)/Z(t)`$. Mathlib has no Lambert function, so the module proves the facts it needs about any `W` with the property above: monotonicity, continuity and derivative $`W'(u)=W(u)/(u(1+W(u)))`$. It also constructs a concrete `lambertW` by the intermediate value theorem. `conjecture12_redux_lambertW` is the same statement for that function, so the hypothesis on `W` is satisfiable.

Every step of the pointwise argument in [POINTWISE.md](POINTWISE.md) is proved in the module. The separate free-energy argument in [PROOF.md](PROOF.md) and the asymptotic form of Conjecture 12 are not formalized; see the coverage paragraph below. The pointwise steps are:

- `toggle`, `Y_zero`, `sum_wMS` and `sum_wSS` give the single-vertex score identities and the covariance sum over ordered edges.
- `Z_star` decomposes the partition function at a vertex. It is the only step that uses triangle-freeness. `Tv_eq` gives the joint-uncovering sum $`\sum_J t^{|J|}K(J)`$.
- `tangent_ineq` replaces Jensen's inequality with the tangent line of the concave function $`x\mapsto x\log(t(1-x)/x)`$, giving `sum_Tv_le`. Cauchy–Schwarz is applied as the nonnegativity of a quadratic in `variance_alg`. Together they give `variance_bound`: $`\mathop{\mathrm{Var}}_t|I|/n\ge\alpha/(1+t+(t/\log(1+t))z)`$, where $`z=\log(t(1-\alpha)/\alpha)`$.
- `hasDerivAt_occ` proves $`t\alpha'(t)=\mathop{\mathrm{Var}}_t|I|/n`$. `hA_antitone` shows $`ze^z/(t(2+t))`$ is nonincreasing on $`t>0`$, using `stepA_ineq` together with $`1\le t/\log(1+t)\le1+t/2`$. `stepA` takes the limit $`t\to0^+`$ against the bound $`z\le dt/(1-dt/(1+t))`$ from `occ_ge`, which yields $`ze^z\le dt(1+t/2)`$.
- `low_range` covers $`W(td)\le9/4`$ through `exp_le_of_xexp_le` and `I_nonneg`. The inequality $`I(x,y)\ge0`$ is proved by a Hermite–Hadamard bound when $`x\le y`$, and when $`x>y`$ by monotonicity in $`x`$ and in $`y`$ down to the corner value $`I(9/4,853/1000)>0`$. Rational Taylor bounds on $`e^{853/1000}`$ and $`e^{9/4}`$ give $`40/47\lt W(2)\le853/1000`$ and the corner value.
- `occupancy_lambert_bound` covers $`W(td)\gt9/4`$. It applies the first-contact theorem `image_le_of_deriv_right_lt_deriv_boundary'` on $`[t_*,t]`$ with $`W(t_*d)=9/4`$. The contact inequality comes from `Q_bounds` and `contact_ineq`.

Coverage is complete for the pointwise statement in POINTWISE.md. It has no hypotheses beyond those of the written theorem, and no `sorry` or custom axioms. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for `conjecture12_redux`, `conjecture12_redux_lambertW`, `occupancy_lambert_bound` and `variance_bound`. The asymptotic Conjecture 12 at $`t=1`$ ($`\alpha(1)\ge(1-o(1))\log d/d`$) follows from this bound by an elementary limit. That limit, the separate free-energy (entropy) argument in [PROOF.md](PROOF.md) and the finite-graph computations in the verifiers are not formalized.

The Lean result is therefore Conjecture 12 redux only. Where the [landing page](README.md) states that Conjecture 12 itself is proved, the deduction from the pointwise bound to $`\alpha(1)\ge(1-o(1))\log d/d`$ is a written argument, not a Lean proof.

Integration status: when this page was written, the module was not yet imported by `lean/Conjectures.lean`, was not in the axiom-audit or kernel-recheck lists and was not recorded in `docs/lean-status.md`. The landing page still says no Lean formalization is recorded. Its verification line and README emoji must be updated together with that registration.

Run environment: the compilations recorded here (`lake env lean -DwarningAsError=true` and `lake build Conjectures.BuysOccupancyLambert` with Lean 4.35.0 and Mathlib v4.35.0) ran on the agent session's machine, not on homelab as the repository policy requires. They should be rerun on homelab, or through `scripts/verify_lean.sh` once the module is registered, before the result counts as a hosted receipt.

[Lean source](../../lean/Conjectures/BuysOccupancyLambert.lean)
