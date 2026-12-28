# Lean formalization of the disc algebra up to homeomorphisms

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3741) with Claude Opus 5.6.

**Status: partial.** Theorem 1, the Proposition on Shapiro's function and the necessity part of Theorem 2 are proved in full. The sufficiency part of Theorem 2 is proved from one explicit hypothesis, the published factorisation of Stoïlow. That theorem is not proved in Lean here.

The statements are in the [main module](../../lean/Conjectures/DiscAlgebraHomeomorphisms.lean), in the namespace `DiscAlgebraHomeomorphisms`. The proofs are in the [submodules](../../lean/Conjectures/DiscAlgebraHomeomorphisms). All theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

The [definitions](../../lean/Conjectures/DiscAlgebraHomeomorphisms/Basic.lean) model the written text as follows.

* `InDiscAlgebra f` is Mathlib's `DiffContOnCl ℂ f (ball 0 1)`. The function is holomorphic in the open unit disc and continuous on the closed disc.
* `SensePreservingHomeo φ` says that a homeomorphism of Mathlib's `Circle` is given in terms of the angle by a continuous strictly increasing function on the real line.
* `ReparametrizedDiscAlgebra` is the class $`\widetilde A`$ of all functions $`f\circ\varphi`$ on the circle.
* `arcLength` is arc length on the circle, with total mass $`2\pi`$.
* `shapiroL` is the function $`L`$, defined by its series.
* `HasWinding γ n` says that a $`2\pi`$-periodic curve has a continuous logarithm on the real line that grows by $`2\pi i n`$ over each period.
* `OpenInDisc`, `LightInDisc` and `SensePreservingInDisc` are the three conditions on the restriction of the extension to the open disc. The last one asks, for each point $`z_0`$ of the disc, for a positive winding number about $`F(z_0)`$ on all sufficiently small circles about $`z_0`$.
* `NotConstantOnArcs g` and `HasOpenLightExtension g` are conditions 1 and 2 of Theorem 2.
* `StoilowFactorisation` is the published theorem that is assumed. Every continuous open light map of the open unit disc into the plane has the form $`f\circ h`$, where $`h`$ is a homeomorphism of the disc onto the disc or the plane and $`f`$ is holomorphic on the image of $`h`$. It combines Stoïlow's theorem with the uniformisation theorem. It does not claim that $`h`$ preserves the sense.

Two small theorems test the definitions. Complex conjugation is not sense-preserving (`not_sensePreserving_conj`), and $`z\mapsto z^{-1}`$ is not in $`\widetilde A`$ (`inv_notMem`).

## Theorems

`theorem_one` is Theorem 1. For every continuous $`h`$ on the circle and every $`\varepsilon>0`$ some $`g`$ in $`\widetilde A`$ satisfies $`|g(z)|\le\sup|h|`$ for all $`z`$ and equals $`h`$ on a closed set of arc length larger than $`2\pi-\varepsilon`$.

**Lean excerpt**

```lean
theorem theorem_one {h : Circle → ℂ} (hh : Continuous h) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ReparametrizedDiscAlgebra, (∀ z, ‖g z‖ ≤ ⨆ w, ‖h w‖) ∧
      ∃ C : Set Circle, IsClosed C ∧ ENNReal.ofReal (2 * π - ε) < arcLength C ∧
        ∀ z ∈ C, g z = h z
```

`shapiro_conjecture_false` applies this to $`L`$ and adds the Proposition: $`L`$ is not in $`\widetilde A`$, and no function in $`\widetilde A`$ equals $`L`$ almost everywhere.

**Lean excerpt**

```lean
theorem shapiro_conjecture_false :
    (∀ ε : ℝ, 0 < ε → ∃ g ∈ ReparametrizedDiscAlgebra, ∃ C : Set Circle, IsClosed C ∧
      ENNReal.ofReal (2 * π - ε) < arcLength C ∧ ∀ z ∈ C, g z = shapiroL z) ∧
    shapiroL ∉ ReparametrizedDiscAlgebra ∧
    ∀ g ∈ ReparametrizedDiscAlgebra, ¬ g =ᵐ[arcLength] shapiroL
```

`not_shapiro_conjecture` is the literal negation of the conjecture: it is not true that every function in $`\widetilde A`$ differs from $`L`$ somewhere on each set of positive measure.

`theorem_two_necessity` proves without any assumed theorem that a nonconstant function in $`\widetilde A`$ satisfies both conditions of Theorem 2. `theorem_two` is the full equivalence, with the hypothesis `StoilowFactorisation`.

**Lean excerpt**

```lean
theorem theorem_two_necessity {g : Circle → ℂ} (hnc : ¬ ∃ c, ∀ z, g z = c)
    (hg : g ∈ ReparametrizedDiscAlgebra) : NotConstantOnArcs g ∧ HasOpenLightExtension g

theorem theorem_two (hSt : StoilowFactorisation) {g : Circle → ℂ} (hnc : ¬ ∃ c, ∀ z, g z = c) :
    g ∈ ReparametrizedDiscAlgebra ↔ NotConstantOnArcs g ∧ HasOpenLightExtension g
```

`mem_of_factorisation` is the part of the sufficiency proof that needs no assumed theorem. If $`g`$ is not constant on any arc and has a continuous sense-preserving extension that is already factored as $`f\circ h`$, then $`g`$ belongs to $`\widetilde A`$. `StoilowFactorisation` is used only to supply this factorisation.

`const_mem` says that constant functions belong to $`\widetilde A`$. `exists_extension_notMem` proves the remark on the first condition: some continuous nonconstant function satisfies condition 2 but does not belong to $`\widetilde A`$.

## Published theorems that are proved here

* `rudin_carleson` is the theorem of Rudin and Carleson with the sharp bound, for compact subsets of the circle of linear measure zero. The proof constructs Fatou's peak function.
* `fatou` is Fatou's theorem on radial limits of bounded holomorphic functions.
* `eq_zero_of_radial_zero` is the case of the theorem of F. and M. Riesz for an arc.

## Differences from the written proof

* The homeomorphism in Theorem 1 is the normalised primitive of the indicator function of an open dense set of angles. The written proof uses Cantor's theorem on countable dense orders.
* The curve $`G`$ on the circle misses a value from the disc because its Hausdorff dimension is at most $`4/3`$. The written proof shows that the curve has area zero. The argument principle is replaced by approximation with polynomials.
* In Step 3 of Theorem 2 no Jordan curve is used. The same sweeping lemma as in Step 2, applied to the inverse homeomorphism, gives an arc that the extended map sends to a point. The maximum principle on the image of a sector then takes the place of Lindelöf's theorem.
* The extended homeomorphism preserves the sense on the circle by a comparison of winding numbers on circles about the origin.

## Not covered

The proof of Stoïlow's factorisation is not covered. The written result does not treat homeomorphisms that must preserve sets of measure zero, and neither does the formalization.
