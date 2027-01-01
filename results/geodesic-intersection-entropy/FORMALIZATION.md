# Lean formalization of the intersection entropy result

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the partial Lean formalization in [#4022](https://github.com/1337isnot1337/solved-conjectures/pull/4022) with Claude Opus 5.6. OpenAI Codex and Cinna Davis wrote the [original proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/ENTROPY.md).

The formalization is **partial**. The main theorem of [ENTROPY.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/ENTROPY.md) is not proved in Lean. The missing parts are the upper bound with the constant $`\pi\sqrt{2q\epsilon}`$ for an actual surface, the lower bound for topological types, the lower bound for surfaces with ends, and the theorem on invariant measures.

What is proved covers the definitions, the unrestricted upper bound, the comparison and scaling of the three counts, one range of budgets on closed surfaces from two published theorems, and a number of separate steps of the written argument.

## The model

The definitions are in [Model.lean](../../lean/Conjectures/GeodesicIntersectionEntropy/Model.lean).

* **Surface.** `IsSurfaceGroup Γ` says that $`\Gamma\subset\mathrm{SL}(2,\mathbb R)`$ is discrete and finitely generated and acts freely on Mathlib's upper half-plane with its hyperbolic metric. The surface is the quotient, and $`\Gamma`$ is its fundamental group. The fundamental group of an orientable hyperbolic surface lifts from $`\mathrm{PSL}(2,\mathbb R)`$ to such a group, so no surface is lost. `IsClosedSurface Γ` says that a compact set meets every orbit.
* **Euler characteristic.** `negEuler Γ` is $`q=b_1-1-b_2`$. Here $`b_1`$ is the rank of the abelianization, and $`b_2`$ is one for closed surfaces and zero otherwise. The theorems that involve $`q`$ assume $`q\gt0`$, as the written theorem does. Lean does not derive this from the other hypotheses.
* **Geodesics.** An oriented closed geodesic is a conjugacy class of hyperbolic elements. The length is the translation length, defined as the least displacement, and the axis is the set of points where it is attained. `trLength_eq` proves the trace formula $`\ell=2\mathop{\mathrm{arcosh}}(\lvert\mathop{\mathrm{tr}}\rvert/2)`$. `IsGeod` asks for a primitive nonperipheral class. On a closed surface nothing is peripheral. On other surfaces a class is called nonperipheral if some closed geodesic crosses it. Boundary geodesics are the ones for which this fails.
* **Crossings.** The lifts of a multicurve are the axes of the elements in its classes. An unordered transverse parameter pair corresponds to an orbit of unordered pairs of distinct lifts that meet. `crossings` counts these orbits, within and between components.
* **Counts.** `countN`, `countG` and `countP` are $`N_X(L,K)`$, $`G_X(L,K)`$ and $`P_X(L,K)`$. A multicurve is a finite set of counted classes that never contains a class with its reverse. Topological types are defined with homeomorphisms of the plane that are equivariant for an automorphism of $`\Gamma`$. These are the lifts of all homeomorphisms of the surface. `sameType_set_eq_iff` shows that two classes give the same set of classes exactly when they have the same type, so `countP` counts types.
* **Surfaces with ends.** `HasTruncatedCore Γ` states the decomposition of the Nielsen core into a compact part and disjoint cusp neighbourhoods. Finitely generated groups have it. Lean takes it as a hypothesis where it is needed. For closed surfaces no such hypothesis is used.

## Theorems about surfaces

The [main module](../../lean/Conjectures/GeodesicIntersectionEntropy.lean) contains or imports these.

* `rates_le_one`. For closed surfaces and for surfaces with a truncated core, the upper rates of all three counts are at most one at every budget. The proof includes the area bound for hyperbolic balls, the bound $`O(e^R)`$ for orbits, the bound $`O(e^B)`$ for closed geodesics, and the product over geodesics at the end of [WINDING.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/WINDING.md).
* `components_le`. A counted multicurve of length at most $`L`$ has $`o(L)`$ components, uniformly (Section 3 of WINDING.md). It assumes that every closed geodesic meets a fixed compact part.
* `countP_le_countG` and `countG_le_countN`. The second uses `mk_ne_mk_inv`, which says that a closed geodesic is not freely homotopic to its reverse.
* `rate_div_sqrt_monotone`. This is the note on existence. For each count, $`h^+(\epsilon)/\sqrt\epsilon`$ and $`h^-(\epsilon)/\sqrt\epsilon`$ are nonincreasing.
* `sharpRate_le_rateInf_countG`. On a closed surface, $`\min\{1,\pi\sqrt{2q\epsilon}\}`$ is a lower bound for the lower rate of $`G_X`$. It assumes the two published theorems below.
* `closed_surface_limit_large_budget`. Under the same assumptions, the rate of $`N_X`$ and of $`G_X`$ on a closed surface is an ordinary limit and equals $`\min\{1,\pi\sqrt{2q\epsilon}\}=1`$ for $`\epsilon\ge1/(2\pi^2q)`$.

**Lean excerpt**

```lean
theorem closed_surface_limit_large_budget (hΓ : IsSurfaceGroup Γ) (hcl : IsClosedSurface Γ)
    (hH : HuberLaw Γ) (hL : LalleyLaw Γ) (hq : 0 < negEuler Γ) {ε : ℝ}
    (hε : 1 / (2 * Real.pi ^ 2 * negEuler Γ) ≤ ε) :
    Tendsto (logRate (countN Γ) ε) atTop (𝓝 (sharpRate (negEuler Γ) ε)) ∧
      Tendsto (logRate (countG Γ) ε) atTop (𝓝 (sharpRate (negEuler Γ) ε))
```

The published theorems are hypotheses about the given closed surface, defined in [LowerClosed.lean](../../lean/Conjectures/GeodesicIntersectionEntropy/LowerClosed.lean).

* `HuberLaw Γ` is the prime geodesic theorem. The number of oriented primitive closed geodesics of length at most $`L`$ is asymptotic to $`e^L/L`$.
* `LalleyLaw Γ` is Lalley's law of large numbers in the form quoted by [Aougab and Souto before Lemma 2.2](https://arxiv.org/pdf/1606.06067v1#page=4). For every $`\delta\gt0`$, the proportion of geodesics of length at most $`L`$ with $`\lvert2J/\ell^2-1/(\pi^2q)\rvert\ge\delta`$ tends to zero.

Two further theorems are deductions from bounds that are **not** proved in Lean. `closed_surface_limit_of_upper` gives formula (2) for $`N_X`$ and $`G_X`$ from the missing upper bound and the two published theorems. `small_budget_limit_of_bounds` gives formula (1) for all three counts from the missing upper bound for $`N_X`$ and the missing lower bound for $`P_X`$.

## Separate steps of the written proof

These are general statements. They have not been combined into a bound for a surface.

* **[Binary words](../../lean/Conjectures/GeodesicIntersectionEntropy/BitWords.lean).** `card_wordFamilies_le` is the count in Section 5 of PIECES.md. Families of $`6Q`$ words of length at most $`n`$ with at most $`B`$ inversions number at most $`(n+1)^{12Q}e^{2\pi\sqrt{QB}}`$.
* **[Encoding](../../lean/Conjectures/GeodesicIntersectionEntropy/Encoding.lean).** `exists_directions_and_sheets` is the averaging step that gives $`J/(2d)`$, starting from an abstract list of at most $`2dJ`$ candidate pairs. `Code.links_unique` shows that words and marks determine the successor links. `coded_family_card_le` counts a family with an injective code. `rateSup_le_of_covers` passes from the bounds (1) of PIECES.md for all degrees $`d`$, as for closed surfaces, to $`\pi\sqrt{2q\epsilon}`$. `rateSup_le_of_trivial_cover` is the case $`d=1`$, $`Q=q`$ used for surfaces with boundary.
* **[Projection lemma](../../lean/Conjectures/GeodesicIntersectionEntropy/Projection.lean).** `projection_lemma` and `retained_length` prove the lemma of Section 1 of WINDING.md in the hyperbolic plane. The connectors have length at most $`\mathop{\mathrm{arcosh}}(\coth1)`$, which is the written constant $`\mathop{\mathrm{arctanh}}(1/\cosh1)`$. Paths in the plane with the same endpoints are homotopic, so the homotopy is not stated separately. The version for a convex subset of the plane is not stated.
* **[Cusp excursions](../../lean/Conjectures/GeodesicIntersectionEntropy/Excursions.lean).** `self_crossings` and `mutual_crossings` give the lower bounds $`w-1`$ and $`2\min(w_1,w_2)-2`$ for arcs in the plane. `long_excursions_le` gives $`O(L^{7/8})`$ long excursions in one cusp when at most $`\kappa L^2`$ relative crossing positions occur. The identification of these positions with crossings counted by `crossings` is not formalized.
* **[Covers](../../lean/Conjectures/GeodesicIntersectionEntropy/Covers.lean).** `exists_peripheral_quotient` constructs the cyclic and dihedral quotients of Section 2 of LOWER.md. `root_crossings_le` deduces inequality (4) from identity (3), and `lower_of_covers` is the limit in Section 5. The filled covering surfaces and identity (3) are not formalized.
* **[Partition names](../../lean/Conjectures/GeodesicIntersectionEntropy/Names.lean).** `separated_set_lower_bound` is inequality (2) of CURRENTS.md. The Shannon entropy estimate and the covering by separated points are hypotheses.

## What is missing

* The counting lemma of PIECES.md for a surface: triangulations of the covers, the ribbon order of lifted geodesics, the charge of inversions to crossings, the bounds for the number of pieces and for inversions inside one piece, the cost of the marks, and the recovery of homotopy classes at the joins.
* The passage in WINDING.md from cusp excursions on a surface to a compact model, including the $`O(L)`$ bound for all excursions.
* In LOWER.md, the bounded multiplicity of topological types, the count of geodesics through a marked point, the filled covers, the projection identity, and the length and multiplicity bounds.
* The theorem of CURRENTS.md. Geodesic currents, their intersection form, measure entropy of the flow, periodic closing and entropy density are not defined here.
* Huber's and Lalley's theorems, which are used only as the hypotheses named above.

The proofs use no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
