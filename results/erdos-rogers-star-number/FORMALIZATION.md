# Lean formalization of the Erdős–Rogers star number results

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3896) with Claude Opus 5.6. OpenAI Codex wrote the mathematical arguments with Cinna Davis.

The Lean development covers the three written proofs in this folder.

- Lean proves the counterexamples in [PROOF.md](PROOF.md) and [SIX.md](SIX.md) without assuming either published theorem below.
- For [tilings by translates](TRANSLATES.md), Lean proves the bound for zonotopes in all dimensions. For a general convex body it uses the Minkowski–Venkov–McMullen theorem through dimension four and both published theorems in dimension five.

The entry point is [ErdosRogersStarNumber.lean](../../lean/Conjectures/ErdosRogersStarNumber.lean). All names below are in the namespace `ErdosRogersStarNumber`. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## What the definitions model

- `star T C` is the number of members of the family `T` that meet `C`, as an extended natural number. A nonempty member counts itself, and one common point is enough. `starNumber T` is the supremum over the members.
- `IsConvexTiling T` says that `T` is a cover of the space by convex hulls of finite sets with nonempty, pairwise disjoint interiors, uniformly bounded diameters, finitely many members meeting each compact set, and a full lattice of periods. The tiles need not meet face to face.
- `AllSymmetric T` says that every tile is centrally symmetric about some point. `HasNoncongruentTiles T` says that no isometry of the space carries one of two particular tiles to the other.
- `ErdosRogersBound n` is the conjectured lower bound $`2^{n+1}-1`$ for all covers of $`\mathbb R^n`$ by nonempty closed sets of uniformly bounded diameter that are locally finite.
- `IsTranslativeTiling K X` says that `K` is a compact convex set with nonempty interior and that the translates of `K` by the vectors in `X` cover the space with pairwise disjoint interiors. The set `X` need not be a lattice or periodic.
- `HasMultiplicity K X m` says that almost every point lies in exactly $`m^d`$ of the bodies $`mK+x`$ with $`x\in X`$.
- `ContactBounds K X x` is the full conclusion of the star theorem at the tile `x`. If the tile meets $`s`$ tiles, itself included, and $`H`$ other tiles in dimension $`d-1`$, then $`H\le 2(2^d-1)`$ and $`2^{d+1}-1\le s`$. Equality in either bound holds exactly when every contact with another tile has dimension $`d-1`$.

## Tilings with small star number

| Lean theorem | Statement |
|---|---|
| `exists_tiling_six` | A tiling of $`\mathbb R^6`$ has star number at most 123. |
| `exists_tiling_of_six_le` | For every $`d\ge6`$ a tiling of $`\mathbb R^d`$ has star number at most $`124\cdot2^{d-6}-1`$, which is below $`2^{d+1}-1`$. |
| `not_erdosRogersBound`, `not_bound_all_closed_covers` | The conjectured bound fails for every $`n\ge6`$, for locally finite covers and so for all covers by closed sets of uniformly bounded diameter. |
| `exists_symmetric_tiling` | For every $`n\ge64`$ a tiling by centrally symmetric polytopes, two of them noncongruent, has a finite star number $`S`$ with $`625(S+1)\lt 624\cdot2^{n+1}`$. |
| `exists_symmetric_tiling_exponential` | For $`r\ge1`$ and every $`t\ge0`$ such a tiling of $`\mathbb R^{8r+t}`$ has $`12(S+1)\le169\cdot2^t\cdot204^r`$. |
| `exists_symmetric_tiling_72` | A tiling of $`\mathbb R^{72}`$ by centrally symmetric polytopes has star number below $`2^{73}-1`$. |
| `exists_grid_tiling` | The integer-grid example in $`\mathbb R^{9r}`$ has $`S\le58(512-1/3)^r`$. |
| `exists_grid_counterexample` | With $`r=5k`$ blocks and $`k\ge1536`$ the grid example is below the conjectured bound. |
| `exists_add` | Staggered prisms add $`t`$ dimensions and give $`S'+1=2^t(S+1)`$. |
| `exists_fine_cover` | For $`n\ge64`$ and $`\eta\gt0`$ the unit cube has a finite cover by closed convex sets of diameter less than $`\eta`$ in which every member meets fewer than $`2^{n+1}-2`$ members, itself included. |
| `not_lichtenbaumLower` | Lichtenbaum's lower condition fails at $`2^{n+1}-2`$ for $`n\ge64`$, with the member itself counted. |

Every periodic convex tiling has finitely many tiles up to translation, by `IsConvexTiling.finite_translation_classes`, and inradii bounded away from zero, by `IsConvexTiling.exists_inradius`.

## Tilings by translates

| Lean theorem | Statement |
|---|---|
| `zonotope_weighted` | For a full-dimensional zonotope and a locally finite real weight, constant multiplicity $`c`$ almost everywhere becomes $`m^dc`$ after dilation by a positive integer $`m`$. |
| `zonotope_multiplicity`, `zonotope_contacts` | The multiplicity theorem and the contact bounds for zonotopal tiles in every dimension. |
| `brick_tiling`, `brick_star` | The brick tiling, in which every tile meets exactly $`2^{d+1}-1`$ tiles, itself included. |
| `brickCenters_sub`, `brick_contactDim` | The brick centers are closed under subtraction, and every contact between different bricks has dimension $`d-1`$. |
| `contacts_of_multiplicity` | For a tiling by translates of a body symmetric about the origin, the contact bounds follow if the doubled tiles cover almost every point exactly $`2^d`$ times. |
| `dichotomy` | The separation of opposite facets by packing, equation (6) of the written proof. |
| `paired_smul` | The lemma for three-dimensional faces, equation (7). |
| `nonsymmetric_smul` | The equation for faces without central symmetry, equation (10). |
| `multiplicity_of_finrank_le_four` | Multiplicity in dimensions through four for a centered polytope with the classical symmetry conditions. |
| `multiplicity_voronoi_five` | Multiplicity in dimension five for lattice Voronoi cells with these conditions, for every tiling by translates. |
| `translates_multiplicity`, `translates_contacts` | The multiplicity theorem and the contact bounds for every convex body in dimensions $`1\le d\le5`$, from the two hypotheses below. |
| `translates_multiplicity_four`, `translates_contacts_four` | The same for $`1\le d\le4`$, from the first hypothesis only. |
| `translates_star_five` | Under both published hypotheses, every tile in a five-dimensional tiling by translates meets at least 63 tiles, including itself. |

**Lean excerpt**

```lean
theorem translates_contacts (hM : MinkowskiVenkovMcMullen) (hG : GarberVoronoiFive) (hd : 1 ≤ d)
    (hd5 : d ≤ 5) (h : IsTranslativeTiling K X) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    ContactBounds K X x
```

## The two published theorems

Lean takes both statements as hypotheses for the five-dimensional theorem. The separate proof through dimension four needs only the first.

- `MinkowskiVenkovMcMullen`. If translates of a convex body tile $`\mathbb R^d`$ with $`d\ge1`$, not necessarily face to face, then the body is a centrally symmetric polytope with centrally symmetric facets, and it also has a face-to-face lattice tiling. The published theorem also describes the belts of the polytope and has a converse. Neither is used, so neither is part of the hypothesis.
- `GarberVoronoiFive`. A convex body that tiles $`\mathbb R^5`$ face to face by translates is affinely equivalent to the Voronoi cell of a full lattice.

The first hypothesis supplies the face-to-face tiling that the second one needs. The multiplicity theorem then applies to the given set of centers, which can be different from that lattice.

## Differences from the written proofs

- The six-dimensional construction uses a sufficiently small $`\epsilon`$ instead of $`10^{-6}`$. A check of residues replaces the volume argument for the eight cubes.
- The bound for eight blocks checks all 256 words in the two-state count instead of the products of run factors.
- The statements about faces use almost everywhere equalities along translates of a subspace instead of distributional gradients. The weighted theorem for zonotopes needs only a locally finite weight, not a uniform bound on its total variation.
- In dimension five the written proof counts the faces of a dual polytope. The Lean proof compares classes of tight lattice vectors modulo twice the lattice. Three nonzero tight vectors that are orthogonal to each other force central symmetry of the face.

## What is not covered

- The two published theorems above.
- The sizes 240 and 2160 of the two shells of the $`E_8`$ lattice, and the remark that the grid construction in Section 3 of PROOF.md has two cells that are not translates. The main bounds do not need them.
- The theorem of Erdős and Rogers for lattice covers, which the written proofs mention only as background.
