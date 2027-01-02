# Lean formalization of weak Lefschetz in three variables

**Status: partial.** The two main theorems of the written note, the separation theorem and the growth criteria, are hypotheses of the Lean statements. They are claims of the note itself. We take them as hypotheses only because no other route was available: their proofs use morphisms of the projective plane, Bézout's theorem, the Hilbert–Burch and Buchsbaum–Eisenbud resolutions, vector bundles on the plane and the Grauert–Mülich theorem, and none of these is available in Mathlib. The published reduction of Boij, Migliore, Miró-Roig, Nagel and Zanello is a third hypothesis. Everything else stated below is proved, with no `sorry` and only the standard axioms.

[Lean source](../../lean/Conjectures/TernaryWeakLefschetz.lean), namespace `TernaryWeakLefschetz`.

## Definitions

Let $`S=k[x_0,x_1,x_2]`$ over a field $`k`$ and $`A=S/I`$.

* `GorensteinFourSI.IsGorenstein I e`, from the shared package: $`I`$ is homogeneous, $`A`$ is finite dimensional, the socle of $`A`$ (the elements killed by all variables) is the graded piece of degree $`e`$, and that piece has dimension one. This is a standard graded Artinian Gorenstein algebra of socle degree $`e`$.
* `ZanelloLevelInterval.hilbertFunction I i` is $`h_i=\dim_k A_i`$, and `diff I i` is $`g_i=h_i-h_{i-1}`$ with $`h_{-1}=0`$.
* `GorensteinFourSI.part I i` is $`I_i`$, the forms of degree $`i`$ in $`I`$. `numGens I i` is $`\nu_i=\dim I_i-\dim(\mathfrak m I)_i`$, the number of minimal generators of degree $`i`$, where $`(\mathfrak m I)_{i}`$ is spanned by the products $`x_t f`$ with $`f\in I_{i-1}`$.
* `HasWLP I`: some linear form $`L`$ gives, in every degree $`i`$, a multiplication $`A_i\to A_{i+1}`$ that is injective (`MulInj`) or surjective (`MulSurj`).
* `IsCompressed I e`: Gorenstein with $`h_i=\min(\dim S_i,\dim S_{e-i})`$.
* `linRel I d`: the linear relations among the forms of $`V=I_d`$, that is the triples $`(w_0,w_1,w_2)\in V^3`$ with $`x_0w_0+x_1w_1+x_2w_2=0`$.
* A general linear form: `linForm c` is $`c_0x_0+c_1x_1+c_2x_2`$, and "general" means that a fixed nonzero polynomial does not vanish at $`c`$. This notion of generality has content only over an infinite field; over a finite field some nonzero polynomial vanishes at every point.

## The hypotheses

* `Question38 k`: every Gorenstein quotient of $`S`$ with $`h_1=3`$ has the weak Lefschetz property. This is the open question and is not assumed anywhere.
* `CompressedReduction k` is Lemma 2.4 with Corollary 2.5 of Boij, Migliore, Miró-Roig, Nagel and Zanello (published in characteristic zero; stated here over `k`) for codimension at most three: if all compressed Gorenstein quotients of $`S`$ of odd socle degree have the weak Lefschetz property, then all Gorenstein quotients of $`S`$ have it.
* `GrowthCriteria k` is the theorem of `MIDDLE-GROWTH.md`, a claim of the note. With $`m=\lfloor e/2\rfloor`$ and $`e\ge2`$, the weak Lefschetz property follows from $`g_m-\nu_{m+2}\le2`$ or from $`g_m\le3`$ when $`e=2m+1`$, and from $`g_m\le1`$ or from $`g_{m-1}\le4`$ when $`e=2m`$. The note proves this over fields of characteristic zero. `GrowthCriteria k` is stated over every field but is false in characteristic two: `not_growthCriteria_charTwo` proves this with $`(x_0^2,x_1^2,x_2^2)`$ in socle degree three. So `sperner_bound` and `hasWLP_of_linRel` have content only in characteristic zero.
* `Separation k` is the theorem of `SEPARATION.md` §3, a claim of the note, in algebraic form. Let $`A`$ be Gorenstein of socle degree $`2d-1`$ with $`d\ge2`$ and $`I_{d-1}=0`$. For a general linear form $`L`$ and every quadric $`q`$ that does not vanish identically on the line $`B=\{L=0\}`$,

```math
S_d=I_d+q\,S_{d-2}+L\,S_{d-1}.
```

Over an algebraically closed field the length-two subschemes of $`B`$ are the zero schemes of such $`q`$, so this says that $`V=I_d`$ separates every pair of points and every tangent direction of a general line. The note proves this over algebraically closed fields of characteristic zero.

## Proved theorems

* `hasWLP_iff`: a Gorenstein algebra of socle degree $`e`$ has the weak Lefschetz property exactly when some linear form is surjective from degree $`\lfloor e/2\rfloor`$ to the next. `hasWLP_of_mulSurj`, `mulSurj_succ`, `mulInj_of_mulSurj` and `mulSurj_of_mulInj` give the reduction used at the start of `MIDDLE-GROWTH.md` §1 (surjectivity persists, and the pairing exchanges injectivity and surjectivity in complementary degrees).
* `hasWLP_iff_line`: in socle degree $`2d-1`$ the property holds exactly when $`S_d=I_d+L\,S_{d-1}`$ for some linear form $`L`$, that is when the restrictions of $`V`$ span all forms of degree $`d`$ on the line. This is the question left open by the separation theorem.
* `isCompressed_iff`: in socle degree $`2d-1`$ with $`d\ge1`$, compressed means $`I_{d-1}=0`$. Then `hilb_one_compressed` gives $`h_1=3`$ for $`d\ge2`$, `diff_compressed` gives $`g_{d-1}=d`$, `finrank_part_d` gives $`\dim V=d+1`$, and `numGens_eq_linRel` gives that $`\nu_{d+1}`$ is the number of independent linear relations among the forms of $`V`$.
* `isGorenstein_colon`: for a form $`C\notin I`$ of degree $`a\le e`$, the colon ideal $`(I:C)`$ is Gorenstein of socle degree $`e-a`$.
* `finrank_inf_mul_le` is inequality (4) of `SEPARATION.md`: for a form $`C`$ of degree $`a`$ with $`1\le a\le d`$, $`\dim(V\cap C\,S_{d-a})\le d-a+1`$. `not_le_mul` is its consequence that no form of positive degree divides every element of $`V`$, the algebraic content of the finiteness of the base locus.
* `middle_no_common_factor` is the first step of `MIDDLE-GROWTH.md` §1: for any Gorenstein quotient of $`S`$ of socle degree $`e\ge2`$, no form of positive degree divides every element of $`I_D`$ with $`D=\lfloor e/2\rfloor+1`$.
* `separation_corollary` is the Corollary of `SEPARATION.md` §4, from `Separation`. For a general $`L`$, every $`u`$ of degree $`d-1`$ with $`u\notin I`$ and $`Lu\in I`$, and every quadric $`q`$ not vanishing on $`B`$, there is $`w`$ of degree $`d-2`$ with $`uqw\notin I`$. In the note's words, the functional $`G(g)=(ug)_{2d-1}`$ does not vanish on $`q\,D_{d-2}`$.
* `sperner_bound` is bound (1) of `MIDDLE-GROWTH.md`, from `GrowthCriteria`. If the property fails and $`e\ge2`$, then $`h_m\ge4m-2`$ for $`e=2m+1`$ and $`h_m\ge5m-8`$ for $`e=2m`$. The binary growth step `diff_ge_min` says that $`g_j\ge b`$ forces $`g_i\ge\min(i+1,b)`$ for $`i\le j`$. It uses the theorem of the shared package that the first differences through the middle form an O-sequence (`ZanelloLevelFirstHalf.isOSequence_firstDiff`), so Stanley's theorem is not a hypothesis.
* `hasWLP_of_linRel`, from `GrowthCriteria`: a compressed algebra of socle degree $`2d-1`$, $`d\ge2`$, whose forms of degree $`d`$ have at least $`d-2`$ independent linear relations has the weak Lefschetz property.
* `question38_of_compressed`: with `CompressedReduction`, the weak Lefschetz property for all compressed algebras of odd socle degree answers Question 3.8.

## Not covered

* The lemma of `SEPARATION.md` §1 on morphisms of the plane, the resolution (5), and the proof of the theorem in §3. These are covered only through the hypothesis `Separation`.
* The proof of the growth criteria in `MIDDLE-GROWTH.md` §§1–4: the self-dual resolution (2), formulas (3) and (4), the regularity bound (5), the bundle argument with (6), the strict decrease in the binary quotient and the passage to three polars. These are covered only through the hypothesis `GrowthCriteria`.
* The examples from Pullagurla's preprint mentioned in `MIDDLE-GROWTH.md`, whose Hilbert functions are not given in the note.

## Reused Lean

The module reuses the shared package: the Gorenstein predicate, inverse systems, duality and symmetry of the Hilbert function (`GorensteinFourSI`), and the first-half theorem for level algebras in three variables (`ZanelloLevelFirstHalf`), which gives $`h_i\le h_j`$ for $`i\le j\le e-i`$ and the O-sequence property.
