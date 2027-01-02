# Lean formalization of Metsch's conjecture on lines blocking the planes of PG(5,q)

**Status: partial.** The main theorem, the lower bound $`f(5,q)\ge F`$, is not formalized. The Lean module proves the matching upper bound (Metsch's construction) for every finite field, Section 1 of the [proof](proof.md) up to and including Lemma 1, and the double count behind Section 7. It assumes no published theorem. Two corollaries take the unproved lower bound as an explicit hypothesis `MetschConjecture K`: the equality $`f(5,q)=F`$ and the Section 7 bounds for $`\mathrm{PG}(6,q)`$. They are the only statements on this page that depend on a claim of the note, and there is no other way to state them while the lower bound is open in Lean.

[Lean source](../../lean/Conjectures/MetschPlaneBlockers.lean), with the submodules in [MetschPlaneBlockers/](../../lean/Conjectures/MetschPlaneBlockers/).

## Model

Let $`K`$ be a finite field with $`q`$ elements. The projective space $`\mathrm{PG}(5,q)`$ is the lattice of subspaces of $`K^6`$, the Lean type `Fin 6 → K`. Points, lines and planes are the subspaces of vector-space dimension 1, 2 and 3, measured by Mathlib's `Module.finrank`. Points are also handled as elements of Mathlib's `Projectivization K V`.

- `IsLineFamily S`: every member of the finite set `S : Finset (Submodule K V)` has dimension 2.
- `BlocksPlanes S`: every subspace of dimension 3 contains a member of `S`.
- `metschF q` is $`F=q^6+2q^4+2q^3+2q^2+q`$.
- `MetschConjecture K`: every `S` of lines of `Fin 6 → K` that blocks all planes has at least `metschF (Fintype.card K)` members. This is the target. It is stated in Lean and not proved.

**Lean excerpt**

```lean
def MetschConjecture (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ S : Finset (Submodule K (Fin 6 → K)), IsLineFamily S → BlocksPlanes S →
    metschF (Fintype.card K) ≤ S.card
```

## Proved statements

**Upper bound.** `metsch_upper_bound K` says that for every finite field $`K`$ there is a family of exactly $`F`$ lines of $`\mathrm{PG}(5,q)`$ such that every plane contains one of them. So $`f(5,q)\le F`$ for every prime power $`q`$.

**Lean excerpt**

```lean
theorem metsch_upper_bound (K : Type*) [Field K] [Fintype K] :
    ∃ S : Finset (Submodule K (Fin 6 → K)), IsLineFamily S ∧ BlocksPlanes S ∧
      S.card = metschF (Fintype.card K)
```

The family is the one in the introduction of the proof. The space is modelled as $`V=K^2\times L^2`$, where $`L`$ is a quadratic extension of $`K`$ (Mathlib's `FiniteField.Extension`). The line $`g`$ is $`K^2\times0`$. The $`q^2+1`$ solids through $`g`$ are $`K^2\times\sigma`$, where $`\sigma`$ runs over the $`L`$-lines of $`L^2`$. These form a line spread in the quotient by $`g`$. The lines skew to $`g`$ in such a solid are the graphs of the $`q^4`$ linear maps $`\sigma\to K^2`$. The hyperplanes through the solid $`K^2\times(L\times0)`$ are matched with the points of $`g`$ by an arbitrary bijection. Lean checks the exact count $`(q^2+1)q^4+(q+1)(q^3+q^2+q)=F`$, the disjointness of the parts, and the three cases of the blocking argument (planes skew to $`g`$, planes through $`g`$, and planes meeting $`g`$ in one point). The family is transported to `Fin 6 → K` along a linear isomorphism.

**Section 1.** These hold for any vector space `V` of dimension 6 over a finite field and any family `B` of lines that blocks the planes. The degree $`d_x`$ of a point is `deg B x`, its excess $`h_x=d_x-(q^2+1)`$ is `hval B x`, the excess $`s_l=\sum_{x\in l}h_x`$ of a line is `sLine B l`, and $`E=\sum_xh_x`$ is `excess B`.

- `excess_eq` gives $`E=(q+1)|B|-(q^2+1)\theta_5`$. If $`|B|\le F-1`$, then `excess_le` gives $`E\le2q^4+2q^3+q^2-q-2`$.
- `sLine_eq` says that for a line $`l\notin B`$, $`s_l`$ is the sum over the $`\theta_3`$ planes $`\pi\supset l`$ of $`c_\pi-1`$, where $`c_\pi`$ is the number of members in $`\pi`$. So `sLine_nonneg` gives $`s_l\ge0`$.
- `lemma1` (and `lemma1_pg5` for `Fin 6 → K`) is **Lemma 1**. If $`|B|\le F-1`$, there is a line $`l\notin B`$ such that $`h_x\ge-2`$ on $`l`$ and $`s_l=0`$, or $`h_x\ge-1`$ on $`l`$ and $`s_l=1`$. It holds for every $`q`$, including $`q=2`$, as in the proof.

**Lean excerpt**

```lean
def Lemma1Line (l : Submodule K V) : Prop :=
  finrank K l = 2 ∧ l ∉ B ∧
    (((∀ x ∈ ptSet l, -2 ≤ hval B x) ∧ sLine B l = 0) ∨
      ((∀ x ∈ ptSet l, -1 ≤ hval B x) ∧ sLine B l = 1))

theorem lemma1 (hV : finrank K V = 6) (hS : IsLineFamily B) (hB : BlocksPlanes B)
    (hcard : B.card + 1 ≤ metschF (Fintype.card K)) :
    ∃ l : Submodule K V, Lemma1Line B l
```

The counting facts behind these are proved from the definitions: $`q+1`$ points on a line, $`\theta_5`$ points, $`\theta_4`$ lines through a point, $`q+1`$ lines through a point of a plane, and $`\theta_3`$ planes through a line. The case $`\delta=0`$, $`q\ge3`$ of Lemma 1 uses the plane argument of the proof (`plane_argument`).

**Section 7.** `pg6_bound_of_conjecture` assumes `MetschConjecture K`. Then every family $`S`$ of lines of $`\mathrm{PG}(6,q)`$ (`Fin 7 → K`) that blocks all planes satisfies

```math
|S|\,(q^5-1)\ \ge\ F\,(q^7-1).
```

This is the recursion the proof cites from Etzion and Vardy, specialized to this case. It is proved here by restricting $`S`$ to each hyperplane and double counting. Hyperplanes are counted through the dual space. `pg6_values_of_conjecture` derives $`|S|\ge500`$ for $`q=2`$ and $`|S|\ge8726`$ for $`q=3`$, again assuming `MetschConjecture K`.

**Other checks.**

- `metsch_min_eq_of_conjecture`: under `MetschConjecture K`, $`F`$ is the least size of a blocking family (`IsLeast`).
- `metschF_two_three`: $`F=122`$ for $`q=2`$ and $`F=966`$ for $`q=3`$.
- `construction_count`: the construction count identity.
- `equation_one_arith`: the polynomial identity behind equation (1).
- `section7_values`: the ceilings $`500`$ and $`8726`$ of Section 7 as integer arithmetic.

## Not covered

- The lower bound $`f(5,q)\ge F`$, so the Theorem and the README claim that Metsch's conjecture holds for every prime power $`q`$.
- Section 2 (the colored quotient and equation (1) as a geometric statement), Proposition 2 and Sections 3.1 to 3.5, Lemmas 3 to 6, inequalities (2) to (8), and Section 5.
- Section 6, the SAT searches for $`q=2`$ and $`q=3`$ in [small_fields.py](small_fields.py). No proof certificates exist for them.
- The reformulations as the $`q`$-Turán number $`T_q(6,3,2)`$ and the $`q`$-covering number $`C_q(6,4,3)`$.
- Lemma 5 is the part of the Eisfeld–Metsch classification that the proof reproves. It is neither formalized nor assumed.

## Checks

The module builds with `lake build Conjectures.MetschPlaneBlockers` under the pinned toolchain. It has no `sorry` and no custom axioms. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for `metsch_upper_bound`, `lemma1_pg5`, `pg6_values_of_conjecture` and `metsch_min_eq_of_conjecture`.
