import Conjectures.Erdos609ShortOddCycles.Dimension
import Conjectures.Erdos609ShortOddCycles.Clifford
import Conjectures.Erdos609ShortOddCycles.Blocks
import Conjectures.Erdos609ShortOddCycles.Labels

/-!
# Erdős 609: the exact factorization on the edges

Section 4 of `results/erdos-609-short-odd-cycles/PROOF.md`.  For every colour `i` and
vertex `x` we build, on the coordinate set `Ω ⊕ Θ × Ω` with `Ω = Fin |V| → Bool` and
`Θ = Fin M × V × Bool`,

* `PP i x`: the projection onto the positive eigenspace of `Γ(u_{ix})` (on the `Ω` block);
* `AA i x`, `BB i x`: the maps `A_{ix}`, `B_{ix}`, where the integral over `t` of the
  written proof is replaced by a finite factorization `β/(n_x+n_y) = ∑_j B_j(x) B_j(y)`
  of the (positive semidefinite) Cauchy matrix.

`PP_edge` is the edge identity `P_x A_xᵀ B_y P_y = P_x P_y`; `bnd_AA` and `bnd_BB` are the
norm bounds with the cost `rr i x`, which is computed in `rr_eq`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Erdos609ShortOddCycles

open Matrix Finset

section Construction

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
  (G : Fin k → SimpleGraph V) (p : ℝ) (lv : Fin k → V → ℕ)

/-- The norm `n_{ix} = ‖u_{ix}‖₂`. -/
noncomputable def nn (i : Fin k) (x : V) : ℝ :=
  Real.sqrt (∑ z, uv (G i) p (lv i) x z ^ 2)

/-- The label `u_{ix}` transported to `Fin |V|`. -/
noncomputable def ut (i : Fin k) (x : V) : Fin (Fintype.card V) → ℝ :=
  fun j => uv (G i) p (lv i) x ((Fintype.equivFin V).symm j)

/-- The projection onto the positive eigenspace of `Γ(u_{ix})`. -/
noncomputable def PO (i : Fin k) (x : V) :
    Matrix (Fin (Fintype.card V) → Bool) (Fin (Fintype.card V) → Bool) ℝ :=
  Proj (ut G p lv i x) (nn G p lv i x)

variable (M : ℕ)

/-- The coordinate set `Ω ⊕ Θ × Ω`. -/
abbrev Idx (V : Type*) [Fintype V] (M : ℕ) :=
  (Fin (Fintype.card V) → Bool) ⊕ (Fin M × V × Bool) × (Fin (Fintype.card V) → Bool)

/-- The coordinates of the `Ω` block. -/
def OmS (V : Type*) [Fintype V] (M : ℕ) : Finset (Idx V M) :=
  (univ : Finset (Fin (Fintype.card V) → Bool)).map Function.Embedding.inl

/-- `P_{ix}`, supported on the `Ω` block. -/
noncomputable def PP (i : Fin k) (x : V) : Matrix (Idx V M) (Idx V M) ℝ :=
  fromBlocks (PO G p lv i x) 0 0 0

variable {M} (Bs : Fin k → Fin M → V → ℝ)

/-- Coefficients of `A_{ix}`: `(j, z, s) ↦ B_j(x) f_s(x, z)`. -/
noncomputable def gA (i : Fin k) (x : V) : Fin M × V × Bool → ℝ :=
  fun t => Bs i t.1 x * Fv (G i) p (lv i) t.2.2 x t.2.1

/-- Coefficients of `B_{ix}`: `(j, z, s) ↦ B_j(x) f_{!s}(x, z)`. -/
noncomputable def gB (i : Fin k) (x : V) : Fin M × V × Bool → ℝ :=
  fun t => Bs i t.1 x * Fv (G i) p (lv i) (!t.2.2) x t.2.1

/-- `A_{ix} v = (B_j(x) f_s(x,z) Γ_z v)_{(j,z,s)}`. -/
noncomputable def AA (i : Fin k) (x : V) : Matrix (Idx V M) (Idx V M) ℝ :=
  blk (gA G p lv Bs i x) (fun t => Gm (Fintype.equivFin V t.2.1))

/-- `B_{ix} v = (B_j(x) f_{!s}(x,z) v)_{(j,z,s)}`. -/
noncomputable def BB (i : Fin k) (x : V) : Matrix (Idx V M) (Idx V M) ℝ :=
  blk (gB G p lv Bs i x) (fun _ => 1)

/-- The cost `r_{ix}`. -/
noncomputable def rr (i : Fin k) (x : V) : ℝ := ∑ t, gA G p lv Bs i x t ^ 2

variable {G p lv Bs}

theorem Gam_ut (w : V → ℝ) :
    Gam (fun j => w ((Fintype.equivFin V).symm j)) =
      ∑ z, w z • Gm (Fintype.equivFin V z) := by
  unfold Gam
  rw [← Equiv.sum_comp (Fintype.equivFin V)]
  simp

theorem nn_sq (i : Fin k) (x : V) : nn G p lv i x ^ 2 = ∑ j, ut G p lv i x j ^ 2 := by
  rw [nn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact (Equiv.sum_comp (Fintype.equivFin V).symm (fun z => uv (G i) p (lv i) x z ^ 2)).symm

section Props

variable (hn : ∀ i x, 0 < nn G p lv i x)
include hn

theorem PO_idem (i : Fin k) (x : V) : PO G p lv i x * PO G p lv i x = PO G p lv i x :=
  Proj_idem _ _ (hn i x) (nn_sq i x)

theorem PP_transpose (i : Fin k) (x : V) : (PP G p lv M i x)ᵀ = PP G p lv M i x := by
  rw [PP, fromBlocks_transpose, PO, Proj_transpose]
  simp

theorem PP_idem (i : Fin k) (x : V) :
    PP G p lv M i x * PP G p lv M i x = PP G p lv M i x := by
  rw [PP, fromBlocks_multiply, PO_idem hn]
  simp

theorem PP_supp (i : Fin k) (x : V) (a b : Idx V M)
    (ha : a ∉ OmS V M) :
    PP G p lv M i x a b = 0 := by
  rcases a with ω | q
  · exact absurd (Finset.mem_map_of_mem _ (mem_univ ω)) ha
  · rcases b <;> simp [PP]

theorem PP_trace (i : Fin k) (x : V) :
    ∑ a ∈ OmS V M, PP G p lv M i x a a = ((OmS V M).card : ℝ) / 2 := by
  rw [OmS, Finset.sum_map, Finset.card_map, Finset.card_univ]
  have := Proj_trace (ut G p lv i x) (nn G p lv i x)
  simp only [Matrix.trace, Matrix.diag] at this
  simpa [PP, PO] using this

/-- The block of `A_xᵀ B_y`, using the Cauchy factorization and the label identity. -/
theorem sum_block (hp : 0 < p)
    (hB : ∀ i x y, (1 - p ^ 2) / p / (nn G p lv i x + nn G p lv i y) =
      ∑ j, Bs i j x * Bs i j y)
    (i : Fin k) {x y : V} (h : (G i).Adj x y) :
    ∑ t, (gA G p lv Bs i x t * gB G p lv Bs i y t) • (Gm (Fintype.equivFin V t.2.1))ᵀ =
      (1 / (nn G p lv i x + nn G p lv i y)) •
        (Gam (ut G p lv i x) + Gam (ut G p lv i y)) := by
  have h1 : Gam (ut G p lv i x) = ∑ z, uv (G i) p (lv i) x z • Gm (Fintype.equivFin V z) :=
    Gam_ut _
  have h2 : Gam (ut G p lv i y) = ∑ z, uv (G i) p (lv i) y z • Gm (Fintype.equivFin V z) :=
    Gam_ut _
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.smul_sum]
  simp_rw [Gm_transpose, ← add_smul, smul_smul]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp_rw [← Finset.sum_smul]
  congr 1
  simp only [Fintype.sum_bool, gA, gB, Bool.not_true, Bool.not_false]
  have hz : ∀ j : Fin M, Bs i j x * Fv (G i) p (lv i) true x z *
      (Bs i j y * Fv (G i) p (lv i) false y z) +
      Bs i j x * Fv (G i) p (lv i) false x z * (Bs i j y * Fv (G i) p (lv i) true y z) =
      Bs i j x * Bs i j y * (Fv (G i) p (lv i) true x z * Fv (G i) p (lv i) false y z +
        Fv (G i) p (lv i) false x z * Fv (G i) p (lv i) true y z) := fun j => by ring
  simp_rw [hz]
  rw [← Finset.sum_mul, ← hB, uv_edge (lv i) hp h z]
  have : 0 < nn G p lv i x + nn G p lv i y := add_pos (hn i x) (hn i y)
  field_simp

/-- **Edge identity** `P_x A_xᵀ B_y P_y = P_x P_y`. -/
theorem PP_edge (hp : 0 < p)
    (hB : ∀ i x y, (1 - p ^ 2) / p / (nn G p lv i x + nn G p lv i y) =
      ∑ j, Bs i j x * Bs i j y)
    (i : Fin k) {x y : V} (h : (G i).Adj x y) :
    PP G p lv M i x * (AA G p lv Bs i x)ᵀ * BB G p lv Bs i y * PP G p lv M i y =
      PP G p lv M i x * PP G p lv M i y := by
  rw [Matrix.mul_assoc (PP G p lv M i x), AA, BB, blk_tmul, sum_block hn hp hB i h]
  simp only [PP, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  congr 1
  have hx := Proj_mul_Gam (ut G p lv i x) (nn G p lv i x) (hn i x) (nn_sq i x)
  have hy := Gam_mul_Proj (ut G p lv i y) (nn G p lv i y) (hn i y) (nn_sq i y)
  have hpos : 0 < nn G p lv i x + nn G p lv i y := add_pos (hn i x) (hn i y)
  rw [PO, PO, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hx,
    Matrix.mul_assoc, hy, Matrix.smul_mul, Matrix.mul_smul, ← add_smul, smul_smul,
    one_div_mul_cancel hpos.ne', one_smul]

end Props

theorem rr_eq (hB : ∀ i x y, (1 - p ^ 2) / p / (nn G p lv i x + nn G p lv i y) =
      ∑ j, Bs i j x * Bs i j y) (i : Fin k) (x : V) :
    rr G p lv Bs i x = (1 - p ^ 2) / p / (nn G p lv i x + nn G p lv i x) *
      ∑ z, (Fv (G i) p (lv i) true x z ^ 2 + Fv (G i) p (lv i) false x z ^ 2) := by
  rw [hB, rr, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Fintype.sum_bool, gA]
  ring

theorem bnd_AA (i : Fin k) (x : V) : Bnd (AA G p lv Bs i x) (rr G p lv Bs i x) :=
  bnd_blk _ _ fun _ v => Gm_dot _ v

theorem bnd_BB (i : Fin k) (x : V) : Bnd (BB G p lv Bs i x) (rr G p lv Bs i x) := by
  have h := bnd_blk (gB G p lv Bs i x) (fun _ => (1 : Matrix (Fin (Fintype.card V) → Bool)
    (Fin (Fintype.card V) → Bool) ℝ)) (fun _ v => by simp)
  have hr : rr G p lv Bs i x = ∑ t, gB G p lv Bs i x t ^ 2 := by
    unfold rr
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Fintype.sum_bool, gA, gB, Bool.not_true, Bool.not_false]
    ring
  rw [hr]
  exact h

theorem rr_nonneg (i : Fin k) (x : V) : 0 ≤ rr G p lv Bs i x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

end Construction

end Erdos609ShortOddCycles
