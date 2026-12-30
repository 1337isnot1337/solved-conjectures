import Conjectures.HausdorffMeasuresPlaneLine.Limit
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The random tree

A `Sys` is a `Core` with branching numbers and with the smallness conditions of the construction.
The random states are indexed by finite lists of digits. A sequence `z` of digits determines a
branch, and the limit point of the branch is `S.pt ω z`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

local notation "I" => unitInterval

/-- A map on a part `Y` of the unit square for which preimages of small discs have small area. The
construction controls the image measures under finitely many such maps. -/
structure Test where
  /-- the map -/
  f : ℂ → ℂ
  /-- the part of the unit square that is considered -/
  Y : Set ℂ
  /-- the exponent -/
  α : ℝ
  /-- the constant in the area bound -/
  C : ℝ
  /-- a bound for the map on `Y` -/
  R : ℝ
  meas_f : Measurable f
  meas_Y : MeasurableSet Y
  sub : Y ⊆ unitSq
  α_pos : 0 < α
  C_pos : 0 < C
  bound : ∀ x ∈ Y, ‖f x‖ ≤ R
  growth : ∀ y r, 0 < r → ar (f ⁻¹' Metric.closedBall y (5 * r) ∩ Y) ≤ C * (r ^ α) ^ 2

/-- The complete data of the construction. -/
structure Sys {ι : Type*} (T : ι → Test) extends Core where
  /-- branching numbers -/
  N : ℕ → ℕ
  /-- mass of a node of level `i` -/
  w : ℕ → ℝ
  /-- scales -/
  θ : ℕ → ℝ
  /-- errors -/
  γ : ℕ → ℝ
  w_zero : w 0 = 1
  m_zero : (F 0).m = 1
  N_pos : ∀ i, 0 < N i
  w_succ : ∀ i, w (i + 1) * N i = w i
  w_le : ∀ i, w i ≤ (F i).m
  le_w : ∀ i, (1 - (1 / 2) ^ i) * (F i).m ≤ w i
  m_succ_le : ∀ i, (F (i + 1)).m ≤ (1 / 2) ^ (i + 1) * w i
  θ_pos : ∀ i, 0 < θ i
  θ_anti : Antitone θ
  θ_le : ∀ i, θ i ≤ (1 / 2) ^ i
  θ_small : ∀ t i, (T t).C * (2 * θ i) ^ (T t).α ≤ (1 / 4) ^ i * (Real.pi / 4 * (F i).m ^ 2)
  γ_pos : ∀ i, 0 < γ i
  γ_le : ∀ t i, γ i ≤ (1 / 2) ^ i * θ i ^ (T t).α
  w_small : ∀ i, 2 ^ 4 ^ n (i + 1) * w (i + 1) ≤ (1 / 2) ^ i * γ i ^ 2
  split : ∀ i, ∑ st ∈ toCore.sts i, defect (n (i + 1)) (toCore.P i st) ≤ (1 / 2) ^ i
  approx : ∀ t i, ∃ B, MeasurableSet B ∧ ar (unitSq ∩ B) ≤ (1 / 2) ^ i * γ i ∧
    ∀ V : Set ℂ, ∃ J ⊆ cells (n (i + 1)),
      (T t).f ⁻¹' V ∩ (T t).Y ⊆ (⋃ c ∈ J, cell (n (i + 1)) c) ∪ B ∧
      ∀ x ∈ ⋃ c ∈ J, cell (n (i + 1)) c, x ∈ B ∨
        (x ∈ (T t).Y ∧ ∃ v ∈ V, dist ((T t).f x) v ≤ (1 / 2) ^ i * θ i)

/-- Lists of digits carry the discrete σ-algebra. -/
instance : MeasurableSpace (List ℕ) := ⊤

instance : DiscreteMeasurableSpace (List ℕ) := ⟨fun _ => trivial⟩

/-- The product measure on families indexed by lists. -/
noncomputable abbrev PO : Measure (List ℕ → U) := prodM volume (List ℕ)

/-- The product measure on sequences of uniform variables, which determine the digits. -/
noncomputable abbrev PZ : Measure (ℕ → I) := prodM volume ℕ

namespace Sys

variable {ι : Type*} {T : ι → Test} (S : Sys T)

theorem w_pos (i : ℕ) : 0 < S.w i := by
  induction i with
  | zero => rw [S.w_zero]; exact one_pos
  | succ i ih =>
    have h := S.w_succ i
    have hN : (0 : ℝ) < S.N i := by exact_mod_cast S.N_pos i
    by_contra hc
    push Not at hc
    nlinarith

/-- The state of the node of the tree given by a list, the last digit first. -/
noncomputable def node (ω : List ℕ → U) : List ℕ → St
  | [] => Core.st0
  | a :: σ => S.stp σ.length (node ω σ) (ω (a :: σ))

theorem node_V (ω : List ℕ → U) (σ : List ℕ) : S.V σ.length (S.node ω σ) := by
  induction σ with
  | nil => exact S.V_st0
  | cons a σ ih => exact S.stp_V ih _

theorem node_congr {ω ω' : List ℕ → U} (σ : List ℕ)
    (h : ∀ ρ, ρ ≠ [] → ρ <:+ σ → ω ρ = ω' ρ) : S.node ω σ = S.node ω' σ := by
  induction σ with
  | nil => rfl
  | cons a σ ih =>
    rw [node, node, ih fun ρ h1 h2 => h ρ h1 (h2.trans (List.suffix_cons a σ)),
      h _ (List.cons_ne_nil a σ) List.suffix_rfl]

theorem measurable_node (σ : List ℕ) : Measurable fun ω => S.node ω σ := by
  induction σ with
  | nil => exact measurable_const
  | cons a σ ih => exact (S.measurable_stp _).comp (ih.prodMk (measurable_pi_apply _))

/-- The digits as functions of uniform variables. -/
noncomputable def dig (i : ℕ) : I → ℕ := (exists_label (S.N i) (S.N_pos i)).choose

theorem dig_spec (i : ℕ) : type_of% (exists_label (S.N i) (S.N_pos i)).choose_spec :=
  (exists_label (S.N i) (S.N_pos i)).choose_spec

/-- The first `i` digits of a branch, the last one first. -/
noncomputable def pre (z : ℕ → I) : ℕ → List ℕ
  | 0 => []
  | i + 1 => S.dig i (z i) :: pre z i

@[simp] theorem length_pre (z : ℕ → I) (i : ℕ) : (S.pre z i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [pre, ih]

theorem measurable_pre (i : ℕ) : Measurable fun z => S.pre z i := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    exact (measurable_of_countable fun p : ℕ × List ℕ => p.1 :: p.2).comp
      (((S.dig_spec i).1.comp (measurable_pi_apply i)).prodMk ih)

theorem pre_injective (z : ℕ → I) : Function.Injective fun j => S.pre z (j + 1) := by
  intro j k h
  have := congrArg List.length h
  simpa using this

theorem pre_suffix (z : ℕ → I) {i j : ℕ} (h : i ≤ j) : S.pre z i <:+ S.pre z j := by
  induction j, h using Nat.le_induction with
  | base => exact List.suffix_rfl
  | succ j _ ih => exact ih.trans (List.suffix_cons _ _)

theorem eq_pre_of_suffix {z : ℕ → I} {j : ℕ} {ρ : List ℕ} (h : ρ <:+ S.pre z j) :
    ρ = S.pre z ρ.length := by
  have hl : ρ.length ≤ j := by simpa using h.length_le
  exact (List.suffix_of_suffix_length_le h (S.pre_suffix z hl) (by simp)).eq_of_length (by simp)

/-- The nodes of level `i`. -/
def lev : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | i + 1 => (Finset.range (S.N i) ×ˢ lev i).image fun p => p.1 :: p.2

theorem sum_lev {M : Type*} [AddCommMonoid M] (i : ℕ) (φ : List ℕ → M) :
    ∑ σ ∈ S.lev (i + 1), φ σ = ∑ σ ∈ S.lev i, ∑ a ∈ Finset.range (S.N i), φ (a :: σ) := by
  rw [lev, Finset.sum_image (fun p _ q _ h => by
    simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2), Finset.sum_product_right]

theorem length_of_mem_lev {i : ℕ} {σ : List ℕ} (h : σ ∈ S.lev i) : σ.length = i := by
  induction i generalizing σ with
  | zero => rw [Finset.mem_singleton.1 h]; rfl
  | succ i ih =>
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
    simp [ih (Finset.mem_product.1 hp).2]

theorem pre_mem_lev (z : ℕ → I) (i : ℕ) : S.pre z i ∈ S.lev i := by
  induction i with
  | zero => exact Finset.mem_singleton_self _
  | succ i ih =>
    exact Finset.mem_image.2 ⟨(S.dig i (z i), S.pre z i), Finset.mem_product.2
      ⟨Finset.mem_range.2 ((S.dig_spec i).2.1 _), ih⟩, rfl⟩

theorem card_lev (i : ℕ) : ((S.lev i).card : ℝ) * S.w i = 1 := by
  induction i with
  | zero => simp [lev, S.w_zero]
  | succ i ih =>
    have h : (S.lev (i + 1)).card = (S.lev i).card * S.N i := by
      simp only [Finset.card_eq_sum_ones]
      rw [sum_lev]; simp
    rw [h]; push_cast
    rw [mul_assoc, mul_comm (S.N i : ℝ), S.w_succ, ih]

theorem measurable_lintegral_right {β : Type*} [MeasurableSpace β] {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [SFinite ν] {f : β → A → ℝ≥0∞}
    (hf : Measurable fun p : β × A => f p.1 p.2) : Measurable fun b => ∫⁻ a, f b a ∂ν :=
  Measurable.lintegral_prod_right' (f := fun p : β × A => f p.1 p.2) hf

theorem pre_congr {z z' : ℕ → I} (i : ℕ) (h : ∀ j < i, z j = z' j) : S.pre z i = S.pre z' i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pre, pre, h i (Nat.lt_succ_self i), ih fun j hj => h j (by omega)]

/-- The first `i` digits are uniformly distributed on the nodes of level `i`. -/
theorem lintegral_pre (i : ℕ) (φ : List ℕ → ℝ≥0∞) :
    ∫⁻ z, φ (S.pre z i) ∂PZ = ∑ σ ∈ S.lev i, ENNReal.ofReal (S.w i) * φ σ := by
  induction i generalizing φ with
  | zero => simp [pre, lev, S.w_zero]
  | succ i ih =>
    have h1 := lintegral_split (volume : Measure I) (g := fun _ : Unit => i)
      (fun _ _ _ => rfl) (S.measurable_pre i)
      (fun z z' h => S.pre_congr i fun j hj => h j (by simp; omega))
      (H := fun σ u => φ (S.dig i (u ()) :: σ))
      ((measurable_of_countable fun p : ℕ × List ℕ => φ (p.1 :: p.2)).comp
        (((S.dig_spec i).1.comp ((measurable_pi_apply ()).comp measurable_snd)).prodMk
          measurable_fst))
    have h2 : ∀ σ : List ℕ, ∫⁻ u, φ (S.dig i (u ()) :: σ) ∂(prodM (volume : Measure I) Unit) =
        ∑ a ∈ Finset.range (S.N i), ENNReal.ofReal (1 / S.N i) * φ (a :: σ) := fun σ => by
      rw [← (S.dig_spec i).2.2 fun a => φ (a :: σ)]
      exact (measurePreserving_eval_infinitePi (fun _ : Unit => (volume : Measure I))
        ()).lintegral_comp ((measurable_of_countable fun a => φ (a :: σ)).comp (S.dig_spec i).1)
    simp only [h2] at h1
    rw [show (fun z => φ (S.pre z (i + 1))) = fun z => φ (S.dig i (z i) :: S.pre z i) from rfl,
      h1, ih fun σ => ∑ a ∈ Finset.range (S.N i), ENNReal.ofReal (1 / S.N i) * φ (a :: σ),
      S.sum_lev]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (S.w_pos i).le]
    congr 2
    have hN : (S.N i : ℝ) ≠ 0 := by exact_mod_cast (S.N_pos i).ne'
    rw [← S.w_succ i]; field_simp

/-- The variables along a branch. -/
noncomputable def br (ω : List ℕ → U) (z : ℕ → I) : ℕ → U := fun j => ω (S.pre z (j + 1))

theorem measurable_br : Measurable fun p : (List ℕ → U) × (ℕ → I) => S.br p.1 p.2 := by
  refine measurable_pi_iff.2 fun j => ?_
  have h : Measurable fun p : List ℕ × (List ℕ → U) => p.2 p.1 :=
    measurable_from_prod_countable_right fun σ => measurable_pi_apply σ
  have h2 := h.comp (((S.measurable_pre (j + 1)).comp measurable_snd).prodMk
    (measurable_fst (α := List ℕ → U)))
  simp only [Function.comp_def] at h2
  exact h2

/-- The state of level `i` on the branch `z`. -/
noncomputable def sta (ω : List ℕ → U) (z : ℕ → I) (i : ℕ) : St := S.node ω (S.pre z i)

theorem sta_eq (ω : List ℕ → U) (z : ℕ → I) (i : ℕ) :
    S.sta ω z i = S.traj 0 Core.st0 (S.br ω z) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Core.traj, ← ih, zero_add, sta, pre, node, length_pre]; rfl

theorem sta_V (ω : List ℕ → U) (z : ℕ → I) (i : ℕ) : S.V i (S.sta ω z i) := by
  have := S.node_V ω (S.pre z i)
  rwa [length_pre] at this

theorem measurable_sta (i : ℕ) :
    Measurable fun p : (List ℕ → U) × (ℕ → I) => S.sta p.1 p.2 i := by
  simp only [sta_eq]
  exact (S.measurable_traj 0 i).comp (measurable_const.prodMk S.measurable_br)

/-- The limit point of the branch `z`. -/
noncomputable def pt (ω : List ℕ → U) (z : ℕ → I) : ℂ := S.run 0 Core.st0 (S.br ω z)

theorem measurable_pt : Measurable fun p : (List ℕ → U) × (ℕ → I) => S.pt p.1 p.2 := by
  have h := (S.measurable_run_right 0 Core.st0).comp S.measurable_br
  simp only [Function.comp_def] at h
  exact h

theorem measurable_pt_right (ω : List ℕ → U) : Measurable (S.pt ω) := by
  have h := S.measurable_pt.comp (measurable_prodMk_left (x := ω))
  simp only [Function.comp_def] at h
  exact h

theorem measurable_pt_left (z : ℕ → I) : Measurable fun ω => S.pt ω z := by
  have h := S.measurable_pt.comp (measurable_prodMk_right (y := z))
  simp only [Function.comp_def] at h
  exact h

theorem pt_mem (ω : List ℕ → U) (z : ℕ → I) (i : ℕ) :
    S.pt ω z ∈ ccell (S.n i) (S.sta ω z i).1 := by
  have := Core.run_mem S.V_st0 (S.br ω z) i
  rwa [zero_add, ← sta_eq] at this

theorem pt_eq (ω : List ℕ → U) (z : ℕ → I) (i : ℕ) :
    S.pt ω z = S.run i (S.sta ω z i) fun k => ω (S.pre z (i + k + 1)) := by
  have := Core.run_add S.V_st0 (S.br ω z) i
  rwa [zero_add, ← sta_eq] at this

theorem measurePreserving_br (z : ℕ → I) :
    MeasurePreserving (fun ω => S.br ω z) PO Core.PU :=
  measurePreserving_reindex volume (S.pre_injective z)

theorem prob_sta_le (z : ℕ → I) (i : ℕ) {st : St} (hst : st ∈ S.sts i) :
    PO {ω | S.sta ω z i = st} ≤ 2 * ENNReal.ofReal (ar (S.P i st)) := by
  cases i with
  | zero =>
    by_cases h : Core.st0 = st
    · subst h
      rw [S.P_st0, ar_unitSq, ENNReal.ofReal_one, mul_one]
      exact prob_le_one.trans (by norm_num)
    · have : {ω | S.sta ω z 0 = st} = ∅ := by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact h
      rw [this, measure_empty]; exact zero_le
  | succ i =>
    simp only [sta_eq]
    have hst' : st ∈ S.sts (0 + i + 1) := by rwa [zero_add]
    have h1 := (S.traj_bounds i 0 Core.st0 S.V_st0 st hst').2
    rw [← (S.measurePreserving_br z).measure_preimage
      (S.measurableSet_traj _ _ _ _).nullMeasurableSet] at h1
    refine h1.trans_eq ?_
    rw [S.Psi_st0 (measurableSet_cell _ _), zero_add,
      inter_eq_right.2 (cell_subset_unitSq (S.mem_sts.1 hst).1), Core.share,
      mul_div_cancel₀ _ (ar_cell_pos _ _).ne', ENNReal.ofReal_mul (by positivity)]
    norm_num

theorem le_prob_sta (z : ℕ → I) (i : ℕ) {st : St} (hst : st ∈ S.sts (i + 1)) :
    ENNReal.ofReal (1 / 2 * ar (S.P (i + 1) st)) ≤ PO {ω | S.sta ω z (i + 1) = st} := by
  simp only [sta_eq]
  have hst' : st ∈ S.sts (0 + i + 1) := by rwa [zero_add]
  have h1 := (S.traj_bounds i 0 Core.st0 S.V_st0 st hst').1
  rw [← (S.measurePreserving_br z).measure_preimage
    (S.measurableSet_traj _ _ _ _).nullMeasurableSet] at h1
  refine Eq.trans_le ?_ h1
  rw [S.Psi_st0 (measurableSet_cell _ _)]
  simp only [zero_add]
  rw [inter_eq_right.2 (cell_subset_unitSq (S.mem_sts.1 hst).1), Core.share,
    mul_div_cancel₀ _ (ar_cell_pos _ _).ne']
  norm_num

/-- The distribution of the limit point of a branch. -/
theorem prob_pt_le (z : ℕ → I) {A : Set ℂ} (hA : MeasurableSet A) :
    PO {ω | S.pt ω z ∈ A} ≤ 2 * ENNReal.ofReal (ar (unitSq ∩ A)) := by
  have h1 := S.law_run_le S.V_st0 hA
  have h2 : MeasurableSet {u | S.run 0 Core.st0 u ∈ A} := S.measurable_run_right 0 Core.st0 hA
  rw [S.Psi_st0 hA, ← (S.measurePreserving_br z).measure_preimage h2.nullMeasurableSet] at h1
  exact h1

end Sys

end HausdorffMeasuresPlaneLine
