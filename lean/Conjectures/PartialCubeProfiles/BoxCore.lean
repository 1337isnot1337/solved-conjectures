import Conjectures.PartialCubeProfiles.Cells

/-! # The trace of a pattern and the occupation of the cells

For a walk cut into pieces, the number of anchors in a cell at which the pattern has not been seen is
compared with the exponential of the occupation of the cell, simultaneously at all multiples of the
length of a piece. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PartialCubeProfiles

variable {d : ℕ} {w : Site d → ℝ} {K : Finset (Site d)}

lemma prodW_add (w : Site d → ℝ) (x z : Site d) (ω : Steps d) (a b : ℕ) : prodW w x ω (a + b) z =
    prodW w x ω a z * prodW w (x + pos ω a) (shift a ω) b z := by
  simp only [prodW, Finset.prod_range_add]
  congr 1
  exact Finset.prod_congr rfl fun t _ => by rw [pos_add, add_assoc]

/-- The number of visits to the cell `β` at the times `0, …, N - 1`. -/
noncomputable def vis (s : ℝ) (x : Site d) (ω : Steps d) (N : ℕ) (β : Site d) : ℝ :=
  ∑ t ∈ Finset.range N, if bx s (x + pos ω t) = β then 1 else 0

lemma vis_add (s : ℝ) (x β : Site d) (ω : Steps d) (a b : ℕ) :
    vis s x ω (a + b) β = vis s x ω a β + vis s (x + pos ω a) (shift a ω) b β := by
  simp only [vis, Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by rw [pos_add, add_assoc]

lemma dep_vis (s : ℝ) (x β : Site d) {N k : ℕ} (h : N ≤ k) : Dep k fun ω => vis s x ω N β :=
  Dep.sum (f := fun t ω => if bx s (x + pos ω t) = β then (1 : ℝ) else 0) fun _ ht =>
    (dep_pos ((Finset.mem_range.1 ht).le.trans h)).comp fun y => if bx s (x + y) = β then (1 : ℝ) else 0

lemma vis_nonneg (s : ℝ) (x : Site d) (ω : Steps d) (N : ℕ) (β : Site d) : 0 ≤ vis s x ω N β :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- The sites of a family of cells. -/
noncomputable def reg (s : ℝ) (B : Finset (Site d)) : Finset (Site d) :=
  Finset.univ.biUnion (fun β : B => cell s β.1)

lemma mem_reg {s : ℝ} (hs : 0 < s) {B : Finset (Site d)} {z : Site d} : z ∈ reg s B ↔ bx s z ∈ B := by
  simp only [reg, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_cell hs]
  exact ⟨fun ⟨β, h⟩ => h ▸ β.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩

lemma sum_cells {s : ℝ} (hs : 0 < s) (B : Finset (Site d)) (f : Site d → Site d → ℝ) :
    ∑ β ∈ B, ∑ z ∈ cell s β, f β z = ∑ z ∈ reg s B, f (bx s z) z := by
  classical
  have h1 : ∀ β ∈ B, ∑ z ∈ cell s β, f β z = ∑ z ∈ (reg s B).filter (fun z => bx s z = β), f (bx s z) z := by
    intro β hβ
    refine Finset.sum_congr ?_ fun z hz => ?_
    · ext z; rw [mem_cell hs, Finset.mem_filter, mem_reg hs]
      exact ⟨fun h => ⟨h ▸ hβ, h⟩, fun h => h.2⟩
    · rw [(Finset.mem_filter.1 hz).2]
  rw [Finset.sum_congr rfl h1]
  exact Finset.sum_fiberwise_of_maps_to (fun z hz => (mem_reg hs).1 hz) _

/-- Observing the region requires a visit to the ball of radius `R r`. -/
def Cov (r R s : ℝ) (B K : Finset (Site d)) : Prop :=
  ∀ z, bx s z ∈ B → sq z ≤ (R * r) ^ 2 ∧ ∀ u ∈ K, sq (z + u) ≤ (R * r) ^ 2

lemma IsPat.step_le (h : IsPat w K) (Λ : Finset (Site d)) (y : Site d) :
    ∑ z ∈ Λ, (1 - w (y - z)) ≤ K.card := by
  classical
  have h1 := h.sum_change Λ (ψ := fun z => if z ∈ Λ then 1 else 0) (fun z hz => by simp [hz]) y fun _ => 1
  have h2 : ∑ z ∈ Λ, (1 - w (y - z)) =
      ∑ z ∈ Λ, (if z ∈ Λ then (1 : ℝ) else 0) * ((1 - w (y - z)) * 1) :=
    Finset.sum_congr rfl fun z hz => by simp [hz]
  rw [h2, h1]
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun u _ => ?_).trans (by simp)
  have := h.nonneg u; have := h.le_one u
  split_ifs <;> linarith

lemma IsPat.one_sub_prodW_le (h : IsPat w K) (x : Site d) (ω : Steps d) (ℓ : ℕ) (z : Site d) :
    1 - prodW w x ω ℓ z ≤ ∑ t ∈ Finset.range ℓ, (1 - w (x + pos ω t - z)) := by
  induction ℓ with
  | zero => simp [prodW]
  | succ ℓ ih =>
    rw [Finset.sum_range_succ]
    have e : prodW w x ω (ℓ + 1) z = prodW w x ω ℓ z * w (x + pos ω ℓ - z) := Finset.prod_range_succ _ _
    rw [e]
    have h1 := h.prodW_le_one x ω ℓ z
    have h2 := h.le_one (x + pos ω ℓ - z)
    nlinarith [h.prodW_nonneg x ω ℓ z]

/-- The trace left by a piece. -/
lemma IsPat.trace_le (h : IsPat w K) (Λ : Finset (Site d)) (x : Site d) (ω : Steps d) (ℓ : ℕ) :
    ∑ z ∈ Λ, (1 - prodW w x ω ℓ z) ≤ K.card * ℓ := by
  calc _ ≤ ∑ z ∈ Λ, ∑ t ∈ Finset.range ℓ, (1 - w (x + pos ω t - z)) :=
        Finset.sum_le_sum fun z _ => h.one_sub_prodW_le x ω ℓ z
    _ ≤ ∑ t ∈ Finset.range ℓ, (K.card : ℝ) := by
        rw [Finset.sum_comm]; exact Finset.sum_le_sum fun t _ => h.step_le Λ _
    _ = _ := by simp [mul_comm]

lemma IsPat.prodW_miss (h : IsPat w K) {r R s : ℝ} {B : Finset (Site d)} (hc : Cov r R s B K)
    {x z : Site d} (hz : bx s z ∈ B) {ω : Steps d} {ℓ : ℕ} (hω : ω ∉ Hit r R ℓ x) :
    prodW w x ω ℓ z = 1 := by
  refine Finset.prod_eq_one fun t ht => h.off _ fun hK => hω ⟨t, Finset.mem_range.1 ht, ?_⟩
  have := (hc z hz).2 _ hK
  rwa [add_sub_cancel] at this

lemma vis_miss {r R s : ℝ} {B : Finset (Site d)} (hc : Cov r R s B K) {x β : Site d} (hβ : β ∈ B)
    {ω : Steps d} {ℓ : ℕ} (hω : ω ∉ Hit r R ℓ x) : vis s x ω ℓ β = 0 := by
  refine Finset.sum_eq_zero fun t ht => ite_eq_right fun hb => hω ⟨t, Finset.mem_range.1 ht, ?_⟩
  exact (hc _ (hb ▸ hβ)).1

lemma sum_vis_le (s : ℝ) (B : Finset (Site d)) (x : Site d) (ω : Steps d) (ℓ : ℕ) :
    ∑ β ∈ B, vis s x ω ℓ β ≤ ℓ := by
  classical
  simp only [vis]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun t _ => ?_).trans (by simp)
  rw [Finset.sum_ite_eq]; split_ifs <;> norm_num

section law
variable [NeZero d]

lemma Lhat_eq {s : ℝ} (hs : 2 ≤ s) (ℓ : ℕ) (y β : Site d) :
    ∫ ω, vis s y ω ℓ β ∂(W d) = cnt s β * Lhat s ℓ y β := by
  have h0 := (cnt_pos hs β).ne'
  rw [Lhat, mul_div_cancel₀ _ h0]
  simp only [vis, Oc]
  exact integral_finsetSum _ fun t _ => integrable_pos (fun v => if bx s (y + v) = β then (1:ℝ) else 0) t

/-- The expected error made by one piece, for the survival weights `A`. -/
noncomputable def errB (w : Site d → ℝ) (K : Finset (Site d)) (s : ℝ) (ℓ : ℕ) (A : Site d → ℝ)
    (y β : Site d) : ℝ :=
  |(∫ ω, ∑ z ∈ cell s β, A z * (1 - prodW w y ω ℓ z) ∂(W d)) -
    capW w K * Lhat s ℓ y β * ∑ z ∈ cell s β, A z|

omit [NeZero d] in
lemma dep_tr (w : Site d → ℝ) (A : Site d → ℝ) (Λ : Finset (Site d)) (y : Site d) (ℓ : ℕ) :
    Dep ℓ fun ω => ∑ z ∈ Λ, A z * (1 - prodW w y ω ℓ z) :=
  Dep.sum (f := fun z ω => A z * (1 - prodW w y ω ℓ z)) fun z _ =>
    (dep_prodW w y z le_rfl).comp fun a => A z * (1 - a)

lemma integral_le_hit {r R : ℝ} {ℓ : ℕ} {y : Site d} {f : Steps d → ℝ} (hf : Dep ℓ f) {b : ℝ}
    (h1 : ∀ ω, f ω ≤ b) (h2 : ∀ ω ∉ Hit r R ℓ y, f ω = 0) :
    ∫ ω, f ω ∂(W d) ≤ b * Pr (Hit r R ℓ y) := by
  have hm : MeasurableSet (Hit r R ℓ y) := (dep_Hit r R ℓ y).measurableSet
  rw [Pr_eq_integral hm, ← integral_const_mul]
  refine integral_mono hf.integrable (((integrable_const (1 : ℝ)).indicator hm).const_mul _) fun ω => ?_
  beta_reduce
  by_cases h : ω ∈ Hit r R ℓ y
  · rw [indicator_of_mem h, mul_one]; exact h1 ω
  · rw [indicator_of_notMem h, h2 ω h]; simp

lemma sum_cnt_Lhat {r R s : ℝ} (hs : 2 ≤ s) {B : Finset (Site d)} (hc : Cov r R s B K) (ℓ : ℕ)
    (y : Site d) : ∑ β ∈ B, cnt s β * Lhat s ℓ y β ≤ ℓ * Pr (Hit r R ℓ y) := by
  simp only [← Lhat_eq hs]
  rw [← integral_finsetSum _ fun β _ => (dep_vis s y β le_rfl).integrable]
  exact integral_le_hit (Dep.sum fun β _ => dep_vis s y β le_rfl) (fun ω => sum_vis_le s B y ω ℓ)
    fun ω hω => Finset.sum_eq_zero fun β hβ => vis_miss hc hβ hω

/-- The error of a piece that starts far from the region. -/
lemma IsPat.errB_far (h : IsPat w K) {r R s : ℝ} (hs : 2 ≤ s) {B : Finset (Site d)}
    (hc : Cov r R s B K) (ℓ : ℕ) {A : Site d → ℝ} (hA0 : ∀ z, 0 ≤ A z) (hA1 : ∀ z, A z ≤ 1)
    (y : Site d) : ∑ β ∈ B, errB w K s ℓ A y β ≤ (K.card + capW w K) * ℓ * Pr (Hit r R ℓ y) := by
  have hs0 : 0 < s := by linarith
  have h1 : ∀ β ∈ B, errB w K s ℓ A y β ≤ (∫ ω, ∑ z ∈ cell s β, (1 - prodW w y ω ℓ z) ∂(W d)) +
      capW w K * (cnt s β * Lhat s ℓ y β) := fun β _ => by
    have a0 : ∀ ω, 0 ≤ ∑ z ∈ cell s β, A z * (1 - prodW w y ω ℓ z) := fun ω =>
      Finset.sum_nonneg fun z _ => mul_nonneg (hA0 z) (sub_nonneg.2 (h.prodW_le_one _ _ _ _))
    have a1 : 0 ≤ ∑ z ∈ cell s β, A z := Finset.sum_nonneg fun z _ => hA0 z
    have a2 : ∑ z ∈ cell s β, A z ≤ cnt s β :=
      (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun z _ => hA1 z).trans (by simp [cnt])
    have a3 := Lhat_nonneg s ℓ y β
    have a4 := h.capW_nonneg
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (integral_nonneg a0)]
      refine integral_mono (dep_tr w A _ y ℓ).integrable
        (by simpa using (dep_tr w (fun _ => 1) (cell s β) y ℓ).integrable) fun ω => ?_
      exact Finset.sum_le_sum fun z _ =>
        mul_le_of_le_one_left (sub_nonneg.2 (h.prodW_le_one _ _ _ _)) (hA1 z)
    · rw [abs_of_nonneg (by positivity)]
      calc _ ≤ capW w K * Lhat s ℓ y β * cnt s β := mul_le_mul_of_nonneg_left a2 (by positivity)
        _ = _ := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_mul, add_mul]
  refine add_le_add ?_ ?_
  · rw [← integral_finsetSum _ fun β _ => by
      simpa using (dep_tr w (fun _ => 1) (cell s β) y ℓ).integrable]
    simp only [sum_cells hs0 B fun _ z => 1 - prodW w y _ ℓ z]
    refine integral_le_hit (by simpa using dep_tr w (fun _ => 1) (reg s B) y ℓ)
      (fun ω => h.trace_le _ y ω ℓ) fun ω hω => Finset.sum_eq_zero fun z hz => ?_
    rw [h.prodW_miss hc ((mem_reg hs0).1 hz) hω, sub_self]
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (sum_cnt_Lhat hs hc ℓ y) h.capW_nonneg

/-- The error of a long piece. -/
lemma IsPat.errB_near (h : IsPat w K) {κ : ℝ} (hκ : 0 < κ) : ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ∀ ℓ ≥ ℓ₀, ∀ s : ℝ, 2 ≤ s →
    ∀ (B : Finset (Site d)) (A : Site d → ℝ), (∀ z, 0 ≤ A z) → (∀ z, A z ≤ 1) → ∀ y : Site d,
      ∑ β ∈ B, errB w K s ℓ A y β ≤ κ * ℓ + capW w K * (8 ^ d * (12 * d ^ 2) * s * √ℓ) := by
  obtain ⟨ℓ₀, hℓ₀⟩ := h.trace_occ hκ
  refine ⟨max ℓ₀ 1, le_max_right _ _, fun ℓ hℓ s hs B A hA0 hA1 y => ?_⟩
  have hs0 : 0 < s := by linarith
  classical
  let X : Site d → ℝ := fun β => (∫ ω, ∑ z ∈ cell s β, A z * (1 - prodW w y ω ℓ z) ∂(W d)) -
    capW w K * Lhat s ℓ y β * ∑ z ∈ cell s β, A z
  let σ : Site d → ℝ := fun β => if 0 ≤ X β then 1 else -1
  have hσ : ∀ β, |X β| = σ β * X β := fun β => by
    simp only [σ]; split_ifs with h0
    · rw [abs_of_nonneg h0, one_mul]
    · rw [abs_of_neg (not_le.1 h0)]; ring
  have hσ1 : ∀ β, |σ β| ≤ 1 := fun β => by simp only [σ]; split_ifs <;> simp
  let ψ : Site d → ℝ := fun z => if bx s z ∈ B then σ (bx s z) * A z else 0
  have hψ1 : ∀ z, |ψ z| ≤ 1 := fun z => by
    simp only [ψ]; split_ifs
    · rw [abs_mul, abs_of_nonneg (hA0 z)]
      exact (mul_le_of_le_one_left (hA0 z) (hσ1 _)).trans (hA1 z)
    · simp
  have hψB : ∀ z, bx s z ∉ B → ψ z = 0 := fun z hz => ite_eq_right hz
  have h1 := hℓ₀ ℓ ((le_max_left _ _).trans hℓ) (reg s B) ψ
    (fun z hz => hψB z fun h => hz ((mem_reg hs0).2 h)) hψ1 y
  have h2 := smooth hs ((le_max_right _ _).trans hℓ) B hψ1 hψB y
  have e1 : ∑ β ∈ B, errB w K s ℓ A y β =
      (∫ ω, ∑ z ∈ reg s B, ψ z * (1 - prodW w y ω ℓ z) ∂(W d)) -
      capW w K * ∑ β ∈ B, ∑ z ∈ cell s β, ψ z * Lhat s ℓ y β := by
    have a1 : ∀ ω, ∑ z ∈ reg s B, ψ z * (1 - prodW w y ω ℓ z) =
        ∑ β ∈ B, σ β * ∑ z ∈ cell s β, A z * (1 - prodW w y ω ℓ z) := fun ω => by
      simp only [Finset.mul_sum]
      rw [sum_cells hs0 B fun β z => σ β * (A z * (1 - prodW w y ω ℓ z))]
      refine Finset.sum_congr rfl fun z hz => ?_
      simp only [ψ]; rw [ite_eq_left ((mem_reg hs0).1 hz)]; ring
    simp only [a1]
    rw [integral_finsetSum _ fun β _ => ((dep_tr w A (cell s β) y ℓ).comp fun a => σ β * a).integrable,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have a2 : ∑ z ∈ cell s β, ψ z * Lhat s ℓ y β = σ β * (∑ z ∈ cell s β, A z) * Lhat s ℓ y β := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z hz => ?_
      have := (mem_cell hs0).1 hz
      simp only [ψ]; rw [this, ite_eq_left hβ]
    rw [a2, integral_const_mul]
    change |X β| = _
    rw [hσ]; simp only [X]; ring
  rw [e1]
  have h3 : capW w K * (Oc ℓ (fun v => ψ (y + v)) - ∑ β ∈ B, ∑ z ∈ cell s β, ψ z * Lhat s ℓ y β) ≤
      capW w K * (8 ^ d * (12 * d ^ 2) * s * √ℓ) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) h.capW_nonneg
  have h4 := (le_abs_self _).trans h1
  linarith

end law

end PartialCubeProfiles
