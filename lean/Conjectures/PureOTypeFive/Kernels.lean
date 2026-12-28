import Conjectures.PureOTypeFive.Restriction
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination

/-!
# Two kernels attached to consecutive levels of an order ideal

For an order ideal `Γ` of monomials in three variables let `lev Γ l` be its members of degree `l`.
`KS Γ s` consists of the balanced functions supported in degree `s + 1`, and `KT Γ s` of the
functions in degree `s` that are killed by the transposed relation. The rank of a matrix and of its
transpose agree, and this relates the two dimensions to the numbers of members of `Γ` in the two
degrees (`card_add_finrank`).
-/

namespace PureOTypeFive

open Module

/-- The members of degree `l`. -/
def lev (Γ : Finset Tri) (l : ℕ) : Finset Tri := Γ.filter fun v => deg v = l

theorem mem_lev {Γ : Finset Tri} {l : ℕ} {v : Tri} : v ∈ lev Γ l ↔ v ∈ Γ ∧ deg v = l :=
  Finset.mem_filter

/-- Extension by zero. -/
noncomputable def ex (B : Finset Tri) : (B → ℚ) →ₗ[ℚ] (Tri → ℚ) where
  toFun f v := if h : v ∈ B then f ⟨v, h⟩ else 0
  map_add' f g := by
    funext v
    by_cases h : v ∈ B <;> simp [h]
  map_smul' c f := by
    funext v
    by_cases h : v ∈ B <;> simp [h]

theorem ex_mem {B : Finset Tri} (f : B → ℚ) (v : B) : ex B f v = f v := by simp [ex]

theorem ex_not_mem {B : Finset Tri} (f : B → ℚ) {v : Tri} (h : v ∉ B) : ex B f v = 0 := by
  simp [ex, h]

theorem ex_injective (B : Finset Tri) : Function.Injective (ex B) := fun f g h =>
  funext fun v => by rw [← ex_mem f v, h, ex_mem]

theorem ex_res {B : Finset Tri} {F : Tri → ℚ} (h : ∀ v, F v ≠ 0 → v ∈ B) : ex B (res B F) = F := by
  funext v
  by_cases hv : v ∈ B
  · exact ex_mem _ ⟨v, hv⟩
  · rw [ex_not_mem _ hv]
    by_contra h0
    exact hv (h v (Ne.symm h0))

/-- Division by the first variable, zero if this is impossible. -/
def dn1 (A : Tri → ℚ) (w : Tri) : ℚ := if w.1 = 0 then 0 else A (w.1 - 1, w.2.1, w.2.2)
/-- Division by the second variable, zero if this is impossible. -/
def dn2 (A : Tri → ℚ) (w : Tri) : ℚ := if w.2.1 = 0 then 0 else A (w.1, w.2.1 - 1, w.2.2)
/-- Division by the third variable, zero if this is impossible. -/
def dn3 (A : Tri → ℚ) (w : Tri) : ℚ := if w.2.2 = 0 then 0 else A (w.1, w.2.1, w.2.2 - 1)

/-- The balanced functions supported on the members of degree `s + 1`. -/
def KS (Γ : Finset Tri) (s : ℕ) : Submodule ℚ (Tri → ℚ) where
  carrier := {F | (∀ v, F v ≠ 0 → v ∈ lev Γ (s + 1)) ∧ Balanced F}
  zero_mem' := ⟨fun v h => (h rfl).elim, fun v => by simp⟩
  add_mem' := by
    rintro F G ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun v h => ?_, fun v => ?_⟩
    · by_contra hv
      have h5 : F v = 0 := by_contra fun h => hv (h1 v h)
      have h6 : G v = 0 := by_contra fun h => hv (h3 v h)
      exact h (by rw [Pi.add_apply, h5, h6, add_zero])
    · have := h2 v
      have := h4 v
      simp only [Pi.add_apply]
      linarith
  smul_mem' := by
    rintro c F ⟨h1, h2⟩
    refine ⟨fun v h => h1 v fun h0 => h (by rw [Pi.smul_apply, h0, smul_zero]), fun v => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * h2 v

/-- The functions on the members of degree `s` that are killed by the transposed relation. -/
def KT (Γ : Finset Tri) (s : ℕ) : Submodule ℚ (Tri → ℚ) where
  carrier := {A | (∀ v, A v ≠ 0 → v ∈ lev Γ s) ∧
    ∀ w ∈ lev Γ (s + 1), dn1 A w + dn2 A w = 2 * dn3 A w}
  zero_mem' := ⟨fun v h => (h rfl).elim, fun v _ => by simp [dn1, dn2, dn3]⟩
  add_mem' := by
    rintro F G ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun v h => ?_, fun v hv => ?_⟩
    · by_contra hv
      have h5 : F v = 0 := by_contra fun h => hv (h1 v h)
      have h6 : G v = 0 := by_contra fun h => hv (h3 v h)
      exact h (by rw [Pi.add_apply, h5, h6, add_zero])
    · have h5 := h2 v hv
      have h6 := h4 v hv
      simp only [dn1, dn2, dn3, Pi.add_apply] at h5 h6 ⊢
      split_ifs at h5 h6 ⊢ <;> linarith
  smul_mem' := by
    rintro c F ⟨h1, h2⟩
    refine ⟨fun v h => h1 v fun h0 => h (by rw [Pi.smul_apply, h0, smul_zero]), fun v hv => ?_⟩
    have h5 := h2 v hv
    simp only [dn1, dn2, dn3, Pi.smul_apply, smul_eq_mul] at h5 ⊢
    split_ifs at h5 ⊢ <;> linear_combination c * h5

instance (Γ : Finset Tri) (s : ℕ) : FiniteDimensional ℚ (KS Γ s) :=
  finite_of_support _ _ fun _ hF => hF.1

instance (Γ : Finset Tri) (s : ℕ) : FiniteDimensional ℚ (KT Γ s) :=
  finite_of_support _ _ fun _ hF => hF.1

/-- The matrix of the relation. -/
def mat (B B' : Finset Tri) : Matrix B B' ℚ := fun v w =>
  (if w.1 = up1 v then 1 else 0) + (if w.1 = up2 v then 1 else 0) -
    2 * (if w.1 = up3 v then 1 else 0)

theorem sum_ex {B' : Finset Tri} (f : B' → ℚ) (u : Tri) :
    ∑ w : B', (if w.1 = u then 1 else 0) * f w = ex B' f u := by
  by_cases h : u ∈ B'
  · rw [Finset.sum_eq_single ⟨u, h⟩]
    · simp [ex, h]
    · intro w _ hw
      rw [ite_eq_right fun h => hw (Subtype.ext h), zero_mul]
    · simp
  · rw [ex_not_mem f h]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [ite_eq_right, zero_mul]
    rintro rfl
    exact h w.2

theorem mat_mulVec (B B' : Finset Tri) (f : B' → ℚ) (v : B) :
    (mat B B').mulVec f v = ex B' f (up1 v) + ex B' f (up2 v) - 2 * ex B' f (up3 v) := by
  simp only [Matrix.mulVec, dotProduct, mat, ← sum_ex, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

theorem sum_dn {B : Finset Tri} (f : B → ℚ) (w : Tri) :
    (∑ v : B, (if w = up1 v then 1 else 0) * f v = dn1 (ex B f) w) ∧
    (∑ v : B, (if w = up2 v then 1 else 0) * f v = dn2 (ex B f) w) ∧
    ∑ v : B, (if w = up3 v then 1 else 0) * f v = dn3 (ex B f) w := by
  obtain ⟨a, b, c⟩ := w
  refine ⟨?_, ?_, ?_⟩
  · rcases a with - | a
    · exact Finset.sum_eq_zero fun v _ => by simp [up1]
    · have : dn1 (ex B f) (a + 1, b, c) = ex B f (a, b, c) := by simp [dn1]
      rw [this, ← sum_ex]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 2
      simp only [up1, Prod.ext_iff, eq_iff_iff]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  · rcases b with - | b
    · exact Finset.sum_eq_zero fun v _ => by simp [up2]
    · have : dn2 (ex B f) (a, b + 1, c) = ex B f (a, b, c) := by simp [dn2]
      rw [this, ← sum_ex]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 2
      simp only [up2, Prod.ext_iff, eq_iff_iff]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  · rcases c with - | c
    · exact Finset.sum_eq_zero fun v _ => by simp [up3]
    · have : dn3 (ex B f) (a, b, c + 1) = ex B f (a, b, c) := by simp [dn3]
      rw [this, ← sum_ex]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 2
      simp only [up3, Prod.ext_iff, eq_iff_iff]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> omega

theorem mat_transpose_mulVec (B B' : Finset Tri) (f : B → ℚ) (w : B') :
    (mat B B').transpose.mulVec f w =
      dn1 (ex B f) w + dn2 (ex B f) w - 2 * dn3 (ex B f) w := by
  obtain ⟨h1, h2, h3⟩ := sum_dn f w.1
  rw [← h1, ← h2, ← h3]
  simp only [Matrix.mulVec, dotProduct, mat, Matrix.transpose_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

theorem finrank_map_ex {B : Finset Tri} (W : Submodule ℚ (B → ℚ)) :
    finrank ℚ (W.map (ex B)) = finrank ℚ W :=
  (Submodule.equivMapOfInjective _ (ex_injective B) W).finrank_eq.symm

/-- Closure under division by a variable. -/
structure Lower (Γ : Finset Tri) : Prop where
  le : ∀ v ∈ Γ, ∀ u : Tri, u.1 ≤ v.1 → u.2.1 ≤ v.2.1 → u.2.2 ≤ v.2.2 → u ∈ Γ

namespace Lower

variable {Γ : Finset Tri} (h : Lower Γ)
include h

theorem of_up1 {v : Tri} (hv : up1 v ∈ Γ) : v ∈ Γ := h.le _ hv v (Nat.le_succ _) le_rfl le_rfl
theorem of_up2 {v : Tri} (hv : up2 v ∈ Γ) : v ∈ Γ := h.le _ hv v le_rfl (Nat.le_succ _) le_rfl
theorem of_up3 {v : Tri} (hv : up3 v ∈ Γ) : v ∈ Γ := h.le _ hv v le_rfl le_rfl (Nat.le_succ _)

theorem map_ker_mat (s : ℕ) :
    (LinearMap.ker (mat (lev Γ s) (lev Γ (s + 1))).mulVecLin).map (ex _) = KS Γ s := by
  ext F
  constructor
  · rintro ⟨f, hf, rfl⟩
    have hsupp : ∀ v, ex (lev Γ (s + 1)) f v ≠ 0 → v ∈ lev Γ (s + 1) := fun v hv => by
      by_contra h0
      exact hv (ex_not_mem f h0)
    refine ⟨hsupp, fun v => ?_⟩
    by_cases hv : v ∈ lev Γ s
    · have h1 := congrFun (LinearMap.mem_ker.1 hf) ⟨v, hv⟩
      rw [Matrix.mulVecLin_apply, mat_mulVec] at h1
      exact sub_eq_zero.1 h1
    · rw [ex_not_mem f, ex_not_mem f, ex_not_mem f, add_zero, mul_zero] <;> intro h1 <;>
        obtain ⟨h1, h2⟩ := mem_lev.1 h1
      · exact hv (mem_lev.2 ⟨h.of_up3 h1, by simpa using h2⟩)
      · exact hv (mem_lev.2 ⟨h.of_up2 h1, by simpa using h2⟩)
      · exact hv (mem_lev.2 ⟨h.of_up1 h1, by simpa using h2⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨res _ F, LinearMap.mem_ker.2 (funext fun v => ?_), ex_res h1⟩
    rw [Matrix.mulVecLin_apply, mat_mulVec, ex_res h1, h2 v]
    exact sub_self _

omit h in
theorem _root_.PureOTypeFive.map_ker_mat_transpose (Γ : Finset Tri) (s : ℕ) :
    (LinearMap.ker (mat (lev Γ s) (lev Γ (s + 1))).transpose.mulVecLin).map (ex _) = KT Γ s := by
  ext F
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun v hv => ?_, fun w hw => ?_⟩
    · by_contra h0
      exact hv (ex_not_mem f h0)
    · have h1 := congrFun (LinearMap.mem_ker.1 hf) ⟨w, hw⟩
      rw [Matrix.mulVecLin_apply, mat_transpose_mulVec] at h1
      exact sub_eq_zero.1 h1
  · rintro ⟨h1, h2⟩
    refine ⟨res _ F, LinearMap.mem_ker.2 (funext fun w => ?_), ex_res h1⟩
    rw [Matrix.mulVecLin_apply, mat_transpose_mulVec, ex_res h1, h2 w w.2]
    exact sub_self _

/-- The difference of consecutive levels is the difference of the two kernel dimensions. -/
theorem card_add_finrank (s : ℕ) :
    (lev Γ s).card + finrank ℚ (KS Γ s) = (lev Γ (s + 1)).card + finrank ℚ (KT Γ s) := by
  rw [← h.map_ker_mat, ← map_ker_mat_transpose, finrank_map_ex, finrank_map_ex]
  have h1 := (mat (lev Γ s) (lev Γ (s + 1))).mulVecLin.finrank_range_add_finrank_ker
  have h2 := (mat (lev Γ s) (lev Γ (s + 1))).transpose.mulVecLin.finrank_range_add_finrank_ker
  have h3 := Matrix.rank_transpose (mat (lev Γ s) (lev Γ (s + 1)))
  simp only [Matrix.rank] at h3
  simp only [finrank_fintype_fun_eq_card, Fintype.card_coe] at h1 h2
  omega

end Lower

theorem finrank_le_of_map {V V' : Submodule ℚ (Tri → ℚ)} [FiniteDimensional ℚ V']
    (φ : (Tri → ℚ) →ₗ[ℚ] (Tri → ℚ)) (h : ∀ F ∈ V, φ F ∈ V') (h0 : ∀ F ∈ V, φ F = 0 → F = 0) :
    finrank ℚ V ≤ finrank ℚ V' := by
  refine LinearMap.finrank_le_finrank_of_injective (f := φ.restrict h) ?_
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨F, hF⟩ h1
  exact Subtype.ext (h0 F hF (congrArg Subtype.val (LinearMap.mem_ker.1 h1)))

/-- `KS` does not grow with the degree as long as some monomial is missing. -/
theorem Lower.finrank_KS_le {Γ : Finset Tri} (h : Lower Γ) (s : ℕ)
    (hfull : ∃ w, deg w = s + 2 ∧ w ∉ Γ) : finrank ℚ (KS Γ (s + 1)) ≤ finrank ℚ (KS Γ s) := by
  refine finrank_le_of_map (LinearMap.funLeft ℚ ℚ up1 - LinearMap.funLeft ℚ ℚ up2) ?_ ?_
  · rintro F ⟨h1, h2⟩
    refine ⟨fun v hv => ?_, fun v => ?_⟩
    · by_contra h0
      have h3 : F (up1 v) = 0 := by_contra fun h3 => h0 (by
        obtain ⟨h4, h5⟩ := mem_lev.1 (h1 _ h3)
        exact mem_lev.2 ⟨h.of_up1 h4, by simpa using h5⟩)
      have h4 : F (up2 v) = 0 := by_contra fun h3 => h0 (by
        obtain ⟨h4, h5⟩ := mem_lev.1 (h1 _ h3)
        exact mem_lev.2 ⟨h.of_up2 h4, by simpa using h5⟩)
      exact hv (by simp [LinearMap.funLeft_apply, h3, h4])
    · have h3 := h2 (up1 v)
      have h4 := h2 (up2 v)
      simp only [LinearMap.sub_apply, Pi.sub_apply, LinearMap.funLeft_apply]
      simp only [up1, up2, up3] at h3 h4 ⊢
      linarith
  · rintro F ⟨h1, h2⟩ h0
    have h3 : ∀ v, F (up1 v) = F (up2 v) := fun v => sub_eq_zero.1 (congrFun h0 v)
    have h4 : ∀ v, F (up3 v) = F (up1 v) := fun v => by
      have := h2 v
      have := h3 v
      linarith
    have h5 : ∀ c a b, F (a, b, c) = F (a + c, b, 0) := by
      intro c
      induction c with
      | zero => exact fun a b => rfl
      | succ c ih =>
        intro a b
        have := h4 (a, b, c)
        simp only [up1, up3] at this
        rw [this, ih, add_right_comm, add_assoc]
    have h6 : ∀ b a, F (a, b, 0) = F (a + b, 0, 0) := by
      intro b
      induction b with
      | zero => exact fun a => rfl
      | succ b ih =>
        intro a
        have := h3 (a, b, 0)
        simp only [up1, up2] at this
        rw [← this, ih, add_right_comm, add_assoc]
    have h7 : ∀ v, F v = F (deg v, 0, 0) := by
      rintro ⟨a, b, c⟩
      rw [h5, h6]
      simp only [deg]
      rw [add_right_comm]
    obtain ⟨w, hw, hw'⟩ := hfull
    have h8 : F w = 0 := by_contra fun h8 => hw' (mem_lev.1 (h1 w h8)).1
    funext v
    by_contra hv
    have h9 := (mem_lev.1 (h1 v hv)).2
    rw [h7, h9, ← hw, ← h7] at hv
    exact hv h8

/-- If `KT` shrinks from one degree to the next, then some nonzero function is killed by the
differences of all variables. -/
theorem Lower.exists_support {Γ : Finset Tri} (h : Lower Γ) (s : ℕ)
    (hlt : finrank ℚ (KT Γ (s + 1)) < finrank ℚ (KT Γ s)) :
    ∃ A : Tri → ℚ, (∃ v, A v ≠ 0) ∧ (∀ v, A v ≠ 0 → v ∈ lev Γ s) ∧
      ∀ w ∈ lev Γ (s + 1), dn2 A w = dn1 A w ∧ dn3 A w = dn1 A w := by
  by_contra hcon
  refine hlt.not_ge ?_
  let φ : (Tri → ℚ) →ₗ[ℚ] (Tri → ℚ) :=
    { toFun := fun A w => if w ∈ Γ then dn1 A w - dn2 A w else 0
      map_add' := fun A B => by
        funext w
        simp only [dn1, dn2, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c A => by
        funext w
        simp only [dn1, dn2, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have hφ : ∀ A w, φ A w = if w ∈ Γ then dn1 A w - dn2 A w else 0 := fun _ _ => rfl
  refine finrank_le_of_map φ ?_ ?_
  · rintro A ⟨h1, h2⟩
    refine ⟨fun w hw => ?_, ?_⟩
    · rw [hφ] at hw
      split_ifs at hw with hΓ
      · refine mem_lev.2 ⟨hΓ, ?_⟩
        by_contra hd
        refine hw ?_
        have h3 : dn1 A w = 0 := by
          rw [dn1]
          split_ifs with h0
          · rfl
          · by_contra h4
            have := (mem_lev.1 (h1 _ h4)).2
            simp only [deg] at this hd
            omega
        have h4 : dn2 A w = 0 := by
          rw [dn2]
          split_ifs with h0
          · rfl
          · by_contra h4
            have := (mem_lev.1 (h1 _ h4)).2
            simp only [deg] at this hd
            omega
        rw [h3, h4, sub_zero]
      · exact (hw rfl).elim
    · rintro ⟨a, b, c⟩ hw
      obtain ⟨hΓ, hd⟩ := mem_lev.1 hw
      have key : ∀ u : Tri, u.1 ≤ a → u.2.1 ≤ b → u.2.2 ≤ c → u ∈ Γ := h.le _ hΓ
      have k1 := h2 (a - 1, b, c)
      have k2 := h2 (a, b - 1, c)
      have e1 := key (a - 1, b, c) (Nat.sub_le _ _) le_rfl le_rfl
      have e2 := key (a, b - 1, c) le_rfl (Nat.sub_le _ _) le_rfl
      have e3 := key (a, b, c - 1) le_rfl le_rfl (Nat.sub_le _ _)
      simp only [deg] at hd
      simp only [mem_lev, e1, e2, true_and, deg] at k1 k2
      rcases a with - | a <;> rcases b with - | b <;> rcases c with - | c
      all_goals try simp only [Nat.add_sub_cancel] at e1 e2 e3
      all_goals
        simp [dn1, dn2, dn3, hφ, e1, e2, e3] at k1 k2 ⊢
        try first
          | linarith [k1 (by omega), k2 (by omega)]
          | linarith [k1 (by omega)]
          | linarith [k2 (by omega)]
          | exact k1 (by omega)
          | exact k2 (by omega)
  · rintro A ⟨h1, h2⟩ h0
    by_contra hA
    refine hcon ⟨A, ?_, h1, fun w hw => ?_⟩
    · by_contra hz
      push Not at hz
      exact hA (funext hz)
    · have h3 := congrFun h0 w
      rw [hφ, ite_eq_left (mem_lev.1 hw).1] at h3
      have h4 : dn1 A w - dn2 A w = 0 := h3
      have h5 := h2 w hw
      constructor <;> linarith

end PureOTypeFive
