import Conjectures.BukhIndependentDistances.Averages

/-!
# Bukh independent distances: the sign construction and the lattice obstruction

Section 4 of `finite.md`, lattice part: the index set `I = {(j, x)}`, sign vectors with
coordinate sum one (encoded by their positive sets `P`, `|P| = b`), the involution
`P ↦ P^{(i)} = {i} ∪ (I \ P)`, the random shift on the lattice, and the Fourier test giving
a finite box with no proper `q`-colouring.
-/

namespace BukhIndependentDistances

open Complex Finset

variable {d : ℕ}

namespace Setup

variable (S : Setup d)

/-- Distance indices `i = (j, x)`. -/
abbrev Idx := Fin S.J × (Fin d → Fin S.N)

/-- Lattice coordinates: two blocks per sign vector, one coordinate per incidence. -/
abbrev Lat := (Finset S.Idx × Fin d) ⊕ (Finset S.Idx × Fin d) ⊕ (Finset S.Idx × S.Idx)

/-- The involution `s ↦ 2 e_i - s` on positive sets. -/
def Pstar (P : Finset S.Idx) (i : S.Idx) : Finset S.Idx := insert i (Finset.univ \ P)

/-- Incidences `(P, i)` with `|P| = b` and `i ∈ P`. -/
def IncF (b : ℕ) : Finset (Finset S.Idx × S.Idx) :=
  ((Finset.univ.powersetCard b) ×ˢ Finset.univ).filter (fun w => w.2 ∈ w.1)

/-- Sample space of the random shift. -/
abbrev Om (b : ℕ) := {w // w ∈ S.IncF b} × Fin S.nU × Fin S.m × Fin S.m

/-- The random shift `g_ω`. -/
def shift (b : ℕ) (ω : S.Om b) : S.Lat → ℤ :=
  Sum.elim
    (fun a => if a.1 = ω.1.1.1 then
      (S.L : ℤ) ^ (ω.1.1.2.1 : ℕ) * ((S.Au ω.2.1).mulVec (xv ω.1.1.2.2)) a.2 else 0)
    (Sum.elim
      (fun a => if a.1 = S.Pstar ω.1.1.1 ω.1.1.2 then
        (S.L : ℤ) ^ (ω.1.1.2.1 : ℕ) *
          ((S.Ac (hgt ω.2.2.1 ω.2.2.2) ω.2.1).mulVec (xv ω.1.1.2.2)) a.2 else 0)
      (fun a => if a = ω.1.1 then hgt ω.2.2.1 ω.2.2.2 else 0))

lemma Pstar_facts (b : ℕ) (hb : 2 * b = Fintype.card S.Idx + 1) (P : Finset S.Idx) (i : S.Idx)
    (hP : P.card = b) (hi : i ∈ P) :
    (S.Pstar P i).card = b ∧ i ∈ S.Pstar P i ∧ S.Pstar (S.Pstar P i) i = P := by
  refine ⟨?_, Finset.mem_insert_self _ _, ?_⟩
  · unfold Pstar
    rw [Finset.card_insert_of_notMem (by simp [hi]), Finset.card_univ_sdiff, hP]
    have : b ≤ Fintype.card S.Idx := by rw [← hP]; exact Finset.card_le_univ P
    omega
  · unfold Pstar
    ext x
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or, not_not]
    constructor
    · rintro (rfl | ⟨_, h⟩)
      · exact hi
      · exact h
    · intro hx
      by_cases hxi : x = i
      · left; exact hxi
      · right; exact ⟨hxi, hx⟩

lemma card_IncF (b : ℕ) : (S.IncF b).card = (Finset.univ.powersetCard b : Finset (Finset S.Idx)).card * b := by
  unfold IncF
  rw [Finset.card_filter, Finset.sum_product]
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun P hP => ?_)
  rw [Finset.mem_powersetCard] at hP
  rw [Finset.sum_boole, one_mul]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, hP.2]; rfl

/-- Frequencies of the blocks. -/
def fα (θ : S.Lat → ℝ) (P : Finset S.Idx) : Fin d → ℝ := fun k => θ (Sum.inl (P, k))
def fβ (θ : S.Lat → ℝ) (P : Finset S.Idx) : Fin d → ℝ := fun k => θ (Sum.inr (Sum.inl (P, k)))
def fz (θ : S.Lat → ℝ) (w : Finset S.Idx × S.Idx) : ℝ := θ (Sum.inr (Sum.inr w))

lemma dot_shift (b : ℕ) (θ : S.Lat → ℝ) (ω : S.Om b) :
    ∑ x, θ x * (S.shift b ω x : ℝ) =
      (S.L : ℝ) ^ (ω.1.1.2.1 : ℕ) * dotZ (S.fα θ ω.1.1.1) ((S.Au ω.2.1).mulVec (xv ω.1.1.2.2)) +
      (S.L : ℝ) ^ (ω.1.1.2.1 : ℕ) * dotZ (S.fβ θ (S.Pstar ω.1.1.1 ω.1.1.2))
        ((S.Ac (hgt ω.2.2.1 ω.2.2.2) ω.2.1).mulVec (xv ω.1.1.2.2)) +
      S.fz θ ω.1.1 * hgt ω.2.2.1 ω.2.2.2 := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [shift, Sum.elim_inl, Sum.elim_inr]
  rw [add_assoc]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only [apply_ite (fun t : ℤ => (t : ℝ)), Int.cast_zero, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold dotZ fα
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    push_cast; ring
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only [apply_ite (fun t : ℤ => (t : ℝ)), Int.cast_zero, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold dotZ fβ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    push_cast; ring
  · simp only [apply_ite (fun t : ℤ => (t : ℝ)), Int.cast_zero, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp [fz]

lemma sum_shift_re (b : ℕ) (θ : S.Lat → ℝ) :
    (∑ ω : S.Om b, e (∑ x, θ x * (S.shift b ω x : ℝ))).re =
      ((S.nU : ℝ) * S.m * S.m) * ∑ w ∈ S.IncF b,
        S.Q (w.2.1 : ℕ) w.2.2 (S.fα θ w.1) (S.fβ θ (S.Pstar w.1 w.2)) (S.fz θ w) := by
  have hnz : (S.nU : ℂ) * S.m * S.m ≠ 0 ∨ (S.nU : ℝ) * S.m * S.m = 0 := by
    by_cases h : (S.nU : ℝ) * S.m * S.m = 0
    · exact Or.inr h
    · left; exact_mod_cast h
  simp_rw [dot_shift]
  rw [Fintype.sum_prod_type, Complex.re_sum, Finset.mul_sum]
  rw [← Finset.sum_coe_sort (S.IncF b)]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  unfold Q
  rcases hnz with hnz | hz
  · rw [← Complex.re_ofReal_mul]
    congr 1
    push_cast
    rw [← mul_assoc, mul_one_div_cancel hnz, one_mul]
  · rw [hz, zero_mul]
    have h1 : S.nU = 0 ∨ S.m = 0 := by
      rcases mul_eq_zero.1 hz with h | h
      · rcases mul_eq_zero.1 h with h | h
        · left; exact_mod_cast h
        · right; exact_mod_cast h
      · right; exact_mod_cast h
    rcases h1 with h | h
    · have : IsEmpty (Fin S.nU) := by rw [h]; infer_instance
      simp
    · have : IsEmpty (Fin S.m) := by rw [h]; infer_instance
      simp

lemma sum_over_IncF_le (b : ℕ) (F : S.Idx → Finset S.Idx → ℝ) (hF : ∀ i P, 0 ≤ F i P) (C : ℝ)
    (hC : ∀ P, ∑ i : S.Idx, F i P ≤ C) :
    ∑ w ∈ S.IncF b, F w.2 w.1 ≤ (Finset.univ.powersetCard b : Finset (Finset S.Idx)).card * C := by
  unfold IncF
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun w _ _ => hF w.2 w.1)).trans ?_
  rw [Finset.sum_product]
  refine (Finset.sum_le_sum (fun P _ => hC P)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]

lemma sum_Idx_eq (F : ℕ → (Fin d → Fin S.N) → ℝ) :
    ∑ i : S.Idx, F (i.1 : ℕ) i.2 = ∑ j ∈ Finset.range S.J, ∑ y : Fin d → Fin S.N, F j y := by
  rw [Fintype.sum_prod_type]
  exact Fin.sum_univ_eq_sum_range (fun j => ∑ y : Fin d → Fin S.N, F j y) S.J

theorem fourier_hyp (hG : S.Good H a0) (q : ℕ) (hq : 0 < q) (b : ℕ)
    (hb : 2 * b = Fintype.card S.Idx + 1)
    (hpar : ((2 * S.ε + Real.sqrt (2 / S.m + S.ε)) * S.J + 4) * (4 * q) ≤ S.J)
    (θ : S.Lat → ℝ) :
    -((1 / (2 * q) : ℝ) * Fintype.card (S.Om b)) ≤
      (∑ ω : S.Om b, e (∑ x, θ x * (S.shift b ω x : ℝ))).re := by
  rw [sum_shift_re]
  have hNd : (0 : ℝ) ≤ (S.N : ℝ) ^ d := by positivity
  have hcardIdx : (Fintype.card S.Idx : ℝ) = S.J * (S.N : ℝ) ^ d := by
    simp [Fintype.card_prod]
  set Sb : Finset (Finset S.Idx) := Finset.univ.powersetCard b with hSb
  have hfsum := S.sum_over_IncF_le b (fun i P => S.f (i.1 : ℕ) i.2 (S.fα θ P))
    (fun i P => S.f_nonneg _ _ _) ((S.N : ℝ) ^ d * (S.J * S.ε + 2))
    (fun P => by rw [S.sum_Idx_eq (fun j y => S.f j y (S.fα θ P))]; exact S.sum_f_le hG _)
  have hg0 : ∀ j y β, 0 ≤ S.g j y β := by
    intro j y β; unfold g; split_ifs
    · exact hG.ε_nonneg
    · exact zero_le_one
    · exact Real.sqrt_nonneg _
  have hgsum0 := S.sum_over_IncF_le b (fun i P => S.g (i.1 : ℕ) i.2 (S.fβ θ P))
    (fun i P => hg0 _ _ _) ((S.N : ℝ) ^ d * (S.J * (S.ε + Real.sqrt (2 / S.m + S.ε)) + 2))
    (fun P => by rw [S.sum_Idx_eq (fun j y => S.g j y (S.fβ θ P))]; exact S.sum_g_le hG _)
  have hinv : ∑ w ∈ S.IncF b, S.g (w.2.1 : ℕ) w.2.2 (S.fβ θ (S.Pstar w.1 w.2)) =
      ∑ w ∈ S.IncF b, S.g (w.2.1 : ℕ) w.2.2 (S.fβ θ w.1) := by
    have hmem : ∀ w ∈ S.IncF b, ((S.Pstar w.1 w.2, w.2) : Finset S.Idx × S.Idx) ∈ S.IncF b ∧
        S.Pstar (S.Pstar w.1 w.2) w.2 = w.1 := by
      intro w hw
      unfold IncF at hw ⊢
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Finset.mem_univ, and_true] at hw ⊢
      obtain ⟨h1, h2, h3⟩ := S.Pstar_facts b hb w.1 w.2 hw.1 hw.2
      exact ⟨⟨h1, h2⟩, h3⟩
    refine Finset.sum_nbij' (fun w => (S.Pstar w.1 w.2, w.2)) (fun w => (S.Pstar w.1 w.2, w.2))
      (fun w hw => (hmem w hw).1) (fun w hw => (hmem w hw).1) ?_ ?_ (fun w _ => rfl)
    · intro w hw; simp only [(hmem w hw).2]
    · intro w hw; simp only [(hmem w hw).2]
  have hQ : ∀ w ∈ S.IncF b, -S.f (w.2.1 : ℕ) w.2.2 (S.fα θ w.1) -
      S.g (w.2.1 : ℕ) w.2.2 (S.fβ θ (S.Pstar w.1 w.2)) ≤
      S.Q (w.2.1 : ℕ) w.2.2 (S.fα θ w.1) (S.fβ θ (S.Pstar w.1 w.2)) (S.fz θ w) :=
    fun w _ => S.Q_bound hG.nU_pos hG.m_pos _ _ _ _ _
  have hsumQ := Finset.sum_le_sum hQ
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, hinv] at hsumQ
  have hcardOm : (Fintype.card (S.Om b) : ℝ) = (S.IncF b).card * (S.nU * S.m * S.m) := by
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]; push_cast; ring
  rw [hcardOm, S.card_IncF b]
  have hbJ : (S.J : ℝ) * (S.N : ℝ) ^ d ≤ 2 * b := by
    have : (2 * b : ℝ) = Fintype.card S.Idx + 1 := by exact_mod_cast hb
    rw [this, hcardIdx]; linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set sq := Real.sqrt (2 / S.m + S.ε)
  have hkey : (S.N : ℝ) ^ d * (S.J * S.ε + 2) + (S.N : ℝ) ^ d * (S.J * (S.ε + sq) + 2) ≤
      b / (2 * q) := by
    have h1 : (S.N : ℝ) ^ d * (S.J * S.ε + 2) + (S.N : ℝ) ^ d * (S.J * (S.ε + sq) + 2) =
        (S.N : ℝ) ^ d * ((2 * S.ε + sq) * S.J + 4) := by ring
    rw [h1, le_div_iff₀ (by positivity)]
    calc (S.N : ℝ) ^ d * ((2 * S.ε + sq) * S.J + 4) * (2 * q) =
        (S.N : ℝ) ^ d * (((2 * S.ε + sq) * S.J + 4) * (4 * q)) / 2 := by ring
      _ ≤ (S.N : ℝ) ^ d * S.J / 2 := by gcongr
      _ ≤ b := by linarith
  have hSb0 : (0 : ℝ) ≤ Sb.card := by positivity
  have hm0 : (0 : ℝ) ≤ (S.nU : ℝ) * S.m * S.m := by positivity
  have hlow : -(((Sb.card : ℝ) * b) / (2 * q)) ≤
      ∑ w ∈ S.IncF b, S.Q (w.2.1 : ℕ) w.2.2 (S.fα θ w.1) (S.fβ θ (S.Pstar w.1 w.2)) (S.fz θ w) := by
    have : (Sb.card : ℝ) * ((S.N : ℝ) ^ d * (S.J * S.ε + 2)) +
        (Sb.card : ℝ) * ((S.N : ℝ) ^ d * (S.J * (S.ε + sq) + 2)) ≤
        (Sb.card : ℝ) * b / (2 * q) := by
      rw [← mul_add, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hkey hSb0
    linarith
  push_cast
  have := mul_le_mul_of_nonneg_left hlow hm0
  calc -(1 / (2 * (q : ℝ)) * ((Sb.card : ℝ) * b * (S.nU * S.m * S.m))) =
      (S.nU * S.m * S.m) * (-(((Sb.card : ℝ) * b) / (2 * q))) := by ring
    _ ≤ _ := this

theorem lattice_obstruction (hG : S.Good H a0) (q : ℕ) (hq : 0 < q) (b : ℕ)
    (hb : 2 * b = Fintype.card S.Idx + 1)
    (hpar : ((2 * S.ε + Real.sqrt (2 / S.m + S.ε)) * S.J + 4) * (4 * q) ≤ S.J) :
    ∃ B : Finset (S.Lat → ℤ), ∀ c : (S.Lat → ℤ) → Fin q,
      ∃ v ∈ B, ∃ ω : S.Om b, v + S.shift b ω ∈ B ∧ c v = c (v + S.shift b ω) := by
  classical
  have hne : Nonempty (S.Om b) := by
    have hbc : b ≤ Fintype.card S.Idx := by omega
    have hb1 : 1 ≤ b := by omega
    obtain ⟨P, hP⟩ := (Finset.powersetCard_nonempty (s := (Finset.univ : Finset S.Idx))
      (n := b)).2 (by rw [Finset.card_univ]; exact hbc)
    rw [Finset.mem_powersetCard] at hP
    obtain ⟨i, hi⟩ : P.Nonempty := by
      rw [← Finset.card_pos, hP.2]; omega
    have hw : ((P, i) : Finset S.Idx × S.Idx) ∈ S.IncF b := by
      unfold IncF; simp [hP.2, hi]
    exact ⟨(⟨(P, i), hw⟩, ⟨0, hG.nU_pos⟩, ⟨0, hG.m_pos⟩, ⟨0, hG.m_pos⟩)⟩
  exact fourier_test (S.shift b) q hq (S.fourier_hyp hG q hq b hb hpar)

end Setup

end BukhIndependentDistances
