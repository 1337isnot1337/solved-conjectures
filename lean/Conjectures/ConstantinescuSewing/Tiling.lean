import Conjectures.ConstantinescuSewing.Construction

/-!
# The translates of the cut strip

With all cells present, the cut strip `D` and its lower side are a fundamental domain of the strip
for the translation by `2 π i`. The upper side is the translate of the lower side.
-/

open Set Filter Topology Metric Complex

namespace ConstantinescuSewing

local notation "π" => Real.pi

section Comb

variable {p q : ℤ → ℝ}

/-- The shifted sequence. -/
def sh (p : ℤ → ℝ) : ℤ → ℝ := fun j => p (j + 1)

lemma ln_sh (j : ℤ) (δ : ℝ) : ln (sh q) (sh p) j (1 - δ) = ln p q (j + 1) δ := by
  simp only [ln, sh]; ring

lemma Bd_flip (hp : Exh p) (hq : Exh q) {x : ℝ × ℝ} (hx : x ∈ Bd p q univ) :
    fl x ∈ Bd (sh q) (sh p) univ := by
  obtain ⟨t, δ⟩ := x
  obtain ⟨h1, h2, h3, h4⟩ := hx
  simp only at h1 h2 h3 h4
  refine ⟨h1, by simp only [fl]; linarith, by simp only [fl]; linarith, ?_⟩
  simp only [fl, ln_sh]
  rcases h4 with ⟨k, -, h4 | h4 | ⟨rfl, h5, h6⟩⟩ | ⟨rfl, h5⟩
  · refine Or.inl ⟨k - 1, mem_univ _, Or.inr (Or.inl ?_)⟩
    rw [h4]; congr 1; ring
  · exact Or.inl ⟨k, mem_univ _, Or.inl h4⟩
  · refine Or.inr ⟨by ring, fun i _ hi => ?_⟩
    have e1 := hq.mono.lt_iff_lt.1 (hi.1.trans h6)
    have e2 := hq.mono.lt_iff_lt.1 (h5.trans hi.2)
    omega
  · obtain ⟨j, hj, hj'⟩ := exists_line hp hp h1 le_rfl zero_le_one
    simp only [ln_zero] at hj hj'
    rcases Int.even_or_odd' j with ⟨k, rfl | rfl⟩
    · rcases hj.eq_or_lt with h | h
      · refine Or.inl ⟨k - 1, mem_univ _, Or.inr (Or.inl ?_)⟩
        rw [← h, show 2 * (k - 1) + 1 + 1 = 2 * k by ring, ln_zero]
      · exact absurd ⟨h, hj'⟩ (h5 k (mem_univ _))
    · rcases hj.eq_or_lt with h | h
      · exact Or.inl ⟨k, mem_univ _, Or.inl (by rw [← h, ln_zero])⟩
      · exact Or.inl ⟨k, mem_univ _, Or.inr (Or.inr ⟨by ring, h, hj'⟩)⟩

lemma Bd_sh (x : ℝ × ℝ) : x ∈ Bd (sh (sh p)) (sh (sh q)) univ ↔ x ∈ Bd p q univ := by
  have e : ∀ (a : ℤ → ℝ) (k : ℤ), sh (sh a) (2 * k) = a (2 * (k + 1)) ∧
      sh (sh a) (2 * k + 1) = a (2 * (k + 1) + 1) := fun a k => by
    simp only [sh]; constructor <;> congr 1 <;> ring
  simp only [Bd, mem_ofPred_eq, ln, (e _ _).1, (e _ _).2, mem_univ, true_and, forall_const]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => or_congr ?_
    (and_congr_right fun _ => ?_)
  · constructor
    · rintro ⟨k, hk⟩; exact ⟨k + 1, hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k - 1, by rw [sub_add_cancel]; exact hk⟩
  · constructor
    · intro h k; have := h (k - 1); rwa [sub_add_cancel] at this
    · intro h k; exact h (k + 1)

lemma Bd_flip_iff (hp : Exh p) (hq : Exh q) {x : ℝ × ℝ} :
    fl x ∈ Bd (sh q) (sh p) univ ↔ x ∈ Bd p q univ := by
  refine ⟨fun h => ?_, Bd_flip hp hq⟩
  have := Bd_flip hq.shift hp.shift h
  rw [fl_fl] at this
  exact (Bd_sh x).1 this

lemma cover (hp : Exh p) (hq : Exh q) {x : ℝ × ℝ} (h : 0 < x.1) (h1 : x ∉ Reg p q univ) :
    fl x ∈ Reg (sh q) (sh p) univ ∨ x ∈ Bd p q univ := by
  obtain ⟨t, δ⟩ := x
  simp only at h
  rcases lt_or_ge δ 0 with h2 | h2
  · exact absurd (Or.inl h2) h1
  rcases lt_or_ge 1 δ with h3 | h3
  · exact Or.inl (Or.inl (by simp only [fl]; linarith))
  obtain ⟨j, hj, hj'⟩ := exists_line hp hq h h2 h3
  rcases Int.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rcases hj.eq_or_lt with h4 | h4
    · exact Or.inr ⟨h, h2, h3, Or.inl ⟨k, mem_univ _, Or.inl h4.symm⟩⟩
    rcases h3.eq_or_lt with h5 | h5
    · subst h5
      exact Or.inr ⟨h, h2, h3, Or.inl ⟨k, mem_univ _, Or.inr (Or.inr ⟨rfl, by simpa using h4,
        by simpa using hj'⟩)⟩⟩
    · exact absurd (Or.inr ⟨h2, h5, k, mem_univ _, h4, hj'⟩) h1
  · rcases hj.eq_or_lt with h4 | h4
    · exact Or.inr ⟨h, h2, h3, Or.inl ⟨k, mem_univ _, Or.inr (Or.inl h4.symm)⟩⟩
    rcases h2.eq_or_lt with h5 | h5
    · subst h5
      refine Or.inr ⟨h, le_rfl, h3, Or.inr ⟨rfl, fun i _ hi => ?_⟩⟩
      simp only [ln_zero] at h4 hj'
      have e1 := hp.mono.lt_iff_lt.1 (hi.1.trans hj')
      have e2 := hp.mono.lt_iff_lt.1 (h4.trans hi.2)
      omega
    · refine Or.inl (Or.inr ⟨by simp only [fl]; linarith, by simp only [fl]; linarith, k,
        mem_univ _, ?_⟩)
      simp only [fl, ln_sh]; exact ⟨h4, hj'⟩

lemma Reg_excl (hp : Exh p) (hq : Exh q) {x : ℝ × ℝ} (h1 : x ∈ Reg p q univ) :
    fl x ∉ Reg (sh q) (sh p) univ := by
  obtain ⟨t, δ⟩ := x
  rintro h2
  simp only [Reg, fl, ln_sh, mem_ofPred_eq] at h1 h2
  rcases h1 with h1 | ⟨h1, h3, k, -, h4, h5⟩
  · rcases h2 with h2 | h2
    · linarith
    · linarith [h2.2.1]
  · rcases h2 with h2 | ⟨h2, h6, i, -, h7, h8⟩
    · linarith
    · have hm := ln_strictMono hp hq h1 h3.le
      have e1 := hm.lt_iff_lt.1 (h4.trans h8)
      have e2 := hm.lt_iff_lt.1 (h7.trans h5)
      omega

end Comb

namespace Data

variable {c : ℝ} {d : Data}

/-- A point whose coordinates lie on the boundary line of the lower comb is on the lower side. -/
lemma lower_surj (h : d.Zig) {w : ℂ} (hw : w ∈ Om c)
    (h1 : fl (MM c (w + 2 * π * I)) ∈ Bd d.p' d.q' univ) : ∃ s > 0, sg c d univ s = w := by
  obtain ⟨τ, hτ, e⟩ := st_surj h.exh_p' h1
  exact ⟨τ, hτ, by rw [sg, sig_lower hτ.le, e, fl_fl, hh_MM (add_mem_Om.2 hw), add_sub_cancel_right]⟩

lemma upper_surj (h : d.Zig) {w : ℂ} (hw : w ∈ Om c) (h1 : MM c w ∈ Bd d.p d.q univ) :
    ∃ t > 0, sg c d univ (-1 - t) = w := by
  obtain ⟨τ, hτ, e⟩ := st_surj h.exh_p h1
  exact ⟨τ, hτ, by rw [sg, sig_upper (by linarith), sub_sub_cancel, e, hh_MM hw]⟩

/-- The upper side is the translate of the lower side. -/
lemma exists_upper (hc : 0 ≤ c) (h : d.Zig) {s : ℝ} (hs : 0 < s) :
    ∃ t > 0, sg c d univ (-1 - t) = sg c d univ s + 2 * π * I := by
  obtain ⟨h1, h2⟩ := lower_coord (p := d.p) (q := d.q) (J := univ) hc h.exh_p' h.exh_q' hs
  have h3 : fl (MM c (sg c d univ s + 2 * π * I)) ∈ Bd d.p' d.q' univ := by
    rw [sg, h2]; exact st_mem h.exh_p' h.exh_q' hs
  exact upper_surj h (add_mem_Om.2 h1) ((Bd_flip_iff h.exh_p h.exh_q).1 h3)

lemma exists_lower (hc : 0 ≤ c) (h : d.Zig) {t : ℝ} (ht : 0 < t) :
    ∃ s > 0, sg c d univ (-1 - t) = sg c d univ s + 2 * π * I := by
  obtain ⟨h1, h2⟩ := upper_coord (p' := d.p') (q' := d.q') (J := univ) hc h.exh_p h.exh_q
    (by linarith : -1 - t < -1)
  have h3 : MM c (sg c d univ (-1 - t)) ∈ Bd d.p d.q univ := by
    rw [sg, h2, sub_sub_cancel]; exact st_mem h.exh_p h.exh_q ht
  have h4 : sg c d univ (-1 - t) - 2 * π * I ∈ Om c := by
    rw [← add_mem_Om, sub_add_cancel]; exact h1
  obtain ⟨s, hs, e⟩ := lower_surj h h4 (by
    rw [sub_add_cancel]; exact Bd_flip h.exh_p h.exh_q h3)
  exact ⟨s, hs, by rw [e, sub_add_cancel]⟩

/-- The cut strip with its lower side. -/
def Fd (c : ℝ) (d : Data) : Set ℂ := Dm c d univ ∪ sg c d univ '' Ioi 0

lemma Fd_sub (hc : 0 ≤ c) (h : d.Zig) {w : ℂ} (hw : w ∈ Fd c d) :
    w ∈ Om c ∧ MM c w ∈ Reg d.p d.q univ ∧ MM c (w + 2 * π * I) ∉ Reg d.p d.q univ := by
  rcases hw with hw | ⟨s, hs, rfl⟩
  · refine ⟨hw.1, hw.2.1, fun h1 => Reg_excl h.exh_p h.exh_q h1 hw.2.2⟩
  · obtain ⟨h1, h2⟩ := lower_coord (p := d.p) (q := d.q) (J := univ) hc h.exh_p' h.exh_q' hs
    have h3 := st_mem (q := d.q') (J := univ) h.exh_p' h.exh_q' hs
    have h4 := depth_add h1
    rw [h2] at h4
    change _ + (MM c (sg c d univ s)).2 < 0 at h4
    refine ⟨h1, Or.inl (by linarith [h3.2.1] : (MM c (sg c d univ s)).2 < 0), ?_⟩
    refine Bd_notMem_Reg h.exh_p h.exh_q ((Bd_flip_iff h.exh_p h.exh_q).1 ?_)
    change fl (MM c (sig c d.p d.q d.p' d.q' univ s + 2 * π * I)) ∈ _
    rw [h2]; exact h3

lemma add_int_mem {w : ℂ} (hw : w ∈ Om c) (m : ℤ) : w + m * (2 * π * I) ∈ Om c := by
  simpa [Om] using hw

lemma MM_add_int {w : ℂ} (hw : w ∈ Om c) (m : ℤ) : MM c (w + m * (2 * π * I)) =
    ((MM c w).1, (MM c w).2 + m * (2 * π * (1 + (MM c w).1) / (MM c w).1)) := by
  have h1 := tt_pos hw
  have h2 : tt c (w + m * (2 * π * I)) = tt c w := by simp [tt]
  ext
  · exact h2
  · simp only [MM, h2]
    have : (w + m * (2 * π * I)).im = w.im + m * (2 * π) := by simp
    rw [this]; field_simp; ring

/-- The translates of the fundamental domain fill the strip. -/
lemma exists_translate (h : d.Zig) {w : ℂ} (hw : w ∈ Om c) :
    ∃ m : ℤ, w + m * (2 * π * I) ∈ Fd c d := by
  have ht := one_lt_turn (tt_pos hw)
  set κ := 2 * π * (1 + (MM c w).1) / (MM c w).1
  have hκ : 1 < κ := ht
  have hlt : ∀ m : ℤ, MM c (w + m * (2 * π * I)) ∈ Reg d.p d.q univ → (MM c w).2 + m * κ < 1 := by
    intro m hm
    rw [MM_add_int hw] at hm
    rcases hm with hm | hm
    · exact (lt_trans hm one_pos)
    · exact hm.2.1
  obtain ⟨B, hB⟩ := exists_int_gt (1 - (MM c w).2 : ℝ)
  obtain ⟨A, hA⟩ := exists_int_lt (-(MM c w).2 : ℝ)
  have hA' : MM c (w + (min A (-1) : ℤ) * (2 * π * I)) ∈ Reg d.p d.q univ := by
    rw [MM_add_int hw]
    refine Or.inl ?_
    have a1 : ((min A (-1) : ℤ) : ℝ) ≤ A := by exact_mod_cast min_le_left _ _
    have a2 : ((min A (-1) : ℤ) : ℝ) ≤ -1 := by exact_mod_cast min_le_right _ _
    change (MM c w).2 + ((min A (-1) : ℤ) : ℝ) * κ < 0
    nlinarith
  obtain ⟨m, hm, hm2⟩ := Int.exists_greatest_of_bdd
    (P := fun m : ℤ => MM c (w + m * (2 * π * I)) ∈ Reg d.p d.q univ)
    ⟨max B 0, fun z hz => by
      have a1 := hlt z hz
      by_contra hcon
      have a2 : ((max B 0 : ℤ) : ℝ) ≤ z := by exact_mod_cast (not_le.1 hcon).le
      have a3 : (B : ℝ) ≤ (max B 0 : ℤ) := by exact_mod_cast le_max_left _ _
      have a4 : (0 : ℝ) ≤ (max B 0 : ℤ) := by exact_mod_cast le_max_right _ _
      nlinarith⟩ ⟨_, hA'⟩
  have hO := add_int_mem hw m
  have e : w + m * (2 * π * I) + 2 * π * I = w + (m + 1 : ℤ) * (2 * π * I) := by push_cast; ring
  have h1 : MM c (w + m * (2 * π * I) + 2 * π * I) ∉ Reg d.p d.q univ := by
    rw [e]; intro h2; have := hm2 _ h2; omega
  refine ⟨m, ?_⟩
  rcases cover h.exh_p h.exh_q (tt_pos (add_mem_Om.2 hO)) h1 with h2 | h2
  · exact Or.inl ⟨hO, hm, h2⟩
  · obtain ⟨s, hs, e⟩ := lower_surj h hO (Bd_flip h.exh_p h.exh_q h2)
    exact Or.inr ⟨s, hs, e⟩

/-- The translates of the fundamental domain are disjoint. -/
lemma translate_unique (hc : 0 ≤ c) (h : d.Zig) {w : ℂ} {m : ℤ} (hw : w ∈ Fd c d)
    (hw' : w + m * (2 * π * I) ∈ Fd c d) : m = 0 := by
  have key : ∀ {w : ℂ} {m : ℤ}, w ∈ Fd c d → w + m * (2 * π * I) ∈ Fd c d → m ≤ 0 := by
    intro w m hw hw'
    obtain ⟨h1, -, h3⟩ := Fd_sub hc h hw
    obtain ⟨-, h5, -⟩ := Fd_sub hc h hw'
    by_contra hcon
    have ht := one_lt_turn (tt_pos h1)
    by_cases h6 : m = 1
    · subst h6; exact h3 (by simpa using h5)
    · have h7 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
      rw [MM_add_int h1] at h5
      refine h3 ?_
      rw [MM_add h1]
      refine Or.inl ?_
      change (MM c w).2 + 2 * π * (1 + (MM c w).1) / (MM c w).1 < 0
      have h8 : (MM c w).2 + m * (2 * π * (1 + (MM c w).1) / (MM c w).1) < 1 := by
        rcases h5 with h5 | h5
        · exact lt_trans h5 one_pos
        · exact h5.2.1
      change 1 < 2 * π * (1 + (MM c w).1) / (MM c w).1 at ht
      nlinarith
  refine le_antisymm (key hw hw') ?_
  have := key (m := -m) hw' (by push_cast; simpa using hw)
  omega

/-- The exponential function on the fundamental domain. -/
lemma exp_inj (hc : 0 ≤ c) (h : d.Zig) {w w' : ℂ} (hw : w ∈ Fd c d) (hw' : w' ∈ Fd c d)
    (he : exp w = exp w') : w = w' := by
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 he.symm
  have := translate_unique hc h hw (hm ▸ hw')
  rw [hm, this]; simp

lemma exp_surj (h : d.Zig) {z : ℂ} (h1 : 1 < ‖z‖) (h2 : c * Real.log ‖z‖ < 1) :
    ∃ w ∈ Fd c d, exp w = z := by
  have h0 : z ≠ 0 := by rintro rfl; simp at h1; linarith
  have hw : log z ∈ Om c := ⟨by rw [log_re]; exact Real.log_pos h1, by rw [log_re]; exact h2⟩
  obtain ⟨m, hm⟩ := exists_translate h hw
  exact ⟨_, hm, by rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_log h0]⟩

end Data

end ConstantinescuSewing
