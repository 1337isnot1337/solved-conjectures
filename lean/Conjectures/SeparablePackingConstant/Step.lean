import Conjectures.L1SumsPackingConstant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Elementary steps

Lemmas 2.1 and 2.2 of `PROOF.md` and Lemmas 1 and 2 of `LATTICE.md`. Throughout, the radius is
`R = 2 - ε` and the length of a displacement is `t = 2 - 2 * ε`.
-/

namespace SeparablePackingConstant

open Set

/-- A real number that is `1` or `-1`. -/
def IsSign (σ : ℝ) : Prop := σ = 1 ∨ σ = -1

theorem IsSign.abs {σ : ℝ} (h : IsSign σ) : |σ| = 1 := by rcases h with rfl | rfl <;> simp

theorem IsSign.neg {σ : ℝ} (h : IsSign σ) : IsSign (-σ) := by
  rcases h with rfl | rfl <;> simp [IsSign]

theorem IsSign.mul {σ τ : ℝ} (h : IsSign σ) (h' : IsSign τ) : IsSign (σ * τ) := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [IsSign]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem norm_smul_div {ε : ℝ} (hε : 0 ≤ ε) {z : X} (hz : 0 < ‖z‖) : ‖(ε / ‖z‖) • z‖ = ε := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp

theorem norm_add_smul_div {ε : ℝ} (hε : 0 ≤ ε) {z : X} (hz : 0 < ‖z‖) :
    ‖z + (ε / ‖z‖) • z‖ = ‖z‖ + ε := by
  have : z + (ε / ‖z‖) • z = (1 + ε / ‖z‖) • z := by module
  rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp

/-- One of `z ± w` is at least as long as `z`. -/
theorem exists_sign_norm_le (z w : X) : ∃ σ : ℝ, IsSign σ ∧ ‖z‖ ≤ ‖z + σ • w‖ := by
  by_contra! h
  have h1 := h 1 (Or.inl rfl)
  have h2 := h (-1) (Or.inr rfl)
  have : (2 : ℝ) • z = (z + (1 : ℝ) • w) + (z + (-1 : ℝ) • w) := by module
  have h3 : ‖(2 : ℝ) • z‖ ≤ _ := this ▸ norm_add_le _ _
  rw [norm_smul] at h3
  norm_num at h3 h1 h2
  linarith

/-- **Lemma 2.1.** The last clause records how the correction `a` is chosen. -/
theorem lemma_2_1 {F : Set X} {x u : X} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hF : ∀ f ∈ F, 2 - ε < ‖x - f‖) (hu : ‖u‖ ≤ 1)
    (h : ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
      ¬(‖x - f + (2 - 2 * ε) • u‖ < 2 + ε ∧ ‖x - g - (2 - 2 * ε) • u‖ < 2 + ε)) :
    ∃ σ : ℝ, IsSign σ ∧ ∃ a : X, ‖a‖ ≤ ε ∧
      ‖x + (σ * (2 - 2 * ε)) • u + a - x‖ ≤ 2 - ε ∧
      (∀ f ∈ F, 2 ≤ ‖x + (σ * (2 - 2 * ε)) • u + a - f‖) ∧
      (a = 0 ∨ ∃ f ∈ F, 2 - ε < ‖x - f + (σ * (2 - 2 * ε)) • u‖ ∧
        a = (ε / ‖x - f + (σ * (2 - 2 * ε)) • u‖) • (x - f + (σ * (2 - 2 * ε)) • u)) := by
  set t := 2 - 2 * ε with ht
  have ht0 : 0 ≤ t := by linarith
  have hnear : ∀ σ : ℝ, IsSign σ → ∀ a : X, ‖a‖ ≤ ε → ‖x + (σ * t) • u + a - x‖ ≤ 2 - ε := by
    intro σ hσ a ha
    have e : x + (σ * t) • u + a - x = (σ * t) • u + a := by abel
    have : ‖(σ * t) • u‖ ≤ t := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ.abs, one_mul, abs_of_nonneg ht0]
      nlinarith [norm_nonneg u]
    rw [e]
    linarith [norm_add_le ((σ * t) • u) a]
  by_cases hA : ∃ σ, IsSign σ ∧ ∀ f ∈ F, 2 + ε ≤ ‖x - f + (σ * t) • u‖
  · obtain ⟨σ, hσ, hA⟩ := hA
    refine ⟨σ, hσ, 0, by simpa using hε.le, hnear σ hσ 0 (by simpa using hε.le), ?_, Or.inl rfl⟩
    intro f hf
    have e : x + (σ * t) • u + 0 - f = x - f + (σ * t) • u := by abel
    rw [e]; linarith [hA f hf]
  · push Not at hA
    obtain ⟨f, hf, hf1⟩ := hA 1 (Or.inl rfl)
    obtain ⟨g, hg, hg1⟩ := hA (-1) (Or.inr rfl)
    have hplus : ∀ f, x - f + ((1 : ℝ) * t) • u = x - f + t • u := fun f => by module
    have hminus : ∀ f, x - f + ((-1 : ℝ) * t) • u = x - f - t • u := fun f => by module
    rw [hplus] at hf1
    rw [hminus] at hg1
    have hfg : f = g := by
      by_contra hne
      exact h f hf g hg hne ⟨hf1, hg1⟩
    subst hfg
    obtain ⟨σ, hσ, hz⟩ := exists_sign_norm_le (x - f) (t • u)
    rw [smul_smul] at hz
    set z := x - f + (σ * t) • u with hzdef
    have hzR : 2 - ε < ‖z‖ := (hF f hf).trans_le hz
    have hz0 : 0 < ‖z‖ := by linarith
    have ha := norm_smul_div hε.le hz0
    refine ⟨σ, hσ, (ε / ‖z‖) • z, ha.le, hnear σ hσ _ ha.le, ?_, Or.inr ⟨f, hf, hzR, rfl⟩⟩
    intro g hg
    by_cases hgf : g = f
    · subst hgf
      have e : x + (σ * t) • u + (ε / ‖z‖) • z - g = z + (ε / ‖z‖) • z := by rw [hzdef]; abel
      rw [e, norm_add_smul_div hε.le hz0]; linarith
    · have hbig : 2 + ε ≤ ‖x - g + (σ * t) • u‖ := by
        by_contra hlt
        push Not at hlt
        rcases hσ with rfl | rfl
        · rw [hplus] at hlt; exact h g hg f hf hgf ⟨hlt, hg1⟩
        · rw [hminus] at hlt; exact h f hf g hg (Ne.symm hgf) ⟨hf1, hlt⟩
      have e : x - g + (σ * t) • u = (x + (σ * t) • u + (ε / ‖z‖) • z - g) - (ε / ‖z‖) • z := by
        abel
      have := norm_sub_le (x + (σ * t) • u + (ε / ‖z‖) • z - g) ((ε / ‖z‖) • z)
      rw [← e, ha] at this
      linarith

/-- The two inequalities of (2.1) give a short vector. -/
theorem norm_sub_add_lt {x f g u : X} {ε : ℝ} (hf : ‖x - f + (2 - 2 * ε) • u‖ < 2 + ε)
    (hg : ‖x - g - (2 - 2 * ε) • u‖ < 2 + ε) :
    ‖(g - f) + (2 * (2 - 2 * ε)) • u‖ < 4 + 2 * ε := by
  have e : (g - f) + (2 * (2 - 2 * ε)) • u =
      (x - f + (2 - 2 * ε) • u) - (x - g - (2 - 2 * ε) • u) := by module
  rw [e]
  linarith [norm_sub_le (x - f + (2 - 2 * ε) • u) (x - g - (2 - 2 * ε) • u)]

/-- **Lemma 2.2.** Here `h` is one of the two points `f, g` of (2.1) and `e` is the other. -/
theorem lemma_2_2 {x f g u h e z v a : X} {ε σ' : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hf : ‖x - f + (2 - 2 * ε) • u‖ < 2 + ε) (hg : ‖x - g - (2 - 2 * ε) • u‖ < 2 + ε)
    (hσ : IsSign σ') (hh : h = z + (σ' * (2 - 2 * ε)) • v + a) (ha : ‖a‖ ≤ ε)
    (hfg : (h = f ∧ e = g) ∨ (h = g ∧ e = f)) :
    ∃ τ ς : ℝ, IsSign τ ∧ IsSign ς ∧
      ‖(τ / (2 * (2 - 2 * ε))) • (z - e) + (ς / 2) • v + u‖ < 1 + 2 * ε := by
  set t := 2 - 2 * ε with ht
  have ht0 : 0 < t := by linarith
  have h0 := norm_sub_add_lt hf hg
  obtain ⟨τ, hτ, hτe⟩ : ∃ τ : ℝ, IsSign τ ∧ g - f = τ • (h - e) := by
    rcases hfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨-1, Or.inr rfl, by module⟩
    · exact ⟨1, Or.inl rfl, by module⟩
  refine ⟨τ, τ * σ', hτ, hτ.mul hσ, ?_⟩
  have e1 : (2 * t) • ((τ / (2 * t)) • (z - e) + (τ * σ' / 2) • v + u) =
      ((g - f) + (2 * t) • u) - τ • a := by
    rw [hτe, hh, smul_add, smul_add, smul_smul, smul_smul,
      show 2 * t * (τ / (2 * t)) = τ by field_simp,
        show 2 * t * (τ * σ' / 2) = τ * (σ' * t) by ring]
    module
  have e2 : ‖(2 * t) • ((τ / (2 * t)) • (z - e) + (τ * σ' / 2) • v + u)‖ < 4 + 3 * ε := by
    rw [e1]
    have : ‖τ • a‖ ≤ ε := by rw [norm_smul, Real.norm_eq_abs, hτ.abs, one_mul]; exact ha
    linarith [norm_sub_le ((g - f) + (2 * t) • u) (τ • a)]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at e2
  by_contra! hc
  have : 2 * t * (1 + 2 * ε) ≤ 2 * t * ‖(τ / (2 * t)) • (z - e) + (τ * σ' / 2) • v + u‖ := by
    gcongr
  nlinarith

/-- **Lemma 1 of `LATTICE.md`.** -/
theorem lattice_lemma_1 {Z : Submodule ℝ X} {D : AddSubgroup X} (hDZ : ∀ g ∈ D, g ∈ Z)
    (hD : ∀ w ∈ D, w ≠ 0 → 2 ≤ ‖w‖) {x u : X} (hx : x ∈ Z) {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 8) (hxD : ∀ g ∈ D, 2 - ε < ‖x + g‖) (hu : ‖u‖ ≤ 1)
    (h1 : ∀ q ∈ Z, 3 / 4 ≤ ‖q + u‖)
    (h2 : ∀ w ∈ D, w ≠ 0 → 4 + 2 * ε ≤ ‖w + (2 * (2 - 2 * ε)) • u‖) :
    ∃ y ∈ Z, ∃ s : ℝ, 2 - 2 * ε ≤ |s| ∧ |s| ≤ 2 - 2 * ε + ε ∧ ‖y + s • u - x‖ ≤ 2 - ε ∧
      ∀ w ∈ D ⊔ AddSubgroup.zmultiples (y + s • u), w ≠ 0 → 2 ≤ ‖w‖ := by
  set t := 2 - 2 * ε with ht
  have ht0 : 0 < t := by linarith
  obtain ⟨σ, hσ, a, -, hdx, hdD, ha⟩ := lemma_2_1 (F := (D : Set X)) (x := x) (u := u) hε
    (by linarith) (fun f hf => by
      simpa [sub_eq_add_neg] using hxD (-f) (D.neg_mem hf)) hu (by
      rintro f hf g hg hne ⟨h3, h4⟩
      have := h2 (g - f) (D.sub_mem hg hf) (sub_ne_zero.2 hne.symm)
      linarith [norm_sub_add_lt h3 h4])
  obtain ⟨y, hy, s, hs1, hs2, hd⟩ : ∃ y ∈ Z, ∃ s : ℝ, t ≤ |s| ∧ |s| ≤ t + ε ∧
      x + (σ * t) • u + a = y + s • u := by
    rcases ha with rfl | ⟨f, hf, hz, rfl⟩
    · refine ⟨x, hx, σ * t, ?_, ?_, by abel⟩ <;> rw [abs_mul, hσ.abs, abs_of_pos ht0] <;> linarith
    · set z := x - f + (σ * t) • u
      have hz0 : 0 < ‖z‖ := by linarith
      refine ⟨x + (ε / ‖z‖) • (x - f), Z.add_mem hx (Z.smul_mem _ (Z.sub_mem hx (hDZ f hf))),
        σ * (t * (1 + ε / ‖z‖)), ?_, ?_, ?_⟩
      · rw [abs_mul, hσ.abs, abs_of_pos (by positivity)]
        have : 0 < ε / ‖z‖ := by positivity
        nlinarith
      · rw [abs_mul, hσ.abs, abs_of_pos (by positivity)]
        have : t * (ε / ‖z‖) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ hz0]; nlinarith
        linarith
      · simp only [z]; module
  rw [hd] at hdx hdD
  refine ⟨y, hy, s, hs1, hs2, hdx, ?_⟩
  intro w hw hw0
  obtain ⟨g, hg, p, hp, rfl⟩ := AddSubgroup.mem_sup.1 hw
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hp
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [zero_smul, add_zero] at hw0 ⊢; exact hD g hg hw0
  by_cases hk1 : |k| = 1
  · rcases (abs_eq (zero_le_one)).1 hk1 with rfl | rfl
    · have := hdD (-g) (D.neg_mem hg)
      rw [one_smul]; convert this using 2; abel
    · have := hdD g hg
      rw [← norm_neg]; convert this using 2; module
  · have hk2 : (2 : ℝ) ≤ |(k : ℝ)| := by
      have h0 : 0 < |k| := abs_pos.2 hk
      have : (2 : ℤ) ≤ |k| := by omega
      exact_mod_cast this
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hs0 : s ≠ 0 := by
      rintro rfl; simp at hs1; linarith
    have e : g + k • (y + s • u) = ((k : ℝ) * s) • (((k : ℝ) * s)⁻¹ • (g + (k : ℝ) • y) + u) := by
      rw [smul_add ((k : ℝ) * s), smul_smul, mul_inv_cancel₀ (mul_ne_zero hk0 hs0), one_smul,
          ← Int.cast_smul_eq_zsmul ℝ]
      module
    rw [e, norm_smul, Real.norm_eq_abs, abs_mul]
    have h3 := h1 (((k : ℝ) * s)⁻¹ • (g + (k : ℝ) • y))
      (Z.smul_mem _ (Z.add_mem (hDZ g hg) (Z.smul_mem _ hy)))
    calc (2 : ℝ) ≤ 2 * t * (3 / 4) := by linarith
      _ ≤ |(k : ℝ)| * |s| * ‖((k : ℝ) * s)⁻¹ • (g + (k : ℝ) • y) + u‖ := by gcongr

/-- **Lemma 2 of `LATTICE.md`.** -/
theorem lattice_lemma_2 {τ : X → ℝ} (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 ≤ 1) {W : Submodule ℝ X}
    {v : X} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ q ∈ W, ∀ ς : ℝ, IsSign ς → 1 + δ ≤ τ (q + (ς / 2) • v)) {q : X} (hq : q ∈ W) {c : ℝ}
    (hc : 1 / 2 ≤ |c|) : 1 + δ ≤ τ (q + c • v) := by
  have hc0 : 0 < |c| := by linarith
  set l := 1 / (2 * |c|) with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := by rw [hl, div_le_one (by positivity)]; linarith
  obtain ⟨ς, hς, hςc⟩ : ∃ ς : ℝ, IsSign ς ∧ c = ς * |c| := by
    rcases abs_cases c with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  have h1 := h (l • q) (W.smul_mem _ hq) ς hς
  have h2 := hτ.2 (mem_univ (q + c • v)) (mem_univ 0) hl0.le (by linarith : 0 ≤ 1 - l) (by ring)
  have e : l • (q + c • v) + (1 - l) • (0 : X) = l • q + (ς / 2) • v := by
    rw [smul_zero, add_zero, smul_add, smul_smul]
    congr 2
    rw [hl]; nth_rw 2 [hςc]; field_simp
  rw [e] at h2
  simp only [smul_eq_mul] at h2
  by_contra! hlt
  nlinarith

theorem convexOn_norm_add (u : X) : ConvexOn ℝ univ fun p : X => ‖p + u‖ := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have e : a • x + b • y + u = a • (x + u) + b • (y + u) := by
    have : u = (a + b) • u := by rw [hab, one_smul]
    nth_rw 1 [this]; module
  simp only [e, smul_eq_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

end SeparablePackingConstant
