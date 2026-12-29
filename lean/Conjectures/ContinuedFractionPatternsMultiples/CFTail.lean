import Conjectures.QueffelecContinuedFractionNormal.Gauss

/-!
# Complete quotients after consecutive convergents

The continued fraction facts used in Section 1 of the proof. If `β = (p₁ + z p₂)/(q₁ + z q₂)`
with an integral basis `(p₁, q₁), (p₂, q₂)` of determinant `±1`, `0 < q₁ < q₂` and an irrational
`z > 1`, then the fractional part of `β` is `[0; W, z]` for a word `W` of positive integers with
continuant `q₂`; consequently the expansion of `z` follows the first `|W|` partial quotients.
We also choose an open interval of complete quotients all beginning with a given word.

The words, continuants and the inverse branches `ev` come from the module
`Conjectures.QueffelecContinuedFractionNormal`.
-/

namespace ContinuedFractionPatternsMultiples

open Set
open QueffelecContinuedFractionNormal

/-- The value of a word at a rational point is rational. -/
theorem ev_rat {W : List ℕ} (hW : Pos W) (q : ℚ) (hq : 0 ≤ q) :
    ∃ r : ℚ, ev W q = r := by
  rw [ev_eq hW (by exact_mod_cast hq)]
  exact ⟨(num W + num' W * q) / (den W + den' W * q), by push_cast; ring⟩

theorem ev_pos_lt_one {W : List ℕ} (hW : Pos W) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    0 < ev W t ∧ ev W t < 1 := by
  induction W with
  | nil => exact ⟨h0, h1⟩
  | cons a W ih =>
    obtain ⟨k0, -⟩ := ih hW.tail
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast hW.head
    rw [ev_cons]
    exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩

theorem continuousOn_ev {W : List ℕ} (hW : Pos W) : ContinuousOn (ev W) (Icc 0 1) := by
  have hd : (0 : ℝ) < den W := by exact_mod_cast den_pos hW
  have e : EqOn (ev W) (fun t => (num W + num' W * t) / (den W + den' W * t)) (Icc 0 1) :=
    fun t ht => ev_eq hW ht.1
  refine ContinuousOn.congr ?_ e
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
  have : (0 : ℝ) ≤ den' W * t := mul_nonneg (by positivity) ht.1
  linarith

/-- **An interval of complete quotients.** For a nonempty word `w` of positive integers there is
an open interval `(r₁, r₂)` with `1 < r₁` such that the reciprocal of every irrational number in it
begins with `w`. -/
theorem exists_interval {w : List ℕ} (hw : Pos w) :
    ∃ r₁ r₂ : ℝ, 1 < r₁ ∧ r₁ < r₂ ∧ ∀ z ∈ Ioo r₁ r₂, Irrational z → z⁻¹ ∈ cyl w := by
  set x1 := ev w (1 / 3)
  set x2 := ev w (2 / 3)
  have hne : x1 ≠ x2 := by
    intro h
    have := ev_sub hw (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    simp only [x1, x2] at h
    rw [h, sub_self] at this
    have hd : (0 : ℝ) < den w := by exact_mod_cast den_pos hw
    have h1 : (0 : ℝ) < (den w + den' w * (2 / 3)) * (den w + den' w * (1 / 3)) := by positivity
    rw [eq_comm, div_eq_zero_iff] at this
    rcases this with h2 | h2
    · simp at h2; norm_num at h2
    · linarith
  obtain ⟨a1, a2⟩ := ev_pos_lt_one hw (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
  obtain ⟨b1, b2⟩ := ev_pos_lt_one hw (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num)
  set u1 := min x1 x2
  set u2 := max x1 x2
  have hu : u1 < u2 := min_lt_max.2 hne
  have hu1 : 0 < u1 := lt_min a1 b1
  have hu2 : u2 < 1 := max_lt a2 b2
  refine ⟨u2⁻¹, u1⁻¹, ?_, ?_, fun z hz hzi => ?_⟩
  · exact one_lt_inv₀ (by linarith) |>.2 hu2
  · exact inv_lt_inv₀ (by linarith) hu1 |>.2 hu
  · have hz0 : 0 < z := lt_trans (inv_pos.2 (by linarith)) hz.1
    have h1 : u1 < z⁻¹ := by
      rw [lt_inv_comm₀ hu1 hz0]; exact hz.2
    have h2 : z⁻¹ < u2 := by
      rw [inv_lt_comm₀ hz0 (by linarith)]; exact hz.1
    have hmem : z⁻¹ ∈ uIcc x1 x2 := by
      rw [uIcc]; exact ⟨h1.le, h2.le⟩
    have hsub : uIcc (1 / 3 : ℝ) (2 / 3) ⊆ Icc 0 1 := by
      rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc (by norm_num) (by norm_num)
    obtain ⟨t, ht, hte⟩ := intermediate_value_uIcc ((continuousOn_ev hw).mono hsub) hmem
    rw [uIcc_of_le (by norm_num)] at ht
    have hti : Irrational t := by
      intro ⟨q, hq⟩
      have hq0 : (0 : ℝ) ≤ q := by rw [hq]; linarith [ht.1]
      obtain ⟨r, hr⟩ := ev_rat hw q (by exact_mod_cast hq0)
      rw [hq, hte] at hr
      exact hzi.inv ⟨r, hr.symm⟩
    rw [cyl_eq hw]
    exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2], hti⟩, hte⟩

/-- **Consecutive convergents followed by a complete quotient.** -/
theorem cf_tail {β z : ℝ} {p₁ p₂ q₁ q₂ : ℤ}
    (hdet : p₁ * q₂ - p₂ * q₁ = 1 ∨ p₁ * q₂ - p₂ * q₁ = -1) (hq₁ : 0 < q₁) (hq : q₁ < q₂)
    (hz : 1 < z) (hzi : Irrational z) (hβ : (q₁ + z * q₂) * β = p₁ + z * p₂) :
    ∃ W : List ℕ, Pos W ∧ (den W : ℤ) = q₂ ∧ Int.fract β = ev W z⁻¹ := by
  set m := p₂ / q₂
  set h := p₂ % q₂
  have hq₂ : 0 < q₂ := hq₁.trans hq
  have hp₂ : p₂ = q₂ * m + h := (Int.mul_ediv_add_emod p₂ q₂).symm
  have h0 : 0 ≤ h := Int.emod_nonneg _ hq₂.ne'
  have hlt : h < q₂ := Int.emod_lt_of_pos _ hq₂
  set δ := p₁ * q₂ - p₂ * q₁
  have hcop : IsCoprime h q₂ := by
    refine ⟨(-q₁) * δ, (p₁ - m * q₁) * δ, ?_⟩
    have hδ : δ * δ = 1 := by rcases hdet with h' | h' <;> rw [h'] <;> norm_num
    rw [← hδ]
    simp only [δ]
    rw [hp₂]
    ring
  have hh0 : h ≠ 0 := by
    intro hh
    rw [hh] at hcop
    have := Int.isUnit_iff.1 (isCoprime_zero_left.1 hcop)
    omega
  -- the word
  obtain ⟨W, hW, hpar, hnum, hden⟩ := word_exists (if δ = 1 then 0 else 1)
    (h := h.toNat) (D := q₂.toNat) (by omega) (by omega)
    (by
      have := Int.isCoprime_iff_gcd_eq_one.1 hcop
      have e1 : h.toNat = h.natAbs := by omega
      have e2 : q₂.toNat = q₂.natAbs := by omega
      rw [e1, e2]; exact this)
  have hnum' : (num W : ℤ) = h := by rw [hnum]; omega
  have hden' : (den W : ℤ) = q₂ := by rw [hden]; omega
  have hsign : ((-1 : ℤ) ^ W.length) = δ := by
    have hp := hpar
    rcases hdet with h' | h'
    · have : δ = 1 := h'
      have hp' : W.length % 2 = 0 := by simpa [this] using hp
      rw [this, Even.neg_one_pow (Nat.even_iff.2 hp')]
    · have : δ = -1 := h'
      have hp' : W.length % 2 = 1 := by simpa [this] using hp
      rw [this, Odd.neg_one_pow (Nat.odd_iff.2 hp')]
  have hdetW := det_eq W
  rw [hsign, hden', hnum'] at hdetW
  set p₁' := p₁ - m * q₁
  have hkey : q₂ * (num' W - p₁') = h * (den' W - q₁) := by
    simp only [p₁', δ] at hdetW ⊢
    rw [hp₂] at hdetW
    linear_combination hdetW
  have hdvd : q₂ ∣ den' W - q₁ := by
    have : q₂ ∣ h * (den' W - q₁) := ⟨_, hkey.symm⟩
    exact hcop.symm.dvd_of_dvd_mul_left this
  have hle : (den' W : ℤ) ≤ q₂ := by rw [← hden']; exact_mod_cast den'_le_den hW
  have hden'' : (den' W : ℤ) = q₁ := by
    have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> omega)
    omega
  have hnum'' : (num' W : ℤ) = p₁' := by
    rw [hden'', sub_self, mul_zero] at hkey
    have := (mul_eq_zero.1 hkey).resolve_left hq₂.ne'
    omega
  refine ⟨W, hW, hden', ?_⟩
  have hz0 : 0 < z := by linarith
  have hzinv : z⁻¹ ∈ Irr := ⟨inv_pos.2 hz0, inv_lt_one_of_one_lt₀ hz, hzi.inv⟩
  have hev := ev_eq hW (inv_pos.2 hz0).le
  have hirr := (ev_irr hW hzinv).1
  have hR : ((num W : ℝ) + num' W * z⁻¹) / (den W + den' W * z⁻¹) = β - m := by
    have e1 : (num W : ℝ) = h := by exact_mod_cast hnum'
    have e2 : (num' W : ℝ) = p₁' := by exact_mod_cast hnum''
    have e3 : (den W : ℝ) = q₂ := by exact_mod_cast hden'
    have e4 : (den' W : ℝ) = q₁ := by exact_mod_cast hden''
    have hp₂' : (p₂ : ℝ) = q₂ * m + h := by exact_mod_cast hp₂
    have hpos : (0 : ℝ) < q₁ + z * q₂ := by
      have : (0 : ℝ) < q₁ := by exact_mod_cast hq₁
      have : (0 : ℝ) < q₂ := by exact_mod_cast hq₂
      positivity
    rw [e1, e2, e3, e4]
    simp only [p₁']
    push_cast
    rw [div_eq_iff (by
      have : (0 : ℝ) < q₁ := by exact_mod_cast hq₁
      have : (0 : ℝ) < q₂ := by exact_mod_cast hq₂
      positivity)]
    have : β = (p₁ + z * p₂) / (q₁ + z * q₂) := by rw [eq_div_iff hpos.ne', mul_comm]; exact hβ
    rw [this, hp₂']
    field_simp
    ring
  rw [hev, hR] at hirr ⊢
  rw [Int.fract_eq_iff]
  exact ⟨hirr.1.le, hirr.2.1, m, by ring⟩

/-- The partial quotients after a prefix `W` are those of the complete quotient. -/
theorem occurs_of_tail {β t : ℝ} {W : List ℕ} (hW : Pos W) (ht : t ∈ Irr)
    (hβ : Int.fract β = ev W t) {k : ℕ} {w : Fin k → ℕ} (hw : t ∈ cyl (List.ofFn w)) :
    Occurs β w W.length := by
  intro j
  have h1 : partialQuotient β (W.length + j) = cf (Int.fract β) (W.length + j) := rfl
  rw [h1, cf_add, hβ, (ev_irr hW ht).2.2]
  have h2 := hw.2
  rw [List.length_ofFn] at h2
  have h3 : (pre t k)[(j : ℕ)]'(by simp) = (List.ofFn w)[(j : ℕ)]'(by simp) := by
    simp only [h2]
  simpa [pre] using h3

end ContinuedFractionPatternsMultiples
