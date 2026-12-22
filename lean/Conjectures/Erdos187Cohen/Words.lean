import Conjectures.Erdos187Cohen.Changes

/-!
# Counting words of labels
-/

namespace Erdos187Cohen

open Finset

/-! ### Words of integer quotients -/

theorem floor_div_eq {m : ℕ} (hm : 0 < m) (n : ℤ) : n / (m : ℤ) = ⌊(n : ℝ) / m⌋ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  symm; rw [Int.floor_eq_iff]
  obtain ⟨g1, g2⟩ := ediv_real' hm n
  exact ⟨by rw [le_div_iff₀ hm']; exact g1, by rw [div_lt_iff₀ hm']; exact g2⟩
where
  ediv_real' {m : ℕ} (hm : 0 < m) (n : ℤ) := Lv.ediv_real hm n

theorem card_aux1 {k κ : ℕ} (hk : k = 2 ^ κ) : k * (2 * (k + 1) + 3) + 1 ≤ 2 ^ (2 * κ + 3) := by
  have h1 : 1 ≤ k := by rw [hk]; exact Nat.one_le_two_pow
  have e : 2 ^ (2 * κ + 3) = 8 * (k * k) := by rw [hk]; ring
  rw [e]; nlinarith

theorem card_aux2 {k κ N ν : ℕ} (hk : k = 2 ^ κ) (hN : N ≤ 2 ^ ν) :
    k * (2 * ((k + 1) * N) + 3) + 1 ≤ 2 ^ (2 * κ + ν + 3) := by
  have h1 : 1 ≤ k := by rw [hk]; exact Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ ν := Nat.one_le_two_pow
  have e : 2 ^ (2 * κ + ν + 3) = 8 * (k * k * 2 ^ ν) := by rw [hk]; ring
  rw [e]
  have h3 : k * (2 * ((k + 1) * N) + 3) + 1 ≤ k * (2 * ((k + 1) * 2 ^ ν) + 3) + 1 := by gcongr
  refine h3.trans ?_
  have h4 : k * 2 ^ ν ≤ k * k * 2 ^ ν := Nat.mul_le_mul_right _ (Nat.le_mul_self k)
  have h5 : k ≤ k * 2 ^ ν := by nlinarith
  nlinarith

/-- All words of a quotient modulo `N`. -/
theorem quot_words {k κ m N ν : ℕ} (hk : k = 2 ^ κ) (hm : 0 < m) (hN0 : 0 < N)
    (hN : N ≤ 2 ^ ν) :
    Bd {v : Fin k → ℤ | ∃ a d : ℤ, ∀ t, v t = (a + ((t : ℕ) : ℤ) * d) / (m : ℤ) % (N : ℤ)}
      ((2 * κ + ν + 3) * 3) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 := floor_words (T := Fin k) (b := 2) (Z := (k + 1) * N) (e := 2 * κ + ν + 3)
    (fun _ => 0) (fun t => ![1, ((t : ℕ) : ℝ)]) (by simpa using card_aux2 hk hN)
  refine h0.code (fun w t => w t % (N : ℤ)) ?_
  rintro v ⟨a, d, hv⟩
  have hmN : (0 : ℤ) < ((m * N : ℕ) : ℤ) := by positivity
  let a' := a % ((m * N : ℕ) : ℤ)
  let d' := d % ((m * N : ℕ) : ℤ)
  have ha0 : 0 ≤ a' := Int.emod_nonneg _ hmN.ne'
  have hd0 : 0 ≤ d' := Int.emod_nonneg _ hmN.ne'
  have ha1 : a' < ((m * N : ℕ) : ℤ) := Int.emod_lt_of_pos _ hmN
  have hd1 : d' < ((m * N : ℕ) : ℤ) := Int.emod_lt_of_pos _ hmN
  have ha0' : (0 : ℝ) ≤ a' := by exact_mod_cast ha0
  have hd0' : (0 : ℝ) ≤ d' := by exact_mod_cast hd0
  have ha1' : (a' : ℝ) ≤ m * N := by exact_mod_cast ha1.le
  have hd1' : (d' : ℝ) ≤ m * N := by exact_mod_cast hd1.le
  refine ⟨fun t => (a' + ((t : ℕ) : ℤ) * d') / (m : ℤ), ⟨![(a' : ℝ) / m, (d' : ℝ) / m], ?_, ?_⟩, ?_⟩
  · intro t
    have ht : ((t : ℕ) : ℝ) ≤ k := by exact_mod_cast t.2.le
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_of_nonneg (by positivity)]
    have e1 : (a' : ℝ) / m ≤ N := by rw [div_le_iff₀ hm']; linarith
    have e2 : (d' : ℝ) / m ≤ N := by rw [div_le_iff₀ hm']; linarith
    push_cast
    calc _ ≤ (N : ℝ) * 1 + N * k := by gcongr
      _ = _ := by ring
  · intro t
    beta_reduce
    rw [floor_div_eq hm]
    congr 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; field_simp; ring
  · funext t
    rw [hv]
    have e : a + ((t : ℕ) : ℤ) * d = (a' + ((t : ℕ) : ℤ) * d') +
        (m : ℤ) * (N * (a / ((m * N : ℕ) : ℤ) + ((t : ℕ) : ℤ) * (d / ((m * N : ℕ) : ℤ)))) := by
      have e1 : a = a' + ((m * N : ℕ) : ℤ) * (a / ((m * N : ℕ) : ℤ)) :=
        (Int.emod_add_mul_ediv a _).symm
      have e2 : d = d' + ((m * N : ℕ) : ℤ) * (d / ((m * N : ℕ) : ℤ)) :=
        (Int.emod_add_mul_ediv d _).symm
      generalize a / ((m * N : ℕ) : ℤ) = x at *
      generalize d / ((m * N : ℕ) : ℤ) = y at *
      rw [e1, e2]; push_cast; ring
    rw [e, Int.add_mul_ediv_left _ _ (by positivity), Int.add_mul_emod_self_left]

/-- Relative words of a quotient modulo `N`, given a return. -/
theorem rel_words {k κ m N : ℕ} (hk : k = 2 ^ κ) (hm : 0 < m) :
    Bd {v : Fin k → ℤ | ∃ (a d : ℤ) (t₀ h : ℕ), 0 < h ∧ t₀ + h < k ∧
      (a + ((t₀ + h : ℕ) : ℤ) * d) / (m : ℤ) % (N : ℤ) = (a + (t₀ : ℤ) * d) / (m : ℤ) % (N : ℤ) ∧
      ∀ t, v t = ((a + ((t : ℕ) : ℤ) * d) / (m : ℤ) - a / (m : ℤ)) % (N : ℤ)}
      (8 * κ + 9) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : k ≤ 2 ^ κ := hk.le
  have h1 : Bd {p : ℕ × ℕ | p.1 ∈ {t : ℕ | t < k} ∧ p.2 ∈ {t : ℕ | t < k}} (κ + κ) :=
    (Bd.nat_lt hk').prod (Bd.nat_lt hk')
  have h2 : 8 * κ + 9 = (κ + κ) + (2 * κ + 3) * 3 := by ring
  rw [h2]
  refine h1.bind (G := fun p => {v : Fin k → ℤ | ∃ w ∈ {w : Fin k → ℤ | ∃ q : Fin 2 → ℝ,
      (∀ t : Fin k, |∑ i, q i * (![1, ((t : ℕ) : ℝ)] : Fin 2 → ℝ) i| ≤ ((k + 1 : ℕ) : ℝ)) ∧
      ∀ t : Fin k, w t = ⌊((t : ℕ) : ℝ) * N * p.2 / p.1 +
        ∑ i, q i * (![1, ((t : ℕ) : ℝ)] : Fin 2 → ℝ) i⌋}, v = fun t => w t % (N : ℤ)}) ?_ ?_
  · rintro p -
    exact (floor_words (T := Fin k) (b := 2) (Z := k + 1) (e := 2 * κ + 3)
      (fun t => ((t : ℕ) : ℝ) * N * p.2 / p.1) (fun t => ![1, ((t : ℕ) : ℝ)])
      (by simpa using card_aux1 hk)).code (fun w t => w t % (N : ℤ)) (fun v hv => hv)
  · rintro v ⟨a, d, t₀, h, hh, hth, hret, hv⟩
    obtain ⟨c, hc⟩ : ∃ c : ℤ, (a + ((t₀ + h : ℕ) : ℤ) * d) / (m : ℤ) -
        (a + (t₀ : ℤ) * d) / (m : ℤ) = N * c := (Int.ModEq.dvd hret.symm)
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    have hhk : (h : ℝ) ≤ k := by exact_mod_cast (by omega : h ≤ k)
    set e : ℝ := (d : ℝ) / m - N * c / h with he
    have heh : |e * h| < 1 := by
      obtain ⟨g1, g2⟩ := Lv.ediv_real hm (a + ((t₀ + h : ℕ) : ℤ) * d)
      obtain ⟨g3, g4⟩ := Lv.ediv_real hm (a + (t₀ : ℤ) * d)
      have hc' : (((a + ((t₀ + h : ℕ) : ℤ) * d) / (m : ℤ) : ℤ) : ℝ) -
        (((a + (t₀ : ℤ) * d) / (m : ℤ) : ℤ) : ℝ) = N * c := by exact_mod_cast hc
      have e1 : e * h * m = h * d - N * c * m := by rw [he]; field_simp
      push_cast at g1 g2 g3 g4 hc'
      have e2 : |e * h * m| < m := by
        rw [e1, ← hc', abs_lt]
        constructor <;> nlinarith
      rw [abs_mul, abs_of_pos hm'] at e2
      nlinarith
    have he1 : |e| ≤ 1 := by
      rw [abs_mul, abs_of_pos hh'] at heh
      have : (1 : ℝ) ≤ h := by exact_mod_cast hh
      nlinarith [abs_nonneg e]
    have hhz : (0 : ℤ) < h := by exact_mod_cast hh
    have hρ0 : 0 ≤ c % h := Int.emod_nonneg _ hhz.ne'
    have hρ1 : c % h < h := Int.emod_lt_of_pos _ hhz
    refine ⟨(h, (c % h).toNat), ⟨by simp; omega, by simp; omega⟩, ?_⟩
    refine ⟨fun t => ⌊((t : ℕ) : ℝ) * N * ((c % h).toNat : ℝ) / h +
      ∑ i, (![Int.fract ((a : ℝ) / m), e] : Fin 2 → ℝ) i * (![1, ((t : ℕ) : ℝ)] : Fin 2 → ℝ) i⌋,
      ⟨![Int.fract ((a : ℝ) / m), e], ?_, fun t => rfl⟩, ?_⟩
    · intro t
      have ht : ((t : ℕ) : ℝ) ≤ k := by exact_mod_cast t.2.le
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      have f0 := Int.fract_nonneg ((a : ℝ) / m)
      have f1 := Int.fract_lt_one ((a : ℝ) / m)
      calc _ ≤ |Int.fract ((a : ℝ) / m)| + |e * ((t : ℕ) : ℝ)| := abs_add_le _ _
        _ ≤ 1 + 1 * k := by
          apply add_le_add
          · rw [abs_of_nonneg f0]; exact f1.le
          · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((t : ℕ) : ℝ))]
            gcongr
        _ = _ := by push_cast; ring
    · funext t
      rw [hv]
      have hcz : c = c % h + h * (c / h) := (Int.emod_add_mul_ediv c h).symm
      have hcr : (((c % h).toNat : ℕ) : ℝ) = ((c % h : ℤ) : ℝ) := by
        exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg hρ0)
      have key : (a + ((t : ℕ) : ℤ) * d) / (m : ℤ) - a / (m : ℤ) =
          ⌊((t : ℕ) : ℝ) * N * ((c % h).toNat : ℝ) / h +
      ∑ i, (![Int.fract ((a : ℝ) / m), e] : Fin 2 → ℝ) i * (![1, ((t : ℕ) : ℝ)] : Fin 2 → ℝ) i⌋
          + (N : ℤ) * (((t : ℕ) : ℤ) * (c / h)) := by
        rw [floor_div_eq hm, floor_div_eq hm, ← Int.floor_sub_intCast, ← Int.floor_add_intCast]
        congr 1
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
        rw [← Int.self_sub_floor, hcr, he]
        have hcr2 : (c : ℝ) = (c % h : ℤ) + h * (c / h : ℤ) := by exact_mod_cast hcz
        push_cast
        generalize ((c % h : ℤ) : ℝ) = x at *
        generalize ((c / h : ℤ) : ℝ) = y at *
        rw [hcr2]
        field_simp
        ring
      rw [key, Int.add_mul_emod_self_left]

/-! ### The refined index near the cut -/

/-- A signed logarithmic index with relative precision `1 / H`. -/
noncomputable def fl (H : ℕ) (s : ℤ) : ℤ :=
  if s = 0 then 0 else if 0 < s then ⌊2 * H * Real.log |(s : ℝ)|⌋ + 1
  else -(⌊2 * H * Real.log |(s : ℝ)|⌋ + 1)

theorem fl_pos_part {H : ℕ} {s : ℤ} (hs : s ≠ 0) : 0 ≤ ⌊2 * H * Real.log |(s : ℝ)|⌋ := by
  apply Int.floor_nonneg.2
  have : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs
  have := Real.log_nonneg this
  positivity

theorem fl_mono (H : ℕ) : Monotone (fl H) := by
  intro s s' hs
  have hlog : ∀ x y : ℤ, x ≠ 0 → |x| ≤ |y| →
      ⌊2 * H * Real.log |(x : ℝ)|⌋ ≤ ⌊2 * H * Real.log |(y : ℝ)|⌋ := by
    intro x y hx hxy
    have h1 : (0 : ℝ) < |(x : ℝ)| := by positivity
    have h2 : |(x : ℝ)| ≤ |(y : ℝ)| := by exact_mod_cast hxy
    exact Int.floor_mono (by gcongr)
  unfold fl
  rcases lt_trichotomy s 0 with h | h | h <;> rcases lt_trichotomy s' 0 with h' | h' | h'
  · have := hlog s' s h'.ne (by rw [abs_of_neg h, abs_of_neg h']; omega)
    simp only [h.ne, h'.ne, not_lt.2 h.le, not_lt.2 h'.le, ite_false]; omega
  · have := fl_pos_part (H := H) h.ne
    simp only [h.ne, h', not_lt.2 h.le, ite_false, ite_true]; omega
  · have := fl_pos_part (H := H) h.ne
    have := fl_pos_part (H := H) h'.ne'
    simp only [h.ne, h'.ne', not_lt.2 h.le, h', ite_false, ite_true]; omega
  · omega
  · simp [h, h']
  · have := fl_pos_part (H := H) h'.ne'
    simp only [h, h'.ne', h', ite_false, ite_true]; omega
  · omega
  · omega
  · have := hlog s s' h.ne' (by rw [abs_of_pos h, abs_of_pos h']; omega)
    simp only [h.ne', h'.ne', h, h', ite_false, ite_true]; omega

theorem fl_bound {H π : ℕ} {s : ℤ} (hs : |s| ≤ 2 ^ π) : |fl H s| ≤ 2 * H * π + 1 := by
  by_cases h : s = 0
  · subst h; simp [fl]; positivity
  have h0 := fl_pos_part (H := H) h
  have h1 : ⌊2 * H * Real.log |(s : ℝ)|⌋ ≤ 2 * H * π := by
    have h2 : |(s : ℝ)| ≤ 2 ^ π := by exact_mod_cast hs
    have h3 : (0 : ℝ) < |(s : ℝ)| := by positivity
    have h4 : Real.log |(s : ℝ)| ≤ π := by
      calc _ ≤ Real.log (2 ^ π) := by gcongr
        _ = π * Real.log 2 := by rw [Real.log_pow]
        _ ≤ π * 1 := by gcongr; linarith [Real.log_two_lt_d9]
        _ = π := mul_one _
    have h5 : ⌊2 * H * Real.log |(s : ℝ)|⌋ ≤ ⌊((2 * H * π : ℤ) : ℝ)⌋ := by
      apply Int.floor_mono; push_cast; gcongr
    rwa [Int.floor_intCast] at h5
  unfold fl
  rw [ite_eq_right h, abs_le]
  split_ifs <;> constructor <;> omega

theorem fl_eq {H : ℕ} (hH : 0 < H) {s s' : ℤ} (h : fl H s = fl H s') :
    |(s : ℝ) - s'| ≤ |(s : ℝ)| / H := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have main : ∀ s s' : ℤ, s ≠ 0 → s' ≠ 0 →
      ⌊2 * H * Real.log |(s : ℝ)|⌋ = ⌊2 * H * Real.log |(s' : ℝ)|⌋ →
      |(s' : ℝ)| - |(s : ℝ)| ≤ |(s : ℝ)| / H := by
    intro s s' hs hs' h
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
    have p1 : (0 : ℝ) < |(s : ℝ)| := by positivity
    have p2 : (0 : ℝ) < |(s' : ℝ)| := by positivity
    have h2 : Real.log |(s' : ℝ)| - Real.log |(s : ℝ)| ≤ 1 / (2 * H) := by
      rw [le_div_iff₀ (by positivity)]
      have := (abs_lt.1 h1).1
      linarith
    have h3 : |(s' : ℝ)| ≤ |(s : ℝ)| * Real.exp (1 / (2 * H)) := by
      calc |(s' : ℝ)| = Real.exp (Real.log |(s' : ℝ)|) := (Real.exp_log p2).symm
        _ ≤ Real.exp (Real.log |(s : ℝ)| + 1 / (2 * H)) := Real.exp_le_exp.2 (by linarith)
        _ = _ := by rw [Real.exp_add, Real.exp_log p1]
    have h4 : Real.exp (1 / (2 * (H : ℝ))) ≤ 1 + 1 / H := by
      have hx : |1 / (2 * (H : ℝ))| ≤ 1 := by
        rw [abs_of_pos (by positivity), div_le_one (by positivity)]
        have : (1 : ℝ) ≤ H := by exact_mod_cast hH
        linarith
      have := Real.abs_exp_sub_one_le hx
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (H : ℝ)))] at this
      have h5 := (abs_le.1 this).2
      have h6 : 2 * (1 / (2 * (H : ℝ))) = 1 / H := by field_simp
      linarith
    calc _ ≤ |(s : ℝ)| * (1 + 1 / H) - |(s : ℝ)| := by
          have := h3.trans (mul_le_mul_of_nonneg_left h4 p1.le); linarith
      _ = _ := by ring
  have comb : ∀ s s' : ℤ, s ≠ 0 → s' ≠ 0 →
      ⌊2 * H * Real.log |(s : ℝ)|⌋ = ⌊2 * H * Real.log |(s' : ℝ)|⌋ →
      |(|(s : ℝ)| - |(s' : ℝ)|)| ≤ |(s : ℝ)| / H := by
    intro s s' hs hs' h
    have a1 := main s s' hs hs' h
    have a2 := main s' s hs' hs h.symm
    rw [abs_le]
    refine ⟨by linarith, ?_⟩
    rcases le_total |(s : ℝ)| |(s' : ℝ)| with g | g
    · have : 0 ≤ |(s : ℝ)| / H := by positivity
      linarith
    · have : |(s' : ℝ)| / H ≤ |(s : ℝ)| / H := by gcongr
      linarith
  by_cases hs : s = 0
  · by_cases hs' : s' = 0
    · simp [hs, hs']
    · have := fl_pos_part (H := H) hs'
      exfalso
      unfold fl at h
      rw [ite_eq_left hs, ite_eq_right hs'] at h
      split_ifs at h <;> omega
  by_cases hs' : s' = 0
  · have := fl_pos_part (H := H) hs
    exfalso
    unfold fl at h
    rw [ite_eq_left hs', ite_eq_right hs] at h
    split_ifs at h <;> omega
  have p1 := fl_pos_part (H := H) hs
  have p2 := fl_pos_part (H := H) hs'
  unfold fl at h
  rw [ite_eq_right hs, ite_eq_right hs'] at h
  by_cases g : 0 < s <;> by_cases g' : 0 < s'
  · rw [ite_eq_left g, ite_eq_left g'] at h
    have := comb s s' hs hs' (by omega)
    have q1 : (0 : ℝ) < s := by exact_mod_cast g
    have q2 : (0 : ℝ) < s' := by exact_mod_cast g'
    rw [abs_of_pos q1, abs_of_pos q2] at this
    rwa [abs_of_pos q1]
  · rw [ite_eq_left g, ite_eq_right g'] at h; omega
  · rw [ite_eq_right g, ite_eq_left g'] at h; omega
  · rw [ite_eq_right g, ite_eq_right g'] at h
    have := comb s s' hs hs' (by omega)
    have q1 : (s : ℝ) < 0 := by exact_mod_cast (by omega : s < 0)
    have q2 : (s' : ℝ) < 0 := by exact_mod_cast (by omega : s' < 0)
    rw [abs_of_neg q1, abs_of_neg q2] at this
    rw [abs_of_neg q1]
    rw [abs_sub_comm]
    have e : (s' : ℝ) - s = -s - -s' := by ring
    rw [e]; exact this

theorem threshold {f : ℤ → ℤ} (hf : Monotone f) (c lo hi : ℤ) :
    ∃ τ : ℤ, ∀ s, lo ≤ s → s ≤ hi → (c ≤ f s ↔ τ ≤ s) := by
  classical
  by_cases h : ((Icc lo hi).filter fun s => c ≤ f s).Nonempty
  · refine ⟨((Icc lo hi).filter fun s => c ≤ f s).min' h, fun s h1 h2 => ⟨fun h3 => ?_, fun h3 => ?_⟩⟩
    · exact min'_le _ _ (mem_filter.2 ⟨mem_Icc.2 ⟨h1, h2⟩, h3⟩)
    · exact (mem_filter.1 (min'_mem _ h)).2.trans (hf h3)
  · refine ⟨hi + 1, fun s h1 h2 => ⟨fun h3 => ?_, fun h3 => by omega⟩⟩
    exact absurd ⟨s, mem_filter.2 ⟨mem_Icc.2 ⟨h1, h2⟩, h3⟩⟩ h

namespace Lv

variable {V : Lv}

/-- Signed distance from the cut in grid units. -/
def s (V : Lv) (r : ℕ) (n : ℤ) : ℤ := (n / (V.B : ℤ)) % (V.Q r : ℤ) - (V.H * (V.S * V.q ^ r) : ℕ)

theorem s_bounds (h : V.Ok) (r : ℕ) (n : ℤ) :
    -((V.H * (V.S * V.q ^ r) : ℕ) : ℤ) ≤ V.s r n ∧ V.s r n < (V.H * (V.S * V.q ^ r) : ℕ) := by
  have hQ : (0 : ℤ) < V.Q r := by exact_mod_cast Q_pos h r
  have h1 := Int.emod_nonneg (n / (V.B : ℤ)) hQ.ne'
  have h2 := Int.emod_lt_of_pos (n / (V.B : ℤ)) hQ
  have e : (V.Q r : ℤ) = 2 * (V.H * (V.S * V.q ^ r) : ℕ) := by unfold Q; push_cast; ring
  unfold s
  constructor <;> omega

/-- Words of the refined index. -/
theorem refined_words (h : V.Ok) {k κ ζ π : ℕ} (hk : k = 2 ^ κ) (r : ℕ)
    (hπ : V.H * (V.S * V.q ^ r) ≤ 2 ^ π) (hζ : 2 * V.H * π + 1 ≤ 2 ^ ζ) :
    Bd {v : Fin k → ℤ | ∃ a d : ℤ, ∀ t, v t = fl V.H (V.s r (a + ((t : ℕ) : ℤ) * d))}
      (9 * κ + 3 * ζ + 15) := by
  classical
  have hB := h.B
  have hQ := Q_pos h r
  have hBQ : 0 < V.B * V.Q r := by positivity
  have hBQ' : (0 : ℝ) < ((V.B * V.Q r : ℕ) : ℝ) := by exact_mod_cast hBQ
  have hBQz : (0 : ℤ) < ((V.B * V.Q r : ℕ) : ℤ) := by exact_mod_cast hBQ
  set Z := 2 ^ ζ with hZ
  set Q' := V.H * (V.S * V.q ^ r) with hQ'
  have hk1 : 1 ≤ k := by rw [hk]; exact Nat.one_le_two_pow
  have hZ1 : 1 ≤ Z := Nat.one_le_two_pow
  -- code by the word of lifts
  have h0 := floor_words (T := Fin k) (b := 2) (Z := k + 1) (e := 2 * κ + 3)
    (fun _ => 0) (fun t => ![1, ((t : ℕ) : ℝ)]) (by simpa using card_aux1 hk)
  choose τ hτ using fun c : ℤ => threshold (fl_mono V.H) c (-(Q' : ℤ)) Q'
  let X := Fin k × Fin (2 * Z + 1)
  let G : (Fin k → ℤ) → X → Fin 3 → ℝ := fun E x =>
    ![-((V.B * (τ (((x.2 : ℕ) : ℤ) - Z) + V.Q r * E x.1 + Q') : ℤ) : ℝ), 1, ((x.1 : ℕ) : ℝ)]
  have hX : Fintype.card X + 1 ≤ 2 ^ (κ + ζ + 2) := by
    simp only [X, Fintype.card_prod, Fintype.card_fin]
    have : 2 ^ (κ + ζ + 2) = 4 * (k * Z) := by rw [hk, hZ]; ring
    rw [this]
    have : 1 ≤ k * Z := Nat.mul_pos hk1 hZ1
    nlinarith
  have ebits : 9 * κ + 3 * ζ + 15 = (2 * κ + 3) * (2 + 1) + (κ + ζ + 2) * 3 := by ring
  rw [ebits]
  have hred : ∀ n x : ℤ, V.s r (n + ((V.B * V.Q r : ℕ) : ℤ) * x) = V.s r n := by
    intro n x
    unfold s
    have : n + ((V.B * V.Q r : ℕ) : ℤ) * x = n + (V.B : ℤ) * (V.Q r * x) := by push_cast; ring
    rw [this, Int.add_mul_ediv_left _ _ (by positivity), Int.add_mul_emod_self_left]
  refine h0.bind (G := fun E => {v : Fin k → ℤ | ∃ a d : ℤ,
    (∀ t, v t = fl V.H (V.s r (a + ((t : ℕ) : ℤ) * d))) ∧
    ∀ t : Fin k, E t = (a + ((t : ℕ) : ℤ) * d) / ((V.B * V.Q r : ℕ) : ℤ)}) ?_ ?_
  · intro E _
    have hbd : ∀ v ∈ {v : Fin k → ℤ | ∃ a d : ℤ,
        (∀ t, v t = fl V.H (V.s r (a + ((t : ℕ) : ℤ) * d))) ∧
        ∀ t : Fin k, E t = (a + ((t : ℕ) : ℤ) * d) / ((V.B * V.Q r : ℕ) : ℤ)},
        ∀ t, |v t| ≤ Z := by
      rintro v ⟨a, d, hv, -⟩ t
      rw [hv]
      have hb := s_bounds h r (a + ((t : ℕ) : ℤ) * d)
      refine (fl_bound (π := π) ?_).trans (by exact_mod_cast hζ)
      have : ((V.H * (V.S * V.q ^ r) : ℕ) : ℤ) ≤ 2 ^ π := by exact_mod_cast hπ
      rw [abs_le]; omega
    refine (signs_bd (G E) hX).injOn (fun v => Finset.univ.filter
      fun x : X => ((x.2 : ℕ) : ℤ) - Z ≤ v x.1) ?_ ?_
    · rintro v ⟨a, d, hv, hE⟩
      refine ⟨![1, (a : ℝ), (d : ℝ)], ?_⟩
      rintro ⟨t, c⟩
      have hb := s_bounds h r (a + ((t : ℕ) : ℤ) * d)
      simp only [mem_filter, mem_univ, true_and]
      rw [hv, hτ _ _ hb.1 hb.2.le]
      have e1 : V.s r (a + ((t : ℕ) : ℤ) * d) =
          (a + ((t : ℕ) : ℤ) * d) / (V.B : ℤ) - V.Q r * E t - Q' := by
        unfold s
        rw [Int.emod_def, Int.ediv_ediv_of_nonneg (by positivity), hE, hQ']
        push_cast; ring
      rw [e1, show (τ (((c : ℕ) : ℤ) - Z) ≤ (a + ((t : ℕ) : ℤ) * d) / (V.B : ℤ) - V.Q r * E t - Q')
        ↔ (τ (((c : ℕ) : ℤ) - Z) + V.Q r * E t + Q' ≤ (a + ((t : ℕ) : ℤ) * d) / (V.B : ℤ)) by
          constructor <;> intro _ <;> linarith,
        Int.le_ediv_iff_mul_le (by positivity)]
      simp only [G, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [← sub_nonneg, ← Int.cast_nonneg_iff (R := ℝ)]
      push_cast
      constructor <;> intro _ <;> linarith
    · intro v hv v' hv' hvv
      funext t
      have b1 := abs_le.1 (hbd v hv t)
      have b2 := abs_le.1 (hbd v' hv' t)
      have e1 := Finset.ext_iff.1 hvv (t, ⟨(v t + Z).toNat, by omega⟩)
      have e2 := Finset.ext_iff.1 hvv (t, ⟨(v' t + Z).toNat, by omega⟩)
      simp only [mem_filter, mem_univ, true_and] at e1 e2
      apply le_antisymm
      · have := e1.1 (by omega); omega
      · have := e2.2 (by omega); omega
  · rintro v ⟨a, d, hv⟩
    let a' := a % ((V.B * V.Q r : ℕ) : ℤ)
    let d' := d % ((V.B * V.Q r : ℕ) : ℤ)
    have ha0 : 0 ≤ a' := Int.emod_nonneg _ hBQz.ne'
    have hd0 : 0 ≤ d' := Int.emod_nonneg _ hBQz.ne'
    have ha1 : a' < ((V.B * V.Q r : ℕ) : ℤ) := Int.emod_lt_of_pos _ hBQz
    have hd1 : d' < ((V.B * V.Q r : ℕ) : ℤ) := Int.emod_lt_of_pos _ hBQz
    have ha0' : (0 : ℝ) ≤ a' := by exact_mod_cast ha0
    have hd0' : (0 : ℝ) ≤ d' := by exact_mod_cast hd0
    have ha1' : (a' : ℝ) ≤ ((V.B * V.Q r : ℕ) : ℝ) := by exact_mod_cast ha1.le
    have hd1' : (d' : ℝ) ≤ ((V.B * V.Q r : ℕ) : ℝ) := by exact_mod_cast hd1.le
    refine ⟨fun t => (a' + ((t : ℕ) : ℤ) * d') / ((V.B * V.Q r : ℕ) : ℤ),
      ⟨![(a' : ℝ) / ((V.B * V.Q r : ℕ) : ℝ), (d' : ℝ) / ((V.B * V.Q r : ℕ) : ℝ)], ?_, ?_⟩,
      a', d', ?_, fun t => rfl⟩
    · intro t
      have ht : ((t : ℕ) : ℝ) ≤ k := by exact_mod_cast t.2.le
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      rw [abs_of_nonneg (by positivity)]
      have e1 : (a' : ℝ) / ((V.B * V.Q r : ℕ) : ℝ) ≤ 1 := by rw [div_le_one hBQ']; exact ha1'
      have e2 : (d' : ℝ) / ((V.B * V.Q r : ℕ) : ℝ) ≤ 1 := by rw [div_le_one hBQ']; exact hd1'
      calc _ ≤ (1 : ℝ) + 1 * k := by gcongr
        _ = _ := by push_cast; ring
    · intro t
      beta_reduce
      rw [floor_div_eq hBQ]
      congr 1
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; field_simp; ring
    · intro t
      rw [hv]
      have e : a + ((t : ℕ) : ℤ) * d = (a' + ((t : ℕ) : ℤ) * d') + ((V.B * V.Q r : ℕ) : ℤ) *
          (a / ((V.B * V.Q r : ℕ) : ℤ) + ((t : ℕ) : ℤ) * (d / ((V.B * V.Q r : ℕ) : ℤ))) := by
        have e1 : a = a' + ((V.B * V.Q r : ℕ) : ℤ) * (a / ((V.B * V.Q r : ℕ) : ℤ)) :=
          (Int.emod_add_mul_ediv a _).symm
        have e2 : d = d' + ((V.B * V.Q r : ℕ) : ℤ) * (d / ((V.B * V.Q r : ℕ) : ℤ)) :=
          (Int.emod_add_mul_ediv d _).symm
        generalize a / ((V.B * V.Q r : ℕ) : ℤ) = x at *
        generalize d / ((V.B * V.Q r : ℕ) : ℤ) = y at *
        rw [e1, e2]; ring
      rw [e, hred]

end Lv

end Erdos187Cohen
