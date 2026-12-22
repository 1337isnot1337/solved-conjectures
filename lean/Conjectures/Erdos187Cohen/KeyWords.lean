import Conjectures.Erdos187Cohen.Words

/-!
# Words of keys along progressions with short returns
-/

namespace Erdos187Cohen

open Finset

namespace Lv

variable {V : Lv}

/-- The centered coordinate in terms of the signed distance from the cut. -/
noncomputable def yOf (V : Lv) (r : ℕ) (s : ℤ) : ℝ :=
  (s : ℝ) / V.Q r + 1 / 2 - if 0 ≤ s then 1 else 0

theorem z_eq (V : Lv) (r : ℕ) (n : ℤ) :
    V.z r n = n / (V.B : ℤ) / ((V.S * V.q ^ r : ℕ) : ℤ) := by
  unfold z; rw [Int.ediv_ediv_of_nonneg (by positivity)]; push_cast; rfl

theorem y_eq_s (h : V.Ok) (r : ℕ) (n : ℤ) : V.y r n = V.yOf r (V.s r n) := by
  have hS := h.S; have hq := h.q; have hH := h.H
  have hm : 0 < V.S * V.q ^ r := by positivity
  have hQ0 := Q_pos h r
  have hQz : (0 : ℤ) < V.Q r := by exact_mod_cast hQ0
  have hQr : (V.Q r : ℝ) ≠ 0 := by positivity
  have hQe : V.Q r = 2 * (V.H * (V.S * V.q ^ r)) := by unfold Q; ring
  have hb := s_bounds h r n
  set Q' := V.H * (V.S * V.q ^ r) with hQ'
  set N := n / (V.B : ℤ) with hN
  have hs : V.s r n = N % (V.Q r : ℤ) - Q' := rfl
  have e1 : V.wind r n = (N + Q') / (V.Q r : ℤ) := by
    unfold wind
    rw [z_eq, ← hN, ← Int.add_mul_ediv_right _ _ (by positivity),
      Int.ediv_ediv_of_nonneg (by positivity)]
    congr 1
    unfold Q; push_cast; ring
  have e2 : N = V.Q r * (N / (V.Q r : ℤ)) + (V.s r n + Q') := by
    rw [hs]; have := Int.mul_ediv_add_emod N (V.Q r : ℤ); linarith
  set E := N / (V.Q r : ℤ) with hE
  have hQe' : (V.Q r : ℤ) = 2 * Q' := by exact_mod_cast hQe
  have e3 : V.wind r n = E + if 0 ≤ V.s r n then 1 else 0 := by
    rw [e1, Int.ediv_eq_iff_of_pos hQz]
    split_ifs with h0
    · constructor <;> nlinarith
    · push Not at h0
      constructor <;> nlinarith
  have hQeR : (V.Q r : ℝ) = 2 * Q' := by exact_mod_cast hQe
  have e2R : (N : ℝ) = V.Q r * E + (V.s r n + Q') := by exact_mod_cast e2
  have hh : (Q' : ℝ) / V.Q r = 1 / 2 := by
    rw [hQeR] at hQr ⊢
    have : (Q' : ℝ) ≠ 0 := by rintro h; rw [h] at hQr; simp at hQr
    field_simp
  unfold y yOf
  rw [← hN, e3, e2R, add_div, add_div, hh, mul_div_cancel_left₀ _ hQr]
  push_cast
  split_ifs <;> ring

theorem abs_y_le (h : V.Ok) (r : ℕ) (n : ℤ) : |V.y r n| ≤ 1 / 2 := by
  rw [y_eq_s h]
  have hb := s_bounds h r n
  have hQ0 := Q_pos h r
  have hQe : V.Q r = 2 * (V.H * (V.S * V.q ^ r)) := by unfold Q; ring
  set Q' := V.H * (V.S * V.q ^ r)
  have hQeR : (V.Q r : ℝ) = 2 * Q' := by exact_mod_cast hQe
  have hQr : (0 : ℝ) < V.Q r := by exact_mod_cast hQ0
  have b1 : -(Q' : ℝ) ≤ V.s r n := by exact_mod_cast hb.1
  have b2 : (V.s r n : ℝ) ≤ Q' := by exact_mod_cast hb.2.le
  have c1 : -(1 / 2 : ℝ) ≤ V.s r n / V.Q r := by rw [le_div_iff₀ hQr]; linarith
  have c2 : (V.s r n : ℝ) / V.Q r ≤ 1 / 2 := by rw [div_le_iff₀ hQr]; linarith
  unfold yOf
  rw [abs_le]
  split_ifs with h0
  · have : (0 : ℝ) ≤ V.s r n / V.Q r := by
      have : (0 : ℝ) ≤ V.s r n := by exact_mod_cast h0
      positivity
    constructor <;> linarith
  · have : (V.s r n : ℝ) / V.Q r ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hQr.le
      exact_mod_cast (not_le.1 h0).le
    constructor <;> linarith

/-- The step is close to an integral multiple of the length of circle `r`. -/
def SlowR (V : Lv) (r : ℕ) (d : ℤ) : Prop :=
  ∃ l : ℤ, |(d : ℝ) / (V.B * V.Q r) - l| ≤ 1 / (2 * V.H)

/-- A return of an index modulo a multiple of its gap makes the step slow. -/
theorem slow_of_return (h : V.Ok) {r : ℕ} {M : ℕ} (a d : ℤ) {t₀ g : ℕ} (hg : 0 < g)
    (hM : g ∣ M) (hret : V.z r (a + ((t₀ + g : ℕ) : ℤ) * d) % (M * (2 * V.H) : ℕ) =
      V.z r (a + (t₀ : ℤ) * d) % (M * (2 * V.H) : ℕ)) : V.SlowR r d := by
  obtain ⟨M', rfl⟩ := hM
  obtain ⟨c, hc⟩ := Int.ModEq.dvd hret.symm
  refine ⟨M' * c, ?_⟩
  have hB := h.B; have hS := h.S; have hq := h.q; have hH := h.H
  have hm : 0 < V.B * (V.S * V.q ^ r) := by positivity
  set m := V.B * (V.S * V.q ^ r) with hm'
  obtain ⟨g1, g2⟩ := ediv_real hm (a + ((t₀ + g : ℕ) : ℤ) * d)
  obtain ⟨g3, g4⟩ := ediv_real hm (a + (t₀ : ℤ) * d)
  have hc' : (((a + ((t₀ + g : ℕ) : ℤ) * d) / (m : ℤ) : ℤ) : ℝ) -
        (((a + (t₀ : ℤ) * d) / (m : ℤ) : ℤ) : ℝ) = (g * M' * (2 * V.H)) * c := by exact_mod_cast hc
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hHR : (0 : ℝ) < V.H := by exact_mod_cast hH
  have hBQ : (V.B * V.Q r : ℝ) = m * (2 * V.H) := by rw [hm']; unfold Q; push_cast; ring
  push_cast at g1 g2 g3 g4 hc'
  have e2 : |g * (d : ℝ) - (g * M' * (2 * V.H)) * (c : ℝ) * m| < m := by
    rw [← hc', abs_lt]; constructor <;> nlinarith
  have e3 : g * (d : ℝ) - (g * M' * (2 * V.H)) * c * m =
      ((d : ℝ) / (V.B * V.Q r) - ((M' * c : ℤ) : ℝ)) * (g * (m * (2 * V.H))) := by
    rw [hBQ]; push_cast; field_simp
  rw [e3, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < g * (m * (2 * V.H)))] at e2
  rw [le_div_iff₀ (by positivity)]
  set A := |(d : ℝ) / (V.B * V.Q r) - ((M' * c : ℤ) : ℝ)|
  have hA : 0 ≤ A := abs_nonneg _
  have e4 : A * (g * (2 * V.H)) < 1 := by
    have : A * (g * (2 * V.H)) * m < 1 * m := by linarith
    exact lt_of_mul_lt_mul_right this hmR.le
  have e5 : A * (1 * (2 * V.H)) ≤ A * (g * (2 * V.H)) := by gcongr
  linarith

/-- The carry in the rounded progression. -/
def carry (V : Lv) (a d : ℤ) (t : ℕ) : ℤ :=
  (a % (V.B : ℤ) + (t : ℤ) * (d % (V.B : ℤ))) / (V.B : ℤ)

theorem round_eq (h : V.Ok) (a d : ℤ) (t : ℕ) :
    (a + (t : ℤ) * d) / (V.B : ℤ) = a / (V.B : ℤ) + t * (d / (V.B : ℤ)) + V.carry a d t := by
  have hB : (0 : ℤ) < V.B := by exact_mod_cast h.B
  unfold carry
  have e1 := Int.emod_add_mul_ediv a (V.B : ℤ)
  have e2 := Int.emod_add_mul_ediv d (V.B : ℤ)
  have e : a + (t : ℤ) * d = (a % (V.B : ℤ) + (t : ℤ) * (d % (V.B : ℤ))) +
      (V.B : ℤ) * (a / (V.B : ℤ) + t * (d / (V.B : ℤ))) := by
    generalize a / (V.B : ℤ) = x at *
    generalize d / (V.B : ℤ) = y at *
    generalize a % (V.B : ℤ) = x' at *
    generalize d % (V.B : ℤ) = y' at *
    rw [← e1, ← e2]; ring
  rw [e, Int.add_mul_ediv_left _ _ hB.ne']; ring

/-- On a slow progression with a return of the refined index, a coordinate is affine in the
index and the carry, or it stays near the cut and moves by a bounded number of grid steps. -/
theorem coord_cases (h : V.Ok) (a d : ℤ) {k : ℕ} (hk : 8 * k ≤ V.H) {r : ℕ} (hQ16 : 16 ≤ V.Q r)
    (hsl : V.SlowR r d) {t₀ g : ℕ} (hg : 0 < g) (hgk : t₀ + g < k)
    (hret : fl V.H (V.s r (a + ((t₀ + g : ℕ) : ℤ) * d)) = fl V.H (V.s r (a + (t₀ : ℤ) * d))) :
    (∃ α β : ℝ, ∀ t < k, V.y r (a + (t : ℤ) * d) = α + β * t + V.carry a d t / V.Q r) ∨
    (∃ p : Fin 2 → ℝ, ∀ t < k, |p 0 + p 1 * t| ≤ ((2 * k + 1 : ℕ) : ℝ) ∧
      V.s r (a + (t : ℤ) * d) = ⌊p 0 + p 1 * t⌋) := by
  obtain ⟨l, hl⟩ := hsl
  have hBpos : (0 : ℝ) < V.B := by exact_mod_cast h.B
  have hQpos : (0 : ℝ) < V.Q r := by exact_mod_cast Q_pos h r
  have hQ16' : (16 : ℝ) ≤ V.Q r := by exact_mod_cast hQ16
  have hH : (0 : ℝ) < V.H := by exact_mod_cast h.H
  have hkH : 8 * (k : ℝ) ≤ V.H := by exact_mod_cast hk
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  set v := (d : ℝ) / (V.B * V.Q r) - l with hv
  set X0 := (a : ℝ) / (V.B * V.Q r) with hX0
  let E : ℕ → ℤ := fun t => V.wind r (a + (t : ℤ) * d) - t * l
  have hw : ∀ t : ℕ, V.w r (a + (t : ℤ) * d) = X0 + t * v - E t := by
    intro t; simp only [E, hX0, hv]; unfold w; push_cast; field_simp; ring
  have hy : ∀ t : ℕ, V.y r (a + (t : ℤ) * d) =
      X0 + t * v - E t - V.del (a + (t : ℤ) * d) / V.Q r := by
    intro t; rw [y_eq h, hw]
  have hinv : 1 / (V.Q r : ℝ) ≤ 1 / 16 := by gcongr
  have hdel : ∀ n : ℤ, 0 ≤ V.del n / V.Q r ∧ V.del n / V.Q r < 1 / V.Q r := by
    intro n
    have := del_nonneg h n
    exact ⟨by positivity, by gcongr; exact del_lt_one h n⟩
  have hkv : k * |v| ≤ 1 / 16 := by
    calc _ ≤ (k : ℝ) * (1 / (2 * V.H)) := by gcongr
      _ ≤ 1 / 16 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have htv : ∀ t t' : ℕ, t < k → t' < k → |((t : ℝ) - t') * v| ≤ k * |v| := by
    intro t t' ht ht'
    rw [abs_mul]; gcongr
    have : (t : ℝ) ≤ k := by exact_mod_cast ht.le
    have : (t' : ℝ) ≤ k := by exact_mod_cast ht'.le
    have : (0 : ℝ) ≤ t := by positivity
    have : (0 : ℝ) ≤ t' := by positivity
    rw [abs_le]; constructor <;> linarith
  by_cases hE : ∀ t < k, E t = E 0
  · left
    refine ⟨X0 - E 0 - ((a % (V.B : ℤ) : ℤ) : ℝ) / (V.B * V.Q r),
      v - ((d % (V.B : ℤ) : ℤ) : ℝ) / (V.B * V.Q r), fun t ht => ?_⟩
    rw [hy, hE t ht]
    have : V.del (a + (t : ℤ) * d) = (((a % (V.B : ℤ) : ℤ) : ℝ) + t * ((d % (V.B : ℤ) : ℤ) : ℝ))
        / V.B - V.carry a d t := by
      unfold del
      rw [round_eq h]
      have e1 : (a : ℝ) = (a % (V.B : ℤ) : ℤ) + V.B * (a / (V.B : ℤ) : ℤ) := by
        exact_mod_cast (Int.emod_add_mul_ediv a (V.B : ℤ)).symm
      have e2 : (d : ℝ) = (d % (V.B : ℤ) : ℤ) + V.B * (d / (V.B : ℤ) : ℤ) := by
        exact_mod_cast (Int.emod_add_mul_ediv d (V.B : ℤ)).symm
      push_cast
      generalize ((a % (V.B : ℤ) : ℤ) : ℝ) = x' at *
      generalize ((d % (V.B : ℤ) : ℤ) : ℝ) = y' at *
      generalize ((a / (V.B : ℤ) : ℤ) : ℝ) = x at *
      generalize ((d / (V.B : ℤ) : ℤ) : ℝ) = y at *
      rw [e1, e2]; field_simp; ring
    rw [this]; field_simp; ring
  · right
    push Not at hE
    obtain ⟨t1, ht1, hne⟩ := hE
    -- two indices with different lifts
    obtain ⟨u, u', hu, hu', hlt⟩ : ∃ u u' : ℕ, u < k ∧ u' < k ∧ E u < E u' := by
      rcases lt_or_gt_of_ne hne with g | g
      · exact ⟨t1, 0, ht1, by omega, g⟩
      · exact ⟨0, t1, by omega, ht1, g⟩
    have yb := fun t : ℕ => abs_le.1 (abs_y_le h r (a + (t : ℤ) * d))
    have hcut : ∀ t < k, |X0 + t * v - (E u + 1 / 2)| ≤ k * |v| + 1 / V.Q r := by
      intro t ht
      have a1 := yb u
      have a2 := yb u'
      rw [hy] at a1 a2
      have b1 := hdel (a + (u : ℤ) * d)
      have b2 := hdel (a + (u' : ℤ) * d)
      have c1 := abs_le.1 (htv t u ht hu)
      have c2 := abs_le.1 (htv t u' ht hu')
      have hlt' : (E u : ℝ) + 1 ≤ E u' := by exact_mod_cast hlt
      rw [abs_le]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2, c1.1, c1.2,
        c2.1, c2.2]
    have hs : ∀ t < k, (V.s r (a + (t : ℤ) * d) : ℝ) =
        V.Q r * (X0 + t * v - (E u + 1 / 2)) - V.del (a + (t : ℤ) * d) := by
      intro t ht
      set n := a + (t : ℤ) * d
      have e1 := y_eq_s h r n
      rw [hy] at e1
      unfold yOf at e1
      have b := hdel n
      have hb := s_bounds h r n
      have hQe : V.Q r = 2 * (V.H * (V.S * V.q ^ r)) := by unfold Q; ring
      set Q' := V.H * (V.S * V.q ^ r)
      have hQeR : (V.Q r : ℝ) = 2 * Q' := by exact_mod_cast hQe
      have b1 : -(Q' : ℝ) ≤ V.s r n := by exact_mod_cast hb.1
      have b2 : (V.s r n : ℝ) ≤ Q' := by exact_mod_cast hb.2.le
      have c1 : -(1 / 2 : ℝ) ≤ V.s r n / V.Q r := by rw [le_div_iff₀ hQpos]; linarith
      have c2 : (V.s r n : ℝ) / V.Q r ≤ 1 / 2 := by rw [div_le_iff₀ hQpos]; linarith
      have c := abs_le.1 (hcut t ht)
      have key := int_zero (x := (V.s r n : ℝ) / V.Q r -
        (X0 + t * v - (E u + 1 / 2) - V.del n / V.Q r))
        (E u - E t + if 0 ≤ V.s r n then 1 else 0) (by
          push_cast
          linarith) (by
          rw [abs_lt]; constructor <;> linarith [c.1, c.2, b.1, b.2])
      have key' : (V.s r n : ℝ) / V.Q r = (X0 + t * v - (E u + 1 / 2) - V.del n / V.Q r) := by
        linarith
      rw [div_eq_iff hQpos.ne'] at key'
      rw [key']; field_simp
    -- the speed is at most two grid steps
    have hspeed : V.Q r * |v| ≤ 2 := by
      have h1 := fl_eq h.H hret.symm
      have s0 := hs t₀ (by omega)
      have s1 := hs (t₀ + g) hgk
      have d0 := del_nonneg h (a + (t₀ : ℤ) * d)
      have d0' := del_lt_one h (a + (t₀ : ℤ) * d)
      have d1 := del_nonneg h (a + ((t₀ + g : ℕ) : ℤ) * d)
      have d1' := del_lt_one h (a + ((t₀ + g : ℕ) : ℤ) * d)
      have c := hcut t₀ (by omega)
      have hsb : |(V.s r (a + (t₀ : ℤ) * d) : ℝ)| ≤ V.Q r * (k * |v|) + 2 := by
        rw [s0]
        calc _ ≤ |V.Q r * (X0 + t₀ * v - (E u + 1 / 2))| + |V.del (a + (t₀ : ℤ) * d)| :=
              abs_sub_le_add _ _
          _ ≤ V.Q r * (k * |v| + 1 / V.Q r) + 1 := by
              apply add_le_add
              · rw [abs_mul, abs_of_pos hQpos]; gcongr
              · rw [abs_of_nonneg d0]; exact d0'.le
          _ = _ := by field_simp; ring
      have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
      have e1 : V.Q r * (g * v) = (V.s r (a + ((t₀ + g : ℕ) : ℤ) * d) : ℝ) -
          V.s r (a + (t₀ : ℤ) * d) + (V.del (a + ((t₀ + g : ℕ) : ℤ) * d) -
          V.del (a + (t₀ : ℤ) * d)) := by
        rw [s0, s1]; push_cast; ring
      have e2 : |V.Q r * (g * v)| ≤ |(V.s r (a + (t₀ : ℤ) * d) : ℝ)| / V.H + 1 := by
        rw [e1]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_sub_comm]; exact h1
        · rw [abs_le]; constructor <;> linarith
      have e3 : V.Q r * |v| ≤ |V.Q r * (g * v)| := by
        rw [abs_mul, abs_mul, abs_of_pos hQpos, abs_of_nonneg (by linarith : (0 : ℝ) ≤ g)]
        gcongr
        exact le_mul_of_one_le_left (abs_nonneg _) hg'
      have e4 : |(V.s r (a + (t₀ : ℤ) * d) : ℝ)| / V.H ≤ V.Q r * |v| / 8 + 1 / 4 := by
        rw [div_le_iff₀ hH]
        refine hsb.trans ?_
        have : (0 : ℝ) ≤ V.Q r * |v| := by positivity
        have e5 : V.Q r * |v| * (8 * k) ≤ V.Q r * |v| * V.H := by gcongr
        nlinarith
      have : (0 : ℝ) ≤ V.Q r * |v| := by positivity
      linarith
    refine ⟨![V.Q r * (X0 - (E u + 1 / 2)), V.Q r * v], fun t ht => ⟨?_, ?_⟩⟩
    · have e : (![V.Q r * (X0 - (E u + 1 / 2)), V.Q r * v] : Fin 2 → ℝ) 0 +
          (![V.Q r * (X0 - (E u + 1 / 2)), V.Q r * v] : Fin 2 → ℝ) 1 * t =
          V.Q r * (X0 + t * v - (E u + 1 / 2)) := by simp; ring
      rw [e, abs_mul, abs_of_pos hQpos]
      calc _ ≤ (V.Q r : ℝ) * (k * |v| + 1 / V.Q r) := by gcongr; exact hcut t ht
        _ = k * (V.Q r * |v|) + 1 := by field_simp
        _ ≤ k * 2 + 1 := by gcongr
        _ = _ := by push_cast; ring
    · have e : (![V.Q r * (X0 - (E u + 1 / 2)), V.Q r * v] : Fin 2 → ℝ) 0 +
          (![V.Q r * (X0 - (E u + 1 / 2)), V.Q r * v] : Fin 2 → ℝ) 1 * t =
          V.Q r * (X0 + t * v - (E u + 1 / 2)) := by simp; ring
      rw [e]
      symm
      rw [Int.floor_eq_iff, hs t ht]
      have d0 := del_nonneg h (a + (t : ℤ) * d)
      have d0' := del_lt_one h (a + (t : ℤ) * d)
      constructor <;> linarith

theorem norm_card {k κ q D β δ : ℕ} (hk : k = 2 ^ κ) (hβ : q ≤ 2 ^ β) (hδ : D ≤ 2 ^ δ) :
    k * (2 * (q ^ 2 * D) + 3) + 1 ≤ 2 ^ (κ + 2 * β + δ + 3) := by
  have h1 : 1 ≤ k := by rw [hk]; exact Nat.one_le_two_pow
  have h2 : q ^ 2 * D ≤ 2 ^ (2 * β + δ) := by
    calc _ ≤ (2 ^ β) ^ 2 * 2 ^ δ := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have h3 : 1 ≤ 2 ^ (2 * β + δ) := Nat.one_le_two_pow
  have e : 2 ^ (κ + 2 * β + δ + 3) = 8 * (k * 2 ^ (2 * β + δ)) := by rw [hk]; ring
  rw [e]
  have h4 : k * (2 * (q ^ 2 * D) + 3) + 1 ≤ k * (2 * 2 ^ (2 * β + δ) + 3) + 1 := by gcongr
  nlinarith

/-- Words of boxes. -/
theorem box_words (h : V.Ok) {k κ ν : ℕ} (hk : k = 2 ^ κ) (hν : 2 * V.H ≤ 2 ^ ν) :
    Bd {w : ℕ → Fin k → ℤ | ∃ a d : ℤ, w = fun r (t : Fin k) => V.box (a + ((t : ℕ) : ℤ) * d) r}
      (V.D * ((2 * κ + ν + 3) * 3)) := by
  classical
  have h1 := Bd.pi (Icc 1 V.D) (fun r => {v : Fin k → ℤ | ∃ a d : ℤ, ∀ t, v t =
      (a + ((t : ℕ) : ℤ) * d) / ((V.B * (V.S * V.q ^ r) : ℕ) : ℤ) % ((2 * V.H : ℕ) : ℤ)})
    (fun _ => (2 * κ + ν + 3) * 3) (fun _ => 0) (by
      intro r _
      have := h.B; have := h.S; have := h.q; have := h.H
      exact quot_words hk (by positivity) (by positivity) hν)
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at h1
  refine h1.mono ?_ le_rfl
  rintro w ⟨a, d, rfl⟩
  refine ⟨fun r hr => ⟨a, d, fun t => ?_⟩, fun r hr => ?_⟩
  · simp only [box, hr, ite_true]; rfl
  · funext t; simp only [box, hr, ite_false]; rfl

/-- The progressions for which the key words have a short description. -/
def Short (V : Lv) (a d : ℤ) (k : ℕ) : Prop :=
  (∀ r ∈ Icc 1 V.D, V.SlowR r d) ∧ ∃ t₀ g : ℕ, 0 < g ∧ t₀ + g < k ∧ ∀ r ∈ Icc 1 V.D,
    fl V.H (V.s r (a + ((t₀ + g : ℕ) : ℤ) * d)) = fl V.H (V.s r (a + (t₀ : ℤ) * d))

/-- Words of keys on progressions with a short return. -/
theorem short_keys (h : V.Ok) {k κ ν β δ : ℕ} (hk : k = 2 ^ κ) (hkH : 8 * k ≤ V.H)
    (hν : 2 * V.H ≤ 2 ^ ν) (hβ : V.q ≤ 2 ^ β) (hδ : V.D ≤ 2 ^ δ) (hq : 4 ≤ V.q) :
    Bd {w : Fin k → (ℕ → ℤ) × ℤ | ∃ a d : ℤ, V.Short a d k ∧ w = V.kw a d k}
      ((((2 * κ + 3) * 3 + V.D) + (V.D * ((2 * κ + 4) * 3) + V.D * ((2 * κ + ν + 3) * 3))) +
        (κ + 2 * β + δ + 3) * 7) := by
  classical
  have hqR : (0 : ℝ) < V.q := by have := h.q; positivity
  have c1 := floor_words (T := Fin k) (b := 2) (Z := k + 1) (e := 2 * κ + 3)
    (fun _ => 0) (fun t => ![1, ((t : ℕ) : ℝ)]) (by simpa using card_aux1 hk)
  have c2 : Bd {χ : Finset ℕ | χ ∈ (Icc 1 V.D).powerset} V.D :=
    Bd.of_finset _ (by rw [card_powerset, Nat.card_Icc]; simp)
  have c3' := floor_words (T := Fin k) (b := 2) (Z := 2 * k + 1) (e := 2 * κ + 4)
    (fun _ => 0) (fun t => ![1, ((t : ℕ) : ℝ)]) (by
      have h1 : 1 ≤ k := by rw [hk]; exact Nat.one_le_two_pow
      have e : 2 ^ (2 * κ + 4) = 16 * (k * k) := by rw [hk]; ring
      rw [Fintype.card_fin, e]; nlinarith)
  have c3 := Bd.pi (Icc 1 V.D) (fun _ => {w : Fin k → ℤ | ∃ p : Fin 2 → ℝ,
      (∀ t : Fin k, |∑ i, p i * (![1, ((t : ℕ) : ℝ)] : Fin 2 → ℝ) i| ≤ ((2 * k + 1 : ℕ) : ℝ)) ∧
      ∀ t : Fin k, w t = ⌊0 + ∑ i, p i * (![1, ((t : ℕ) : ℝ)] : Fin 2 → ℝ) i⌋})
    (fun _ => (2 * κ + 4) * 3) (fun _ => 0) (fun _ _ => c3')
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at c3
  have c4 := box_words h hk hν
  let g : (Fin k → ℤ) → Fin k → Fin 6 → ℝ := fun f t =>
    ![1, ((t : ℕ) : ℝ), (f t : ℝ), ((t : ℕ) : ℝ) ^ 2, ((t : ℕ) : ℝ) * f t, (f t : ℝ) ^ 2]
  let κf : Finset ℕ → (ℕ → Fin k → ℤ) → Fin k → ℝ := fun χ ς t =>
    (V.q : ℝ) ^ 2 * ∑ r ∈ (Icc 1 V.D).filter (· ∈ χ), V.yOf r (ς r t) ^ 2
  refine ((c1.prod c2).prod (c3.prod c4)).bind (G := fun p =>
    {w : Fin k → (ℕ → ℤ) × ℤ | ∃ u ∈ {u : Fin k → ℤ | ∃ q : Fin 6 → ℝ,
      (∀ t, |∑ i, q i * g p.1.1 t i| ≤ ((V.q ^ 2 * V.D : ℕ) : ℝ)) ∧
      ∀ t, u t = ⌊κf p.1.2 p.2.1 t + ∑ i, q i * g p.1.1 t i⌋},
      w = fun t => (fun r => p.2.2 r t, u t)}) ?_ ?_
  · rintro p -
    exact (floor_words (T := Fin k) (κf p.1.2 p.2.1) (g p.1.1)
      (by simpa using norm_card hk hβ hδ)).code _ (fun w hw => hw)
  · rintro w ⟨a, d, ⟨hsl, t₀, gp, hg, hgk, hret⟩, rfl⟩
    have hQ16 : ∀ r ∈ Icc 1 V.D, 16 ≤ V.Q r := by
      intro r hr
      have h1 := Q_ge h hr
      have h2 : V.D * V.q ^ 2 ≤ V.Q r := by exact_mod_cast h1
      have := h.D
      calc 16 = 1 * 4 ^ 2 := by norm_num
        _ ≤ V.D * V.q ^ 2 := by gcongr; omega
        _ ≤ _ := h2
    have cases := fun r (hr : r ∈ Icc 1 V.D) =>
      coord_cases h a d hkH (hQ16 r hr) (hsl r hr) hg hgk (hret r hr)
    let P : ℕ → Prop := fun r => ∃ α β : ℝ, ∀ t < k,
      V.y r (a + (t : ℤ) * d) = α + β * t + V.carry a d t / V.Q r
    let χ := (Icc 1 V.D).filter fun r => ¬ P r
    let ς : ℕ → Fin k → ℤ := fun r t => if r ∈ χ then V.s r (a + ((t : ℕ) : ℤ) * d) else 0
    have hP : ∀ r, ∃ α β : ℝ, P r → ∀ t < k,
        V.y r (a + (t : ℤ) * d) = α + β * t + V.carry a d t / V.Q r := by
      intro r
      by_cases hr : P r
      · obtain ⟨α, β, hr⟩ := hr; exact ⟨α, β, fun _ => hr⟩
      · exact ⟨0, 0, fun h => absurd h hr⟩
    choose α β hαβ using hP
    have hcarry : (fun t : Fin k => V.carry a d t) ∈ {w : Fin k → ℤ | ∃ p : Fin 2 → ℝ,
        (∀ t : Fin k, |∑ i, p i * (![1, ((t : ℕ) : ℝ)] : Fin 2 → ℝ) i| ≤ ((k + 1 : ℕ) : ℝ)) ∧
        ∀ t : Fin k, w t = ⌊0 + ∑ i, p i * (![1, ((t : ℕ) : ℝ)] : Fin 2 → ℝ) i⌋} := by
      have hB : (0 : ℤ) < V.B := by exact_mod_cast h.B
      have hB' : (0 : ℝ) < V.B := by exact_mod_cast h.B
      have a0 : (0 : ℝ) ≤ (a % (V.B : ℤ) : ℤ) := by exact_mod_cast Int.emod_nonneg _ hB.ne'
      have a1 : ((a % (V.B : ℤ) : ℤ) : ℝ) ≤ V.B := by
        exact_mod_cast (Int.emod_lt_of_pos a hB).le
      have d0 : (0 : ℝ) ≤ (d % (V.B : ℤ) : ℤ) := by exact_mod_cast Int.emod_nonneg _ hB.ne'
      have d1 : ((d % (V.B : ℤ) : ℤ) : ℝ) ≤ V.B := by
        exact_mod_cast (Int.emod_lt_of_pos d hB).le
      refine ⟨![((a % (V.B : ℤ) : ℤ) : ℝ) / V.B, ((d % (V.B : ℤ) : ℤ) : ℝ) / V.B], ?_, ?_⟩
      · intro t
        have ht : ((t : ℕ) : ℝ) ≤ k := by exact_mod_cast t.2.le
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
        rw [abs_of_nonneg (by positivity)]
        have e1 : ((a % (V.B : ℤ) : ℤ) : ℝ) / V.B ≤ 1 := by rw [div_le_one hB']; exact a1
        have e2 : ((d % (V.B : ℤ) : ℤ) : ℝ) / V.B ≤ 1 := by rw [div_le_one hB']; exact d1
        calc _ ≤ (1 : ℝ) + 1 * k := by gcongr
          _ = _ := by push_cast; ring
      · intro t
        unfold carry
        beta_reduce
        rw [floor_div_eq h.B]
        congr 1
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; field_simp; ring
    refine ⟨((fun t => V.carry a d t, χ), (ς, fun r t => V.box (a + ((t : ℕ) : ℤ) * d) r)),
      ⟨⟨hcarry, ?_⟩, ?_, a, d, rfl⟩, ?_⟩
    · exact (mem_powerset.2 (filter_subset _ _) : χ ∈ (Icc 1 V.D).powerset)
    · refine ⟨fun r hr => ?_, fun r hr => ?_⟩
      · by_cases hrχ : r ∈ χ
        · have hnP : ¬ P r := (mem_filter.1 hrχ).2
          rcases cases r hr with g | ⟨p, hp⟩
          · exact absurd g hnP
          · refine ⟨p, fun t => ?_, fun t => ?_⟩
            · simpa using (hp t t.2).1
            · simp only [ς, hrχ, ite_true]
              simpa using (hp t t.2).2
        · refine ⟨![0, 0], fun t => ?_, fun t => ?_⟩
          · simp; positivity
          · simp [ς, hrχ]
      · have : r ∉ χ := fun h => hr (mem_filter.1 h).1
        funext t; simp [ς, this]
    · -- the norm word
      let I1 := (Icc 1 V.D).filter (· ∈ χ)
      let I2 := (Icc 1 V.D).filter (· ∉ χ)
      let q6 : Fin 6 → ℝ := ![(V.q : ℝ) ^ 2 * ∑ r ∈ I2, α r ^ 2,
        (V.q : ℝ) ^ 2 * ∑ r ∈ I2, 2 * α r * β r, (V.q : ℝ) ^ 2 * ∑ r ∈ I2, 2 * α r / V.Q r,
        (V.q : ℝ) ^ 2 * ∑ r ∈ I2, β r ^ 2, (V.q : ℝ) ^ 2 * ∑ r ∈ I2, 2 * β r / V.Q r,
        (V.q : ℝ) ^ 2 * ∑ r ∈ I2, 1 / (V.Q r : ℝ) ^ 2]
      have hsum : ∀ t : Fin k, ∑ i, q6 i * g (fun t => V.carry a d t) t i =
          (V.q : ℝ) ^ 2 * ∑ r ∈ I2, V.y r (a + ((t : ℕ) : ℤ) * d) ^ 2 := by
        intro t
        have : ∀ r ∈ I2, V.y r (a + ((t : ℕ) : ℤ) * d) ^ 2 =
            α r ^ 2 * 1 + 2 * α r * β r * (t : ℕ) + 2 * α r / V.Q r * V.carry a d t +
            β r ^ 2 * ((t : ℕ) : ℝ) ^ 2 + 2 * β r / V.Q r * ((t : ℕ) * V.carry a d t) +
            1 / (V.Q r : ℝ) ^ 2 * (V.carry a d t : ℝ) ^ 2 := by
          intro r hr
          obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
          have hPr : P r := by
            by_contra hn; exact hr2 (mem_filter.2 ⟨hr1, hn⟩)
          rw [hαβ r hPr t t.2]
          ring
        rw [sum_congr rfl this]
        simp only [sum_add_distrib, ← sum_mul]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, q6, g]
        simp
        ring
      refine ⟨fun t => V.nrm (a + ((t : ℕ) : ℤ) * d), ⟨q6, fun t => ?_, fun t => ?_⟩, rfl⟩
      · rw [hsum]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        gcongr
        calc ∑ r ∈ I2, V.y r (a + ((t : ℕ) : ℤ) * d) ^ 2 ≤ ∑ r ∈ I2, (1 : ℝ) := by
              apply sum_le_sum
              intro r _
              have := abs_y_le h r (a + ((t : ℕ) : ℤ) * d)
              rw [← sq_abs]
              nlinarith [abs_nonneg (V.y r (a + ((t : ℕ) : ℤ) * d))]
          _ ≤ V.D := by
              simp only [sum_const, nsmul_eq_mul, mul_one]
              have : I2.card ≤ V.D := (card_filter_le _ _).trans (by simp)
              exact_mod_cast this
      · rw [hsum]
        have hκ : κf χ ς t = (V.q : ℝ) ^ 2 * ∑ r ∈ I1, V.y r (a + ((t : ℕ) : ℤ) * d) ^ 2 := by
          simp only [κf]
          congr 1
          refine sum_congr rfl fun r hr => ?_
          have hr2 := (mem_filter.1 hr).2
          rw [y_eq_s h]
          simp only [ς, hr2, ite_true]
        change V.nrm _ = ⌊κf χ ς t + _⌋
        rw [hκ, ← mul_add]
        unfold nrm
        rw [sum_filter_add_sum_filter_not]

/-- The key is periodic. -/
theorem key_period (h : V.Ok) (n x : ℤ) :
    V.key (n + ((V.B * V.Q V.D : ℕ) : ℤ) * x) = V.key n := by
  have hB := h.B; have hS := h.S; have hq := h.q; have hH := h.H
  have hz : ∀ r ∈ Icc 1 V.D, V.z r (n + ((V.B * V.Q V.D : ℕ) : ℤ) * x) =
      V.z r n + (2 * V.H : ℕ) * (V.q ^ (V.D - r) * x) := by
    intro r hr
    have hr' := mem_Icc.1 hr
    unfold z
    rw [← Int.add_mul_ediv_left _ _ (by positivity :
      ((V.B * (V.S * V.q ^ r) : ℕ) : ℤ) ≠ 0)]
    congr 2
    unfold Q
    have : V.q ^ V.D = V.q ^ (V.D - r) * V.q ^ r := by rw [← pow_add]; congr 1; omega
    rw [this]; push_cast; ring
  unfold key
  refine Prod.ext ?_ ?_
  · funext r
    simp only [box]
    split_ifs with hr
    · rw [hz r hr, Int.add_mul_emod_self_left]
    · rfl
  · simp only [nrm]
    congr 2
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_Icc.1 hr
    congr 1
    have hw : V.wind r (n + ((V.B * V.Q V.D : ℕ) : ℤ) * x) =
        V.wind r n + V.q ^ (V.D - r) * x := by
      unfold wind
      rw [hz r hr, add_right_comm, Int.add_mul_ediv_left _ _ (by positivity)]
    have hN : (n + ((V.B * V.Q V.D : ℕ) : ℤ) * x) / (V.B : ℤ) = n / (V.B : ℤ) + V.Q V.D * x := by
      rw [← Int.add_mul_ediv_left _ _ (by positivity : (V.B : ℤ) ≠ 0)]
      congr 2; push_cast; ring
    have hQQ : (V.Q V.D : ℝ) = V.q ^ (V.D - r) * V.Q r := by
      unfold Q; push_cast
      have : (V.q : ℝ) ^ V.D = V.q ^ (V.D - r) * V.q ^ r := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring
    have hQr : (V.Q r : ℝ) ≠ 0 := by have := Q_pos h r; positivity
    unfold y
    rw [hw, hN]
    push_cast
    rw [hQQ]
    field_simp
    ring

/-- All key words, by periodicity. -/
theorem period_keys (h : V.Ok) {k π : ℕ} (hπ : V.B * V.Q V.D ≤ 2 ^ π) :
    Bd {w : Fin k → (ℕ → ℤ) × ℤ | ∃ a d : ℤ, w = V.kw a d k} (π + π) := by
  have hP : 0 < V.B * V.Q V.D := Nat.mul_pos h.B (Q_pos h _)
  have hP' : (0 : ℤ) < ((V.B * V.Q V.D : ℕ) : ℤ) := by exact_mod_cast hP
  refine ((Bd.nat_lt hπ).prod (Bd.nat_lt hπ)).code (fun p => V.kw p.1 p.2 k) ?_
  rintro w ⟨a, d, rfl⟩
  have a0 := Int.emod_nonneg a hP'.ne'
  have a1 := Int.emod_lt_of_pos a hP'
  have d0 := Int.emod_nonneg d hP'.ne'
  have d1 := Int.emod_lt_of_pos d hP'
  refine ⟨((a % ((V.B * V.Q V.D : ℕ) : ℤ)).toNat, (d % ((V.B * V.Q V.D : ℕ) : ℤ)).toNat),
    ⟨by simp only [Set.mem_ofPred_eq]; omega, by simp only [Set.mem_ofPred_eq]; omega⟩, ?_⟩
  funext t
  simp only [kw]
  rw [Int.toNat_of_nonneg a0, Int.toNat_of_nonneg d0]
  have e : a + ((t : ℕ) : ℤ) * d = (a % ((V.B * V.Q V.D : ℕ) : ℤ) +
      ((t : ℕ) : ℤ) * (d % ((V.B * V.Q V.D : ℕ) : ℤ))) + ((V.B * V.Q V.D : ℕ) : ℤ) *
      (a / ((V.B * V.Q V.D : ℕ) : ℤ) + ((t : ℕ) : ℤ) * (d / ((V.B * V.Q V.D : ℕ) : ℤ))) := by
    have e1 := (Int.emod_add_mul_ediv a ((V.B * V.Q V.D : ℕ) : ℤ)).symm
    have e2 := (Int.emod_add_mul_ediv d ((V.B * V.Q V.D : ℕ) : ℤ)).symm
    generalize a / ((V.B * V.Q V.D : ℕ) : ℤ) = x at *
    generalize d / ((V.B * V.Q V.D : ℕ) : ℤ) = y at *
    generalize a % ((V.B * V.Q V.D : ℕ) : ℤ) = x' at *
    generalize d % ((V.B * V.Q V.D : ℕ) : ℤ) = y' at *
    rw [e1, e2]; ring
  rw [e, key_period h]

end Lv

end Erdos187Cohen
