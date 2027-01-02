import Conjectures.MatroidBasisMatching.Transition

/-!
# Consecutive differences change sign once

`normD_succ_lt` and `normD_mono` are the two monotonicity statements for the normalized difference,
`F_diff_eq` relates it to `F_{t+1} - F_t`, and `sign_change` is the consequence used in the
endpoint theorem.
-/

namespace MatroidBasisMatching

open Finset

section Decrease

lemma outside_ratio {s z a K : ℝ} (hs : 2 ≤ s) (hz0 : 0 ≤ z) (hz1 : z < 1) (ha : 0 < a) :
    (6 * K ≤ a * ((2 - z) * (3 - z)) → s * (s + 1) * (K / ((s - z) * (s + 1 - z))) ≤ a) ∧
    (6 * K < a * ((2 - z) * (3 - z)) → s * (s + 1) * (K / ((s - z) * (s + 1 - z))) < a) := by
  have d1 : 0 < s - z := by linarith
  have d2 : 0 < s + 1 - z := by linarith
  have e1 : s * (2 - z) ≤ 2 * (s - z) := by nlinarith
  have e2 : (s + 1) * (3 - z) ≤ 3 * (s + 1 - z) := by nlinarith
  have hr : s * (s + 1) * ((2 - z) * (3 - z)) ≤ 6 * ((s - z) * (s + 1 - z)) := by
    have := mul_le_mul e1 e2 (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  have hss : 0 < s * (s + 1) := by nlinarith
  have hd : 0 < (s - z) * (s + 1 - z) := mul_pos d1 d2
  have h5 := mul_le_mul_of_nonneg_left hr ha.le
  constructor
  · intro h
    rw [mul_div_assoc', div_le_iff₀ hd]
    have := mul_le_mul_of_nonneg_left h hss.le
    linarith
  · intro h
    rw [mul_div_assoc', div_lt_iff₀ hd]
    have := mul_lt_mul_of_pos_left h hss
    linarith

/-- At a fixed threshold, the normalized difference strictly decreases in the outside count. -/
theorem normD_succ_lt {p : ℕ} (hp : 3 ≤ p) {a : ℝ} (hau : 1 / ((p : ℝ) - 1) ≤ a)
    (ha2 : 1 / 2 - 1 / ((p : ℝ) - 1) ≤ a) (ha1 : a < 1) (t : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    normD p a t (s + 1) < normD p a t s := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hV := V_lower hp
  have hweights := weighted_change hp a
  have htail := tail_weight hp
  unfold normD
  set u : ℝ := 1 / ((p : ℝ) - 1) with hu
  have hq : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu2 : u ≤ 1 / 2 := by
    rw [hu, div_le_div_iff₀ hq (by norm_num)]; linarith
  have ha0 : 0 < a := by linarith
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  set T : ℝ := ∑ j ∈ range (p + 1), (p.choose j : ℝ) * u ^ j *
    ∑ v ∈ Ico 1 j, (outsideP u a (s + 1) v - outsideP u a s v) with hT
  have hdP : ∀ v, 0 ≤ outsideP u a (s + 1) v - outsideP u a s v := fun v =>
    sub_nonneg.2 (outsideP_mono hu0.le ha1 hs v)
  have step1 : (∑ b ∈ Icc 1 p, ∑ v ∈ Icc 1 p, (p.choose (b + v) : ℝ) * u ^ (b + v) *
      insideP u t b * outsideP u a (s + 1) v) -
      (∑ b ∈ Icc 1 p, ∑ v ∈ Icc 1 p, (p.choose (b + v) : ℝ) * u ^ (b + v) *
      insideP u t b * outsideP u a s v) ≤ T := by
    rw [hT, ← sum_by_total p (fun j => (p.choose j : ℝ) * u ^ j)
      (fun v => outsideP u a (s + 1) v - outsideP u a s v)
      (fun j hj => by rw [Nat.choose_eq_zero_of_lt hj]; simp), ← sum_sub_distrib]
    refine sum_le_sum fun b _ => ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun v _ => ?_
    have h0 : (0 : ℝ) ≤ (p.choose (b + v) : ℝ) * u ^ (b + v) := by positivity
    calc _ = (p.choose (b + v) : ℝ) * u ^ (b + v) * (insideP u t b *
          (outsideP u a (s + 1) v - outsideP u a s v)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (hdP v) (insideP_le_one hu0.le t b)) h0
  have main : (s : ℝ) * (s + 1) * T < a := by
    rcases Nat.eq_or_lt_of_le hs with h1 | h2
    · obtain rfl : s = 1 := h1.symm
      have hin : ∀ j ∈ range (p + 1), (p.choose j : ℝ) * u ^ j *
          ∑ v ∈ Ico 1 j, (outsideP u a (1 + 1) v - outsideP u a 1 v) =
          if j ∈ Ico 3 (p + 1) then (p.choose j : ℝ) * u ^ j * (1 / (2 - a + u)) else 0 := by
        intro j hj
        have hv : ∀ v ∈ Ico 1 j, outsideP u a (1 + 1) v - outsideP u a 1 v =
            if v = 2 then 1 / (2 - a + u) else 0 := by
          intro v hv
          rw [mem_Ico] at hv
          split_ifs with h
          · subst h
            simp [outsideP]
          · rcases Nat.lt_or_ge v 2 with h' | h'
            · obtain rfl : v = 1 := by omega
              simp [outsideP]
            · have z1 : outsideP u a (1 + 1) v = 0 :=
                prod_eq_zero (i := 2) (by rw [mem_Ico]; omega) (by simp)
              have z2 : outsideP u a 1 v = 0 :=
                prod_eq_zero (i := 1) (by rw [mem_Ico]; omega) (by simp)
              rw [z1, z2, sub_zero]
        rw [sum_congr rfl hv, sum_ite_eq']
        rw [mem_range] at hj
        by_cases h : 3 ≤ j
        · rw [ite_eq_left (by rw [mem_Ico]; omega), ite_eq_left (by rw [mem_Ico]; omega)]
        · rw [ite_eq_right (by rw [mem_Ico]; omega), ite_eq_right (by rw [mem_Ico]; omega),
            mul_zero]
      have hsub : Ico 3 (p + 1) ⊆ range (p + 1) := fun j hj => by
        rw [mem_Ico] at hj; rw [mem_range]; omega
      have hTle : T ≤ 2 / 9 * (1 / (2 - a + u)) := by
        rw [hT, sum_congr rfl hin, ← sum_filter, filter_mem_eq_inter,
          inter_eq_right.2 hsub, ← sum_mul]
        have : 0 ≤ 1 / (2 - a + u) := by
          have : 0 < 2 - a + u := by linarith
          positivity
        exact mul_le_mul_of_nonneg_right htail this
      have hd : 0 < 2 - a + u := by linarith
      have ha4 : 1 / 2 ≤ a * (2 - a + u) := by
        rcases le_total a (1 / 2) with h | h
        · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - 1 / 4) (by linarith : (0 : ℝ) ≤ 1 - a)]
        · nlinarith
      have : 2 / 9 * (1 / (2 - a + u)) < a / 2 := by
        rw [mul_one_div, div_lt_iff₀ hd]; nlinarith
      push_cast; linarith
    · have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast h2
      set z : ℝ := a - u with hz
      have hz0 : 0 ≤ z := by rw [hz]; linarith
      have hz1 : z < 1 := by rw [hz]; linarith
      set den : ℝ := ((s : ℝ) - a + u) * ((s : ℝ) + 1 - a + u) with hden
      have d1 : 0 < (s : ℝ) - a + u := by linarith
      have d2 : 0 < (s : ℝ) + 1 - a + u := by linarith
      have hden0 : 0 < den := by rw [hden]; positivity
      set V : ℝ := (1 + u) ^ (p - 1) with hVdef
      set K : ℝ := (1 - u) * V / 6 - a * (V / 2 - 1) with hK
      have inner_le : ∀ j, ∑ v ∈ Ico 1 j, (outsideP u a (s + 1) v - outsideP u a s v) ≤
          (∑ v ∈ Ico 1 j, ∑ i ∈ Ico (1 : ℕ) v, ((i : ℝ) * (1 + u) - a)) / den := by
        intro j
        rw [sum_div]
        exact sum_le_sum fun v _ => outsideP_change hu0.le ha1 hs v
      have hTK : T ≤ K / den := by
        rw [← hweights, sum_div, hT]
        refine sum_le_sum fun j _ => ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (inner_le j) (by positivity)
      have hden' : den = ((s : ℝ) - z) * ((s : ℝ) + 1 - z) := by rw [hden, hz]; ring
      have hKa : 6 * K ≤ a * ((2 - z) * (3 - z)) := by
        have h2 := inequality_two hu0 hau ha2 ha1.le hV
        rw [hK, hz]; linarith
      have hss : 0 < (s : ℝ) * (s + 1) := by positivity
      obtain ⟨hweak, hstrong⟩ := outside_ratio (K := K) hs2 hz0 hz1 ha0
      rw [← hden'] at hweak hstrong
      rcases Nat.eq_or_lt_of_le hp with h3 | h4
      · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hTK hss.le) ?_
        have hp3 : (p : ℝ) = 3 := by exact_mod_cast h3.symm
        have hu3 : u = 1 / 2 := by rw [hu, hp3]; norm_num
        have hVv : V = 9 / 4 := by rw [hVdef, hu3, ← h3]; norm_num
        have hlt : 6 * K < a * ((2 - z) * (3 - z)) := by
          rw [hK, hz, hVv, hu3]; nlinarith [mul_pos ha0 (by linarith : (0 : ℝ) < 1 - a)]
        exact hstrong hlt
      · refine lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ hss) (hweak hKa)
        rw [← hweights, sum_div, hT]
        refine sum_lt_sum (fun j _ => ?_) ⟨4, by rw [mem_range]; omega, ?_⟩
        · rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (inner_le j) (by positivity)
        · rw [mul_div_assoc]
          have hc : (0 : ℝ) < (p.choose 4 : ℝ) := by exact_mod_cast Nat.choose_pos h4
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          rw [sum_div]
          exact sum_lt_sum (fun v _ => outsideP_change hu0.le ha1 hs v)
            ⟨3, by rw [mem_Ico]; omega, outsideP_change_three hu0.le ha1 h2⟩
  have hfrac : a / s - a / ((s + 1 : ℕ) : ℝ) = a / (s * (s + 1)) := by
    push_cast
    have : (s : ℝ) ≠ 0 := by linarith
    have : (s : ℝ) + 1 ≠ 0 := by linarith
    field_simp; ring
  have hTlt : T < a / (s * (s + 1)) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  linarith

/-- At a fixed outside count, the normalized difference is nondecreasing in the threshold. -/
theorem normD_mono {p : ℕ} (hp : 3 ≤ p) {a : ℝ} (ha1 : a < 1) {t s : ℕ} (ht : 1 ≤ t)
    (hs : 1 ≤ s) : normD p a t s ≤ normD p a (t + 1) s := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hq : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hu0 : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
  unfold normD
  gcongr with b _ v _
  · exact outsideP_nonneg hu0 ha1 hs v
  · exact insideP_mono hu0 ht b

end Decrease

section Relation

/-- `F_{t+1} - F_t` equals a positive number times `D t s`. -/
theorem F_diff_eq {p r t n h : ℕ} (hp : 3 ≤ p) (ht : 1 ≤ t) (htr : t < r) (hh : 1 ≤ h)
    (hhp : h ≤ p - 2) (hn : n + 1 = p * r + h) :
    ∃ c : ℝ, 0 < c ∧ (F p r (t + 1) n : ℝ) - F p r t n =
      c * normD p (1 - h / ((p : ℝ) - 1)) t (r - t) := by
  obtain ⟨h1, h2⟩ := F_block (n := n) (by omega : 1 ≤ p) ht htr (by omega)
  obtain ⟨s, rfl⟩ : ∃ s, r = t + s := ⟨r - t, by omega⟩
  have hs : 1 ≤ s := by omega
  rw [show t + s - t = s by omega] at *
  have hps : p * (t + s) = p * t + p * s := by ring
  have hpt : p * (t + 1) = p * t + p := by ring
  have hps1 : p ≤ p * s := Nat.le_mul_of_pos_right p hs
  have hpt1 : p ≤ p * t := Nat.le_mul_of_pos_right p ht
  have h3s : 3 * s ≤ p * s := Nat.mul_le_mul_right _ hp
  have h3t : 3 * t ≤ p * t := Nat.mul_le_mul_right _ hp
  have hN : n + 1 - p * (t + 1) = p * s - p + h := by omega
  rw [hN] at h1 h2
  have hid := block_identity p (p * t - 1) (p * s - p + h) t s hs
  rw [← h1, ← h2] at hid
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hq : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hmt : t ≤ p * t - 1 := by omega
  have hsN : s ≤ p * s - p + h := by
    rcases Nat.eq_or_lt_of_le hs with h1 | h1
    · subst h1; omega
    · have : p * 2 ≤ p * s := Nat.mul_le_mul_left _ h1
      have : 2 * p + 2 * s ≤ p * s + 4 := by
        obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h1
        obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hp
        nlinarith
      omega
  set u : ℝ := 1 / ((p : ℝ) - 1) with hu
  have hup : u * ((p : ℝ) - 1) = 1 := by rw [hu]; field_simp
  have hu0 : 0 < u := by rw [hu]; positivity
  set a : ℝ := 1 - h / ((p : ℝ) - 1) with ha
  have hau : a = 1 - h * u := by rw [ha, hu]; ring
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have ha1 : a < 1 := by rw [hau]; nlinarith
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hsa : 0 < (s : ℝ) - a := by linarith
  have hm : ((p * t - 1 : ℕ) : ℝ) = p * t - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hNr : ((p * s - p + h : ℕ) : ℝ) = p * s - p + h := by
    push_cast [Nat.cast_sub hps1]; ring
  have hin : ∀ b, (down (p * t - 1) t b : ℝ) = (p * t - 1).choose t * (u ^ b * insideP u t b) := by
    intro b
    rw [down_eq hmt, insideP]
    congr 1
    rw [show u ^ b = ∏ _i ∈ range b, u by simp, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have hi : (0 : ℝ) ≤ i * u := by positivity
    have hi' : (0 : ℝ) ≤ i := by positivity
    have e : ((p * t - 1 : ℕ) : ℝ) - t + 1 + i = ((p : ℝ) - 1) * (t + i * u) := by
      rw [hm]; linear_combination (-(i : ℝ)) * hup
    rw [e, mul_comm u, div_mul_eq_mul_div, div_eq_div_iff (by nlinarith) (by linarith)]
    linear_combination (-((t - i : ℕ) : ℝ) * (t + i * u)) * hup
  have hout : ∀ v ∈ Icc 1 p, (down (p * s - p + h) s v : ℝ) =
      (p * s - p + h).choose s * (u ^ v * (s / ((s : ℝ) - a) * outsideP u a s v)) := by
    intro v hv
    have hv1 := (mem_Icc.1 hv).1
    rw [down_eq hsN]
    congr 1
    have e : ∀ i : ℕ, ((s - i : ℕ) : ℝ) / (((p * s - p + h : ℕ) : ℝ) - s + 1 + i) =
        u * (((s - i : ℕ) : ℝ) / ((s : ℝ) - a + i * u)) := by
      intro i
      have hi : (0 : ℝ) ≤ i * u := by positivity
      have e : ((p * s - p + h : ℕ) : ℝ) - s + 1 + i = ((p : ℝ) - 1) * ((s : ℝ) - a + i * u) := by
        rw [hNr, hau]; linear_combination (-(i : ℝ) - h) * hup
      rw [e, mul_comm u, div_mul_eq_mul_div, div_eq_div_iff (by nlinarith) (by linarith)]
      linear_combination (-((s - i : ℕ) : ℝ) * ((s : ℝ) - a + i * u)) * hup
    rw [prod_congr rfl fun i _ => e i, prod_mul_distrib, prod_const, card_range, outsideP,
      range_eq_Ico, prod_eq_prod_Ico_succ_bot hv1]
    simp
  have hg : (gains p (p * t - 1) (p * s - p + h) t s : ℝ) =
      (p * t - 1).choose t * (p * s - p + h).choose s * (s / ((s : ℝ) - a)) *
      ∑ b ∈ Icc 1 p, ∑ v ∈ Icc 1 p, (p.choose (b + v) : ℝ) * u ^ (b + v) *
        insideP u t b * outsideP u a s v := by
    rw [gains]; push_cast
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v hv => ?_
    rw [hin, hout v hv, pow_add]; ring
  have hL : (0 : ℝ) < (p * t - 1).choose t * (p * s - p + h).choose s := by
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hmt) (Nat.choose_pos hsN)
  refine ⟨(p * t - 1).choose t * (p * s - p + h).choose s * (s / ((s : ℝ) - a)),
    by positivity, ?_⟩
  have hid' : (F p (t + s) (t + 1) n : ℝ) + (p * t - 1).choose t * (p * s - p + h).choose s =
      F p (t + s) t n + gains p (p * t - 1) (p * s - p + h) t s := by exact_mod_cast hid
  rw [normD, ← hu, show (F p (t + s) (t + 1) n : ℝ) - F p (t + s) t n =
    gains p (p * t - 1) (p * s - p + h) t s - (p * t - 1).choose t * (p * s - p + h).choose s by
    linarith, hg]
  have hs0 : (s : ℝ) ≠ 0 := by linarith
  field_simp; ring

/-- **Sign change.**  In the transition range consecutive differences of the threshold counts
change sign only from negative to positive, with at most one zero. -/
theorem sign_change {p r t n h : ℕ} (hp : 3 ≤ p) (ht : 1 ≤ t) (htr : t + 1 < r) (hh : 1 ≤ h)
    (hhp : h ≤ p - 2) (hh2 : 2 * h ≤ p + 1) (hn : n + 1 = p * r + h)
    (hle : F p r t n ≤ F p r (t + 1) n) : F p r (t + 1) n < F p r (t + 2) n := by
  obtain ⟨c, hc, e⟩ := F_diff_eq (t := t) hp ht (by omega) hh hhp hn
  obtain ⟨c', hc', e'⟩ := F_diff_eq (t := t + 1) hp (by omega) htr hh hhp hn
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hq : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hhp' : (h : ℝ) + 2 ≤ p := by exact_mod_cast (by omega : h + 2 ≤ p)
  have hh2' : 2 * (h : ℝ) ≤ p + 1 := by exact_mod_cast hh2
  have a1 : 1 - (h : ℝ) / ((p : ℝ) - 1) < 1 := by
    have : 0 < (h : ℝ) / ((p : ℝ) - 1) := by positivity
    linarith
  have a2 : 1 / ((p : ℝ) - 1) ≤ 1 - (h : ℝ) / ((p : ℝ) - 1) := by
    rw [le_sub_iff_add_le, ← add_div, div_le_one hq]; linarith
  have a3 : 1 / 2 - 1 / ((p : ℝ) - 1) ≤ 1 - (h : ℝ) / ((p : ℝ) - 1) := by
    have : ((h : ℝ) - 1) / ((p : ℝ) - 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hq (by norm_num)]; linarith
    rw [sub_div] at this; linarith
  have d1 := normD_mono (t := t) (s := r - (t + 1)) hp a1 ht (by omega)
  have d2 := normD_succ_lt hp a2 a3 a1 t (s := r - (t + 1)) (by omega)
  rw [show r - (t + 1) + 1 = r - t by omega] at d2
  have d3 : 0 ≤ normD p (1 - h / ((p : ℝ) - 1)) t (r - t) := by
    have hle' : (F p r t n : ℝ) ≤ F p r (t + 1) n := by exact_mod_cast hle
    by_contra hneg
    have := mul_neg_of_pos_of_neg hc (not_le.1 hneg)
    linarith
  have d4 := mul_pos hc' (lt_of_le_of_lt d3 (d2.trans_le d1))
  have : (F p r (t + 1) n : ℝ) < F p r (t + 2) n := by
    rw [show t + 1 + 1 = t + 2 from rfl] at e'; linarith
  exact_mod_cast this

end Relation

end MatroidBasisMatching
