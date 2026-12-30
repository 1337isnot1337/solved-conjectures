import Conjectures.DeepIntersectingShadows.Stage

/-!
# The descent for fixed parameters

The first stages lose little, because the last coordinate has few pivotal traces. The later stages
gain in proportion to the number of changes on the lower level.
-/

open Finset

namespace DeepIntersectingShadows

/-- The ratio of one more element for the gains and changes: the changes at a trace are at most
`N + 1` times its number of missing extensions, apart from dropped traces with one extension. -/
lemma lam_le {a N s : ℕ} (b : Bool) :
    lam a N s b ≤ (N + 1) * ch N ((a : ℤ) - s) + if b = false ∧ a = s + N + 1 then 1 else 0 := by
  have h0 := ch_nonneg N ((a : ℤ) - s)
  have hN : (0 : ℤ) ≤ N := by positivity
  cases b
  · simp only [lam, true_and, Bool.false_eq_true, ite_false]
    split_ifs with h
    · have : (a : ℤ) - s - 1 = (N : ℕ) := by omega
      rw [this, ch_natCast, Nat.choose_self]
      have := mul_nonneg (by omega : (0 : ℤ) ≤ N + 1) h0
      push_cast; omega
    · rw [add_zero]
      rcases lt_trichotomy ((a : ℤ) - s) (N + 1) with h1 | h1 | h1
      · rcases le_or_gt ((a : ℤ) - s) 0 with h2 | h2
        · rw [ch_of_neg _ (by omega : (a : ℤ) - s - 1 < 0)]
          exact mul_nonneg (by omega) h0
        · have h3 := ch_mul N ((a : ℤ) - s)
          have h4 := ch_nonneg N ((a : ℤ) - s - 1)
          have h5 := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ N - (a - s) + 1) h4
          have h6 := mul_le_mul_of_nonneg_right (by omega : (a : ℤ) - s ≤ N + 1) h0
          linarith
      · omega
      · rw [ch_of_gt (by omega)]; exact mul_nonneg (by omega) h0
  · simp only [lam, Bool.true_eq_false, false_and, ite_false, ite_true, add_zero]
    have := mul_nonneg hN h0
    linarith

/-- The bound on the central term of a stage in terms of the changes. -/
lemma central_term {t r k m N : ℕ} (ht : 1 ≤ t) (hn : 2 * r + t + 1 = m + 1 + N) (hm : t ≤ m)
    (T : Finset (Finset ℕ)) :
    ∃ s, (∀ X ∈ mid t m T, #X = s) ∧
      ((mid t m T).Nonempty → ∃ i ≤ r, 1 ≤ i ∧ m + 1 = t + 2 * i ∧ N = 2 * (r - i) + 1 ∧
        s + 1 = t + i ∧ (s : ℤ) * wt (r + t) k N (s + 1) - (m - s) * wt (r + t) k N s =
          (t - 1 : ℕ) * cu (r - i) k - i * df (r - i) k) := by
  refine ⟨(m + t - 1) / 2, fun X hX => by have := (mem_mid.1 hX).2; omega, fun ⟨X, hX⟩ => ?_⟩
  have h1 := (mem_mid.1 hX).2
  obtain ⟨j, hj⟩ : ∃ j, m = t + 2 * j + 1 := ⟨(m - t - 1) / 2, by omega⟩
  refine ⟨j + 1, by omega, by omega, by omega, by omega, by omega, ?_⟩
  have hs : (m + t - 1) / 2 = t + j := by omega
  have hN : N = 2 * (r - (j + 1)) + 1 := by omega
  rw [hs, hN, (wt_central (by omega)).1, (wt_central (by omega)).2, hj]
  push_cast [Nat.cast_sub ht]
  ring

lemma mid_sum {t m a N : ℕ} {T : Finset (Finset ℕ)} {s : ℕ} (hs : ∀ X ∈ mid t m T, #X = s) :
    (#(mid t m T) : ℤ) * ch N ((a : ℤ) - s) ≤ ∑ X ∈ piv m T, ch N ((a : ℤ) - #X) := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_congr rfl fun X hX => by rw [hs X hX]).trans_le
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => ch_nonneg _ _)

section count

open IntersectingFamilyDegree

/-- A family with positive score has few pivotal traces at the last coordinate. -/
lemma pivotal_few {t r k m N : ℕ} (hk : 1 ≤ k) (hr : 2 * k * (t + 2 * k) ≤ r + 1) (hkr : k ≤ r)
    (hn : 2 * r + t + 1 = m + 1 + N) {T : Finset (Finset ℕ)} (hT : Adm t (range (m + 1)) T)
    (hs : Shifted T) (hW : 0 < W (r + t) k N T) :
    ((m + 1 : ℕ) : ℝ) * (∑ X ∈ piv m T, ch N (((r + t : ℕ) : ℤ) - #X) : ℤ) ≤
      2 * k * (t + 2 * k) * (2 * r + t + 1).choose (r + t) := by
  set n := 2 * r + t + 1 with hn'
  have h1 := pivotal_count hn (by omega : r + t < n) hT hs
  have h1' := (Int.cast_le (R := ℝ)).2 h1
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_natCast] at h1'
  refine h1'.trans ?_
  set G := full n (m + 1) T
  have hGa : Adm t (range n) G := adm_full T hT
  have hup : ∀ j, up (range n) G j = lvl j G := fun j => by
    ext S
    rw [mem_up, mem_lvl]
    exact ⟨fun ⟨⟨h1, h2⟩, L, hL, h3⟩ => ⟨hGa.up _ hL _ h3 h1, h2⟩,
      fun ⟨h1, h2⟩ => ⟨⟨hGa.sub _ h1, h2⟩, S, h1, Subset.rfl⟩⟩
  have h2 := dens_mono (W := range n) G (i := r + t + 1) (j := r + t + k) (by omega)
    (by rw [card_range]; omega)
  rw [IntersectingFamilyDegree.dens, IntersectingFamilyDegree.dens, hup, hup, card_range] at h2
  have h3 : (#(lvl (r + t + k) G) : ℝ) < #(lvl (r + t) G) := by
    have := W_eq_full (a := r + t) (k := k) (by omega : m + 1 ≤ n) hT
    rw [show n - (m + 1) = N by omega] at this
    rw [this] at hW
    exact_mod_cast sub_pos.1 hW
  have h4 : (#(lvl (r + t) G) : ℝ) ≤ n.choose (r + t) := by
    have : lvl (r + t) G ⊆ powersetCard (r + t) (range n) := fun S hS =>
      mem_powersetCard.2 ⟨hGa.sub _ (mem_lvl.1 hS).1, (mem_lvl.1 hS).2⟩
    have := card_le_card this
    rw [card_powersetCard, card_range] at this
    exact_mod_cast this
  have h5 := choose_step (by omega : r + t < n)
  have h6 : ((r : ℝ) + 1) * (n.choose (r + t) - n.choose (r + t + k)) ≤
      2 * k * (t + 2 * k) * n.choose (r + t + k) := by exact_mod_cast levels_close hr hkr
  have p1 : (0 : ℝ) < n.choose (r + t + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have p2 : (0 : ℝ) < n.choose (r + t + k) := by exact_mod_cast Nat.choose_pos (by omega)
  have p3 : (0 : ℝ) < n.choose (r + t) := by exact_mod_cast Nat.choose_pos (by omega)
  have hnr : (n : ℝ) - (r + t : ℕ) = r + 1 := by rw [hn']; push_cast; ring
  rw [hnr] at h5
  -- write the levels as densities
  set x : ℝ := (#(lvl (r + t + 1) G) : ℝ)
  set y : ℝ := (#(lvl (r + t + k) G) : ℝ)
  set z : ℝ := (#(lvl (r + t) G) : ℝ)
  have h7 : (((r + t : ℕ) : ℝ) + 1) * x ≤ (r + 1) * (n.choose (r + t) * (y / n.choose (r + t + k))) := by
    calc _ = (((r + t : ℕ) : ℝ) + 1) * (n.choose (r + t + 1) * (x / n.choose (r + t + 1))) := by
          rw [mul_div_cancel₀ _ p1.ne']
      _ ≤ (((r + t : ℕ) : ℝ) + 1) * (n.choose (r + t + 1) * (y / n.choose (r + t + k))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 p1.le) (by positivity)
      _ = _ := by linear_combination (y / n.choose (r + t + k)) * h5
  have h8 : y / n.choose (r + t + k) ≤ n.choose (r + t) / n.choose (r + t + k) :=
    div_le_div_of_nonneg_right (h3.le.trans h4) p2.le
  have h9 : y / n.choose (r + t + k) * n.choose (r + t + k) = y := div_mul_cancel₀ _ p2.ne'
  set q := y / n.choose (r + t + k) with hq
  have q0 : 0 ≤ q := by positivity
  have h10 := mul_le_mul_of_nonneg_left h6 q0
  have h11 : ((r : ℝ) + 1) * y ≤ (r + 1) * z := mul_le_mul_of_nonneg_left h3.le (by positivity)
  rw [hnr]
  have h12 : 2 * (k : ℝ) * (t + 2 * k) * y ≤ 2 * k * (t + 2 * k) * n.choose (r + t) :=
    mul_le_mul_of_nonneg_left (h3.le.trans h4) (by positivity)
  have h13 : q * (2 * (k : ℝ) * (t + 2 * k) * n.choose (r + t + k)) =
      2 * k * (t + 2 * k) * y := by rw [← h9]; ring
  have h14 : ((r : ℝ) + 1) * (q * n.choose (r + t + k)) = (r + 1) * y := by rw [h9]
  linarith

end count

/-- One of the first stages. -/
lemma stage_early {t r k m N : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) (hn : 2 * r + t + 1 = m + 1 + N)
    (hm : t ≤ m) {P : Finset (Finset ℕ)} (hP : P ⊆ powersetCard (r + t) (range (2 * r + t + 1)))
    (hPs : Shifted P) {T : Finset (Finset ℕ)} (hT : Adm t (range (m + 1)) T) (hs : Shifted T) :
    ∃ T' : Finset (Finset ℕ), ∃ x : ℝ, 0 ≤ x ∧ Adm t (range m) T' ∧ Shifted T' ∧
      (m : ℝ) * (W (r + t) k N T - W (r + t) k (N + 1) T' + x) ≤
        t * (∑ X ∈ piv m T, ch N (((r + t : ℕ) : ℤ) - #X) : ℤ) ∧
      (dist (r + t) (N + 1) m P T' : ℝ) ≤ dist (r + t) N (m + 1) P T +
        (N + 1) * (∑ X ∈ piv m T, ch N (((r + t : ℕ) : ℤ) - #X) : ℤ) + x := by
  obtain ⟨s, hs1, hs2⟩ := central_term (k := k) ht hn hm T
  let pen : ℕ → Bool → ℝ := fun s b => if b = false ∧ r + t = s + N + 1 then 1 else 0
  obtain ⟨T', c, h1, h2, h3, h4⟩ := exists_stage (a := r + t) (k := k) hn hP hPs ht (by omega) hT hs
    pen (by
      intro s hs' d d'
      have e2 : pen (m + t - 1 - s) false = 0 := by simp only [pen]; rw [ite_eq_right]; omega
      have e1 : ∀ s, pen s true = 0 := fun s => by simp [pen]
      by_cases h : r + t = s + N + 1
      · left
        rw [e1, e2, sub_zero, sub_zero]
        have h5 : gam (r + t) k N s true = 0 := by
          simp only [gam, wt, ite_true]
          rw [ch_of_gt (by omega), ch_of_gt (by omega)]; rfl
        have h6 : 0 ≤ gam (r + t) k N (m + t - 1 - s) false := by
          simp only [gam, wt, Bool.false_eq_true, ite_false]
          rw [ch_of_neg _ (by omega)]
          have := ch_nonneg N (((r + t : ℕ) : ℤ) + k - ((m + t - 1 - s + 1 : ℕ) : ℤ))
          omega
        rw [h5]
        have h6' : (0 : ℝ) ≤ gam (r + t) k N (m + t - 1 - s) false := by exact_mod_cast h6
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ d') h6'
        simpa using this
      · have e3 : pen s false = 0 := by simp only [pen]; rw [ite_eq_right]; omega
        rw [e1, e2, e3, e1]
        simp only [sub_zero]
        exact_mod_cast pair_wt (k := k) (by omega : N + m + t = 2 * (r + t)) hs' d d')
    hs1
  have hpen0 : ∀ s b, 0 ≤ pen s b := fun s b => by simp only [pen]; split_ifs <;> norm_num
  refine ⟨T', ∑ X ∈ (piv m T).filter (fun X => ¬ 2 * #X + 1 = m + t), pen #X (c X),
    sum_nonneg fun _ _ => hpen0 _ _, h1, h2, h3.trans ?_, ?_⟩
  · have h5 : (0 : ℤ) ≤ ∑ X ∈ piv m T, ch N (((r + t : ℕ) : ℤ) - #X) :=
      sum_nonneg fun _ _ => ch_nonneg _ _
    rcases (mid t m T).eq_empty_or_nonempty with h6 | h6
    · rw [h6, card_empty]
      have : (0 : ℝ) ≤ (∑ X ∈ piv m T, ch N (((r + t : ℕ) : ℤ) - #X) : ℤ) := by exact_mod_cast h5
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ t) this
      simpa using this
    · obtain ⟨i, hi, hi1, hmi, hNi, hsi, h7⟩ := hs2 h6
      have h8 := mid_sum (a := r + t) (N := N) hs1
      have h9 : cu (r - i) k ≤ ch N (((r + t : ℕ) : ℤ) - s) := by
        rw [cu, hNi, show ((r + t : ℕ) : ℤ) - s = ((r - i : ℕ) : ℤ) + 1 by omega]
        have := ch_nonneg (2 * (r - i) + 1) (((r - i : ℕ) : ℤ) + k)
        omega
      have h10 := df_nonneg (r - i) k
      have h11 := ch_nonneg N (((r + t : ℕ) : ℤ) - s)
      have : (#(mid t m T) : ℤ) * (s * wt (r + t) k N (s + 1) - (m - s) * wt (r + t) k N s) ≤
          t * ∑ X ∈ piv m T, ch N (((r + t : ℕ) : ℤ) - #X) := by
        rw [h7]
        calc _ ≤ (#(mid t m T) : ℤ) * (t * ch N (((r + t : ℕ) : ℤ) - s)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have e1 := mul_le_mul_of_nonneg_left h9 (by positivity : (0 : ℤ) ≤ (t - 1 : ℕ))
              have e2 := mul_nonneg (by positivity : (0 : ℤ) ≤ i) h10
              rw [Nat.cast_sub ht] at e1 ⊢
              push_cast at e1 h11 ⊢
              linarith
          _ = t * ((#(mid t m T) : ℤ) * ch N (((r + t : ℕ) : ℤ) - s)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by positivity)
      exact_mod_cast this
  · have h5 : (∑ X ∈ piv m T, lam (r + t) N #X (c X) : ℤ) ≤
        ((N + 1) * ∑ X ∈ piv m T, ch N (((r + t : ℕ) : ℤ) - #X) : ℤ) +
          ∑ X ∈ piv m T, if c X = false ∧ r + t = #X + N + 1 then (1 : ℤ) else 0 := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun X _ => lam_le _
    have h6 : ((∑ X ∈ piv m T, if c X = false ∧ r + t = #X + N + 1 then (1 : ℤ) else 0 : ℤ) : ℝ) =
        ∑ X ∈ (piv m T).filter (fun X => ¬ 2 * #X + 1 = m + t), pen #X (c X) := by
      push_cast
      rw [sum_filter]
      refine sum_congr rfl fun X _ => ?_
      simp only [pen]
      by_cases h : c X = false ∧ r + t = #X + N + 1
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_self]
    have h7 : (dist (r + t) (N + 1) m P T' : ℝ) ≤ dist (r + t) N (m + 1) P T +
        (∑ X ∈ piv m T, lam (r + t) N #X (c X) : ℤ) := by exact_mod_cast h4
    have h5' : ((∑ X ∈ piv m T, lam (r + t) N #X (c X) : ℤ) : ℝ) ≤
        (N + 1) * (∑ X ∈ piv m T, ch N (((r + t : ℕ) : ℤ) - #X) : ℤ) +
          (∑ X ∈ piv m T, if c X = false ∧ r + t = #X + N + 1 then (1 : ℤ) else 0 : ℤ) := by
      exact_mod_cast h5
    rw [h6] at h5'
    linarith

/-- One of the later stages: the gain is proportional to the number of changes. -/
lemma stage_late {t r k m N : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) (hn : 2 * r + t + 1 = m + 1 + N)
    (hm : t ≤ m) (hm0 : t + 2 * ((t - 1) * (k - 1) / 2) ≤ m)
    (hN : 10 * k + 10 + 4 * k ^ 2 * ((t - 1) * (k - 1) + 1) ≤ N) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η * (2 * 4 ^ k * ((t - 1) * (k - 1) + 1 : ℕ) * (t + 1) * (2 * r + t + 1 : ℕ)) ≤ 1)
    {P : Finset (Finset ℕ)} (hP : P ⊆ powersetCard (r + t) (range (2 * r + t + 1)))
    (hPs : Shifted P) {T : Finset (Finset ℕ)} (hT : Adm t (range (m + 1)) T) (hs : Shifted T) :
    ∃ T' : Finset (Finset ℕ), Adm t (range m) T' ∧ Shifted T' ∧
      η * (dist (r + t) (N + 1) m P T' - dist (r + t) N (m + 1) P T) ≤
        W (r + t) k (N + 1) T' - W (r + t) k N T := by
  set Q := (t - 1) * (k - 1) + 1 with hQ
  have hQ1 : (1 : ℝ) ≤ (Q : ℕ) := by exact_mod_cast (by omega : 1 ≤ Q)
  have hNn : (N : ℝ) ≤ (2 * r + t + 1 : ℕ) := by exact_mod_cast (by omega : N ≤ 2 * r + t + 1)
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have h4 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hη1 : η * (2 * 4 ^ k * N) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hη0) hη
    refine mul_le_mul ?_ hNn hN0 (by positivity)
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by nlinarith)
  have hη2 : η * (Q * (t + 1) * N) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hη0) hη
    refine mul_le_mul ?_ hNn hN0 (by positivity)
    rw [mul_assoc (2 * 4 ^ k : ℝ)]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  obtain ⟨s, hs1, hs2⟩ := central_term (k := k) ht hn hm T
  obtain ⟨T', c, h1, h2, h3, h5⟩ := exists_stage (a := r + t) (k := k) hn hP hPs ht (by omega) hT hs
    (fun s b => η * lam (r + t) N s b) (by
      intro s hs' d d'
      have := pair_gain_pen (N := N) (k := k) (i := ((r + t : ℕ) : ℤ) - (m + t - 1 - s : ℕ))
        (j := ((r + t : ℕ) : ℤ) - s) hk (by omega) (by omega) (by omega) hη0 hη1
        (d := d) (d' := d') (by positivity) (by positivity)
      have e : ∀ s : ℕ, ((r + t : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) = ((r + t : ℕ) : ℤ) - s - 1 ∧
          ((r + t : ℕ) : ℤ) + k - ((s + 1 : ℕ) : ℤ) = ((r + t : ℕ) : ℤ) - s - 1 + k ∧
          ((r + t : ℕ) : ℤ) + k - (s : ℤ) = ((r + t : ℕ) : ℤ) - s + k := fun s => by
        push_cast; refine ⟨by ring, by ring, by ring⟩
      simp only [gam, lam, wt, Bool.false_eq_true, ite_true, ite_false, (e _).1, (e _).2.1,
        (e _).2.2]
      exact this) hs1
  refine ⟨T', h1, h2, ?_⟩
  have hmp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  -- the central gain
  have h6 : (#(mid t m T) : ℝ) * (s * wt (r + t) k N (s + 1) - (m - s) * wt (r + t) k N s) ≤
      -(m * (η * ∑ X ∈ mid t m T, (lam (r + t) N #X (c X) : ℝ))) := by
    rcases (mid t m T).eq_empty_or_nonempty with h6 | h6
    · simp [h6]
    obtain ⟨i, hi, hi1, hmi, hNi, hsi, h7⟩ := hs2 h6
    set h := r - i
    have hh : 2 * k ^ 2 * Q ≤ h + 1 := by
      have : 4 * k ^ 2 * Q = 2 * (2 * k ^ 2 * Q) := by ring
      omega
    have h8 : (i : ℤ) * k * ch (2 * h + 1) (h + 1) ≤
        (Q : ℤ) * (h + 1) * (i * df h k - (t - 1 : ℕ) * cu h k) :=
      central_gain (h := h) hk (by omega : Q ≤ 2 * i) hh
    have h9 : ∑ X ∈ mid t m T, (lam (r + t) N #X (c X) : ℝ) =
        #(mid t m T) * ch (2 * h + 1) (h + 1) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun X hX => ?_
      rw [hs1 X hX, lam, hNi, show ((r + t : ℕ) : ℤ) - s = (h : ℤ) + 1 by omega]
      split_ifs
      · rfl
      · rw [show (h : ℤ) + 1 - 1 = h by ring,
          ch_symm' (by push_cast; ring : (h : ℤ) + (h + 1) = (2 * h + 1 : ℕ))]
    have h7' : (s : ℝ) * wt (r + t) k N (s + 1) - (m - s) * wt (r + t) k N s =
        (t - 1 : ℕ) * cu h k - i * df h k := by exact_mod_cast h7
    rw [h9, h7']
    set β : ℝ := ((ch (2 * h + 1) (h + 1) : ℤ) : ℝ) with hβd
    have hβ : 0 ≤ β := by rw [hβd]; exact_mod_cast ch_nonneg _ _
    set G : ℝ := (i : ℝ) * (df h k : ℤ) - (t - 1 : ℕ) * (cu h k : ℤ) with hG
    have h8' : (i : ℝ) * k * β ≤ (Q : ℕ) * (h + 1) * G := by rw [hβd, hG]; exact_mod_cast h8
    have hkey : (m : ℝ) * (η * β) ≤ G := by
      have hA : (0 : ℝ) < (Q : ℕ) * (h + 1) := by positivity
      refine le_of_mul_le_mul_left ?_ hA
      refine le_trans ?_ h8'
      have hm' : (m : ℝ) ≤ (t + 1) * i := by
        have : m ≤ (t + 1) * i := by nlinarith
        exact_mod_cast this
      have hhN : (h : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : h + 1 ≤ N)
      have hi0 : (0 : ℝ) ≤ i := by positivity
      calc ((Q : ℕ) : ℝ) * (h + 1) * (m * (η * β))
          ≤ (Q : ℕ) * N * (((t + 1) * i) * (η * β)) := by gcongr
        _ = (η * (Q * (t + 1) * N)) * (i * β) := by ring
        _ ≤ 1 * (i * β) := mul_le_mul_of_nonneg_right hη2 (by positivity)
        _ ≤ i * k * β := by
            have : (1 : ℝ) ≤ k := by exact_mod_cast hk
            rw [one_mul, mul_right_comm]
            exact le_mul_of_one_le_right (by positivity) this
    have := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ #(mid t m T))
    linarith
  have h7 := h3.trans h6
  have h8 : (∑ X ∈ piv m T, lam (r + t) N #X (c X) : ℝ) =
      ∑ X ∈ mid t m T, (lam (r + t) N #X (c X) : ℝ) +
      ∑ X ∈ (piv m T).filter (fun X => ¬ 2 * #X + 1 = m + t), (lam (r + t) N #X (c X) : ℝ) :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  rw [← mul_sum] at h7
  have h5' : (dist (r + t) (N + 1) m P T' : ℝ) - dist (r + t) N (m + 1) P T ≤
      ∑ X ∈ piv m T, (lam (r + t) N #X (c X) : ℝ) := by
    have : (dist (r + t) (N + 1) m P T' : ℝ) ≤ dist (r + t) N (m + 1) P T +
      ((∑ X ∈ piv m T, lam (r + t) N #X (c X) : ℤ) : ℝ) := by exact_mod_cast h5
    push_cast at this
    linarith
  have h9 := mul_le_mul_of_nonneg_left h5' hη0
  rw [h8] at h9
  refine h9.trans ?_
  refine le_of_mul_le_mul_left ?_ hmp
  linarith

end DeepIntersectingShadows
