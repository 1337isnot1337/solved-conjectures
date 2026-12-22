import Conjectures.Erdos187Cohen.Sparse
import Mathlib.Combinatorics.Pigeonhole

/-!
# Words of the sparse part between two returns
-/

namespace Erdos187Cohen

open Finset

theorem mem_changes_unit {n : ℕ} {S : Fin n → ZMod 2} {t : Fin n} :
    t ∈ changes (fun _ => ()) 0 S ↔ ((t : ℕ) = 0 ∧ S t ≠ 0) ∨
      ∃ p : Fin n, (p : ℕ) + 1 = t ∧ S p ≠ S t := by
  rw [mem_changes]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨p, h1, -, h2, h3⟩)
    · left
      refine ⟨?_, h1⟩
      by_contra h0
      exact h2 ⟨0, by omega⟩ (Fin.lt_def.2 (by simp only; omega)) rfl
    · right
      refine ⟨p, ?_, h3⟩
      have h1' := Fin.lt_def.1 h1
      by_contra h0
      have hu : (p : ℕ) + 1 < t := by omega
      exact h2 ⟨p + 1, by omega⟩ (Fin.lt_def.2 (by simp only; omega)) (Fin.lt_def.2 hu) rfl
  · rintro (⟨h1, h2⟩ | ⟨p, h1, h2⟩)
    · left; refine ⟨h2, fun u hu => ?_⟩
      have := Fin.lt_def.1 hu; omega
    · right
      refine ⟨p, Fin.lt_def.2 (by omega), rfl, fun u h3 h4 => ?_, h2⟩
      have := Fin.lt_def.1 h3
      have := Fin.lt_def.1 h4
      omega

theorem changes_sum {n : ℕ} (I : Finset ℕ) (S : ℕ → Fin n → ZMod 2) :
    (changes (fun _ => ()) 0 (fun t => ∑ j ∈ I, S j t)).card ≤
      ∑ j ∈ I, (changes (fun _ => ()) 0 (S j)).card := by
  classical
  refine (card_le_card ?_).trans card_biUnion_le
  intro t ht
  rw [mem_changes_unit] at ht
  by_contra hcon
  have h : ∀ j ∈ I, ¬ (((t : ℕ) = 0 ∧ S j t ≠ 0) ∨
      ∃ p : Fin n, (p : ℕ) + 1 = t ∧ S j p ≠ S j t) := by
    intro j hj h
    exact hcon (mem_biUnion.2 ⟨j, hj, mem_changes_unit.2 h⟩)
  rcases ht with ⟨h1, h2⟩ | ⟨p, h1, h2⟩
  · refine h2 (sum_eq_zero fun j hj => ?_)
    by_contra h3
    exact h j hj (Or.inl ⟨h1, h3⟩)
  · refine h2 (sum_congr rfl fun j hj => ?_)
    by_contra h3
    exact h j hj (Or.inr ⟨p, h1, h3⟩)

/-- A word with few changes has a block with few changes. -/
theorem quiet_block {k h c n : ℕ} (hh : 0 < h) (hhk : h ≤ k) (f : ℕ → ZMod 2)
    (hc : (changes (fun _ => ()) 0 (fun t : Fin k => f t)).card ≤ c) (hn : c ≤ k / h * n) :
    ∃ t₁, t₁ + h ≤ k ∧
      (changes (fun _ => ()) 0 (fun t : Fin h => f (t₁ + t))).card ≤ n + 1 := by
  classical
  have hN : 0 < k / h := Nat.div_pos hhk hh
  obtain ⟨q, hq, hq2⟩ := Finset.exists_card_fiber_le_of_card_le_mul
    (s := changes (fun _ => ()) 0 (fun t : Fin k => f t)) (t := range (k / h))
    (f := fun t : Fin k => (t : ℕ) / h) (n := n) ⟨0, mem_range.2 hN⟩ (by rw [card_range]; omega)
  have hqk : q * h + h ≤ k := by
    have h1 := mem_range.1 hq
    have h2 := Nat.div_mul_le_self k h
    have h3 : (q + 1) * h ≤ k / h * h := Nat.mul_le_mul_right _ h1
    rw [add_mul, one_mul] at h3; omega
  refine ⟨q * h, hqk, ?_⟩
  have hsub : (changes (fun _ => ()) 0 (fun t : Fin h => f (q * h + t))) ⊆
      insert ⟨0, hh⟩ (((changes (fun _ => ()) 0 (fun t : Fin k => f t)).filter
        fun t : Fin k => (t : ℕ) / h = q).image fun t : Fin k => ⟨(t : ℕ) % h, Nat.mod_lt _ hh⟩) := by
    intro t ht
    rw [mem_changes_unit] at ht
    rcases ht with ⟨h1, -⟩ | ⟨p, h1, h2⟩
    · exact mem_insert.2 (Or.inl (Fin.ext h1))
    · refine mem_insert.2 (Or.inr (mem_image.2 ⟨⟨q * h + t, by omega⟩, mem_filter.2 ⟨?_, ?_⟩, ?_⟩))
      · rw [mem_changes_unit]
        exact Or.inr ⟨⟨q * h + p, by omega⟩, by simp only; omega, h2⟩
      · simp only
        rw [mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt t.2, add_zero]
      · apply Fin.ext
        simp only
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_insert_le _ _
    _ ≤ _ := by gcongr; exact card_image_le.trans hq2

theorem small_lin (i : ℕ) : i + 3 ≤ 2 ^ (i / 50 + 6) := by
  have h1 := lt_pow (i / 50)
  rw [pow_add]; norm_num; omega

/-- A tighter bound for sums over the active levels. -/
theorem sum_levels' {i X : ℕ} (I : Finset ℕ) (hI : ∀ j ∈ I, j ≤ i + 2) (f : ℕ → ℕ)
    (hf : ∀ j ∈ I, f j ≤ X) : ∑ j ∈ I, f j ≤ 2 ^ (i / 50 + 6) * X := by
  have h1 : I.card ≤ i + 3 := by
    have : I ⊆ range (i + 3) := fun j hj => mem_range.2 (by have := hI j hj; omega)
    simpa using card_le_card this
  calc _ ≤ ∑ j ∈ I, X := sum_le_sum hf
    _ = I.card * X := by simp
    _ ≤ _ := by gcongr; exact h1.trans (small_lin i)

/-- The levels whose scale is not much larger than `h`. -/
def low (i J h : ℕ) : Finset ℕ := (act i J).filter fun j => 2 ^ (40 * j) ≤ 2 ^ 100 * h

/-- The other levels. -/
def high (i J h : ℕ) : Finset ℕ := (act i J).filter fun j => ¬ 2 ^ (40 * j) ≤ 2 ^ 100 * h

theorem pert_split (b : ℕ → Key → ZMod 2) (i J h : ℕ) (n : ℤ) :
    pert b (act i J) n = pert b (low i J h) n + pert b (high i J h) n :=
  (sum_filter_add_sum_filter_not _ _ _).symm

theorem high_changes {i J h : ℕ} {b : ℕ → Key → ZMod 2} (hb : SparseOne J b) (hi : 1000 ≤ i)
    (h1 : 2 ^ (16 * i) ≤ h) (a d : ℤ)
    (hret : ∀ j ∈ high i J h, (lv j).SlowR (lv j).D d) :
    (changes (fun _ => ()) 0 (fun t : Fin (2 ^ (40 * i)) =>
      pert b (high i J h) (a + ((t : ℕ) : ℤ) * d))).card ≤ 2 ^ (40 * i - 21) := by
  have hj : ∀ j ∈ high i J h, (1000 ≤ j ∧ j ≤ J) ∧ j ≤ i + 2 ∧ 2 * i + 12 ≤ 5 * j := by
    intro j hj
    obtain ⟨h2, h3⟩ := mem_filter.1 hj
    obtain ⟨h4, h5⟩ := mem_act.1 h2
    refine ⟨h4, h5, ?_⟩
    have h6 : 2 ^ (100 + 16 * i) < 2 ^ (40 * j) := by
      rw [pow_add]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h1) (not_le.1 h3)
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h6
    omega
  refine (changes_sum (high i J h) fun j (t : Fin (2 ^ (40 * i))) =>
    b j ((lv j).key (a + ((t : ℕ) : ℤ) * d))).trans ?_
  have hlev : ∀ j ∈ high i J h, (changes (fun _ => ()) 0 (fun t : Fin (2 ^ (40 * i)) =>
      b j ((lv j).key (a + ((t : ℕ) : ℤ) * d)))).card ≤
      2 ^ 5 * 2 ^ (40 * j - 150) + 2 ^ (40 * i - 2 * i / 5 + 5) := by
    intro j hjm
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hj j hjm
    obtain ⟨l, hl⟩ := hret j hjm
    have h2 := Lv.slow_changes (lv_ok a1) (b j) a d (m := 2 ^ (40 * i))
      (by change _ ≤ 2 ^ (480 * j); exact pow_mono (by omega)) (by
        rw [two_H, ← pow_add]
        have := be_ge a1
        have h3 := lin_small (c := 600) a1 (by norm_num)
        have h4 : 2 ^ (2 * j) ≤ 2 ^ (35 * j) := pow_mono (by omega)
        have h5 : 480 * j + 1 + 40 * i ≤ be j := by omega
        calc _ ≤ 2 ^ be j := pow_mono h5
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by norm_num)) hl
      (hb j (mem_lvls.2 ⟨a1, a2⟩) a d _ (pow_mono (by omega)))
    refine h2.trans ?_
    have h3 : 2 ^ (40 * i) / 2 ^ j ≤ 2 ^ (40 * i - 2 * i / 5) := by
      rw [Nat.pow_div (by omega) (by norm_num)]; exact pow_mono (by omega)
    rw [pow_add 2 (40 * i - 2 * i / 5) 5]
    norm_num
    omega
  refine (sum_le_sum hlev).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have g1 := geom_levels (i := i + 2) (e := 150) (by norm_num) (high i J h)
    (fun j hjm => ⟨(hj j hjm).1.1, (hj j hjm).2.1⟩)
  have g2 := sum_levels' (i := i) (high i J h) (fun j hjm => (hj j hjm).2.1)
    (fun _ => 2 ^ (40 * i - 2 * i / 5 + 5)) (fun _ _ => le_rfl)
  have g3 : 2 ^ 5 * 2 ^ (40 * (i + 2) - 150 + 1) ≤ 2 ^ (40 * i - 22) := by
    rw [← pow_add]; exact pow_mono (by omega)
  have g4 : 2 ^ (i / 50 + 6) * 2 ^ (40 * i - 2 * i / 5 + 5) ≤ 2 ^ (40 * i - 22) := by
    rw [← pow_add]; exact pow_mono (by omega)
  have g5 : 2 ^ (40 * i - 21) = 2 ^ (40 * i - 22) + 2 ^ (40 * i - 22) := by
    rw [← two_mul, ← pow_succ']; exact pe (by omega)
  rw [g5]
  exact Nat.add_le_add ((Nat.mul_le_mul_left _ g1).trans g3) (g2.trans g4)

/-- Blocks with few changes at the high levels. -/
theorem high_block {i J h : ℕ} {b : ℕ → Key → ZMod 2} (hb : SparseOne J b) (hi : 1000 ≤ i)
    (h1 : 2 ^ (16 * i) ≤ h) (h2 : h ≤ 2 ^ (40 * i)) (a d : ℤ)
    (hret : h = 2 ^ (40 * i) ∨ ∃ t₀ : ℕ, t₀ + h < 2 ^ (40 * i) ∧
      WI (act i J) (a + ((t₀ + h : ℕ) : ℤ) * d) = WI (act i J) (a + (t₀ : ℤ) * d)) :
    ∃ t₁, t₁ + h ≤ 2 ^ (40 * i) ∧ (changes (fun _ => ()) 0 (fun t : Fin h =>
      pert b (high i J h) (a + ((t₁ + (t : ℕ) : ℕ) : ℤ) * d))).card ≤ h / 2 ^ 20 + 2 := by
  have hpos : 0 < h := lt_of_lt_of_le (Nat.two_pow_pos _) h1
  have hs : ∀ j ∈ high i J h, (lv j).SlowR (lv j).D d := by
    intro j hj
    obtain ⟨h3, h4⟩ := mem_filter.1 hj
    obtain ⟨h5, h6⟩ := mem_act.1 h3
    rcases hret with rfl | ⟨t₀, -, h8⟩
    · exact absurd (by rw [← pow_add]; exact pow_mono (by omega)) h4
    · refine Lv.slowTop_of_return (lv_ok h5.1) hpos (dvd_L hpos ?_)
        (by simpa only [WI, h3, ite_true] using congrFun h8 j)
      have h9 : 2 ^ 100 * h ≤ 2 ^ 100 * 2 ^ (40 * j - 100) := by
        rw [← pow_add, show 100 + (40 * j - 100) = 40 * j by omega]
        exact (not_le.1 h4).le
      exact Nat.le_of_mul_le_mul_left h9 (Nat.two_pow_pos _)
  refine quiet_block (n := h / 2 ^ 20 + 1) hpos h2
    (fun t => pert b (high i J h) (a + (t : ℤ) * d)) (high_changes hb hi h1 a d hs) ?_
  have e1 : 2 ^ (40 * i) ≤ 2 * (2 ^ (40 * i) / h * h) := by
    have := Nat.lt_div_mul_add (a := 2 ^ (40 * i)) hpos
    have : 1 ≤ 2 ^ (40 * i) / h := Nat.div_pos h2 hpos
    have : h ≤ 2 ^ (40 * i) / h * h := Nat.le_mul_of_pos_left _ this
    omega
  have e2 : h ≤ 2 ^ 20 * (h / 2 ^ 20 + 1) := by omega
  have e3 : 2 ^ (40 * i) = 2 ^ 21 * 2 ^ (40 * i - 21) := by rw [← pow_add]; exact pe (by omega)
  have e4 : 2 ^ 21 * 2 ^ (40 * i - 21) ≤ 2 ^ 21 * (2 ^ (40 * i) / h * (h / 2 ^ 20 + 1)) := by
    rw [← e3]
    calc _ ≤ 2 * (2 ^ (40 * i) / h * h) := e1
      _ ≤ 2 * (2 ^ (40 * i) / h * (2 ^ 20 * (h / 2 ^ 20 + 1))) := by gcongr
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left e4 (Nat.two_pow_pos _)

/-- Words of the sparse bits of one level. -/
theorem level_words {i J h j : ℕ} {b : ℕ → Key → ZMod 2} (hb : SparseOne J b) (hi : 1000 ≤ i)
    (h2 : h ≤ 2 ^ (40 * i)) (hj : 1000 ≤ j) (hjJ : j ≤ J)
    (hji : j ≤ i + 2) (e : ℕ) (he : 2 ^ (40 * (j + e)) ≤ 2 ^ 100 * h) :
    Bd {w : Fin h → ZMod 2 | ∃ a d : ℤ, w = fun t : Fin h =>
      b j ((lv j).key (a + ((t : ℕ) : ℤ) * d))}
      (2 ^ (11 * i) + (h / 2 ^ 10 / 2 ^ e + h / 2 ^ (i / 5))) := by
  by_cases hc : i < 4 * j
  · let T := 2 ^ (40 * j - 150) + h / 2 ^ j
    have hbox := box_cost hi hj hji
    have hu : 2 * h ≤ 2 ^ (12 + e) * (h / 2 ^ 11 / 2 ^ e + 1) := by
      have := Nat.lt_div_mul_add (a := h) (show 0 < 2 ^ 11 * 2 ^ e by positivity)
      rw [← Nat.div_div_eq_div_mul] at this
      calc 2 * h ≤ 2 * (h / 2 ^ 11 / 2 ^ e * (2 ^ 11 * 2 ^ e) + 2 ^ 11 * 2 ^ e) := by gcongr
        _ = _ := by rw [pow_add]; ring
    refine (hbox.bind (G := fun B => {S : Fin h → ZMod 2 |
      (changes (fun (t : Fin h) (r : ℕ) => B r ⟨t, lt_of_lt_of_le t.2 h2⟩) 0 S).card ≤ 24 * T})
      (fun B _ => changes_bd _ hu) ?_).mono (fun w hw => hw) ?_
    · rintro w ⟨a, d, rfl⟩
      refine ⟨_, ⟨a, d, rfl⟩, ?_⟩
      exact Lv.level_changes (lv_ok hj) (b j) a d (m := h)
        (h2.trans (by change _ ≤ 2 ^ (480 * j); exact pow_mono (by omega)))
        (hb j (mem_lvls.2 ⟨hj, hjJ⟩) a d h (h2.trans (pow_mono (by omega))))
    · have hee : e ≤ i + 3 := by
        have h3 : 2 ^ (40 * (j + e)) ≤ 2 ^ (100 + 40 * i) := by
          rw [pow_add 2 100]; exact he.trans (Nat.mul_le_mul_left _ h2)
        have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h3
        omega
      have hL := small_lin i
      have a1 : 2 ^ (5 * i + 19) + 1 ≤ 2 ^ (11 * i) := by
        calc _ ≤ 2 ^ (5 * i + 19) + 2 ^ (5 * i + 19) := by gcongr; exact Nat.one_le_two_pow
          _ = 2 ^ (5 * i + 19 + 1) := by rw [pow_succ 2 (5 * i + 19)]; ring
          _ ≤ _ := pow_mono (by omega)
      have a2 : (12 + e) * (24 * 2 ^ (40 * j - 150)) ≤ h / 2 ^ 11 / 2 ^ e := by
        rw [Nat.div_div_eq_div_mul, Nat.le_div_iff_mul_le (by positivity)]
        have b1 : (12 + e) * 24 ≤ 2 ^ 9 * 2 ^ e := by
          have := lt_pow e
          have b2 : 12 + e ≤ 2 ^ 4 * 2 ^ e := by norm_num; omega
          calc _ ≤ (2 ^ 4 * 2 ^ e) * 2 ^ 5 := by gcongr; norm_num
            _ = _ := by ring
        have b3 : (12 + e) * (24 * 2 ^ (40 * j - 150)) * (2 ^ 11 * 2 ^ e) * 2 ^ 100 ≤
            h * 2 ^ 100 := by
          calc _ = ((12 + e) * 24) * (2 ^ (40 * j - 150) * (2 ^ 11 * 2 ^ e) * 2 ^ 100) := by ring
            _ ≤ (2 ^ 9 * 2 ^ e) * (2 ^ (40 * j - 150) * (2 ^ 11 * 2 ^ e) * 2 ^ 100) := by gcongr
            _ = 2 ^ (9 + e + (40 * j - 150 + (11 + e) + 100)) := by
                rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
            _ ≤ 2 ^ (40 * (j + e)) := pow_mono (by omega)
            _ ≤ _ := by rw [mul_comm h]; exact he
        exact Nat.le_of_mul_le_mul_right b3 (Nat.two_pow_pos _)
      have a3 : (12 + e) * (24 * (h / 2 ^ j)) ≤ h / 2 ^ (i / 5) := by
        rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
        have b1 : (12 + e) * 24 * 2 ^ (i / 5) ≤ 2 ^ j := by
          calc _ ≤ (5 * 2 ^ (i / 50 + 6)) * 2 ^ 5 * 2 ^ (i / 5) := by
                gcongr
                · omega
                · norm_num
            _ ≤ (2 ^ 3 * 2 ^ (i / 50 + 6)) * 2 ^ 5 * 2 ^ (i / 5) := by gcongr; norm_num
            _ = 2 ^ (3 + (i / 50 + 6) + 5 + i / 5) := by rw [← pow_add, ← pow_add, ← pow_add]
            _ ≤ _ := pow_mono (by omega)
        calc _ = (h / 2 ^ j) * ((12 + e) * 24 * 2 ^ (i / 5)) := by ring
          _ ≤ (h / 2 ^ j) * 2 ^ j := by gcongr
          _ ≤ _ := Nat.div_mul_le_self _ _
      have a4 : 2 * (h / 2 ^ 11 / 2 ^ e) ≤ h / 2 ^ 10 / 2 ^ e := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
          Nat.le_div_iff_mul_le (by positivity)]
        calc _ = h / (2 ^ 11 * 2 ^ e) * (2 ^ 11 * 2 ^ e) := by ring
          _ ≤ _ := Nat.div_mul_le_self _ _
      have a5 : (12 + e) * (24 * T) = (12 + e) * (24 * 2 ^ (40 * j - 150)) +
          (12 + e) * (24 * (h / 2 ^ j)) := by simp only [T]; ring
      rw [a5]
      omega
  · have hok := lv_ok hj
    refine ((Lv.period_keys (k := h) hok (lv_P hj).le).code (fun w t => b j (w t))
      (fun w hw => ?_)).mono (fun w hw => hw) ?_
    · obtain ⟨a, d, rfl⟩ := hw
      exact ⟨_, ⟨a, d, rfl⟩, rfl⟩
    · refine le_trans ?_ (Nat.le_add_right _ _)
      have h1 := al_five j
      rcases al_le j with h2 | h2
      · calc _ ≤ 2 ^ 4 * 2 ^ (41 * j - 160) := by norm_num; omega
          _ = 2 ^ (4 + (41 * j - 160)) := by rw [← pow_add]
          _ ≤ _ := pow_mono (by omega)
      · omega

theorem low_words {i J h : ℕ} {b : ℕ → Key → ZMod 2} (hb : SparseOne J b) (hi : 1000 ≤ i)
    (h1 : 2 ^ (16 * i) ≤ h) (h2 : h ≤ 2 ^ (40 * i)) :
    Bd {w : Fin h → ZMod 2 | ∃ a d : ℤ, w = fun t : Fin h =>
      pert b (low i J h) (a + ((t : ℕ) : ℤ) * d)} (h / 2 ^ 8) := by
  classical
  have hpos : 0 < h := lt_of_lt_of_le (Nat.two_pow_pos _) h1
  let E := (Nat.log 2 h + 100) / 40
  have hE : 2 ^ (40 * E) ≤ 2 ^ 100 * h := by
    calc _ ≤ 2 ^ (100 + Nat.log 2 h) := pow_mono (by omega)
      _ = 2 ^ 100 * 2 ^ Nat.log 2 h := by rw [pow_add]
      _ ≤ _ := by gcongr; exact Nat.pow_log_le_self 2 hpos.ne'
  have hlow : ∀ j ∈ low i J h, (1000 ≤ j ∧ j ≤ J) ∧ j ≤ i + 2 ∧ j ≤ E := by
    intro j hj
    obtain ⟨h3, h4⟩ := mem_filter.1 hj
    obtain ⟨h5, h6⟩ := mem_act.1 h3
    refine ⟨h5, h6, ?_⟩
    have h7 : 2 ^ (40 * j) < 2 ^ (100 + (Nat.log 2 h + 1)) := by
      rw [pow_add]
      exact lt_of_le_of_lt h4 (Nat.mul_lt_mul_of_pos_left
        (Nat.lt_pow_succ_log_self (by norm_num) h) (Nat.two_pow_pos _))
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h7
    omega
  have hpi := Bd.pi (low i J h) (fun j => {w : Fin h → ZMod 2 | ∃ a d : ℤ, w = fun t : Fin h =>
      b j ((lv j).key (a + ((t : ℕ) : ℤ) * d))})
      (fun j => 2 ^ (11 * i) + (h / 2 ^ 10 / 2 ^ (E - j) + h / 2 ^ (i / 5))) (fun _ => 0)
    (fun j hj => by
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hlow j hj
      exact level_words hb hi h2 a1 a2 a3 (E - j)
        (by rw [show j + (E - j) = E by omega]; exact hE))
  refine (hpi.code (fun w t => ∑ j ∈ low i J h, w j t) ?_).mono (fun w hw => hw) ?_
  · rintro w ⟨a, d, rfl⟩
    refine ⟨fun j => if j ∈ low i J h then fun t : Fin h =>
      b j ((lv j).key (a + ((t : ℕ) : ℤ) * d)) else 0,
      ⟨fun j hj => ⟨a, d, by simp only [hj, ite_true]⟩, fun j hj => by simp only [hj, ite_false]⟩, ?_⟩
    funext t
    unfold pert
    refine sum_congr rfl fun j hj => ?_
    simp only [hj, ite_true]
  · rw [sum_add_distrib, sum_add_distrib]
    have hI : ∀ j ∈ low i J h, j ≤ i + 2 := fun j hj => (hlow j hj).2.1
    have s1 := sum_levels' (i := i) (low i J h) hI (fun _ => 2 ^ (11 * i)) (fun _ _ => le_rfl)
    have s2 := sum_levels' (i := i) (low i J h) hI (fun _ => h / 2 ^ (i / 5)) (fun _ _ => le_rfl)
    have s3 : ∑ j ∈ low i J h, h / 2 ^ 10 / 2 ^ (E - j) ≤ h / 2 ^ 10 * 2 := by
      calc _ = ∑ e ∈ (low i J h).image fun j => E - j, h / 2 ^ 10 / 2 ^ e := by
            rw [sum_image]
            intro x hx y hy hxy
            have a1 := (hlow x hx).2.2
            have a2 := (hlow y hy).2.2
            simp only at hxy
            omega
        _ ≤ ∑ e ∈ range (E + 1), h / 2 ^ 10 / 2 ^ e := by
            apply sum_le_sum_of_subset
            intro x hx
            obtain ⟨j, -, rfl⟩ := mem_image.1 hx
            exact mem_range.2 (by omega)
        _ ≤ h / 2 ^ 10 * 2 / (2 - 1) := Nat.geom_sum_le le_rfl _ _
        _ = _ := by simp
    have t1 : 2 ^ (i / 50 + 6) * 2 ^ (11 * i) ≤ h / 2 ^ 10 := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← pow_add, ← pow_add]
      exact (pow_mono (by omega)).trans h1
    have t2 : 2 ^ (i / 50 + 6) * (h / 2 ^ (i / 5)) ≤ h / 2 ^ 10 := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
      calc _ = h / 2 ^ (i / 5) * (2 ^ (i / 50 + 6) * 2 ^ 10) := by ring
        _ ≤ h / 2 ^ (i / 5) * 2 ^ (i / 5) := by
            rw [← pow_add]; exact Nat.mul_le_mul_left _ (pow_mono (by omega))
        _ ≤ _ := Nat.div_mul_le_self _ _
    have t3 : 4 * (h / 2 ^ 10) ≤ h / 2 ^ 8 := by omega
    have := s1.trans t1
    have := s2.trans t2
    omega

/-- Between two returns of the labels the sparse part takes few words on a suitable block. -/
theorem pert_family {i J h : ℕ} {b : ℕ → Key → ZMod 2} (hb : SparseOne J b) (hi : 1000 ≤ i)
    (h1 : 2 ^ (16 * i) ≤ h) (h2 : h ≤ 2 ^ (40 * i)) :
    ∃ P : Set (Fin h → ZMod 2), Bd P (h / 2 ^ 7) ∧ ∀ a d : ℤ,
      (h = 2 ^ (40 * i) ∨ ∃ t₀ : ℕ, t₀ + h < 2 ^ (40 * i) ∧
        WI (act i J) (a + ((t₀ + h : ℕ) : ℤ) * d) = WI (act i J) (a + (t₀ : ℤ) * d)) →
      ∃ t₁, t₁ + h ≤ 2 ^ (40 * i) ∧ (fun t : Fin h =>
        pert b (act i J) (a + ((t₁ + (t : ℕ) : ℕ) : ℤ) * d)) ∈ P := by
  have hbig : 2 ^ 1000 ≤ h := (pow_mono (by omega)).trans h1
  have hbig' : 2 ^ 20 ≤ h := (pow_mono (by norm_num)).trans hbig
  have hu : 2 * h ≤ 2 ^ 11 * (h / 2 ^ 10 + 1) := by omega
  refine ⟨{w | ∃ p ∈ {w : Fin h → ZMod 2 | ∃ a d : ℤ, w = fun t : Fin h =>
      pert b (low i J h) (a + ((t : ℕ) : ℤ) * d)} ×ˢ
      {S : Fin h → ZMod 2 | (changes (fun _ => ()) 0 S).card ≤ h / 2 ^ 20 + 2},
      w = p.1 + p.2}, ?_, ?_⟩
  · refine (((low_words hb hi h1 h2).prod (changes_bd (s := h / 2 ^ 20 + 2)
      (fun _ => ()) hu)).code
      (fun p => p.1 + p.2) (fun w hw => ?_)).mono (fun w hw => hw) ?_
    · exact hw
    · omega
  · intro a d hret
    obtain ⟨t₁, h3, h4⟩ := high_block hb hi h1 h2 a d hret
    refine ⟨t₁, h3, (_, _), ⟨⟨a + (t₁ : ℤ) * d, d, rfl⟩, h4⟩, ?_⟩
    funext t
    simp only [Pi.add_apply]
    rw [pert_split b i J h]
    congr 2
    push_cast; ring

end Erdos187Cohen
