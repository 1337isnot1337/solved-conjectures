import Conjectures.BugeaudCantorSelfNormal.Words
import Conjectures.PisotRajchmanNormality.Parry
import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Occurrences of a word and reduction to full words

Lowering the last nonzero letter of an admissible word gives a full word. This changes the number
of occurrences of a fixed word `w` by at most the length of `w`.
-/

open Set PisotRajchmanNormality MeasureTheory

namespace BugeaudCantorSelfNormal

/-- The cylinder of a word: the points of `[0, 1)` whose expansion starts with it. -/
def cyl (b : ℝ) (w : List ℕ) : Set ℝ := {x | x ∈ Ico (0 : ℝ) 1 ∧ digs b w.length x = w}

/-- The number of occurrences of `w` in `v`, with overlaps. -/
def occ (w v : List ℕ) : ℕ := ((Finset.range (v.length + 1)).filter fun i => w <+: v.drop i).card

lemma drop_digs (b : ℝ) {n i : ℕ} (hi : i ≤ n) (x : ℝ) :
    (digs b n x).drop i = digs b (n - i) ((greedy b)^[i] x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [digs_add, List.drop_left' (length_digs b i x), Nat.add_sub_cancel_left]

lemma prefix_digs_iff {b : ℝ} {w : List ℕ} {n : ℕ} {x : ℝ} :
    w <+: digs b n x ↔ w.length ≤ n ∧ digs b w.length x = w := by
  constructor
  · intro h
    have h1 : w.length ≤ n := by simpa using h.length_le
    refine ⟨h1, ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [digs_add] at h
    exact (List.prefix_of_prefix_length_le h (List.prefix_append _ _) (by simp)).eq_of_length
      (by simp) |>.symm
  · rintro ⟨h1, h2⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [digs_add, h2]
    exact List.prefix_append _ _

lemma occ_digs {b : ℝ} {w : List ℕ} (hw : w ≠ []) (n : ℕ) (x : ℝ) :
    occ w (digs b n x) = ((Finset.range n).filter fun i =>
      i + w.length ≤ n ∧ digs b w.length ((greedy b)^[i] x) = w).card := by
  have h0 : 0 < w.length := List.length_pos_iff.2 hw
  unfold occ
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, length_digs]
  constructor
  · rintro ⟨h1, h2⟩
    rw [drop_digs b (by omega), prefix_digs_iff] at h2
    exact ⟨by omega, by omega, h2.2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, by rw [drop_digs b (by omega), prefix_digs_iff]; exact ⟨by omega, h3⟩⟩

lemma iterate_mem_Ico {b : ℝ} {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    (greedy b)^[n] x ∈ Ico (0 : ℝ) 1 := by
  cases n with
  | zero => exact hx
  | succ n => exact iterate_greedy_mem' b x n.succ_pos

lemma birkhoffSum_cyl {b : ℝ} (w : List ℕ) (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    birkhoffSum (greedy b) ((cyl b w).indicator (1 : ℝ → ℝ)) n x
      = ((Finset.range n).filter fun i => digs b w.length ((greedy b)^[i] x) = w).card := by
  classical
  unfold birkhoffSum
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := iterate_mem_Ico (b := b) hx i
  by_cases h1 : digs b w.length ((greedy b)^[i] x) = w
  · rw [ite_eq_left h1, indicator_of_mem (show _ ∈ cyl b w from ⟨h, h1⟩)]; rfl
  · rw [ite_eq_right h1, indicator_of_notMem fun h2 : _ ∈ cyl b w => h1 h2.2]

lemma occ_le_birkhoffSum {b : ℝ} {w : List ℕ} (hw : w ≠ []) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) :
    (occ w (digs b n x) : ℝ) ≤ birkhoffSum (greedy b) ((cyl b w).indicator (1 : ℝ → ℝ)) n x := by
  classical
  rw [birkhoffSum_cyl w n hx, occ_digs hw]
  refine Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.2⟩

lemma birkhoffSum_le_occ {b : ℝ} {w : List ℕ} (hw : w ≠ []) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) :
    birkhoffSum (greedy b) ((cyl b w).indicator (1 : ℝ → ℝ)) n x
      ≤ occ w (digs b n x) + w.length := by
  classical
  rw [birkhoffSum_cyl w n hx, occ_digs hw]
  have : ((Finset.range n).filter fun i => digs b w.length ((greedy b)^[i] x) = w)
      ⊆ ((Finset.range n).filter fun i =>
        i + w.length ≤ n ∧ digs b w.length ((greedy b)^[i] x) = w)
        ∪ Finset.Ico (n - w.length) n := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hi ⊢
    by_cases h : i + w.length ≤ n
    · exact Or.inl ⟨hi.1, h, hi.2⟩
    · exact Or.inr ⟨by omega, hi.1⟩
  have h2 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  rw [Nat.card_Ico] at h2
  have h3 : n - (n - w.length) ≤ w.length := by omega
  exact_mod_cast h2.trans (Nat.add_le_add_left h3 _)

/-- Changing one letter changes the number of occurrences of `w` by at most its length. -/
lemma occ_le_of_differ {w v v' : List ℕ} (hl : v.length = v'.length) (j : ℕ)
    (h : ∀ i, i ≠ j → v[i]? = v'[i]?) : occ w v ≤ occ w v' + w.length := by
  classical
  unfold occ
  rw [hl]
  have : ((Finset.range (v'.length + 1)).filter fun i => w <+: v.drop i)
      ⊆ ((Finset.range (v'.length + 1)).filter fun i => w <+: v'.drop i)
        ∪ Finset.Ioc (j - w.length) j ∪ (if j < w.length then {0} else ∅) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ioc] at hi ⊢
    by_cases h1 : i ≤ j ∧ j < i + w.length
    · by_cases h2 : i = 0
      · right; subst h2; rw [ite_eq_left (by omega)]; simp
      · left; right; omega
    · refine Or.inl (Or.inl ⟨hi.1, ?_⟩)
      have h3 := hi.2
      rw [List.prefix_iff_getElem?] at h3 ⊢
      intro t ht
      rw [← h3 t ht, List.getElem?_drop, List.getElem?_drop]
      exact (h _ (by omega)).symm
  refine (Finset.card_le_card this).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  have h4 := Finset.card_union_le ((Finset.range (v'.length + 1)).filter fun i => w <+: v'.drop i)
    (Finset.Ioc (j - w.length) j)
  rw [Nat.card_Ioc] at h4
  split_ifs with h5
  · simp only [Finset.card_singleton]; omega
  · simp only [Finset.card_empty]; omega

section

variable {b : ℝ} (hb : 1 < b)
include hb

lemma digs_cons (n a : ℕ) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    digs b (n + 1) (b⁻¹ * (a + y)) = a :: digs b n y := by
  have hb0 : b ≠ 0 := by linarith
  rw [digs, greedy_digit hb _ hy, mul_inv_cancel_left₀ hb0, add_comm,
    Nat.floor_add_natCast hy.1, Nat.floor_eq_zero.2 hy.2, zero_add]

lemma zero_mem_full (n : ℕ) : (0 : ℝ) ∈ full b n := by
  have hb0 : 0 < b := by linarith
  induction n with
  | zero => simp [full]
  | succ n ih =>
    refine (mem_full_succ hb).2 ⟨0, 0, ih, ?_, by simp⟩
    have : (b⁻¹) ^ n ≤ 1 := pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hb).le
    rw [Nat.cast_zero, zero_add, zero_add]; linarith

lemma mem_Ico_of_full {n : ℕ} {u : ℝ} (hu : u ∈ full b n) : u ∈ Ico (0 : ℝ) 1 :=
  have h := (mem_full_iff hb).1 hu
  ⟨h.nonneg, h.lt_one hb⟩

omit hb in
/-- The possible decreases of the value. -/
noncomputable def drops (b : ℝ) (n : ℕ) : Finset ℝ :=
  insert 0 ((Finset.range n).image fun j => (b⁻¹) ^ (j + 1))

omit hb in
lemma card_drops (b : ℝ) (n : ℕ) : (drops b n).card ≤ n + 1 := by
  refine (Finset.card_insert_le _ _).trans ?_
  have := Finset.card_image_le (s := Finset.range n) (f := fun j => (b⁻¹) ^ (j + 1))
  rw [Finset.card_range] at this; omega

/-- **Reduction to a full word.** -/
theorem exists_reduce (n : ℕ) : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → ∃ v ∈ full b n,
    (∃ s ∈ drops b n, val b (digs b n x) = v + s) ∧
    (val b (digs b n x) ≠ 0 → v + (b⁻¹) ^ n ≤ val b (digs b n x)) ∧
    ∃ j : ℕ, ∀ i : ℕ, i ≠ j → (digs b n x)[i]? = (digs b n v)[i]? := by
  have hb0 : 0 < b := by linarith
  have hbi : 0 < b⁻¹ := by positivity
  induction n with
  | zero =>
    intro x _
    exact ⟨0, by simp [full], ⟨0, by simp [drops], by simp [digs, val]⟩, fun h => by
      simp [digs, val] at h, 0, fun i _ => by simp [digs]⟩
  | succ n ih =>
    intro x hx
    have hT := greedy_mem b x
    set a := ⌊b * x⌋₊ with ha
    have hd : digs b (n + 1) x = a :: digs b n (greedy b x) := rfl
    have hv : val b (digs b (n + 1) x) = b⁻¹ * (a + val b (digs b n (greedy b x))) := rfl
    have hpn : (b⁻¹) ^ n ≤ 1 := pow_le_one₀ hbi.le (inv_lt_one_of_one_lt₀ hb).le
    have hax : (a : ℝ) + greedy b x ≤ b := by
      rw [ha, nfloor_add_greedy hb0.le hx.1]
      calc b * x ≤ b * 1 := by gcongr; exact hx.2
        _ = b := mul_one b
    by_cases h0 : val b (digs b n (greedy b x)) = 0
    · have h1 := digs_val hb n hT
      rw [h0] at h1
      rcases Nat.eq_zero_or_pos a with h2 | h2
      · refine ⟨0, zero_mem_full hb _, ⟨0, by simp [drops], ?_⟩, fun h => ?_, 0, fun i _ => ?_⟩
        · rw [hv, h0, h2]; simp
        · rw [hv, h0, h2] at h; simp at h
        · have h3 := digs_cons hb n 0 (y := 0) (by simp)
          rw [Nat.cast_zero, zero_add, mul_zero] at h3
          rw [hd, h2, h3, h1]
      · have hc : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub h2, Nat.cast_one]
        refine ⟨b⁻¹ * ((a - 1 : ℕ) + 0), (mem_full_succ hb).2
          ⟨a - 1, 0, zero_mem_full hb n, ?_, rfl⟩, ⟨b⁻¹, ?_, ?_⟩, fun _ => ?_, 0, fun i hi => ?_⟩
        · rw [hc]; linarith [hT.1]
        · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨0, by simp, by simp⟩)
        · rw [hv, h0, hc]; ring
        · rw [hv, h0, hc, pow_succ]
          have : (b⁻¹) ^ n * b⁻¹ ≤ 1 * b⁻¹ := by gcongr
          linarith
        · rw [digs_cons hb n _ (by simp), hd, h1]
          obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
          simp
    · obtain ⟨v, hvf, ⟨s, hs, hsv⟩, hle, j, hj⟩ := ih hT
      have hle := hle h0
      have h3 := val_digs_le hb n hT
      refine ⟨b⁻¹ * (a + v), (mem_full_succ hb).2 ⟨a, v, hvf, by linarith, rfl⟩,
        ⟨b⁻¹ * s, ?_, by rw [hv, hsv]; ring⟩, fun _ => ?_, j + 1, fun i hi => ?_⟩
      · rcases Finset.mem_insert.1 hs with rfl | hs
        · simp [drops]
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
          refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨k + 1, ?_, by simp only [pow_succ]; ring⟩)
          simp only [Finset.mem_range] at hk ⊢; omega
      · rw [hv, pow_succ]
        have : b⁻¹ * (v + (b⁻¹) ^ n) ≤ b⁻¹ * val b (digs b n (greedy b x)) := by gcongr
        linarith
      · rw [digs_cons hb n _ (mem_Ico_of_full hb hvf), hd]
        cases i with
        | zero => simp
        | succ i => simpa using hj i (by omega)

lemma ordConnected_cyl (w : List ℕ) : (cyl b w).OrdConnected := by
  refine ⟨fun x hx z hz y hy => ⟨⟨hx.1.1.trans hy.1, hy.2.trans_lt hz.1.2⟩, ?_⟩⟩
  rw [digs_eq_of_between hb hx.1.1 hy.1 hy.2 (hx.2.trans hz.2.symm), hz.2]

lemma measurableSet_cyl (w : List ℕ) : MeasurableSet (cyl b w) :=
  (ordConnected_cyl hb w).measurableSet

end

end BugeaudCantorSelfNormal
