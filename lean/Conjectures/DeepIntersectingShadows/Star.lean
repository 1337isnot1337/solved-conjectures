import Conjectures.DeepIntersectingShadows.Reverse
import Mathlib.Tactic.FieldSimp

/-!
# Increasing candidate scores and the full star
-/

open Finset

namespace DeepIntersectingShadows

/-- Consecutive differences beyond the middle of an odd row. -/
def df (h l : ℕ) : ℤ := ch (2 * h + 1) (h + l) - ch (2 * h + 1) (h + l + 1)

lemma df_mul (h l : ℕ) : ((h + l + 1 : ℕ) : ℤ) * df h l = 2 * l * ch (2 * h + 1) (h + l) := by
  have := ch_mul (2 * h + 1) (h + l + 1)
  rw [show (h : ℤ) + l + 1 - 1 = h + l by ring] at this
  rw [df]
  push_cast at this ⊢
  linear_combination -this

lemma df_nonneg (h l : ℕ) : 0 ≤ df h l := by
  have h1 := df_mul h l
  have h2 : 0 ≤ 2 * (l : ℤ) * ch (2 * h + 1) (h + l) := mul_nonneg (by positivity) (ch_nonneg _ _)
  rw [← h1] at h2
  exact nonneg_of_mul_nonneg_right h2 (by positivity)

lemma df_one_pos (h : ℕ) : 0 < df h 1 := by
  have h1 := df_mul h 1
  have h2 : 0 < 2 * ((1 : ℕ) : ℤ) * ch (2 * h + 1) (h + (1 : ℕ)) :=
    mul_pos (by simp) (ch_pos (by positivity) (by push_cast; omega))
  rw [← h1] at h2
  exact pos_of_mul_pos_right h2 (by positivity)

/-- The sequence `df h l / l` does not increase. -/
lemma df_ratio (h : ℕ) {l : ℕ} : (l : ℤ) * df h (l + 1) ≤ (l + 1) * df h l := by
  have h1 := df_mul h l
  have h2 := df_mul h (l + 1)
  have h3 : ch (2 * h + 1) (h + (l + 1 : ℕ)) ≤ ch (2 * h + 1) (h + l) := by
    have := df_nonneg h l
    rw [df] at this
    push_cast
    rw [← add_assoc]
    linarith
  have hp : (0 : ℤ) < (h + l + 1 : ℕ) := by positivity
  refine le_of_mul_le_mul_left ?_ hp
  have h4 : ((h + l + 1 : ℕ) : ℤ) * (l * df h (l + 1)) ≤ ((h + (l + 1) + 1 : ℕ) : ℤ) *
      (l * df h (l + 1)) := by
    refine mul_le_mul_of_nonneg_right (by push_cast; omega) (mul_nonneg (by positivity)
      (df_nonneg _ _))
  have h5 : 2 * (l : ℤ) * (l + 1) * ch (2 * h + 1) (h + (l + 1 : ℕ)) ≤
      2 * (l : ℤ) * (l + 1) * ch (2 * h + 1) (h + l) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  push_cast at *
  nlinarith

/-- The central cost of dropping a trace, for `k ≥ 1`. -/
def cu (h k : ℕ) : ℤ := ch (2 * h + 1) (h + 1) - ch (2 * h + 1) (h + k)

lemma cu_succ (h k : ℕ) : cu h (k + 1) = cu h k + df h k := by
  rw [cu, cu, df]; push_cast; rw [← add_assoc]; ring

lemma cu_one (h : ℕ) : cu h 1 = 0 := by rw [cu]; push_cast; ring

lemma cu_pos (h : ℕ) {k : ℕ} (hk : 2 ≤ k) : 0 < cu h k := by
  induction k, hk using Nat.le_induction with
  | base => rw [cu_succ, cu_one, zero_add]; exact df_one_pos h
  | succ k _ ih => rw [cu_succ]; have := df_nonneg h k; omega

lemma df_lt_cu (h : ℕ) {k : ℕ} (hk : 2 ≤ k) : ((k : ℤ) - 1) * df h k < 2 * cu h k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [cu_succ, cu_one, zero_add]
    have h1 := df_mul h 1
    have h2 := df_mul h 2
    have h3 := df_one_pos h
    have h4 : ch (2 * h + 1) (h + (2 : ℕ)) < ch (2 * h + 1) (h + (1 : ℕ)) := by
      rw [df] at h3; push_cast at h3 ⊢
      rw [show (h : ℤ) + 1 + 1 = h + 2 by ring] at h3; linarith
    push_cast at h1 h2 h4 ⊢
    have hp : (0 : ℤ) < h + 2 + 1 := by positivity
    refine lt_of_mul_lt_mul_left ?_ hp.le
    nlinarith
  | succ k hk ih =>
    rw [cu_succ]
    have := df_ratio h (l := k)
    push_cast
    nlinarith

lemma wt_central {t r k i : ℕ} (hi : i + 1 ≤ r) :
    wt (r + t) k (2 * (r - (i + 1)) + 1) (t + i + 1) = cu (r - (i + 1)) k ∧
    wt (r + t) k (2 * (r - (i + 1)) + 1) (t + i) = cu (r - (i + 1)) k + df (r - (i + 1)) k := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show i + 1 + h - (i + 1) = h by omega, wt, wt, cu, df]
  have e : ch (2 * h + 1) h = ch (2 * h + 1) (h + 1) := ch_symm' (by push_cast; ring)
  push_cast
  rw [show (i : ℤ) + 1 + h + t - (t + i + 1) = h by ring,
    show (i : ℤ) + 1 + h + t + k - (t + i + 1) = h + k by ring,
    show (i : ℤ) + 1 + h + t - (t + i) = h + 1 by ring,
    show (i : ℤ) + 1 + h + t + k - (t + i) = h + k + 1 by ring, e]
  exact ⟨rfl, by ring⟩

/-- The increment of the candidate scores in terms of binomial differences. -/
lemma c_step' {t r k i : ℕ} (hi : i + 1 ≤ r) (ht : 1 ≤ t) :
    ((t + 2 * i + 1 : ℕ) : ℤ) * (c t r k (i + 1) - c t r k i) =
      ((t + 2 * i + 1).choose (i + 1) : ℤ) *
        ((t - 1 : ℕ) * cu (r - (i + 1)) k - (i + 1 : ℕ) * df (r - (i + 1)) k) := by
  rw [c_step hi, (wt_central hi).1, (wt_central hi).2]
  push_cast [Nat.cast_sub ht]
  ring

lemma c_step_sign {t r k i : ℕ} (hi : i + 1 ≤ r) (ht : 1 ≤ t) :
    (c t r k i < c t r k (i + 1) ↔
      ((i + 1 : ℕ) : ℤ) * df (r - (i + 1)) k < (t - 1 : ℕ) * cu (r - (i + 1)) k) ∧
    (c t r k (i + 1) < c t r k i ↔
      ((t - 1 : ℕ) : ℤ) * cu (r - (i + 1)) k < (i + 1 : ℕ) * df (r - (i + 1)) k) := by
  have h := c_step' (t := t) (k := k) hi ht
  have hP : (0 : ℤ) < (t + 2 * i + 1).choose (i + 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hm : (0 : ℤ) < (t + 2 * i + 1 : ℕ) := by positivity
  constructor
  · rw [← sub_pos, ← mul_pos_iff_of_pos_left hm, h, mul_pos_iff_of_pos_left hP, sub_pos]
  · have h' : ((t + 2 * i + 1 : ℕ) : ℤ) * (c t r k i - c t r k (i + 1)) =
      ((t + 2 * i + 1).choose (i + 1) : ℤ) *
        ((i + 1 : ℕ) * df (r - (i + 1)) k - (t - 1 : ℕ) * cu (r - (i + 1)) k) := by
      linear_combination -h
    rw [← sub_pos, ← mul_pos_iff_of_pos_left hm, h', mul_pos_iff_of_pos_left hP, sub_pos]

/-- The scores increase strictly while `2 i ≤ (t - 1) (k - 1)`. -/
lemma c_lt {t r k i : ℕ} (hi : i + 1 ≤ r) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (h : 2 * (i + 1) ≤ (t - 1) * (k - 1)) : c t r k i < c t r k (i + 1) := by
  rw [(c_step_sign hi ht).1]
  have h1 := df_lt_cu (r - (i + 1)) hk
  have h2 := cu_pos (r - (i + 1)) hk
  have h3 : 2 * ((i + 1 : ℕ) : ℤ) ≤ (t - 1 : ℕ) * (k - 1) := by
    have : ((2 * (i + 1) : ℕ) : ℤ) ≤ ((t - 1) * (k - 1) : ℕ) := by exact_mod_cast h
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at this ⊢
    exact this
  have hk' : (0 : ℤ) < k - 1 := by omega
  refine lt_of_mul_lt_mul_left ?_ hk'.le
  have h4 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℤ) < (i + 1 : ℕ))
  have h5 := mul_le_mul_of_nonneg_right h3 h2.le
  nlinarith

/-- For `t = 1` or `k = 1` the scores do not increase. -/
lemma c_le_of_eq_one {t r k i : ℕ} (hi : i + 1 ≤ r) (ht : 1 ≤ t)
    (h : t = 1 ∨ k = 1) : c t r k (i + 1) ≤ c t r k i := by
  rw [← not_lt, (c_step_sign hi ht).1, not_lt]
  have h1 : ((t - 1 : ℕ) : ℤ) * cu (r - (i + 1)) k = 0 := by
    rcases h with rfl | rfl
    · simp
    · rw [cu_one, mul_zero]
  rw [h1]
  exact mul_nonneg (by positivity) (df_nonneg _ _)

lemma c_zero_pos (t r : ℕ) {k : ℕ} (hk : 2 ≤ k) : 0 < c t r k 0 := by
  have h := cu_pos r hk
  rw [c_zero]
  rw [cu] at h
  rwa [ch_symm' (by push_cast; ring : (r : ℤ) + (r + 1) = (2 * r + 1 : ℕ))]

/-- An admissible family whose central pivotal traces form a full layer is a candidate. -/
lemma eq_cand_of_full {t i : ℕ} (ht : 1 ≤ t) {T : Finset (Finset ℕ)}
    (hT : Adm t (range (t + 2 * (i + 1))) T) (hs : Shifted T)
    (hf : ∀ X ⊆ range (t + 2 * i + 1), #X = t + i → X ∈ piv (t + 2 * i + 1) T) :
    T = cand t (i + 1) := by
  have e : t + 2 * (i + 1) = t + 2 * i + 1 + 1 := by ring
  have h1 : cand t (i + 1) ⊆ T := by
    intro X hX
    obtain ⟨hX1, hX2⟩ := mem_cand.1 hX
    have hY1 : X.erase (t + 2 * i + 1) ⊆ range (t + 2 * i + 1) :=
      erase_subset_range (by rwa [← e])
    have hc := pred_card_le_card_erase (s := X) (a := t + 2 * i + 1)
    obtain ⟨Y, hY, hYc⟩ := exists_subset_card_eq (s := X.erase (t + 2 * i + 1)) (n := t + i)
      (by omega)
    have h2 := (mem_piv.1 (hf Y (hY.trans hY1) hYc)).2.2
    by_cases h3 : t + 2 * i + 1 ∈ X
    · exact hT.up _ h2 _ (insert_subset h3 (hY.trans (erase_subset _ _))) hX1
    · rw [erase_eq_of_notMem h3] at hY hY1
      obtain ⟨p, hp, hpY⟩ : ∃ p ∈ X, p ∉ Y := by
        by_contra hh; push Not at hh
        have := card_le_card (show X ⊆ Y from hh); omega
      have hpm := mem_range.1 (hY1 hp)
      have hmY : t + 2 * i + 1 ∉ Y := fun h => h3 (hY h)
      have hp' : p ∉ insert (t + 2 * i + 1) Y := by simp [hpY, hpm.ne]
      have h4 := hs _ h2 p _ hpm (mem_insert_self _ _) hp'
      rw [sw_eq_insert (mem_insert_self _ _) hp', erase_insert hmY] at h4
      exact hT.up _ h4 _ (insert_subset hp hY) hX1
  refine Subset.antisymm (fun X hX => ?_) h1
  have hXs := hT.sub _ hX
  refine mem_cand.2 ⟨hXs, ?_⟩
  by_contra hlt
  obtain ⟨X', hX1, hX2, hXc⟩ := exists_subsuperset_card_eq (n := t + i) hXs (by omega)
    (by rw [card_range]; omega)
  have hX' := hT.up _ hX _ hX1 hX2
  obtain ⟨V, hV, hVc⟩ := exists_subset_card_eq (s := X') (n := t - 1) (by omega)
  have hYs : range (t + 2 * (i + 1)) \ X' ∪ V ⊆ range (t + 2 * (i + 1)) :=
    union_subset sdiff_subset (hV.trans hX2)
  have hYc : #(range (t + 2 * (i + 1)) \ X' ∪ V) = t + (i + 1) := by
    rw [card_union_of_disjoint (disjoint_of_subset_right hV sdiff_disjoint),
      card_sdiff_of_subset hX2, card_range]
    omega
  have h2 := hT.int _ hX' _ (h1 (mem_cand.2 ⟨hYs, hYc.ge⟩))
  have h3 : X' ∩ (range (t + 2 * (i + 1)) \ X' ∪ V) ⊆ V := fun x hx => by
    rw [mem_inter, mem_union, mem_sdiff] at hx
    exact hx.2.resolve_left fun h => h.2 hx.1
  have := card_le_card h3
  omega

/-- While the candidate scores increase, the last candidate is the only optimal shifted family. -/
theorem tight {t r k : ℕ} (ht : 1 ≤ t) (hk : 2 ≤ k) : ∀ i ≤ r,
    (∀ j < i, c t r k j < c t r k (j + 1)) →
    ∀ T, Adm t (range (t + 2 * i)) T → Shifted T →
    W (r + t) k (2 * r + 1 - 2 * i) T ≤ c t r k i ∧
      (W (r + t) k (2 * r + 1 - 2 * i) T = c t r k i → T = cand t i) := by
  intro i
  induction i with
  | zero =>
    intro _ _ T hT _
    have := W_base (r := r) (k := k) hT
    refine ⟨this.1, fun h => this.2 ?_⟩
    simp only [mul_zero, tsub_zero] at h
    rw [h]
    exact c_zero_pos t r hk
  | succ i ih =>
    intro hi hc T hT hs
    obtain ⟨T₁, h1, h2, h3⟩ := step_mid (k := k) ht hi hT hs
    obtain ⟨T₂, h4, h5, h6⟩ := step_off (k := k) ht (by omega : i ≤ r) h1 h2
    have h7 := (ih (by omega) (fun j hj => hc j (by omega)) T₂ h4 h5).1
    have hd := hc i (by omega)
    have hP : (0 : ℤ) < (t + 2 * i + 1).choose (i + 1) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hle := card_mid_le t i T
    have h9 : (#(mid t (t + 2 * i + 1) T) : ℤ) ≤ (t + 2 * i + 1).choose (i + 1) := by
      exact_mod_cast hle
    have h10 := mul_le_mul_of_nonneg_right h9 (sub_pos.2 hd).le
    refine ⟨?_, fun h => ?_⟩
    · have := le_of_mul_le_mul_left (h3.trans h10) hP
      linarith
    · have h11 := mul_le_mul_of_nonneg_left (show c t r k (i + 1) - c t r k i ≤
        W (r + t) k (2 * r + 1 - 2 * (i + 1)) T - W (r + t) k (2 * r - 2 * i) T₁ by linarith) hP.le
      have h12 := le_of_mul_le_mul_right (h11.trans h3) (sub_pos.2 hd)
      have h13 : #(mid t (t + 2 * i + 1) T) = (t + 2 * i + 1).choose (i + 1) := by
        exact le_antisymm hle (by exact_mod_cast h12)
      have h14 : mid t (t + 2 * i + 1) T = powersetCard (t + i) (range (t + 2 * i + 1)) := by
        refine eq_of_subset_of_card_le (fun X hX => ?_) ?_
        · obtain ⟨h1, h2⟩ := mem_mid.1 hX
          exact mem_powersetCard.2 ⟨(mem_piv.1 h1).1, by omega⟩
        · rw [h13, card_powersetCard, card_range,
            Nat.choose_symm_of_eq_add (by omega : t + 2 * i + 1 = (t + i) + (i + 1))]
      exact eq_cand_of_full ht hT hs fun X hX hXc =>
        (mem_mid.1 (h14 ▸ mem_powersetCard.2 ⟨hX, hXc⟩ : X ∈ mid t (t + 2 * i + 1) T)).1

/-- A shifted optimal family has the lower level of the full star when the scores increase. -/
theorem shifted_full {t r k : ℕ} (ht : 1 ≤ t) (hk : 2 ≤ k)
    (hc : ∀ j < r, c t r k j < c t r k (j + 1)) {T : Finset (Finset ℕ)}
    (hT : Adm t (range (2 * r + t + 1)) T) (hs : Shifted T)
    (hW : W (r + t) k 0 T = c t r k r)
    (hmax : ∀ T, Adm t (range (2 * r + t + 1)) T → W (r + t) k 0 T ≤ c t r k r) :
    lvl (r + t) T = star (2 * r + t + 1) (r + t) (t + r) (range (t + 2 * r)) := by
  set m := 2 * r + t with hm
  set G := gen (m + 1) (r + t) T with hG
  have hGl : lvl (r + t) G = lvl (r + t) T := lvl_gen hT.sub
  have hGa : Adm t (range (m + 1)) G := adm_gen fun X hX Y hY =>
    hT.int _ (mem_lvl.1 hX).1 _ (mem_lvl.1 hY).1
  have hGW : W (r + t) k 0 G = c t r k r := by
    refine le_antisymm (hmax _ hGa) ?_
    rw [← hW, W_full, W_full, hGl]
    have : #(lvl (r + t + k) G) ≤ #(lvl (r + t + k) T) :=
      card_le_card (filter_subset_filter _ (gen_subset hT))
    omega
  -- the generated family is shifted
  have hGs : Shifted G := by
    intro Y hY p q hpq hq hp
    obtain ⟨h1, X, hX, hXY⟩ := mem_gen.1 hY
    have hqm := h1 hq
    have hpm : p ∈ range (m + 1) := by rw [mem_range] at hqm ⊢; omega
    refine mem_gen.2 ⟨sw_subset hpm hqm h1, ?_⟩
    by_cases hqX : q ∈ X
    · refine ⟨sw p q X, mem_lvl.2 ⟨hs _ (mem_lvl.1 hX).1 p q hpq hqX fun h => hp (hXY h), ?_⟩,
        sw_mono hXY⟩
      rw [card_sw]; exact (mem_lvl.1 hX).2
    · refine ⟨X, hX, fun x hx => ?_⟩
      have h2 : x ≠ p := fun h => hp (hXY (h ▸ hx))
      have h3 : x ≠ q := fun h => hqX (h ▸ hx)
      exact (mem_sw_of_ne h2 h3).2 (hXY hx)
  -- its last coordinate is only pivotal just below the lower level
  have hpiv : ∀ X ∈ piv m G, #X + 1 = r + t := by
    intro X hX
    obtain ⟨h1, h2, h3⟩ := mem_piv.1 hX
    have hmX := notMem_of_subset_range h1
    obtain ⟨h4, Z, hZ, hZX⟩ := mem_gen.1 h3
    have h1' : X ⊆ range (m + 1) := h1.trans (range_mono (by omega))
    have hmZ : m ∈ Z := by
      by_contra hmZ
      exact h2 (mem_gen.2 ⟨h1', Z, hZ, fun x hx =>
        (mem_insert.1 (hZX hx)).resolve_left fun h => hmZ (h ▸ hx)⟩)
    have h5 := (mem_lvl.1 hZ).2
    by_contra hne
    have h6 := card_le_card hZX
    rw [card_insert_of_notMem hmX] at h6
    obtain ⟨p, hp, hpZ⟩ : ∃ p ∈ insert m X, p ∉ Z := by
      by_contra hh; push Not at hh
      have := card_le_card (show insert m X ⊆ Z from hh)
      rw [card_insert_of_notMem hmX] at this; omega
    have hpX : p ∈ X := (mem_insert.1 hp).resolve_left fun h => hpZ (h ▸ hmZ)
    have hpm := mem_range.1 (h1 hpX)
    refine h2 (mem_gen.2 ⟨h1', sw p m Z, mem_lvl.2 ⟨hs _ (mem_lvl.1 hZ).1 p m hpm hmZ hpZ, ?_⟩, ?_⟩)
    · rw [card_sw, h5]
    · rw [sw_eq_insert hmZ hpZ]
      refine insert_subset hpX fun x hx => ?_
      rw [mem_erase] at hx
      exact (mem_insert.1 (hZX hx.2)).resolve_left hx.1
  set H := edit m G (fun _ => true) with hH
  have hHm : ∀ X, X ∈ H ↔ X ⊆ range m ∧ insert m X ∈ G := by
    intro X
    rw [hH, edit, mem_union, mem_low, mem_filter, mem_piv]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h, _⟩)
      · refine ⟨low_subset hGa (mem_low.2 ⟨h1, h2⟩), hGa.up _ h1 _ (subset_insert _ _) ?_⟩
        exact insert_subset (by simp) (hGa.sub _ h1)
      · exact ⟨h.1, h.2.2⟩
    · rintro ⟨h1, h2⟩
      by_cases h : X ∈ G
      · exact Or.inl ⟨h, notMem_of_subset_range h1⟩
      · exact Or.inr ⟨⟨h1, h, h2⟩, rfl⟩
  have hHa : Adm t (range m) H := adm_edit hGa (hGs.last _) fun X hX Y hY _ _ => by
    by_contra hlt
    have h1 := conflict_card hGa (hGs.last _) hX hY (not_le.1 hlt)
    have h2 := hpiv X hX
    have h3 := hpiv Y hY
    omega
  have hHs : Shifted H := by
    intro X hX p q hpq hq hp
    rw [hHm] at hX ⊢
    have hqm := mem_range.1 (hX.1 hq)
    refine ⟨sw_subset (by rw [mem_range]; omega) (hX.1 hq) hX.1, ?_⟩
    have h1 := hGs _ hX.2 p q hpq (mem_insert_of_mem hq) (by simp [hp]; omega)
    convert h1 using 1
    ext x
    by_cases h2 : x = p
    · subst h2; simp [left_mem_sw, hq]
    by_cases h3 : x = q
    · subst h3; simp [right_mem_sw, hp]; omega
    simp [mem_sw_of_ne h2 h3]
  have hHW : W (r + t) k 1 H = c t r k r := by
    rw [hH, W_edit hGa, hGW, sum_eq_zero, add_zero]
    intro X hX
    have h1 := hpiv X hX
    rw [gam, ite_eq_left rfl, wt, ch_of_gt (by push_cast; omega), ch_of_gt (by push_cast; omega),
      sub_zero]
  have hHc : H = cand t r := by
    have := (tight ht hk r le_rfl hc H (by rwa [hm, add_comm] at hHa) hHs).2
    rw [show 2 * r + 1 - 2 * r = 1 by omega] at this
    exact this hHW
  rw [← hGl]
  ext X
  rw [mem_lvl, mem_star]
  have key : X ⊆ range (m + 1) → #X = r + t → (X ∈ G ↔ t + r ≤ #(X ∩ range (t + 2 * r))) := by
    intro h1 h2
    rw [show t + 2 * r = m by omega]
    by_cases h3 : m ∈ X
    · have h4 : X ∩ range m = X.erase m := by
        ext x; simp only [mem_inter, mem_erase, mem_range]
        refine ⟨fun h => ⟨by omega, h.1⟩, fun h => ⟨h.2, ?_⟩⟩
        have := mem_range.1 (h1 h.2); omega
      have h5 := card_erase_of_mem h3
      rw [h4, h5]
      refine ⟨fun h => ?_, fun h => by omega⟩
      have h6 : X.erase m ∈ H := (hHm _).2 ⟨erase_subset_range h1, by rwa [insert_erase h3]⟩
      rw [hHc, mem_cand] at h6
      omega
    · have h4 : X ⊆ range m := by
        have := erase_subset_range h1
        rwa [erase_eq_of_notMem h3] at this
      rw [inter_eq_left.2 h4]
      refine ⟨fun _ => by omega, fun _ => ?_⟩
      have h5 : X ∈ H := by
        rw [hHc, mem_cand]
        exact ⟨by rwa [show t + 2 * r = m by omega], by omega⟩
      by_contra h6
      have := hpiv X (mem_piv.2 ⟨h4, h6, ((hHm X).1 h5).2⟩)
      omega
  exact ⟨fun h => ⟨hGa.sub _ h.1, h.2, (key (hGa.sub _ h.1) h.2).1 h.1⟩,
    fun h => ⟨(key h.1 h.2.1).2 h.2.2, h.2.1⟩⟩

end DeepIntersectingShadows
