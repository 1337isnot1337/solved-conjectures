import Conjectures.DeepIntersectingShadows.Step

/-!
# The candidate families and the upper bound by positive increments
-/

open Finset

namespace DeepIntersectingShadows

/-- The score of the family of sets with at least `t + i` points in a fixed `(t + 2 i)`-set, on
`2 r + t + 1` points and between the levels `r + t` and `r + t + k`. -/
def c (t r k i : ℕ) : ℤ := ∑ j ∈ Icc (t + i) (t + 2 * i),
  ((t + 2 * i).choose j : ℤ) *
    (ch (2 * r + 1 - 2 * i) (((r + t : ℕ) : ℤ) - j) - ch (2 * r + 1 - 2 * i) ((r + t : ℕ) + k - j))

/-- The traces of the candidate family with index `i`. -/
def cand (t i : ℕ) : Finset (Finset ℕ) := (range (t + 2 * i)).powerset.filter fun X => t + i ≤ #X

lemma mem_cand {t i : ℕ} {X : Finset ℕ} :
    X ∈ cand t i ↔ X ⊆ range (t + 2 * i) ∧ t + i ≤ #X := by rw [cand, mem_filter, mem_powerset]

lemma W_cand (t r k i : ℕ) : W (r + t) k (2 * r + 1 - 2 * i) (cand t i) = c t r k i := by
  rw [W, cand, sum_filter, sum_powerset_apply_card
    (fun s => if t + i ≤ s then wt (r + t) k (2 * r + 1 - 2 * i) s else 0), card_range, c]
  simp_rw [smul_ite, smul_zero]
  rw [← sum_filter]
  refine sum_congr ?_ fun j _ => by rw [nsmul_eq_mul, wt]
  ext j; simp only [mem_filter, mem_range, mem_Icc]; omega

lemma adm_cand (t i : ℕ) : Adm t (range (t + 2 * i)) (cand t i) := by
  refine ⟨fun X hX => (mem_cand.1 hX).1, fun X hX Y hXY hY => ?_, fun X hX Y hY => ?_⟩
  · exact mem_cand.2 ⟨hY, (mem_cand.1 hX).2.trans (card_le_card hXY)⟩
  · rw [mem_cand] at hX hY
    have h1 := card_union_add_card_inter X Y
    have h2 := card_le_card (union_subset hX.1 hY.1)
    rw [card_range] at h2
    omega

/-- The same family with one more coordinate that plays no role. -/
def lift (m : ℕ) (T : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (range (m + 1)).powerset.filter fun X => X.erase m ∈ T

lemma mem_lift {m : ℕ} {T : Finset (Finset ℕ)} {X : Finset ℕ} :
    X ∈ lift m T ↔ X ⊆ range (m + 1) ∧ X.erase m ∈ T := by rw [lift, mem_filter, mem_powerset]

lemma erase_subset_range {m : ℕ} {X : Finset ℕ} (h : X ⊆ range (m + 1)) : X.erase m ⊆ range m := by
  intro x hx
  have h1 := h (mem_erase.1 hx).2
  have h2 := (mem_erase.1 hx).1
  rw [mem_range] at h1 ⊢; omega

lemma adm_lift {t m : ℕ} {T : Finset (Finset ℕ)} (hT : Adm t (range m) T) :
    Adm t (range (m + 1)) (lift m T) := by
  refine ⟨fun X hX => (mem_lift.1 hX).1, fun X hX Y hXY hY => ?_, fun X hX Y hY => ?_⟩
  · exact mem_lift.2 ⟨hY, hT.up _ (mem_lift.1 hX).2 _ (erase_subset_erase _ hXY)
      (erase_subset_range hY)⟩
  · exact (hT.int _ (mem_lift.1 hX).2 _ (mem_lift.1 hY).2).trans
      (card_le_card (inter_subset_inter (erase_subset _ _) (erase_subset _ _)))

lemma low_lift {t m : ℕ} {T : Finset (Finset ℕ)} (hT : Adm t (range m) T) :
    low m (lift m T) = T := by
  ext X
  rw [mem_low, mem_lift]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩; rwa [erase_eq_of_notMem h3] at h2
  · intro h
    have h1 := hT.sub _ h
    have h2 := notMem_of_subset_range h1
    exact ⟨⟨h1.trans (range_mono (by omega)), by rwa [erase_eq_of_notMem h2]⟩, h2⟩

lemma piv_lift (m : ℕ) (T : Finset (Finset ℕ)) :
    piv m (lift m T) = ∅ := by
  refine eq_empty_of_forall_notMem fun X hX => ?_
  obtain ⟨h1, h2, h3⟩ := mem_piv.1 hX
  have h4 := notMem_of_subset_range h1
  rw [mem_lift, erase_insert h4] at h3
  exact h2 (mem_lift.2 ⟨h1.trans (range_mono (by omega)), by rw [erase_eq_of_notMem h4]; exact h3.2⟩)

lemma W_lift {t m : ℕ} {T : Finset (Finset ℕ)} (hT : Adm t (range m) T) (a k N : ℕ) :
    W a k N (lift m T) = W a k (N + 1) T := by
  have := W_edit (a := a) (k := k) (N := N) (adm_lift hT) (fun _ => true)
  rw [edit, low_lift hT, piv_lift] at this
  simpa using this.symm

/-- The pivotal traces of a candidate form a full layer. -/
lemma piv_cand {t i : ℕ} (hi : 1 ≤ i) :
    piv (t + 2 * i - 1) (cand t i) = powersetCard (t + i - 1) (range (t + 2 * i - 1)) := by
  ext X
  rw [mem_piv, mem_powersetCard, mem_cand, mem_cand]
  constructor
  · rintro ⟨h1, h2, _, h4⟩
    rw [card_insert_of_notMem (notMem_of_subset_range h1)] at h4
    refine ⟨h1, ?_⟩
    by_contra hne
    exact h2 ⟨h1.trans (range_mono (by omega)), by omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, by omega, insert_subset (by simp; omega) (h1.trans (range_mono (by omega))), ?_⟩
    rw [card_insert_of_notMem (notMem_of_subset_range h1)]
    omega

lemma edit_cand {t i : ℕ} :
    edit (t + 2 * (i + 1) - 1) (cand t (i + 1)) (fun X => decide (t + 2 * i ∉ X)) =
      lift (t + 2 * i) (cand t i) := by
  ext X
  rw [edit, mem_union, mem_low, mem_filter, piv_cand (by omega), mem_powersetCard, mem_lift,
    mem_cand, mem_cand, decide_eq_true_eq]
  have e : t + 2 * (i + 1) - 1 = t + 2 * i + 1 := by omega
  rw [e]
  constructor
  · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · have h4 : X ⊆ range (t + 2 * i + 1) := by
        have := erase_subset_range (m := t + 2 * i + 1) (X := X) h1
        rwa [erase_eq_of_notMem h3] at this
      refine ⟨h4, erase_subset_range h4, ?_⟩
      have := pred_card_le_card_erase (s := X) (a := t + 2 * i)
      omega
    · refine ⟨h1, erase_subset_range h1, ?_⟩
      rw [erase_eq_of_notMem h3]; omega
  · rintro ⟨h1, _, h3⟩
    by_cases h4 : t + 2 * i ∈ X
    · left
      rw [card_erase_of_mem h4] at h3
      have := card_pos.2 ⟨_, h4⟩
      exact ⟨⟨h1.trans (range_mono (by omega)), by omega⟩, notMem_of_subset_range h1⟩
    · rw [erase_eq_of_notMem h4] at h3
      by_cases h5 : #X = t + (i + 1) - 1
      · exact Or.inr ⟨⟨h1, h5⟩, h4⟩
      · exact Or.inl ⟨⟨h1.trans (range_mono (by omega)), by omega⟩, notMem_of_subset_range h1⟩

/-- The increment of the candidate scores is the average loss on a full central layer. -/
lemma c_step {t r k i : ℕ} (hi : i + 1 ≤ r) :
    ((t + 2 * i + 1 : ℕ) : ℤ) * (c t r k (i + 1) - c t r k i) =
      ((t + 2 * i + 1).choose (i + 1) : ℤ) *
        (((t + i : ℕ) : ℤ) * wt (r + t) k (2 * (r - (i + 1)) + 1) (t + i + 1) -
          (i + 1 : ℕ) * wt (r + t) k (2 * (r - (i + 1)) + 1) (t + i)) := by
  have e : t + 2 * (i + 1) - 1 + 1 = t + 2 * (i + 1) := by omega
  have h1 := W_edit (t := t) (m := t + 2 * (i + 1) - 1) (a := r + t) (k := k)
    (N := 2 * (r - (i + 1)) + 1) (T := cand t (i + 1)) (by rw [e]; exact adm_cand t (i + 1))
    (fun X => decide (t + 2 * i ∉ X))
  rw [edit_cand, W_lift (adm_cand t i)] at h1
  have h2 := W_cand t r k i
  have h3 := W_cand t r k (i + 1)
  rw [show 2 * r + 1 - 2 * i = 2 * (r - (i + 1)) + 1 + 1 + 1 by omega] at h2
  rw [show 2 * r + 1 - 2 * (i + 1) = 2 * (r - (i + 1)) + 1 by omega] at h3
  rw [h2, h3, piv_cand (by omega), show t + 2 * (i + 1) - 1 = t + 2 * i + 1 by omega,
    show t + (i + 1) - 1 = t + i by omega] at h1
  have h4 : ∑ X ∈ powersetCard (t + i) (range (t + 2 * i + 1)),
      gam (r + t) k (2 * (r - (i + 1)) + 1) #X (decide (t + 2 * i ∉ X)) =
      ∑ X ∈ powersetCard (t + i) (range (t + 2 * i + 1)),
        (-wt (r + t) k (2 * (r - (i + 1)) + 1) (t + i + 1) + if t + 2 * i ∉ X then
          wt (r + t) k (2 * (r - (i + 1)) + 1) (t + i + 1) +
          wt (r + t) k (2 * (r - (i + 1)) + 1) (t + i) else 0) := by
    refine sum_congr rfl fun X hX => ?_
    rw [(mem_powersetCard.1 hX).2, gam]
    by_cases h : t + 2 * i ∈ X <;> simp [h]
  have h5 : (powersetCard (t + i) (range (t + 2 * i + 1))).filter (fun X => t + 2 * i ∉ X) =
      powersetCard (t + i) (range (t + 2 * i)) := by
    ext X
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have := erase_subset_range h1
      rw [erase_eq_of_notMem h3] at this
      exact ⟨this, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.trans (range_mono (by omega)), h2⟩, notMem_of_subset_range h1⟩
  rw [h4, sum_add_distrib, ← sum_filter, h5, sum_const, sum_const, card_powersetCard,
    card_powersetCard, card_range, card_range, nsmul_eq_mul, nsmul_eq_mul] at h1
  have h6 : ((t + 2 * i + 1).choose (t + i) : ℤ) = (t + 2 * i + 1).choose (i + 1) := by
    rw [Nat.choose_symm_of_eq_add (by omega : t + 2 * i + 1 = (t + i) + (i + 1))]
  have h7 : ((t + 2 * i + 1 : ℕ) : ℤ) * ((t + 2 * i).choose (t + i) : ℤ) =
      (i + 1 : ℕ) * (t + 2 * i + 1).choose (i + 1) := by
    rw [Nat.choose_symm_of_eq_add (by omega : t + 2 * i = (t + i) + i)]
    have := Nat.add_one_mul_choose_eq (t + 2 * i) i
    have h8 : ((t + 2 * i).succ * (t + 2 * i).choose i : ℤ) =
      ((t + 2 * i).succ.choose i.succ * i.succ : ℕ) := by rw [← this]; push_cast; rfl
    push_cast at h8 ⊢
    linarith
  rw [h6] at h1
  push_cast at h1 h7 ⊢
  linear_combination (-(t + 2 * i + 1 : ℤ)) * h1 -
    (wt (r + t) k (2 * (r - (i + 1)) + 1) (t + i + 1) +
      wt (r + t) k (2 * (r - (i + 1)) + 1) (t + i)) * h7

/-- The binomial form of the two edits on a pair of sizes. -/
lemma pair_wt {a k N m t s : ℕ} (hN : N + m + t = 2 * a) (hs : 2 * s + 1 < m + t) (d d' : ℕ) :
    0 ≤ (d : ℤ) * gam a k N s true + d' * gam a k N (m + t - 1 - s) false ∨
    0 ≤ (d : ℤ) * gam a k N s false + d' * gam a k N (m + t - 1 - s) true := by
  have h := pair_gain (N := N) (k := k) (i := a - (m + t - 1 - s : ℕ)) (j := a - s)
    (by omega) (by omega) (d := d) (d' := d') (by positivity) (by positivity)
  simp only [gam, wt]
  push_cast
  rw [show (a : ℤ) - s + k = a + k - s by ring,
    show (a : ℤ) - (m + t - 1 - s : ℕ) - 1 + k = a + k - ((m + t - 1 - s : ℕ) + 1) by ring,
    show (a : ℤ) - (m + t - 1 - s : ℕ) + k = a + k - (m + t - 1 - s : ℕ) by ring,
    show (a : ℤ) - s - 1 + k = a + k - (s + 1) by ring,
    show (a : ℤ) - (m + t - 1 - s : ℕ) - 1 = a - ((m + t - 1 - s : ℕ) + 1) by ring,
    show (a : ℤ) - s - 1 = a - (s + 1) by ring] at h
  rcases h with h | h
  · left; simp; linarith
  · right; simp; linarith

/-- The elimination step: the total loss is at most the average central loss. -/
theorem exists_edit_zero {t m a k N s : ℕ} {T : Finset (Finset ℕ)} (ht : 1 ≤ t) (hm : 0 < m)
    (hN : N + m + t = 2 * a) (hT : Adm t (range (m + 1)) T) (hs : Shifted T)
    (hms : ∀ X ∈ mid t m T, #X = s) :
    ∃ T', Adm t (range m) T' ∧ Shifted T' ∧
      (m : ℤ) * (W a k N T - W a k (N + 1) T') ≤
        #(mid t m T) * (s * wt a k N (s + 1) - (m - s) * wt a k N s) := by
  obtain ⟨c, h1, h2⟩ := exists_edit_avg (a := a) (k := k) (N := N) ht hm hT hs (fun _ _ => 0)
    (fun s hs d d' => by
      simp only [sub_zero]
      exact_mod_cast pair_wt hN hs d d') hms
  obtain ⟨T', h3, h4, h5, -⟩ := exists_shifted (fun _ => 0) (by simp) _ h1
  refine ⟨T', h3, h4, ?_⟩
  rw [sum_const_zero, add_zero] at h2
  rw [W, W, h5]
  rw [W, W] at h2
  exact_mod_cast h2

lemma step_off {t r k i : ℕ} (ht : 1 ≤ t) (hi : i ≤ r) {T : Finset (Finset ℕ)}
    (hT : Adm t (range (t + 2 * i + 1)) T) (hs : Shifted T) :
    ∃ T', Adm t (range (t + 2 * i)) T' ∧ Shifted T' ∧
      W (r + t) k (2 * r - 2 * i) T ≤ W (r + t) k (2 * r + 1 - 2 * i) T' := by
  have h0 : mid t (t + 2 * i) T = ∅ :=
    eq_empty_of_forall_notMem fun X hX => by have := (mem_mid.1 hX).2; omega
  obtain ⟨T', h1, h2, h3⟩ := exists_edit_zero (a := r + t) (k := k) (N := 2 * r - 2 * i) (s := 0) ht
    (by omega) (by omega) hT hs (by simp [h0])
  refine ⟨T', h1, h2, ?_⟩
  rw [h0, card_empty, show 2 * r - 2 * i + 1 = 2 * r + 1 - 2 * i by omega] at h3
  have : (0 : ℤ) < (t + 2 * i : ℕ) := by exact_mod_cast (by omega : 0 < t + 2 * i)
  by_contra hcon
  push Not at hcon
  have := mul_pos this (sub_pos.2 hcon)
  simp at h3 this
  omega

lemma step_mid {t r k i : ℕ} (ht : 1 ≤ t) (hi : i + 1 ≤ r) {T : Finset (Finset ℕ)}
    (hT : Adm t (range (t + 2 * (i + 1))) T) (hs : Shifted T) :
    ∃ T', Adm t (range (t + 2 * i + 1)) T' ∧ Shifted T' ∧
      ((t + 2 * i + 1).choose (i + 1) : ℤ) *
        (W (r + t) k (2 * r + 1 - 2 * (i + 1)) T - W (r + t) k (2 * r - 2 * i) T') ≤
        #(mid t (t + 2 * i + 1) T) * (c t r k (i + 1) - c t r k i) := by
  obtain ⟨T', h1, h2, h3⟩ := exists_edit_zero (a := r + t) (k := k) (N := 2 * (r - (i + 1)) + 1)
    (s := t + i) ht (by omega : 0 < t + 2 * i + 1) (by omega) hT hs
    (fun X hX => by have := (mem_mid.1 hX).2; omega)
  refine ⟨T', h1, h2, ?_⟩
  rw [show 2 * r + 1 - 2 * (i + 1) = 2 * (r - (i + 1)) + 1 by omega,
    show 2 * r - 2 * i = 2 * (r - (i + 1)) + 1 + 1 by omega]
  have h4 := c_step (t := t) (k := k) hi
  have hP : (0 : ℤ) < (t + 2 * i + 1).choose (i + 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hm : (0 : ℤ) < (t + 2 * i + 1 : ℕ) := by positivity
  rw [show (((t + 2 * i + 1 : ℕ) : ℤ) - (t + i : ℕ)) = (i + 1 : ℕ) by push_cast; ring] at h3
  refine le_of_mul_le_mul_left ?_ hm
  have h5 := mul_le_mul_of_nonneg_left h3 hP.le
  linear_combination h5 - (#(mid t (t + 2 * i + 1) T) : ℤ) * h4

lemma card_mid_le (t i : ℕ) (T : Finset (Finset ℕ)) :
    #(mid t (t + 2 * i + 1) T) ≤ (t + 2 * i + 1).choose (i + 1) := by
  rw [← Nat.choose_symm_of_eq_add (by omega : t + 2 * i + 1 = (t + i) + (i + 1))]
  calc _ ≤ #(powersetCard (t + i) (range (t + 2 * i + 1))) := card_le_card fun X hX => by
        obtain ⟨h1, h2⟩ := mem_mid.1 hX
        exact mem_powersetCard.2 ⟨(mem_piv.1 h1).1, by omega⟩
    _ = _ := by rw [card_powersetCard, card_range]

lemma c_zero (t r k : ℕ) : c t r k 0 = ch (2 * r + 1) r - ch (2 * r + 1) (r + k) := by
  rw [c]
  simp only [mul_zero, add_zero, Icc_self, sum_singleton, Nat.choose_self]
  rw [show ((r + t : ℕ) : ℤ) - t = r by push_cast; ring,
    show ((r + t : ℕ) : ℤ) + k - t = r + k by push_cast; ring]
  simp

lemma c_zero_nonneg (t r k : ℕ) : 0 ≤ c t r k 0 := by
  rw [c_zero, sub_nonneg]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact ch_anti (by omega) (by push_cast; omega)

lemma W_base {t r k : ℕ} {T : Finset (Finset ℕ)} (hT : Adm t (range t) T) :
    W (r + t) k (2 * r + 1) T ≤ c t r k 0 ∧ (0 < W (r + t) k (2 * r + 1) T → T = cand t 0) := by
  have h1 : T ⊆ {range t} := fun X hX => by
    have h2 := hT.int _ hX _ hX
    rw [inter_self] at h2
    exact mem_singleton.2 (eq_of_subset_of_card_le (hT.sub _ hX) (by simpa using h2))
  have h3 : cand t 0 = {range t} := by
    ext X
    rw [mem_cand, mem_singleton]
    constructor
    · rintro ⟨h4, h5⟩; exact eq_of_subset_of_card_le h4 (by simpa using h5)
    · rintro rfl; simp
  rcases subset_singleton_iff.1 h1 with h | h
  · subst h
    simp only [W, sum_empty, lt_irrefl, false_implies, and_true]
    exact c_zero_nonneg t r k
  · rw [h, ← h3]
    exact ⟨(W_cand t r k 0).le, fun _ => rfl⟩

/-- The bound by positive increments, for a shifted family on the first `t + 2 i` coordinates. -/
theorem W_le {t r k : ℕ} (ht : 1 ≤ t) : ∀ i ≤ r, ∀ T, Adm t (range (t + 2 * i)) T → Shifted T →
    W (r + t) k (2 * r + 1 - 2 * i) T ≤
      c t r k 0 + ∑ j ∈ range i, max 0 (c t r k (j + 1) - c t r k j) := by
  intro i
  induction i with
  | zero => intro _ T hT _; simpa using (W_base hT).1
  | succ i ih =>
    intro hi T hT hs
    obtain ⟨T₁, h1, h2, h3⟩ := step_mid (k := k) ht hi hT hs
    obtain ⟨T₂, h4, h5, h6⟩ := step_off (k := k) ht (by omega : i ≤ r) h1 h2
    have h7 := ih (by omega) T₂ h4 h5
    rw [sum_range_succ]
    have hP : (0 : ℤ) < (t + 2 * i + 1).choose (i + 1) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have h8 : W (r + t) k (2 * r + 1 - 2 * (i + 1)) T - W (r + t) k (2 * r - 2 * i) T₁ ≤
        max 0 (c t r k (i + 1) - c t r k i) := by
      refine le_of_mul_le_mul_left (h3.trans ?_) hP
      have h9 : (#(mid t (t + 2 * i + 1) T) : ℤ) ≤ (t + 2 * i + 1).choose (i + 1) := by
        exact_mod_cast card_mid_le t i T
      calc _ ≤ (#(mid t (t + 2 * i + 1) T) : ℤ) * max 0 (c t r k (i + 1) - c t r k i) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right h9 (le_max_left _ _)
    linarith

/-- The bound by positive increments on the whole ground set. -/
theorem W_le_full {t r k : ℕ} (ht : 1 ≤ t) {T : Finset (Finset ℕ)}
    (hT : Adm t (range (2 * r + t + 1)) T) :
    W (r + t) k 0 T ≤ c t r k 0 + ∑ j ∈ range r, max 0 (c t r k (j + 1) - c t r k j) := by
  obtain ⟨T₁, h1, h2, h3, -⟩ := exists_shifted (fun _ => 0) (by simp) _ hT
  rw [show 2 * r + t + 1 = t + 2 * r + 1 by ring] at h1
  obtain ⟨T₂, h4, h5, h6⟩ := step_off (k := k) ht le_rfl h1 h2
  have h7 := W_le (k := k) ht r le_rfl T₂ h4 h5
  rw [Nat.sub_self] at h6
  rw [W, ← h3]
  exact h6.trans h7

end DeepIntersectingShadows
