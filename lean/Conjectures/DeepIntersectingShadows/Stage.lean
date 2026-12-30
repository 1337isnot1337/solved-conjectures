import Conjectures.DeepIntersectingShadows.Asym
import Conjectures.IntersectingFamilyDegree.Layers

/-!
# The elimination with a count of the changes

`dist` counts the members of the lower level that a family of traces gains or loses against a fixed
family `P` of `a`-sets.
-/

open Finset

namespace DeepIntersectingShadows

/-- The number of members of `P` with trace `X` on `range m`. -/
def phi (P : Finset (Finset ℕ)) (m : ℕ) (X : Finset ℕ) : ℕ := #(P.filter fun S => S ∩ range m = X)

/-- The sets of size `j` in `range n` with a given trace on `range m`. -/
lemma card_fiber {n m j : ℕ} (hmn : m ≤ n) {X : Finset ℕ} (hX : X ⊆ range m) :
    (#((powersetCard j (range n)).filter fun S => S ∩ range m = X) : ℤ) =
      ch (n - m) ((j : ℤ) - #X) := by
  have hdis : ∀ {Y}, Y ⊆ range n \ range m → Disjoint X Y := fun hY =>
    disjoint_left.2 fun x h1 h2 => (mem_sdiff.1 (hY h2)).2 (hX h1)
  rcases lt_or_ge j #X with h | h
  · rw [ch_of_neg _ (by omega)]
    norm_cast
    rw [card_eq_zero]
    refine filter_eq_empty_iff.2 fun S hS he => ?_
    have := card_le_card (inter_subset_left : S ∩ range m ⊆ S)
    rw [he, (mem_powersetCard.1 hS).2] at this
    omega
  · rw [show (j : ℤ) - #X = ((j - #X : ℕ) : ℤ) by omega, ch_natCast]
    norm_cast
    rw [show n - m = #(range n \ range m) by
      rw [card_sdiff_of_subset (range_mono hmn), card_range, card_range], ← card_powersetCard]
    refine card_nbij' (fun S => S \ range m) (fun Y => X ∪ Y) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq, mem_coe] at hS ⊢
      refine ⟨sdiff_subset_sdiff hS.1.1 Subset.rfl, ?_⟩
      have := card_sdiff_add_card_inter S (range m)
      rw [hS.2, hS.1.2] at this; omega
    · intro Y hY
      simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq, mem_coe] at hY ⊢
      refine ⟨⟨union_subset (hX.trans (range_mono hmn)) (hY.1.trans sdiff_subset), ?_⟩, ?_⟩
      · rw [card_union_of_disjoint (hdis hY.1), hY.2]; omega
      · rw [union_inter_distrib_right, inter_eq_left.2 hX, union_eq_left]
        intro x hx
        rw [mem_inter] at hx
        exact absurd hx.2 (mem_sdiff.1 (hY.1 hx.1)).2
    · intro S hS
      simp only [coe_filter, Set.mem_ofPred_eq] at hS
      simp only
      rw [← hS.2, union_comm, sdiff_union_inter]
    · intro Y hY
      simp only [mem_coe, mem_powersetCard] at hY
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (hX h1) h2
        · exact h1
      · intro h1
        exact ⟨Or.inr h1, (mem_sdiff.1 (hY.1 h1)).2⟩

section dist

variable {P : Finset (Finset ℕ)} {n a : ℕ}

lemma phi_le (hP : P ⊆ powersetCard a (range n)) {m : ℕ} (hmn : m ≤ n) {X : Finset ℕ}
    (hX : X ⊆ range m) : (phi P m X : ℤ) ≤ ch (n - m) ((a : ℤ) - #X) := by
  rw [← card_fiber hmn hX, phi]
  exact_mod_cast card_le_card (filter_subset_filter _ hP)

lemma phi_succ (P : Finset (Finset ℕ)) {m : ℕ} {X : Finset ℕ} (hX : X ⊆ range m) :
    phi P m X = phi P (m + 1) X + phi P (m + 1) (insert m X) := by
  have hm := notMem_of_subset_range hX
  rw [phi, phi, phi, ← card_union_of_disjoint]
  · congr 1
    ext S
    simp only [mem_union, mem_filter, ← and_or_left, and_congr_right_iff]
    intro _
    have h1 : S ∩ range (m + 1) = if m ∈ S then insert m (S ∩ range m) else S ∩ range m := by
      rw [range_add_one]
      split_ifs with h
      · rw [inter_insert_of_mem h]
      · rw [inter_insert_of_notMem h]
    have h2 : m ∉ S ∩ range m := by simp
    rw [h1]
    split_ifs with h
    · constructor
      · rintro rfl; exact Or.inr rfl
      · rintro (h3 | h3)
        · exact absurd (h3 ▸ mem_insert_self _ _) hm
        · rw [← erase_insert h2, h3, erase_insert hm]
    · constructor
      · exact Or.inl
      · rintro (h3 | h3)
        · exact h3
        · exact absurd (h3 ▸ mem_insert_self _ _) h2
  · refine disjoint_left.2 fun S h1 h2 => ?_
    rw [mem_filter] at h1 h2
    have := h1.2.symm.trans h2.2
    exact hm (this ▸ mem_insert_self _ _)

lemma phi_shift (hP : Shifted P) {m : ℕ} {X : Finset ℕ} (hX : X ⊆ range m) {p q : ℕ} (hpq : p < q)
    (hq : q ∈ X) (hp : p ∉ X) : phi P m X ≤ phi P m (sw p q X) := by
  have hqm := hX hq
  have hpm : p ∈ range m := by rw [mem_range] at hqm ⊢; omega
  refine card_le_card_of_injOn (sw p q) (fun S hS => ?_) (sw_injective p q).injOn
  rw [mem_coe, mem_filter] at hS ⊢
  have h1 : q ∈ S := (mem_inter.1 (hS.2 ▸ hq)).1
  have h2 : p ∉ S := fun h => hp (hS.2 ▸ mem_inter.2 ⟨h, hpm⟩)
  refine ⟨hP _ hS.1 p q hpq h1 h2, ?_⟩
  have h3 : sw p q (range m) = range m := sw_eq_self (by simp [hpm, hqm])
  rw [← hS.2, sw_inter, h3]

/-- The number of `a`-sets in exactly one of `P` and the family with traces `T`. -/
def dist (a N m : ℕ) (P T : Finset (Finset ℕ)) : ℤ :=
  #P + ∑ X ∈ T, (ch N ((a : ℤ) - #X) - 2 * phi P m X)

lemma dist_edit {t m N : ℕ} (hn : n = m + 1 + N) (hP : P ⊆ powersetCard a (range n))
    {T : Finset (Finset ℕ)} (hT : Adm t (range (m + 1)) T) (c : Finset ℕ → Bool) :
    dist a (N + 1) m P (edit m T c) ≤
      dist a N (m + 1) P T + ∑ X ∈ piv m T, lam a N #X (c X) := by
  have hc : ∀ X ⊆ range m, (#(insert m X) : ℤ) = #X + 1 := fun X hX => by
    rw [card_insert_of_notMem (notMem_of_subset_range hX)]; push_cast; ring
  have e : ∀ X ⊆ range m, ch (N + 1) ((a : ℤ) - #X) - 2 * phi P m X =
      (ch N ((a : ℤ) - #X) - 2 * phi P (m + 1) X) +
        (ch N ((a : ℤ) - #(insert m X)) - 2 * phi P (m + 1) (insert m X)) := fun X hX => by
    rw [phi_succ P hX, ch_succ, hc X hX, show (a : ℤ) - (#X + 1) = a - #X - 1 by ring]
    push_cast; ring
  rw [dist, dist, add_assoc, add_le_add_iff_left, sum_edit, sum_split hT]
  rw [sum_congr rfl fun X hX => e X (low_subset hT hX), sum_add_distrib, add_assoc, add_assoc,
    add_assoc, add_le_add_iff_left, add_le_add_iff_left, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun X hX => ?_
  have hXm := (mem_piv.1 hX).1
  have h1 := e X hXm
  have hle := phi_le hP (by omega : m + 1 ≤ n) (X := insert m X)
    (insert_subset (by simp) (hXm.trans (range_mono (by omega))))
  rw [show n - (m + 1) = N by omega] at hle
  rw [lam]
  split_ifs
  · rw [h1]
    have : (0 : ℤ) ≤ phi P (m + 1) X := by positivity
    linarith
  · rw [hc X hXm, show (a : ℤ) - (#X + 1) = a - #X - 1 by ring] at hle ⊢
    linarith

/-- One stage of the elimination: score, changes and shiftedness together. -/
theorem exists_stage {t m k N s : ℕ} (hn : n = m + 1 + N) (hP : P ⊆ powersetCard a (range n))
    (hPs : Shifted P) {T : Finset (Finset ℕ)} (ht : 1 ≤ t) (hm : 0 < m)
    (hT : Adm t (range (m + 1)) T) (hs : Shifted T) (pen : ℕ → Bool → ℝ)
    (hpen : ∀ s, 2 * s + 1 < m + t → ∀ d d' : ℕ,
      0 ≤ d * ((gam a k N s true : ℝ) - pen s true) +
          d' * ((gam a k N (m + t - 1 - s) false : ℝ) - pen (m + t - 1 - s) false) ∨
      0 ≤ d * ((gam a k N s false : ℝ) - pen s false) +
          d' * ((gam a k N (m + t - 1 - s) true : ℝ) - pen (m + t - 1 - s) true))
    (hms : ∀ X ∈ mid t m T, #X = s) :
    ∃ T' : Finset (Finset ℕ), ∃ c : Finset ℕ → Bool, Adm t (range m) T' ∧ Shifted T' ∧
      (m : ℝ) * (W a k N T - W a k (N + 1) T' +
        ∑ X ∈ (piv m T).filter (fun X => ¬ 2 * #X + 1 = m + t), pen #X (c X)) ≤
      #(mid t m T) * (s * wt a k N (s + 1) - (m - s) * wt a k N s) ∧
      dist a (N + 1) m P T' ≤ dist a N (m + 1) P T + ∑ X ∈ piv m T, lam a N #X (c X) := by
  obtain ⟨c, h1, h2⟩ := exists_edit_avg (a := a) (k := k) (N := N) ht hm hT hs pen hpen hms
  obtain ⟨T', h3, h4, h5, h6⟩ := exists_shifted (fun X => (phi P m X : ℤ))
    (fun X hX p q hpq hq hp => by exact_mod_cast phi_shift hPs hX hpq hq hp) _ h1
  refine ⟨T', c, h3, h4, ?_, ?_⟩
  · rw [show W a k (N + 1) T' = W a k (N + 1) (edit m T c) by rw [W, W, h5]]
    exact h2
  · refine le_trans ?_ (dist_edit hn hP hT c)
    rw [dist, dist, sum_sub_distrib, sum_sub_distrib, h5 (fun s => ch (N + 1) ((a : ℤ) - s)),
      ← mul_sum, ← mul_sum]
    linarith

end dist

/-- The family on `range n` with traces `T` on `range m`. -/
def full (n m : ℕ) (T : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (range n).powerset.filter fun S => S ∩ range m ∈ T

lemma mem_full {n m : ℕ} {T : Finset (Finset ℕ)} {S : Finset ℕ} :
    S ∈ full n m T ↔ S ⊆ range n ∧ S ∩ range m ∈ T := by rw [full, mem_filter, mem_powerset]

lemma adm_full {t n m : ℕ} (T : Finset (Finset ℕ)) (hT : Adm t (range m) T) :
    Adm t (range n) (full n m T) := by
  refine ⟨fun S hS => (mem_full.1 hS).1, fun S hS S' h hS' => ?_, fun S hS S' hS' => ?_⟩
  · exact mem_full.2 ⟨hS', hT.up _ (mem_full.1 hS).2 _ (inter_subset_inter_right h)
      inter_subset_right⟩
  · exact (hT.int _ (mem_full.1 hS).2 _ (mem_full.1 hS').2).trans
      (card_le_card (inter_subset_inter inter_subset_left inter_subset_left))

lemma card_lvl_full {t n m : ℕ} (hmn : m ≤ n) {T : Finset (Finset ℕ)} (hT : Adm t (range m) T)
    (j : ℕ) : (#(lvl j (full n m T)) : ℤ) = ∑ X ∈ T, ch (n - m) ((j : ℤ) - #X) := by
  rw [card_eq_sum_card_fiberwise (f := fun S => S ∩ range m) (t := T)
    (fun S hS => (mem_full.1 (mem_lvl.1 (mem_coe.1 hS)).1).2)]
  push_cast
  refine sum_congr rfl fun X hX => ?_
  rw [← card_fiber hmn (hT.sub _ hX)]
  congr 2
  ext S
  simp only [mem_filter, mem_lvl, mem_full, mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, h3 ▸ hX⟩, h2⟩, h3⟩

lemma W_eq_full {t n m a k : ℕ} (hmn : m ≤ n) {T : Finset (Finset ℕ)} (hT : Adm t (range m) T) :
    W a k (n - m) T = #(lvl a (full n m T)) - #(lvl (a + k) (full n m T)) := by
  rw [card_lvl_full hmn hT, card_lvl_full hmn hT, W, ← sum_sub_distrib]
  exact sum_congr rfl fun X _ => by rw [wt]; push_cast; rfl

open IntersectingFamilyDegree in
/-- The last coordinate of a shifted family has the least number of boundary pairs. -/
lemma pivotal_count {t m N n a : ℕ} (hn : n = m + 1 + N) (han : a < n)
    {T : Finset (Finset ℕ)} (hT : Adm t (range (m + 1)) T) (hs : Shifted T) :
    ((m + 1 : ℕ) : ℤ) * ∑ X ∈ piv m T, ch N ((a : ℤ) - #X) ≤
      (a + 1) * #(lvl (a + 1) (full n (m + 1) T)) - (n - a) * #(lvl a (full n (m + 1) T)) := by
  set G := full n (m + 1) T with hG
  have hGa : Adm t (range n) G := adm_full T hT
  have hup : ∀ j, up (range n) G j = lvl j G := fun j => by
    ext S
    rw [mem_up, mem_lvl]
    constructor
    · rintro ⟨⟨h1, h2⟩, L, hL, h3⟩; exact ⟨hGa.up _ hL _ h3 h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨hGa.sub _ h1, h2⟩, S, h1, Subset.rfl⟩
  have h1 := card_jumps_self (W := range n) G a (by simp; omega)
  rw [hup, hup, card_range] at h1
  have h1' : (#(jumps (range n) (range n) G a) : ℤ) = (a + 1) * #(lvl (a + 1) G) -
      (n - a) * #(lvl a G) := by exact_mod_cast h1
  rw [← h1']
  let J : ℕ → Finset (Finset ℕ) := fun q =>
    (powersetCard a (range n)).filter fun S => q ∉ S ∧ S ∉ G ∧ insert q S ∈ G
  have hJ : (∑ X ∈ piv m T, ch N ((a : ℤ) - #X)) = #(J m) := by
    rw [card_eq_sum_card_fiberwise (f := fun S => S ∩ range (m + 1)) (t := piv m T)]
    · push_cast
      refine sum_congr rfl fun X hX => ?_
      obtain ⟨h2, h3, h4⟩ := mem_piv.1 hX
      have hmX := notMem_of_subset_range h2
      have := card_fiber (n := n) (m := m + 1) (j := a) (by omega)
        (h2.trans (range_mono (by omega)) : X ⊆ range (m + 1))
      rw [show n - (m + 1) = N by omega] at this
      rw [← this]
      congr 2
      ext S
      simp only [J, mem_filter]
      constructor
      · rintro ⟨h5, h6⟩
        refine ⟨⟨h5, fun h => hmX (h6 ▸ mem_inter.2 ⟨h, by simp⟩), fun h => ?_, ?_⟩, h6⟩
        · exact h3 (h6 ▸ (mem_full.1 h).2)
        · refine mem_full.2 ⟨insert_subset (by simp; omega) (mem_powersetCard.1 h5).1, ?_⟩
          rw [insert_inter_of_mem (by simp), h6]; exact h4
      · rintro ⟨⟨h5, _⟩, h6⟩; exact ⟨h5, h6⟩
    · intro S hS
      simp only [J, coe_filter, Set.mem_ofPred_eq] at hS
      obtain ⟨h5, h6, h7, h8⟩ := hS
      rw [mem_full] at h8
      rw [insert_inter_of_mem (by simp)] at h8
      refine mem_coe.2 (mem_piv.2 ⟨fun x hx => ?_, fun h => ?_, h8.2⟩)
      · rw [mem_inter, mem_range] at hx
        have : x ≠ m := fun h => h6 (h ▸ hx.1)
        rw [mem_range]; omega
      · exact h7 (mem_full.2 ⟨(mem_powersetCard.1 h5).1, h⟩)
  have hle : ∀ q ∈ range (m + 1), #(J m) ≤ #(J q) := by
    intro q hq
    rcases eq_or_ne q m with rfl | hqm
    · exact le_rfl
    have hqm : q < m := by rw [mem_range] at hq; omega
    refine card_le_card_of_injOn (sw q m) (fun S hS => ?_) (sw_injective q m).injOn
    simp only [J, coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hS ⊢
    obtain ⟨⟨h2, h3⟩, h4, h5, h6⟩ := hS
    have hr : sw q m (range (m + 1)) = range (m + 1) := sw_eq_self (by simp; omega)
    -- shifting inside the full family
    have hGs : ∀ U ∈ G, m ∈ U → q ∉ U → sw q m U ∈ G := fun U hU h7 h8 => by
      rw [mem_full] at hU ⊢
      refine ⟨sw_subset (by simp; omega) (hU.1 h7) hU.1, ?_⟩
      rw [← hr, ← sw_inter]
      exact hs _ hU.2 q m hqm (by simp [h7]) (by simp [h8])
    refine ⟨⟨sw_subset (by simp; omega) (by simp; omega) h2, by simpa using h3⟩,
      by rwa [left_mem_sw], ?_, ?_⟩
    · intro h7
      by_cases h8 : q ∈ S
      · refine h5 ?_
        have := hGs _ h7 (right_mem_sw.2 h8) (by rwa [left_mem_sw])
        rwa [sw_sw] at this
      · rw [sw_eq_self (by simp [h8, h4])] at h7
        exact h5 h7
    · by_cases h8 : q ∈ S
      · have : insert q (sw q m S) = insert m S := by
          ext x
          by_cases h9 : x = q
          · subst h9; simp [h8]
          by_cases h10 : x = m
          · subst h10; simp [right_mem_sw, h8]
          simp [mem_sw_of_ne h9 h10, h9, h10]
        rwa [this]
      · rw [sw_eq_self (by simp [h8, h4])]
        have := hGs _ h6 (mem_insert_self _ _) (by simp [h8]; omega)
        rwa [sw_eq_insert (mem_insert_self _ _) (by simp [h8]; omega), erase_insert h4] at this
  rw [hJ]
  norm_cast
  have h9 : #(jumps (range n) (range n) G a) = ∑ q ∈ range n, #(J q) := by
    rw [card_eq_sum_card_fiberwise (f := fun p => p.2) (t := range n)]
    · refine sum_congr rfl fun q hq => ?_
      refine card_nbij' (fun p => p.1) (fun S => ⟨S, q⟩) ?_ ?_ ?_ ?_
      · rintro ⟨S, x⟩ hS
        simp only [jumps, pairs, coe_filter, mem_filter, mem_sigma, Set.mem_ofPred_eq, hup,
          mem_lvl, mem_powersetCard, mem_sdiff, J] at hS ⊢
        obtain ⟨⟨⟨⟨h2, _, h3⟩, h4⟩, h5⟩, rfl⟩ := hS
        exact ⟨h2, h3, fun h => h5 ⟨h, h2.2⟩, h4.1⟩
      · intro S hS
        simp only [jumps, pairs, coe_filter, mem_filter, mem_sigma, Set.mem_ofPred_eq, hup,
          mem_lvl, mem_powersetCard, mem_sdiff, J] at hS ⊢
        obtain ⟨h2, h3, h4, h5⟩ := hS
        exact ⟨⟨⟨⟨h2, hq, h3⟩, h5, by rw [card_insert_of_notMem h3, h2.2]⟩, fun h => h4 h.1⟩, trivial⟩
      · rintro ⟨S, x⟩ hS
        simp only [coe_filter, Set.mem_ofPred_eq] at hS
        simp [hS.2]
      · intro S _; rfl
    · rintro ⟨S, x⟩ hS
      simp only [jumps, pairs, coe_filter, mem_filter, mem_sigma, Set.mem_ofPred_eq,
        mem_sdiff] at hS
      exact mem_coe.2 hS.1.1.2.1
  rw [h9]
  calc (m + 1) * #(J m) = ∑ _q ∈ range (m + 1), #(J m) := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ ∑ q ∈ range (m + 1), #(J q) := sum_le_sum hle
    _ ≤ _ := sum_le_sum_of_subset (range_mono (by omega))

end DeepIntersectingShadows
