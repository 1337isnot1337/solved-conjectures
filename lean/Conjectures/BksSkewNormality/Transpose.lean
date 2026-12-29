import Conjectures.BksSkewNormality.Coupling

/-!
# The mixture of the transposed diagram

The descent distributions of the straight shapes of a given size are linearly independent, by
triangularity for the sum of the row indices.  As transposition complements the descents, the
multiplicity of `ν` in a skew shape is that of the transpose of `ν` in the transposed skew shape.
-/

open scoped Classical
open Finset

namespace BksSkewNormality

theorem exists_isExt (s : Diagram) : ∃ L, IsExt s L := by
  induction hn : s.card generalizing s with
  | zero => exact ⟨[], by rw [card_eq_zero.1 hn]; exact ⟨rfl, List.Pairwise.nil⟩⟩
  | succ n ih =>
    have hne : s.Nonempty := card_pos.1 (by omega)
    obtain ⟨c, hc⟩ := s.exists_minimal hne
    obtain ⟨L, hL⟩ := ih (s.erase c) (by rw [card_erase_of_mem hc.1]; omega)
    exact ⟨c :: L, isExt_cons.2 ⟨hc.1, fun d hd hdc => le_antisymm hdc (hc.2 hd hdc), hL⟩⟩

theorem tabs_nonempty (s : Diagram) : (tabs s).Nonempty := by
  obtain ⟨L, hL⟩ := exists_isExt s
  obtain ⟨f, hf, _⟩ := mem_image.1 (mem_LX.2 hL)
  exact ⟨f, hf⟩

theorem card_tabs_pos (s : Diagram) : 0 < (tabs s).card := card_pos.2 (tabs_nonempty s)

/-- The largest letters compatible with a descent pattern. -/
def ascs : ℕ → List Bool → List ℕ
  | _, [] => []
  | k, b :: d => (k + if b then 1 else 0) :: ascs (k + if b then 1 else 0) d

/-- In a partition word every letter is at most the number of ascents before it. -/
theorem le_ascs : ∀ (w : List ℕ) (m : ℕ → ℕ) (a k : ℕ), Antitone m → 0 < m a →
    (∀ i, 0 < m i → i ≤ k) → Pth m w → List.Forall₂ (· ≤ ·) w (ascs k (dsc (a :: w)))
  | [], _, _, _, _, _, _, _ => by simp [dsc, ascs]
  | b :: w, m, a, k, hm, ha, hk, hp => by
    have hb : b ≤ k + if a < b then 1 else 0 := by
      split_ifs with h
      · by_contra hc
        have h1 := hp.1 (show b - 1 ≤ b by omega)
        have h2 : m (b - 1) = 0 := by
          by_contra h2; have := hk (b - 1) (by omega); omega
        have h3 : b - 1 ≠ b := by omega
        simp [up, h2, h3] at h1
      · have := hk a ha; omega
    have hrec := le_ascs w (up m b) b (k + if a < b then 1 else 0) hp.1 (by simp [up])
      (fun i hi => by
        by_cases hib : i = b
        · subst hib; exact hb
        · have := hk i (by simpa [up, hib] using hi); omega) hp.2
    simp only [dsc, ascs, decide_eq_true_eq]
    exact .cons hb hrec

theorem sum_le_of_forall₂ {l l' : List ℕ} (h : List.Forall₂ (· ≤ ·) l l') :
    l.sum ≤ l'.sum ∧ (l.sum = l'.sum → l = l') := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    simp only [List.sum_cons]
    refine ⟨by omega, fun e => ?_⟩
    rw [ih.2 (by omega)]; congr 1; omega

/-- A sorted word that starts with `0` and has no gaps is the extremal word of its pattern. -/
theorem sorted_eq_ascs : ∀ (w : List ℕ) (a : ℕ), (a :: w).Pairwise (· ≤ ·) →
    (∀ i, a < i → i ∈ w → i - 1 ∈ a :: w) → w = ascs a (dsc (a :: w))
  | [], _, _, _ => rfl
  | b :: w, a, hs, hg => by
    have h1 := List.pairwise_cons.1 hs
    have h2 := List.pairwise_cons.1 h1.2
    have hab := h1.1 b (by simp)
    have hb : b = a + if a < b then 1 else 0 := by
      split_ifs with h
      · have := hg b h (by simp)
        rcases List.mem_cons.1 this with h3 | h3
        · omega
        · rcases List.mem_cons.1 h3 with h3 | h3
          · omega
          · have := h2.1 _ h3; omega
      · omega
    have hrec := sorted_eq_ascs w b h1.2 fun i hi hiw => by
      rcases List.mem_cons.1 (hg i (by omega) (by simp [hiw])) with h3 | h3
      · have : b = i - 1 := by omega
        simp [this]
      · exact h3
    simp only [dsc, ascs, decide_eq_true_eq]
    rw [← hb, ← hrec]

theorem pth_sorted {l : ℕ → ℕ} (hl : Antitone l) : ∀ (w v : List ℕ),
    (∀ i, (v ++ w).count i = l i) → (v ++ w).Pairwise (· ≤ ·) → Pth (fun i => v.count i) w
  | [], _, _, _ => trivial
  | a :: w, v, h1, h2 => by
    have e : up (fun i => v.count i) a = fun i => (v ++ [a]).count i := by
      funext i; have := up_count (fun i => v.count i) a [] i
      simp only [List.count_nil, add_zero] at this
      rw [this, List.count_append]
    refine ⟨?_, ?_⟩
    · rw [e, antitone_iff_succ]
      intro i
      by_cases hi : i + 1 ∈ v ++ [a]
      · have hw : w.count i = 0 := List.count_eq_zero.2 fun hw => by
          have h3 : ((v ++ [a]) ++ w).Pairwise (· ≤ ·) := by simpa using h2
          have := (List.pairwise_append.1 h3).2.2 _ hi _ hw; omega
        have h4 := h1 i; have h5 := h1 (i + 1); have h6 := hl (Nat.le_succ i)
        rw [show v ++ a :: w = (v ++ [a]) ++ w by simp, List.count_append] at h4 h5
        simp only [Nat.succ_eq_add_one] at h6
        omega
      · rw [List.count_eq_zero.2 hi]; omega
    · rw [e]
      exact pth_sorted hl w (v ++ [a]) (by simpa using h1) (by simpa using h2)

/-- The sum of the row indices of the cells. -/
def rowSum (s : Diagram) : ℕ := ∑ p ∈ s, p.1

theorem word_sum {s : Diagram} (f : Filling s) : (word f).sum = rowSum s := by
  simp only [word, rows, cells, List.map_ofFn, List.sum_ofFn, rowSum]
  rw [← sum_coe_sort s, ← Equiv.sum_comp f fun p : ↥s => p.val.1]; rfl

theorem straight.prof {s : Diagram} (hs : straight s) : Prof s 0 (rowSize s) := by
  obtain ⟨m, l, h⟩ := hs.skew.exists_prof
  have h1 : ∀ i j, (i, j) ∈ s ↔ j < l i - m i := by
    intro i j
    rw [h.mem]
    constructor
    · rintro ⟨h1, h2⟩
      have := (h.mem i 0).1 (hs _ ((h.mem i j).2 ⟨h1, h2⟩) _ (Prod.mk_le_mk.2 ⟨le_rfl, Nat.zero_le _⟩))
      omega
    · intro hj
      have := (h.mem i 0).1 (hs _ ((h.mem i (m i)).2 ⟨le_rfl, by omega⟩) _
        (Prod.mk_le_mk.2 ⟨le_rfl, Nat.zero_le _⟩))
      omega
  have h2 : ∀ i, rowSize s i = l i - m i := h.rowSize
  refine ⟨fun _ _ _ => le_rfl, fun a b hab => ?_, fun _ => Nat.zero_le _, fun i j => by
    rw [h1, h2]; simp⟩
  by_contra hc
  have hb : (b, rowSize s a) ∈ s := by rw [h1, ← h2]; omega
  have := hs _ hb (a, rowSize s a) (Prod.mk_le_mk.2 ⟨hab, le_rfl⟩)
  rw [h1, ← h2] at this; omega

theorem exists_word {s : Diagram} {w : List ℕ} (hw : w ∈ RW s) : ∃ f ∈ tabs s, word f = w := by
  obtain ⟨L, hL, rfl⟩ := mem_image.1 hw
  obtain ⟨f, hf, rfl⟩ := mem_image.1 hL
  exact ⟨f, hf, rfl⟩

theorem eq_of_word_eq {s t : Diagram} (hs : straight s) (ht : straight t) {f : Filling s}
    {g : Filling t} (hf : f ∈ tabs s) (hg : g ∈ tabs t) (h : word f = word g) : s = t := by
  have h1 := (hs.prof.mem_RW.1 (mem_RW_word hf)).2
  have h2 := (ht.prof.mem_RW.1 (mem_RW_word hg)).2
  ext ⟨i, j⟩
  rw [hs.prof.mem, ht.prof.mem, ← h1, ← h2, h]

/-- Every nonempty straight shape has a pattern whose tableaux in other shapes have a smaller sum of
row indices. -/
theorem exists_extremal {ν : Diagram} (hν : straight ν) (hne : 0 < ν.card) :
    ∃ d, (∃ f ∈ tabs ν, des f = d) ∧ ∀ κ, straight κ → κ.card = ν.card →
      ∀ f ∈ tabs κ, des f = d → rowSum κ ≤ rowSum ν ∧ (rowSum κ = rowSum ν → κ = ν) := by
  obtain ⟨f₀, hf₀⟩ := tabs_nonempty ν
  have h0 := hν.prof.mem_RW.1 (mem_RW_word hf₀)
  have head : ∀ {κ : Diagram}, straight κ → 0 < κ.card → ∀ f ∈ tabs κ, ∃ t, word f = 0 :: t ∧
      Pth (up 0 0) t := by
    intro κ hκ hc f hf
    have h1 := hκ.prof.mem_RW.1 (mem_RW_word hf)
    have h2 : (word f).length = κ.card := by simp [word, rows, cells]
    match hw : word f with
    | [] => rw [hw] at h2; simp at h2; omega
    | a :: t =>
      rw [hw] at h1
      have h3 := h1.1.1 (Nat.zero_le a)
      by_cases ha : a = 0
      · subst ha; exact ⟨t, rfl, h1.1.2⟩
      · simp [up, Ne.symm ha] at h3
  have bound : ∀ {κ : Diagram}, straight κ → 0 < κ.card → ∀ f ∈ tabs κ, ∃ t, word f = 0 :: t ∧
      List.Forall₂ (· ≤ ·) t (ascs 0 (des f)) := by
    intro κ hκ hc f hf
    obtain ⟨t, ht, hp⟩ := head hκ hc f hf
    refine ⟨t, ht, ?_⟩
    rw [des, ht]
    refine le_ascs t (up 0 0) 0 0 ?_ (by simp [up]) (fun i hi => ?_) hp
    · have := (hκ.prof.mem_RW.1 (mem_RW_word hf)).1
      rw [ht] at this; exact this.1
    · by_contra hc; simp [up, show i ≠ 0 by omega] at hi
  -- the sorted word
  set w := (word f₀).mergeSort (· ≤ ·) with hw
  have hperm : w.Perm (word f₀) := List.mergeSort_perm _ _
  have hsort : w.Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (by intro a b c; simp; omega) (by intro a b; simp; omega) (word f₀)
    simpa using this
  have hcount : ∀ i, w.count i = rowSize ν i := fun i => by
    rw [hperm.count_eq]; simpa using h0.2 i
  have hwR : w ∈ RW ν := hν.prof.mem_RW.2 ⟨by
    have : Pth (fun _ => 0) w := by simpa using pth_sorted hν.prof.al w [] (by simpa using hcount) (by simpa using hsort)
    exact this, by simpa using hcount⟩
  obtain ⟨f, hf, hfw⟩ := exists_word hwR
  obtain ⟨t, ht, _⟩ := head hν hne f hf
  have hext : t = ascs 0 (des f) := by
    rw [des, ht]
    refine sorted_eq_ascs t 0 (by rw [← ht, hfw]; exact hsort) fun i hi hit => ?_
    rw [← ht, hfw]
    have h1 : 0 < w.count i := List.count_pos_iff.2 (by rw [← hfw, ht]; simp [hit])
    rw [hcount] at h1
    have h2 := hν.prof.al (show i - 1 ≤ i by omega)
    exact List.count_pos_iff.1 (by rw [hcount]; omega)
  refine ⟨des f, ⟨f, hf, rfl⟩, fun κ hκ hc g hg hgd => ?_⟩
  obtain ⟨t', ht', hle⟩ := bound hκ (by omega) g hg
  rw [hgd, ← hext] at hle
  have h1 := sum_le_of_forall₂ hle
  have e1 := word_sum g; have e2 := word_sum f
  rw [ht'] at e1; rw [ht] at e2
  simp only [List.sum_cons, zero_add] at e1 e2
  rw [← e1, ← e2]
  exact ⟨h1.1, fun e => eq_of_word_eq hκ hν hg hf (by rw [ht', ht, h1.2 e])⟩

/-- Linear independence of the descent distributions of straight shapes. -/
theorem independent {Ω : Finset Diagram} {n : ℕ} (hn : 0 < n) (hΩ : ∀ ν ∈ Ω, straight ν ∧ ν.card = n)
    (c : Diagram → ℤ)
    (h : ∀ d, ∑ ν ∈ Ω, c ν * ((tabs ν).filter fun f => des f = d).card = 0) :
    ∀ ν ∈ Ω, c ν = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨ν₀, h0, h1⟩ := hc
  obtain ⟨ν, hν, hmin⟩ := exists_min_image (Ω.filter fun ν => c ν ≠ 0) rowSum
    ⟨ν₀, mem_filter.2 ⟨h0, h1⟩⟩
  obtain ⟨hν, hcν⟩ := mem_filter.1 hν
  obtain ⟨d, ⟨f, hf, hfd⟩, hd⟩ := exists_extremal (hΩ ν hν).1 (by rw [(hΩ ν hν).2]; exact hn)
  have h2 := h d
  rw [sum_eq_single ν] at h2
  · rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hcν h3
    · have : 0 < ((tabs ν).filter fun f => des f = d).card :=
        card_pos.2 ⟨f, mem_filter.2 ⟨hf, hfd⟩⟩
      omega
  · intro κ hκ hne
    by_cases hcκ : c κ = 0
    · rw [hcκ, zero_mul]
    · rw [card_eq_zero.2, Nat.cast_zero, mul_zero]
      refine filter_eq_empty_iff.2 fun g hg hgd => hne ?_
      have h3 := hd κ (hΩ κ hκ).1 (by rw [(hΩ κ hκ).2, (hΩ ν hν).2]) g hg hgd
      exact h3.2 (le_antisymm h3.1 (hmin κ (mem_filter.2 ⟨hκ, hcκ⟩)))
  · exact fun h => absurd hν h

theorem mult_eq_zero {s ν : Diagram} (h : ν ∉ (tabs s).image V) : mult s ν = 0 := by
  rw [mult, card_eq_zero, image_eq_empty, filter_eq_empty_iff]
  intro w hw e
  obtain ⟨L, hL, rfl⟩ := mem_image.1 hw
  obtain ⟨f, hf, rfl⟩ := mem_image.1 hL
  exact h (mem_image.2 ⟨f, hf, e⟩)

/-- The descent distribution of a skew shape is a combination of those of straight shapes. -/
theorem card_des {s : Diagram} (hs : skew s) {Ω : Finset Diagram} (hΩ : (tabs s).image V ⊆ Ω)
    (d : List Bool) : ((tabs s).filter fun f => des f = d).card =
      ∑ ν ∈ Ω, mult s ν * ((tabs ν).filter fun f => des f = d).card := by
  have h1 : ((tabs s).filter fun f => des f = d).card = ∑ f ∈ tabs s, if des f = d then 1 else 0 := by
    rw [card_filter]
  rw [h1, ← sum_fiberwise_of_maps_to (t := Ω) fun f hf => hΩ (mem_image_of_mem V hf)]
  refine sum_congr rfl fun ν _ => ?_
  rw [coupling hs ν fun e => if e = d then 1 else 0, smul_eq_mul, card_filter]

theorem card_des_tr {s : Diagram} (hs : skew s) (d : List Bool) :
    ((tabs (tr s)).filter fun f => des f = d).card =
      ((tabs s).filter fun f => des f = d.map (! ·)).card := by
  rw [card_filter, card_filter]
  have h1 := sum_LX (tr s) fun L => if dsc (rows L) = d then 1 else 0
  have h2 := sum_LX s fun L => if dsc (rows L) = d.map (! ·) then 1 else 0
  refine h1.symm.trans (Eq.trans ?_ h2)
  rw [sum_LX_tr]
  refine sum_congr rfl fun L hL => ?_
  have h3 := dsc_cols hs (mem_LX.1 hL)
  have h4 : rows (L.map Prod.swap) = cols L := by simp [rows, cols, Function.comp_def]
  rw [h4, h3]
  congr 1
  rw [eq_iff_iff]
  constructor
  · rintro rfl; simp [Function.comp_def]
  · intro h; rw [h]; simp [Function.comp_def]

/-- The transpose law: the multiplicities of the transposed diagram are those of the transposed
shapes. -/
theorem mult_tr {s : Diagram} (hs : skew s) (ν : Diagram) : mult (tr s) (tr ν) = mult s ν := by
  by_cases hn : s.card = 0
  · obtain rfl := card_eq_zero.1 hn
    have h0 : tr (∅ : Diagram) = ∅ := rfl
    rw [h0]
    by_cases hν : ν = ∅
    · subst hν; rfl
    · have h1 : ∀ κ : Diagram, κ ≠ ∅ → mult ∅ κ = 0 := fun κ hκ => mult_eq_zero fun h => by
        obtain ⟨f, _, rfl⟩ := mem_image.1 h
        exact hκ (card_eq_zero.1 (V_card f))
      rw [h1 ν hν, h1 (tr ν) fun h => hν (by rw [← tr_tr ν, h]; rfl)]
  let Ω := (tabs (tr s)).image V ∪ ((tabs s).image V).image tr
  have hΩ : ∀ κ ∈ Ω, straight κ ∧ κ.card = s.card := by
    intro κ hκ
    rcases mem_union.1 hκ with h | h
    · obtain ⟨f, _, rfl⟩ := mem_image.1 h
      exact ⟨shp_straight _, by rw [V_card, card_tr]⟩
    · obtain ⟨κ', h', rfl⟩ := mem_image.1 h
      obtain ⟨f, _, rfl⟩ := mem_image.1 h'
      exact ⟨(shp_straight _).tr, by rw [card_tr, V_card]⟩
  have key := independent (Nat.pos_of_ne_zero hn) hΩ
    (fun κ => (mult (tr s) κ : ℤ) - mult s (tr κ)) fun d => by
      have e1 := card_des hs.tr (Ω := Ω) subset_union_left d
      have e2 := card_des hs (Ω := Ω.image tr) (fun κ hκ => mem_image.2 ⟨tr κ,
        mem_union_right _ (mem_image_of_mem tr hκ), tr_tr κ⟩) (d.map (! ·))
      rw [← card_des_tr hs] at e2
      rw [sum_image fun a _ b _ h => by rw [← tr_tr a, h, tr_tr]] at e2
      have e3 : ∀ κ ∈ Ω, mult s (tr κ) * ((tabs (tr κ)).filter fun f => des f = d.map (! ·)).card =
          mult s (tr κ) * ((tabs κ).filter fun f => des f = d).card := fun κ hκ => by
        rw [card_des_tr (hΩ κ hκ).1.skew, List.map_map]; simp [Function.comp_def]
      rw [sum_congr rfl e3] at e2
      simp only [sub_mul, sum_sub_distrib]
      have := e1.symm.trans e2
      have : ((∑ κ ∈ Ω, mult (tr s) κ * ((tabs κ).filter fun f => des f = d).card : ℕ) : ℤ) =
        (∑ κ ∈ Ω, mult s (tr κ) * ((tabs κ).filter fun f => des f = d).card : ℕ) := by rw [this]
      push_cast at this
      rw [this, sub_self]
  by_cases hν : tr ν ∈ Ω
  · have := key _ hν
    rw [tr_tr] at this; omega
  · rw [mult_eq_zero fun h => hν (mem_union_left _ h), mult_eq_zero fun h => hν
      (mem_union_right _ (mem_image_of_mem tr h))]

/-- The law of the random shape of the transposed diagram. -/
theorem card_shape_tr {s : Diagram} (hs : skew s) (ν : Diagram) :
    ((tabs (tr s)).filter fun f => V f = tr ν).card = ((tabs s).filter fun f => V f = ν).card := by
  rw [card_shape hs.tr, card_shape hs, mult_tr hs, card_tabs_tr]

/-- Sums over the random shape, transposed. -/
theorem sum_V_tr {s : Diagram} (hs : skew s) {M : Type*} [AddCommMonoid M] (G : Diagram → M) :
    ∑ f ∈ tabs (tr s), G (V f) = ∑ f ∈ tabs s, G (tr (V f)) := by
  have h1 : ∀ ν, ∑ f ∈ (tabs (tr s)).filter (fun f => V f = tr ν), G (V f) =
      ∑ f ∈ (tabs s).filter (fun f => V f = ν), G (tr (V f)) := fun ν => by
    rw [sum_congr rfl fun f hf => by rw [(mem_filter.1 hf).2],
      sum_congr (s₁ := (tabs s).filter fun f => V f = ν) rfl fun f hf => by
        rw [(mem_filter.1 hf).2], sum_const, sum_const, card_shape_tr hs]
  let Ω := (tabs s).image V ∪ ((tabs (tr s)).image V).image tr
  rw [← sum_fiberwise_of_maps_to (s := tabs s) (t := Ω)
      fun f hf => mem_union_left _ (mem_image_of_mem V hf),
    ← sum_fiberwise_of_maps_to (t := Ω.image tr) fun f hf => mem_image.2 ⟨tr (V f),
      mem_union_right _ (mem_image_of_mem tr (mem_image_of_mem V hf)), tr_tr _⟩,
    sum_image fun a _ b _ h => by rw [← tr_tr a, h, tr_tr]]
  exact sum_congr rfl fun ν _ => h1 ν

end BksSkewNormality
