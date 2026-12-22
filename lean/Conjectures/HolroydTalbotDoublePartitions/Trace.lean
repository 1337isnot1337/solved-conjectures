import Conjectures.HolroydTalbotDoublePartitions.Exterior
import Conjectures.HolroydTalbotDoublePartitions.Tilt
import Conjectures.HolroydTalbotDoublePartitions.Star

/-!
# Trace counts inside subsets of the ground set
-/

set_option linter.unusedSectionVars false

namespace HolroydTalbotDoublePartitions

open Finset

section Trace

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- Number of `t`-subsets of `S` in the family. -/
noncomputable def trc (A : Finset V → Prop) (S : Finset V) (t : ℕ) : ℕ :=
  (S.powersetCard t |>.filter A).card

theorem trc_eq_zero_of_lt (A : Finset V → Prop) {S : Finset V} {t : ℕ} (h : S.card < t) :
    trc A S t = 0 := by
  unfold trc; rw [powersetCard_eq_empty.2 h]; simp

theorem cc_eq_zero_of_lt {s t : ℕ} (hs : 0 < s) (h : s < t) : cc s t = 0 := by
  unfold cc; rw [ite_eq_right (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- The family seen inside `S`. -/
def sub (A : Finset V → Prop) (S : Finset V) (T : Finset {x // x ∈ S}) : Prop :=
  A (T.map (Function.Embedding.subtype (· ∈ S)))

theorem acount_sub (A : Finset V → Prop) (S : Finset V) (t : ℕ) :
    acount (sub A S) t = trc A S t := by
  classical
  unfold acount trc
  rw [← card_map (mapEmbedding (Function.Embedding.subtype (· ∈ S))).toEmbedding]
  congr 1
  ext T
  simp only [mem_map, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨T', ⟨⟨-, h1⟩, h2⟩, rfl⟩
    refine ⟨⟨?_, by simpa using h1⟩, h2⟩
    intro x hx
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact y.2
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : (T.subtype (· ∈ S)).map (Function.Embedding.subtype (· ∈ S)) = T := by
      rw [subtype_map]; exact filter_true_of_mem h1
    refine ⟨T.subtype (· ∈ S), ⟨⟨subset_univ _, ?_⟩, ?_⟩, h4⟩
    · rw [← h2, ← card_map (Function.Embedding.subtype (· ∈ S)), h4]
    · unfold sub; rw [h4]; exact h3

variable {A : Finset V → Prop} (hA : ∀ T T', A T → A T' → (T ∩ T').Nonempty)
  (hup : ∀ T T', A T → T ⊆ T' → A T')

include hA in
theorem sub_inter (S : Finset V) (T T' : Finset {x // x ∈ S}) (h : sub A S T) (h' : sub A S T') :
    (T ∩ T').Nonempty := by
  have := hA _ _ h h'
  rwa [← map_inter, map_nonempty] at this

include hup in
theorem sub_up (S : Finset V) (T T' : Finset {x // x ∈ S}) (h : sub A S T) (h' : T ⊆ T') :
    sub A S T' := hup _ _ h (map_subset_map.2 h')

include hA in
theorem trc_zero (S : Finset V) : trc A S 0 = 0 := by
  classical
  unfold trc
  rw [card_eq_zero, filter_eq_empty_iff]
  intro T hT h
  have h1 : T = ∅ := by simpa using hT
  have := hA _ _ h h
  simp [h1] at this

theorem comp_zero_of_lt {s R t : ℕ} (hs : s ≤ 2 * R) (h : R + t < s) : comp s R t = 0 := by
  unfold comp; split_ifs
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rfl

include hup in
/-- The exterior count in terms of trace sizes. -/
theorem cnt_eq (R : ℕ) (S : Finset V) (hS : S.card ≤ 2 * R) :
    ∃ E : Finset (V ⊕ Fin (2 * R)), E.card ≤ 2 * R ∧ (∀ x, Sum.inl x ∈ E → x ∈ S) ∧
      (cnt R A E : ℝ) = ∑ t ∈ range (S.card + 1), comp S.card R t * trc A S t := by
  classical
  obtain ⟨D, -, hD⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2 * R))))
    (n := 2 * R - S.card) (by simp)
  refine ⟨S.disjSum D, by rw [card_disjSum, hD]; omega, by simp, ?_⟩
  unfold cnt
  have hmem : ∀ K ∈ (S.disjSum D).powersetCard R |>.filter
      (fun K => ∃ T, A T ∧ T.map Function.Embedding.inl ⊆ K),
      K.toLeft ⊆ S ∧ K.toRight ⊆ D ∧ K.toLeft.card + K.toRight.card = R ∧ A K.toLeft := by
    intro K hK
    obtain ⟨h1, T, hT, hTK⟩ := mem_filter.1 hK
    obtain ⟨h2, h3⟩ := mem_powersetCard.1 h1
    refine ⟨fun x hx => ?_, fun x hx => ?_, by rw [card_toLeft_add_card_toRight, h3], ?_⟩
    · simpa using h2 (mem_toLeft.1 hx)
    · simpa using h2 (mem_toRight.1 hx)
    · refine hup _ _ hT fun x hx => mem_toLeft.2 (hTK (mem_map_of_mem _ hx))
  rw [card_eq_sum_card_fiberwise (f := fun K => K.toLeft.card) (t := range (S.card + 1))]
  · rw [Nat.cast_sum]
    refine sum_congr rfl fun t _ => ?_
    unfold comp trc
    split_ifs with htR
    · have hc : (2 * R - S.card).choose (R - t) = (D.powersetCard (R - t)).card := by
        rw [card_powersetCard, hD]
      refine Eq.trans ?_ (congrArg (fun n : ℕ => (n : ℝ) * _) hc.symm)
      refine Eq.trans ?_ (mul_comm _ _)
      rw [← Nat.cast_mul, ← card_product]
      congr 1
      refine card_bij (fun K _ => (K.toLeft, K.toRight)) ?_ ?_ ?_
      · intro K hK
        obtain ⟨h1, h2⟩ := mem_filter.1 hK
        obtain ⟨a, b, c, d⟩ := hmem K h1
        exact mem_product.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨a, h2⟩, d⟩,
          mem_powersetCard.2 ⟨b, by dsimp only at h2 ⊢; omega⟩⟩
      · intro K _ K' _ h
        rw [← toLeft_disjSum_toRight (u := K), ← toLeft_disjSum_toRight (u := K')]
        simp only [Prod.mk.injEq] at h
        rw [h.1, h.2]
      · rintro ⟨T, U⟩ h
        obtain ⟨h1, h2⟩ := mem_product.1 h
        obtain ⟨h1, h3⟩ := mem_filter.1 h1
        obtain ⟨h4, h5⟩ := mem_powersetCard.1 h1
        obtain ⟨h6, h7⟩ := mem_powersetCard.1 h2
        dsimp only at h3 h4 h5 h6 h7
        refine ⟨T.disjSum U, ?_, by simp⟩
        refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨disjSum_mono h4 h6, ?_⟩, T, h3, ?_⟩,
          by simpa using h5⟩
        · rw [card_disjSum, h5, h7]; omega
        · intro x hx
          obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
          simpa using hy
    · rw [zero_mul, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      intro K hK h
      obtain ⟨a, b, c, d⟩ := hmem K hK
      omega
  · intro K hK
    obtain ⟨a, -⟩ := hmem K (mem_coe.1 hK)
    exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (card_le_card a)))

theorem card_supersets (S T : Finset V) (hT : T ⊆ S) (n : ℕ) (hn : T.card ≤ n) :
    (S.powersetCard n |>.filter (T ⊆ ·)).card = (S.card - T.card).choose (n - T.card) := by
  rw [← card_sdiff_of_subset hT, ← card_powersetCard]
  refine card_bij (fun L _ => L \ T) ?_ ?_ ?_
  · intro L hL
    obtain ⟨h1, h2⟩ := mem_filter.1 hL
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
    exact mem_powersetCard.2 ⟨sdiff_subset_sdiff h3 le_rfl, by rw [card_sdiff_of_subset h2, h4]⟩
  · intro L hL L' hL' h
    have h1 := (mem_filter.1 hL).2
    have h2 := (mem_filter.1 hL').2
    rw [← sdiff_union_of_subset h1, h, sdiff_union_of_subset h2]
  · intro U hU
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hU
    have hd : Disjoint U T := disjoint_of_subset_left h1 sdiff_disjoint
    refine ⟨U ∪ T, mem_filter.2 ⟨mem_powersetCard.2 ⟨union_subset (h1.trans sdiff_subset) hT, ?_⟩,
      subset_union_right⟩, ?_⟩
    · rw [card_union_of_disjoint hd, h2]; omega
    · rw [union_sdiff_right]; exact sdiff_eq_self_of_disjoint hd

/-- Double counting pairs `T ⊆ L`. -/
theorem sum_trc (A : Finset V → Prop) (S : Finset V) (n t : ℕ) (hn : t ≤ n) :
    ∑ L ∈ S.powersetCard n, trc A L t = trc A S t * (S.card - t).choose (n - t) := by
  classical
  have h1 : ∀ L ∈ S.powersetCard n, trc A L t =
      ∑ T ∈ (S.powersetCard t).filter A, if T ⊆ L then 1 else 0 := by
    intro L hL
    rw [← card_filter]
    unfold trc
    congr 1
    ext T
    simp only [mem_filter, mem_powersetCard]
    have := (mem_powersetCard.1 hL).1
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨⟨a.trans this, b⟩, c⟩, a⟩
    · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; exact ⟨⟨d, b⟩, c⟩
  rw [sum_congr rfl h1, sum_comm]
  unfold trc
  rw [sum_const_nat]
  intro T hT
  obtain ⟨h2, h3⟩ := mem_powersetCard.1 (mem_filter.1 hT).1
  rw [← card_filter, card_supersets S T h2 n (by omega), h3]

theorem sum_weight (p : V → ℝ) (S : Finset V) (n : ℕ) (hn : 0 < n) :
    ∑ L ∈ S.powersetCard n, ∑ x ∈ L, p x =
      (∑ x ∈ S, p x) * ((S.card - 1).choose (n - 1) : ℝ) := by
  classical
  have h1 : ∀ L ∈ S.powersetCard n, ∑ x ∈ L, p x = ∑ x ∈ S, if {x} ⊆ L then p x else 0 := by
    intro L hL
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext x
    have := (mem_powersetCard.1 hL).1
    simp only [mem_filter, singleton_subset_iff]
    exact ⟨fun h => ⟨this h, h⟩, fun h => h.2⟩
  rw [sum_congr rfl h1, sum_comm, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter, sum_const, card_supersets S {x} (by simpa using hx) n (by rw [card_singleton]; omega)]
  simp [mul_comm]

/-- Weights as supplied by the exterior allocation, for one family. -/
structure Allocated (A : Finset V → Prop) (R : ℕ) (p : V → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x, p x ≤ 1
  bound : ∀ S : Finset V, 0 < S.card → S.card ≤ 2 * R →
    ∑ t ∈ range (S.card + 1), comp S.card R t * trc A S t ≤
      (∑ x ∈ S, p x) * ∑ t ∈ range (S.card + 1), comp S.card R t * cc S.card t

include hA hup in
theorem exists_allocated (R : ℕ) : ∃ p, Allocated A R p := by
  obtain ⟨p, h0, h1, h2⟩ := allocation R A hA
  refine ⟨p, h0, h1, fun S hS hR => ?_⟩
  obtain ⟨E, hE, hES, hc⟩ := cnt_eq hup R S hR
  have h3 := h2 E S hE hES
  rw [hc, ← two_sum_comp_cc hS hR] at h3
  nlinarith

variable {R : ℕ} {p : V → ℝ} (hp : Allocated A R p)

theorem star_total_pos {s R : ℕ} (hs : 0 < s) (hR : s ≤ 2 * R) :
    0 < ∑ t ∈ range (s + 1), comp s R t * cc s t := by
  have := two_sum_comp_cc hs hR
  have h2 : (0 : ℝ) < (2 * R).choose R := by exact_mod_cast Nat.choose_pos (by omega)
  linarith

include hA hup in
theorem tilt_set (S : Finset V) (hS : 0 < S.card) (hR : S.card ≤ 2 * R) (f : ℕ → ℝ)
    (hf0 : ∀ t, 0 ≤ f t) (hf : Antitone f) :
    (∑ t ∈ range (S.card + 1), comp S.card R t * (f t * trc A S t)) *
        (∑ t ∈ range (S.card + 1), comp S.card R t * cc S.card t) ≤
      (∑ t ∈ range (S.card + 1), comp S.card R t * trc A S t) *
        ∑ t ∈ range (S.card + 1), comp S.card R t * (f t * cc S.card t) := by
  have : NeZero S.card := ⟨hS.ne'⟩
  have h := tilt (sub_inter hA S) (sub_up hup S) hR (by simp) f hf0 hf
  simpa only [acount_sub] using h

include hA hup hp in
theorem tilted_bound (S : Finset V) (hS : 0 < S.card) (hR : S.card ≤ 2 * R) (f : ℕ → ℝ)
    (hf0 : ∀ t, 0 ≤ f t) (hf : Antitone f) :
    ∑ t ∈ range (S.card + 1), comp S.card R t * (f t * trc A S t) ≤
      (∑ x ∈ S, p x) * ∑ t ∈ range (S.card + 1), comp S.card R t * (f t * cc S.card t) := by
  have h1 := tilt_set hA hup S hS hR f hf0 hf
  have h2 := hp.bound S hS hR
  have h3 := star_total_pos hS hR
  have h4 : 0 ≤ ∑ t ∈ range (S.card + 1), comp S.card R t * (f t * cc S.card t) :=
    sum_nonneg fun t _ => mul_nonneg (comp_nonneg _ _ _) (mul_nonneg (hf0 t) (cc_nonneg _ _))
  refine le_of_mul_le_mul_right ?_ h3
  have h5 := mul_le_mul_of_nonneg_right h2 h4
  linarith

include hA hup hp in
theorem small_bound_exact (S : Finset V) {t : ℕ} (ht : 0 < t) (htR : t ≤ R)
    (hS : S.card = R + t) : (trc A S t : ℝ) ≤ (∑ x ∈ S, p x) * cc S.card t := by
  have h := tilted_bound hA hup hp S (by omega) (by omega) (fun u => if u ≤ t then 1 else 0)
    (fun u => by split_ifs <;> norm_num)
    (by intro a b hab; dsimp only; split_ifs <;> first | omega | norm_num)
  have key : ∀ g : ℕ → ℝ, ∑ u ∈ range (S.card + 1),
      comp S.card R u * ((if u ≤ t then 1 else 0) * g u) = g t := by
    intro g
    rw [sum_eq_single t]
    · unfold comp
      have : 2 * R - S.card = R - t := by omega
      rw [this]; simp [htR]
    · intro u _ hu
      rcases lt_or_gt_of_ne hu with h | h
      · rw [comp_zero_of_lt (by omega) (by omega), zero_mul]
      · simp [not_le.2 h]
    · intro h; exact absurd (mem_range.2 (by omega)) h
  rwa [key, key] at h

include hA hup hp in
theorem small_bound (S : Finset V) {t : ℕ} (ht : 0 < t) (htR : t ≤ R)
    (hS : R + t ≤ S.card) : (trc A S t : ℝ) ≤ (∑ x ∈ S, p x) * cc S.card t := by
  have h1 : ∑ L ∈ S.powersetCard (R + t), (trc A L t : ℝ) ≤
      ∑ L ∈ S.powersetCard (R + t), (∑ x ∈ L, p x) * cc (R + t) t := by
    refine sum_le_sum fun L hL => ?_
    have h2 := (mem_powersetCard.1 hL).2
    have := small_bound_exact hA hup hp L ht htR h2
    rwa [h2] at this
  have h2 := sum_trc A S (R + t) t (by omega)
  rw [← sum_mul, sum_weight p S (R + t) (by omega), ← Nat.cast_sum, h2] at h1
  have h3 := Nat.choose_mul (n := S.card - 1) (k := R + t - 1) (s := t - 1)
    (by omega)
  rw [show S.card - 1 - (t - 1) = S.card - t by omega,
    show R + t - 1 - (t - 1) = R + t - t by omega] at h3
  have h4 : (0 : ℝ) < (S.card - t).choose (R + t - t) := by
    exact_mod_cast Nat.choose_pos (by omega)
  refine le_of_mul_le_mul_right ?_ h4
  push_cast at h1
  refine h1.trans (le_of_eq ?_)
  unfold cc
  rw [ite_eq_right ht.ne', ite_eq_right ht.ne', mul_assoc, mul_assoc]
  congr 1
  exact_mod_cast h3

include hA hup hp in
/-- Comparison for one group of outside sets, described by its counts `b`. -/
theorem group_bound (S : Finset V) (hS : 0 < S.card) {k : ℕ} (hk : k ≤ R)
    (b : ℕ → ℝ) (hb0 : ∀ l, 0 ≤ b l)
    (hb : ∀ l, S.card + l < R + k →
      ((R + k - S.card - l : ℕ) : ℝ) * b l ≤ (l + 1) * b (l + 1)) :
    ∑ t ∈ range (k + 1), b (k - t) * trc A S t ≤
      (∑ x ∈ S, p x) * ∑ t ∈ range (k + 1), b (k - t) * cc S.card t := by
  have small : ∀ t ≤ k, R + t ≤ S.card →
      b (k - t) * trc A S t ≤ (∑ x ∈ S, p x) * (b (k - t) * cc S.card t) := by
    intro t htk hts
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · rw [trc_zero hA]; simp [cc]
    · have := small_bound hA hup hp S hpos (by omega) hts
      have := mul_le_mul_of_nonneg_left this (hb0 (k - t))
      linarith
  rcases le_or_gt (2 * R) S.card with hbig | hsmall
  · rw [mul_sum]
    exact sum_le_sum fun t ht => small t (Nat.lt_succ_iff.1 (mem_range.1 ht))
      (by have := mem_range.1 ht; omega)
  · set s := S.card with hs
    set q := 2 * R - s with hq
    set t0 := s - R with ht0
    let F : ℕ → ℝ := fun t => if t ≤ k then b (k - t) / (q.choose (R - t) : ℝ) else 0
    let f : ℕ → ℝ := fun t => F (max t t0)
    have hF0 : ∀ t, 0 ≤ F t := fun t => by
      simp only [F]; split_ifs
      · exact div_nonneg (hb0 _) (by positivity)
      · exact le_rfl
    have hFs : ∀ t, t0 ≤ t → F (t + 1) ≤ F t := by
      intro t ht
      by_cases h1 : t + 1 ≤ k
      · simp only [F, ite_eq_left h1, ite_eq_left (by omega : t ≤ k)]
        have hl := hb (k - (t + 1)) (by omega)
        have e1 : k - t = k - (t + 1) + 1 := by omega
        have e2 : R - t = R - (t + 1) + 1 := by omega
        rw [e1, e2]
        set l := k - (t + 1)
        set m := R - (t + 1)
        have hlm : l ≤ m := by omega
        have hmq : m < q := by omega
        have c1 : (0 : ℝ) < q.choose m := by exact_mod_cast Nat.choose_pos hmq.le
        have c2 : (0 : ℝ) < q.choose (m + 1) := by exact_mod_cast Nat.choose_pos hmq
        have c3 : (q.choose (m + 1) : ℝ) * (m + 1) = q.choose m * (q - m) := by
          have := Nat.choose_succ_right_eq q m
          have h' : ((q - m : ℕ) : ℝ) = q - m := Nat.cast_sub hmq.le
          rw [← h']; exact_mod_cast this
        have h' : ((R + k - s - l : ℕ) : ℝ) = q - m := by
          rw [show R + k - s - l = q - m by omega, Nat.cast_sub (by omega)]
        rw [h'] at hl
        rw [div_le_div_iff₀ c1 c2]
        have hm0 : (0 : ℝ) < m + 1 := by positivity
        have hlm' : (l : ℝ) ≤ m := by exact_mod_cast hlm
        have h5 : b l * (q - m) ≤ b (l + 1) * (m + 1) := by
          have := mul_le_mul_of_nonneg_right (by linarith : (l : ℝ) + 1 ≤ m + 1) (hb0 (l + 1))
          linarith
        refine le_of_mul_le_mul_right ?_ hm0
        have h10 := mul_le_mul_of_nonneg_left h5 c1.le
        calc b l * (q.choose (m + 1)) * (m + 1) = b l * ((q.choose (m + 1)) * (m + 1)) := by ring
          _ = q.choose m * (b l * (q - m)) := by rw [c3]; ring
          _ ≤ q.choose m * (b (l + 1) * (m + 1)) := h10
          _ = b (l + 1) * q.choose m * (m + 1) := by ring
      · have : F (t + 1) = 0 := by simp only [F]; rw [ite_eq_right h1]
        rw [this]; exact hF0 t
    have hf : Antitone f := by
      refine antitone_nat_of_succ_le fun t => ?_
      simp only [f]
      rcases le_or_gt t0 t with h | h
      · rw [max_eq_left h, max_eq_left (by omega)]; exact hFs t h
      · rw [max_eq_right h.le, max_eq_right (by omega)]
    have h1 := tilted_bound hA hup hp S hS hsmall.le f (fun t => hF0 _) hf
    rw [← hs] at h1
    have key : ∀ g : ℕ → ℝ, (∀ t, s < t → g t = 0) →
        ∑ t ∈ range (s + 1), comp s R t * (f t * g t) =
          ∑ t ∈ range (k + 1), if t0 ≤ t then b (k - t) * g t else 0 := by
      intro g hg
      have e1 : ∀ t, comp s R t * (f t * g t) = if t ≤ k ∧ t0 ≤ t then b (k - t) * g t else 0 := by
        intro t
        rcases le_or_gt t0 t with h | h
        · by_cases htk : t ≤ k
          · rw [ite_eq_left ⟨htk, h⟩]
            simp only [f, F, max_eq_left h, ite_eq_left htk]
            unfold comp
            rw [ite_eq_left (by omega : t ≤ R), ← hq]
            by_cases hts : s < t
            · rw [hg t hts]; simp
            · have : (0 : ℝ) < q.choose (R - t) := by
                exact_mod_cast Nat.choose_pos (by omega)
              field_simp
          · rw [ite_eq_right (by tauto)]
            simp only [f, F, max_eq_left h, ite_eq_right htk]; simp
        · rw [comp_zero_of_lt (by omega) (by omega), ite_eq_right (by omega), zero_mul]
      rw [sum_congr rfl fun t _ => e1 t]
      have e2 : ∑ t ∈ range (s + 1), (if t ≤ k ∧ t0 ≤ t then b (k - t) * g t else 0) =
          ∑ t ∈ range (s + k + 1), (if t ≤ k ∧ t0 ≤ t then b (k - t) * g t else 0) := by
        refine sum_subset (range_subset_range.2 (by omega)) fun t _ ht => ?_
        rw [mem_range, not_lt] at ht
        rw [hg t (by omega)]; simp
      have e3 : ∑ t ∈ range (k + 1), (if t ≤ k ∧ t0 ≤ t then b (k - t) * g t else 0) =
          ∑ t ∈ range (s + k + 1), (if t ≤ k ∧ t0 ≤ t then b (k - t) * g t else 0) := by
        refine sum_subset (range_subset_range.2 (by omega)) fun t _ ht => ?_
        rw [mem_range, not_lt] at ht
        rw [ite_eq_right (by omega)]
      rw [e2, ← e3]
      refine sum_congr rfl fun t ht => ?_
      have := mem_range.1 ht
      simp [Nat.lt_succ_iff.1 this]
    rw [key _ fun t ht => by rw [trc_eq_zero_of_lt A ht]; simp,
      key _ fun t ht => cc_eq_zero_of_lt hS ht] at h1
    have split : ∀ g : ℕ → ℝ, ∑ t ∈ range (k + 1), b (k - t) * g t =
        ∑ t ∈ range (k + 1), (if t0 ≤ t then b (k - t) * g t else 0) +
        ∑ t ∈ range (k + 1), (if t0 ≤ t then 0 else b (k - t) * g t) := by
      intro g
      rw [← sum_add_distrib]
      exact sum_congr rfl fun t _ => by split_ifs <;> simp
    rw [split, split (fun t => cc s t), mul_add]
    refine add_le_add h1 ?_
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    split_ifs with h
    · simp
    · exact small t (Nat.lt_succ_iff.1 (mem_range.1 ht)) (by omega)

include hA hup hp in
/-- Equality for a group with counts proportional to binomials, except for the empty outside
set: the weight of `S` vanishes or the family contains a star of `(s-R)`-sets on `S`. -/
theorem group_equality (S : Finset V) (h2R : 2 ≤ R) (hRs : R < S.card) (hs2 : S.card < 2 * R)
    (heq : ∑ t ∈ range (S.card + 1), comp S.card R t * ((if t < R then 1 else 0) * trc A S t) =
      (∑ x ∈ S, p x) *
        ∑ t ∈ range (S.card + 1), comp S.card R t * ((if t < R then 1 else 0) * cc S.card t)) :
    ∑ x ∈ S, p x = 0 ∨
      ∃ x ∈ S, ∀ T ⊆ S, T.card = S.card - R → x ∈ T → A T := by
  classical
  have : NeZero S.card := ⟨by omega⟩
  have hS : 0 < S.card := by omega
  have h1 := tilt_set hA hup S hS hs2.le (fun t => if t < R then 1 else 0)
    (fun t => by split_ifs <;> norm_num)
    (by intro a b hab; dsimp only; split_ifs <;> first | omega | norm_num)
  have h2 := hp.bound S hS hs2.le
  have h3 := star_total_pos hS hs2.le
  have h4 : 0 < ∑ t ∈ range (S.card + 1),
      comp S.card R t * ((if t < R then 1 else 0) * cc S.card t) := by
    refine sum_pos' (fun t _ => mul_nonneg (comp_nonneg _ _ _) (mul_nonneg
      (by split_ifs <;> norm_num) (cc_nonneg _ _))) ⟨R - 1, mem_range.2 (by omega), ?_⟩
    unfold comp cc
    rw [ite_eq_left (by omega : R - 1 ≤ R), ite_eq_left (by omega : R - 1 < R),
      ite_eq_right (by omega : ¬ R - 1 = 0), one_mul]
    have a := Nat.choose_pos (n := 2 * R - S.card) (k := R - (R - 1)) (by omega)
    have b := Nat.choose_pos (n := S.card - 1) (k := R - 1 - 1) (by omega)
    positivity
  set X := ∑ t ∈ range (S.card + 1), comp S.card R t * ((if t < R then 1 else 0) * (trc A S t : ℝ))
  set Y := ∑ t ∈ range (S.card + 1), comp S.card R t * ((if t < R then 1 else 0) * cc S.card t)
  set M := ∑ t ∈ range (S.card + 1), comp S.card R t * (trc A S t : ℝ) with hM
  set C := ∑ t ∈ range (S.card + 1), comp S.card R t * cc S.card t
  have h5 : X * C = M * Y := by
    refine le_antisymm h1 ?_
    have := mul_le_mul_of_nonneg_right h2 h4.le
    rw [heq]; linarith
  have hcard : Fintype.card {x // x ∈ S} = S.card := by simp
  have dich := tilt_dichotomy (sub_inter hA S) (sub_up hup S) hcard h2R hRs hs2
    (by simpa only [acount_sub] using h5)
  by_cases hall : ∀ σ : ZMod S.card ≃ {x // x ∈ S},
      ∑ t ∈ range (S.card + 1), wt S.card R t * hh (sub A S) σ t = 0
  · left
    have h6 := sum_orders_wt (R := R) (sub A S) hcard (fun _ => 1)
    simp only [one_mul, acount_sub] at h6
    rw [sum_eq_zero fun σ _ => hall σ, ← hM] at h6
    have h7 := orders_pos (s := S.card) hcard
    have h8 : M = 0 := (mul_eq_zero.1 h6.symm).resolve_left h7.ne'
    rw [h8, zero_mul, heq] at h5
    have h9 := (mul_eq_zero.1 h5).resolve_right h3.ne'
    exact (mul_eq_zero.1 h9).resolve_right h4.ne'
  · right
    push Not at hall
    obtain ⟨σ, hσ⟩ := hall
    have h6 := (dich σ).resolve_left hσ
    obtain ⟨i, hi⟩ := card_pos.1 (by rw [h6]; omega : 0 <
      (starts (sub A S) σ (S.card - R)).card)
    obtain ⟨x, hx⟩ := exists_star (sub_inter hA S) (t := S.card - R) (by omega) (by omega) hcard
      (fun σ => (dich σ).imp_left fun h => starts_eq_zero_of_sum hRs hs2 h) (mem_starts.1 hi)
      (by rw [card_map, card_win _ (by omega)])
    refine ⟨x, x.2, fun T hTS hT hxT => ?_⟩
    have h7 : (T.subtype (· ∈ S)).map (Function.Embedding.subtype (· ∈ S)) = T := by
      rw [subtype_map]; exact filter_true_of_mem hTS
    have h8 := hx (T.subtype (· ∈ S))
      (by rw [← hT, ← card_map (Function.Embedding.subtype (· ∈ S)), h7]) (mem_subtype.2 hxT)
    unfold sub at h8
    rwa [h7] at h8

include hA in
/-- An extremal family of `R`-sets on more than `2R` points contains a full star. -/
theorem pure_equality (S : Finset V) (hR0 : 0 < R) (hs : 2 * R < S.card)
    (heq : (trc A S R : ℝ) = cc S.card R) :
    ∃ x ∈ S, ∀ T ⊆ S, T.card = R → x ∈ T → A T := by
  classical
  have : NeZero S.card := ⟨by omega⟩
  have hcard : Fintype.card {x // x ∈ S} = S.card := by simp
  have h6 := fun σ => saturated_of_card (sub_inter hA S) hcard hs.le hR0
    (by rw [acount_sub]; exact heq) σ
  let σ : ZMod S.card ≃ {x // x ∈ S} := Fintype.equivOfCardEq (by rw [ZMod.card, hcard])
  obtain ⟨i, hi⟩ := card_pos.1 (by rw [h6 σ]; exact hR0 : 0 < (starts (sub A S) σ R).card)
  obtain ⟨x, hx⟩ := exists_star (sub_inter hA S) (t := R) hR0 hs hcard
    (fun σ => Or.inr (h6 σ)) (mem_starts.1 hi) (by rw [card_map, card_win _ (by omega)])
  refine ⟨x, x.2, fun T hTS hT hxT => ?_⟩
  have h7 : (T.subtype (· ∈ S)).map (Function.Embedding.subtype (· ∈ S)) = T := by
    rw [subtype_map]; exact filter_true_of_mem hTS
  have h8 := hx (T.subtype (· ∈ S))
    (by rw [← hT, ← card_map (Function.Embedding.subtype (· ∈ S)), h7]) (mem_subtype.2 hxT)
  unfold sub at h8
  rwa [h7] at h8

end Trace

end HolroydTalbotDoublePartitions
