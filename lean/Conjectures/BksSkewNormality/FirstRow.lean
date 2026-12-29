import Conjectures.BksSkewNormality.HookBound
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The first row of the random shape

If every row of a skew diagram has at most `w` cells, then the first row of the random straight
shape has at least `k` cells with probability at most `C(n,k) w ^ k / k!`.
-/

open scoped Classical
open Finset

namespace BksSkewNormality

/-- The first `k` letters of a word with pattern `d` have no descent. -/
def ND (k : ℕ) (d : List Bool) : Prop := ∀ b ∈ d.take (k - 1), b = false

theorem nd_iff : ∀ (k : ℕ) (w : List ℕ), ND k (dsc w) ↔ (w.take k).Pairwise (· ≥ ·)
  | 0, w => by cases w <;> simp [ND]
  | 1, w => by cases w <;> simp [ND]
  | _ + 2, [] => by simp [ND, dsc]
  | _ + 2, [a] => by simp [ND, dsc]
  | k + 2, a :: b :: t => by
    have ih := nd_iff (k + 1) (b :: t)
    simp only [ND, dsc, Nat.add_sub_cancel, Nat.add_succ_sub_one, List.take_succ_cons,
      List.mem_cons, forall_eq_or_imp, decide_eq_false_iff_not, not_lt] at ih ⊢
    rw [ih, List.pairwise_cons (a := a)]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx => ?_, h2⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h1
      · exact ((List.pairwise_cons.1 h2).1 x hx).le.trans h1
    · rintro ⟨h1, h2⟩
      exact ⟨h1 b (by simp), h2⟩

/-! ## The straight side -/

theorem nx_row (ν : Diagram) (hν : ∀ p ∈ ν, p.1 = 0) (hs : straight ν) : nx ν = 1 := by
  refine le_antisymm ?_ (nx_pos ν)
  rw [nx, ← hs.prof.card_RW, card_le_one]
  have key : ∀ w ∈ RW ν, w = List.replicate ν.card 0 := fun w hw => by
    obtain ⟨L, hL, rfl⟩ := mem_image.1 hw
    rw [mem_LX] at hL
    refine List.eq_replicate_iff.2 ⟨by simp [rows, hL.length], fun b hb => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact hν c (by rw [← hL.1]; exact List.mem_toFinset.2 hc)
  intro a ha b hb; rw [key a ha, key b hb]

/-- In a straight shape with a long first row the first labels often fill the start of it. -/
theorem straight.nd_lower {ν : Diagram} (hν : straight ν) {k : ℕ} (hk : k ≤ rowSize ν 0) :
    nx ν ≤ ν.card.choose k * ((tabs ν).filter fun f => ND k (des f)).card := by
  set K : Diagram := (range k).image fun j => (0, j) with hK
  have hmem : ∀ i j, (i, j) ∈ K ↔ i = 0 ∧ j < k := fun i j => by
    simp only [hK, mem_image, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨_, h, rfl, rfl⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨j, h, rfl, rfl⟩
  have hKν : K ⊆ ν := by
    rintro ⟨i, j⟩ h
    obtain ⟨rfl, h⟩ := (hmem i j).1 h
    exact (hν.prof.mem 0 j).2 ⟨Nat.zero_le _, by omega⟩
  have hKs : straight K := by
    rintro ⟨i, j⟩ hp ⟨a, b⟩ hq
    obtain ⟨h1, h2⟩ := Prod.mk_le_mk.1 hq
    rw [hmem] at hp ⊢; omega
  have hKc : K.card = k := by
    rw [hK, card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2, card_range]
  have h1 := nx_le (A := K) (B := ν \ K) disjoint_sdiff
  have h2 : K.card + (ν \ K).card = ν.card := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset hKν]
  rw [union_sdiff_of_subset hKν, h2, hKc, nx_row K (fun p hp => ((hmem p.1 p.2).1 hp).1) hKs,
    one_mul] at h1
  refine h1.trans (Nat.mul_le_mul_left _ ?_)
  have h3 : ((tabs ν).filter fun f => ND k (des f)).card =
      ((LX ν).filter fun L => ND k (dsc (rows L))).card := by
    rw [card_filter, card_filter, sum_LX]
  rw [h3, nx_eq]
  refine card_le_card_of_injOn (fun L => (List.range k).map (fun j => (0, j)) ++ L) ?_
    fun _ _ _ _ h => List.append_cancel_left h
  intro L hL
  rw [mem_coe, mem_LX] at hL
  have hr : (List.range k).map (fun j => (0, j)) = (List.range k).map (fun j => ((0 : ℕ), j)) := rfl
  refine mem_coe.2 (mem_filter.2 ⟨mem_LX.2 ⟨?_, ?_⟩, ?_⟩)
  · rw [List.toFinset_append, hL.1]
    have : ((List.range k).map fun j => ((0 : ℕ), j)).toFinset = K := by
      ext ⟨i, j⟩; rw [hmem]; simp; tauto
    rw [this, union_sdiff_of_subset hKν]
  · refine List.pairwise_append.2 ⟨?_, hL.2, ?_⟩
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun {a b} h h' => by
        have := (Prod.mk_le_mk.1 h').2; omega
    · rintro a ha ⟨i, j⟩ hb hba
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      have h4 : (i, j) ∈ ν \ K := by rw [← hL.1]; exact List.mem_toFinset.2 hb
      obtain ⟨h5, h6⟩ := Prod.mk_le_mk.1 hba
      exact (mem_sdiff.1 h4).2 ((hmem i j).2 ⟨by omega, by have := List.mem_range.1 hx; omega⟩)
  · rw [nd_iff]
    have : (rows ((List.range k).map (fun j => ((0 : ℕ), j)) ++ L)).take k =
        List.replicate k 0 := by
      rw [rows, List.map_append, List.take_left' (by simp)]
      simp [Function.comp_def]
    rw [this]
    exact List.pairwise_replicate.2 (Or.inr le_rfl)

/-! ## The skew side -/

/-- Rows without mutual comparisons: a lower bound for the number of orders. -/
theorem factorial_le {w : ℕ} {H : Diagram} (hw : ∀ i, rowSize H i ≤ w)
    (h : ∀ p ∈ H, ∀ q ∈ H, p ≤ q → p.1 = q.1) : H.card.factorial ≤ nx H * w ^ H.card := by
  induction hn : H.card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
  rcases H.eq_empty_or_nonempty with rfl | ⟨⟨i, j⟩, hij⟩
  · simp at hn; subst hn; simp [nx_empty]
  set A := H.filter fun q => q.1 = i
  set B := H.filter fun q => ¬ q.1 = i
  have hAB : Disjoint A B := disjoint_filter_filter_not _ _ _
  have hU : A ∪ B = H := filter_union_filter_not_eq _ _
  have hA : 0 < A.card := card_pos.2 ⟨(i, j), mem_filter.2 ⟨hij, rfl⟩⟩
  have hc : A.card + B.card = n := by rw [← card_union_of_disjoint hAB, hU, hn]
  have h1 := nx_union hAB fun p hp q hq => by
    obtain ⟨hp, hp'⟩ := mem_filter.1 hp
    obtain ⟨hq, hq'⟩ := mem_filter.1 hq
    exact ⟨fun hle => hq' ((h p hp q hq hle).symm.trans hp'),
      fun hle => hq' ((h q hq p hp hle).trans hp')⟩
  have h2 := ih B.card (by omega) (H := B)
    (fun i' => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hw i'))
    (fun p hp q hq => h p (mem_filter.1 hp).1 q (mem_filter.1 hq).1) rfl
  have h3 : A.card.factorial ≤ w ^ A.card :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (hw i) _)
  rw [hU, hc] at h1
  rw [← Nat.choose_mul_factorial_mul_factorial (show A.card ≤ n by omega),
    show n - A.card = B.card by omega]
  calc _ ≤ n.choose A.card * w ^ A.card * (nx B * w ^ B.card) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h2
    _ = n.choose A.card * nx B * w ^ n := by rw [← hc, pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (le_trans ?_ h1)
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (nx_pos A))

theorem nd_upper {s : Diagram} {k w : ℕ} (hk : k ≤ s.card) (hw : ∀ i, rowSize s i ≤ w) :
    k.factorial * ((tabs s).filter fun f => ND k (des f)).card ≤ w ^ k * nx s := by
  have h3 : ((tabs s).filter fun f => ND k (des f)).card =
      ((LX s).filter fun L => ND k (dsc (rows L))).card := by
    rw [card_filter, card_filter, sum_LX]
  rw [h3]
  set N := (LX s).filter fun L => ND k (dsc (rows L)) with hN
  set 𝓗 := N.image fun L => (L.take k).toFinset with h𝓗
  -- facts about a list and its beginning
  have cut : ∀ L ∈ LX s, IsExt (L.take k).toFinset (L.take k) ∧
      IsExt (s \ (L.take k).toFinset) (L.drop k) ∧ (L.take k).toFinset ⊆ s ∧
      (L.take k).toFinset.card = k ∧
      ∀ p ∈ (L.take k).toFinset, ∀ q ∈ s \ (L.take k).toFinset, ¬ q ≤ p := by
    intro L hL
    rw [mem_LX] at hL
    have hp : (L.take k ++ L.drop k).Pairwise fun a b => ¬ b ≤ a := by
      rw [List.take_append_drop]; exact hL.2
    obtain ⟨p1, p2, p3⟩ := List.pairwise_append.1 hp
    have e1 : (L.take k).toFinset ∪ (L.drop k).toFinset = s := by
      rw [← List.toFinset_append, List.take_append_drop, hL.1]
    have hd : Disjoint (L.take k).toFinset (L.drop k).toFinset := by
      rw [disjoint_left]; intro x hx hx'
      exact p3 x (List.mem_toFinset.1 hx) x (List.mem_toFinset.1 hx') le_rfl
    have e2 : s \ (L.take k).toFinset = (L.drop k).toFinset := by
      rw [← e1, union_sdiff_left]; exact hd.symm.sdiff_eq_left
    refine ⟨⟨rfl, p1⟩, ⟨e2.symm, p2⟩, by rw [← e1]; exact subset_union_left, ?_, ?_⟩
    · have := (show IsExt (L.take k).toFinset (L.take k) from ⟨rfl, p1⟩).length
      rw [← this, List.length_take, hL.length]; omega
    · intro p hp q hq
      rw [e2] at hq
      exact p3 p (List.mem_toFinset.1 hp) q (List.mem_toFinset.1 hq)
  -- in a list without descents the rows of the beginning are taken from the bottom
  have order : ∀ L ∈ N, (L.take k).Pairwise fun p q => q.1 < p.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
    intro L hL
    obtain ⟨h1, h2⟩ := mem_filter.1 hL
    rw [nd_iff, rows, ← List.map_take, List.pairwise_map] at h2
    refine (h2.and (cut L h1).1.2).imp fun {p q} h => ?_
    rcases (show q.1 ≤ p.1 from h.1).lt_or_eq with h3 | h3
    · exact Or.inl h3
    · right
      refine ⟨h3.symm, ?_⟩
      by_contra hc
      exact h.2 (Prod.le_def.2 ⟨h3.le, by omega⟩)
  have up : N.card ≤ ∑ H ∈ 𝓗, nx (s \ H) := by
    simp only [nx_eq]
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun L => ⟨(L.take k).toFinset, L.drop k⟩) ?_ ?_
    · intro L hL
      rw [mem_coe] at hL
      exact mem_coe.2 (mem_sigma.2 ⟨mem_image_of_mem _ hL, mem_LX.2 (cut L (mem_filter.1 hL).1).2.1⟩)
    · intro L hL L' hL' e
      rw [mem_coe] at hL hL'
      simp only [Sigma.mk.injEq, heq_eq_eq] at e
      have o1 := order L hL; have o2 := order L' hL'
      have hperm : (L.take k).Perm (L'.take k) := by
        refine List.perm_of_nodup_nodup_toFinset_eq
          (cut L (mem_filter.1 hL).1).1.nodup (cut L' (mem_filter.1 hL').1).1.nodup e.1
      have h4 : L.take k = L'.take k := hperm.eq_of_pairwise (fun a b _ _ h h' => by
        exfalso; omega) o1 o2
      rw [← List.take_append_drop k L, h4, e.2, List.take_append_drop]
  have low : ∑ H ∈ 𝓗, nx H * nx (s \ H) ≤ nx s := by
    simp only [nx_eq, ← card_product]
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun x => x.2.1 ++ x.2.2) ?_ ?_
    · rintro ⟨H, L₁, L₂⟩ hx
      simp only [mem_coe, mem_sigma, mem_product, mem_LX] at hx ⊢
      obtain ⟨hH, h1, h2⟩ := hx
      obtain ⟨L, hL, rfl⟩ := mem_image.1 hH
      obtain ⟨_, _, c3, _, c5⟩ := cut L (mem_filter.1 hL).1
      refine ⟨by rw [List.toFinset_append, h1.1, h2.1, union_sdiff_of_subset c3],
        List.pairwise_append.2 ⟨h1.2, h2.2, fun a ha b hb => ?_⟩⟩
      exact c5 a (by rw [← h1.1]; exact List.mem_toFinset.2 ha) b
        (by rw [← h2.1]; exact List.mem_toFinset.2 hb)
    · rintro ⟨H, L₁, L₂⟩ hx ⟨H', L₁', L₂'⟩ hx' e
      simp only [mem_coe, mem_sigma, mem_product, mem_LX] at hx hx'
      have cd : ∀ H ∈ 𝓗, H.card = k := fun H hH => by
        obtain ⟨L, hL, rfl⟩ := mem_image.1 hH
        exact (cut L (mem_filter.1 hL).1).2.2.2.1
      have e0 : L₁.length = L₁'.length := by
        rw [hx.2.1.length, hx'.2.1.length, cd _ hx.1, cd _ hx'.1]
      obtain ⟨rfl, rfl⟩ := List.append_inj e e0
      have : H = H' := by rw [← hx.2.1.1, ← hx'.2.1.1]
      subst this; rfl
  calc k.factorial * N.card ≤ k.factorial * ∑ H ∈ 𝓗, nx (s \ H) := Nat.mul_le_mul_left _ up
    _ = ∑ H ∈ 𝓗, k.factorial * nx (s \ H) := mul_sum _ _ _
    _ ≤ ∑ H ∈ 𝓗, w ^ k * (nx H * nx (s \ H)) := sum_le_sum fun H hH => by
        obtain ⟨L, hL, rfl⟩ := mem_image.1 hH
        obtain ⟨c1, _, c3, c4, _⟩ := cut L (mem_filter.1 hL).1
        have o := order L hL
        have := factorial_le (w := w) (H := (L.take k).toFinset)
          (fun i => (card_le_card (filter_subset_filter _ c3)).trans (hw i))
          fun p hp q hq hpq => by
            by_contra hne
            have h1 : p.1 < q.1 := lt_of_le_of_ne (Prod.le_def.1 hpq).1 hne
            let R : ℕ × ℕ → ℕ × ℕ → Prop := fun a b => ¬ (a.1 < b.1 ∧ a ≤ b) ∧ ¬ (b.1 < a.1 ∧ b ≤ a)
            have hR : (L.take k).Pairwise R := (c1.2.and o).imp fun {a b} h =>
              ⟨fun h' => by have := h'.1; omega, fun h' => h.1 h'.2⟩
            have : Std.Symm R := ⟨fun a b h => ⟨h.2, h.1⟩⟩
            have hr : ∀ a ∈ L.take k, R a a := fun a _ =>
              ⟨fun h => lt_irrefl _ h.1, fun h => lt_irrefl _ h.1⟩
            have := List.Pairwise.forall_of_forall hr hR
              (List.mem_toFinset.1 hp) (List.mem_toFinset.1 hq)
            exact this.1 ⟨h1, hpq⟩
        rw [c4] at this
        calc _ ≤ (nx (L.take k).toFinset * w ^ k) * nx (s \ (L.take k).toFinset) :=
              Nat.mul_le_mul_right _ this
          _ = _ := by ring
    _ = w ^ k * ∑ H ∈ 𝓗, nx H * nx (s \ H) := (mul_sum _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ low

/-! ## The estimate -/

/-- The first row of the random shape: the counting form of the estimate. -/
theorem first_row {s : Diagram} (hs : skew s) {k w : ℕ} (hk : k ≤ s.card)
    (hw : ∀ i, rowSize s i ≤ w) :
    (((tabs s).filter fun f => k ≤ rowSize (V f) 0).card : ℝ) ≤
      s.card.choose k * w ^ k / k.factorial * nx s := by
  have hC : (0 : ℝ) < s.card.choose k := by exact_mod_cast Nat.choose_pos hk
  have h1 := sum_V hs fun ν d => if k ≤ rowSize ν 0 ∧ ND k d then 1 else 0
  have h2 : ∑ f ∈ tabs s, (if k ≤ rowSize (V f) 0 ∧ ND k (des f) then (1 : ℝ) else 0) ≤
      ((tabs s).filter fun f => ND k (des f)).card := by
    rw [card_filter]; push_cast
    exact sum_le_sum fun f _ => by split_ifs <;> first | tauto | norm_num
  have h3 : (((tabs s).filter fun f => k ≤ rowSize (V f) 0).card : ℝ) / s.card.choose k ≤
      ∑ f ∈ tabs s, (∑ q ∈ tabs (V f), if k ≤ rowSize (V f) 0 ∧ ND k (des q) then (1 : ℝ) else 0) /
        (tabs (V f)).card := by
    rw [card_filter]; push_cast
    rw [sum_div]
    refine sum_le_sum fun f _ => ?_
    split_ifs with hf
    · have h4 := (V_straight f).nd_lower hf
      rw [V_card] at h4
      have h5 : (0 : ℝ) < (tabs (V f)).card := by exact_mod_cast card_tabs_pos _
      have h6 : (nx (V f) : ℝ) ≤ s.card.choose k *
          ((tabs (V f)).filter fun q => ND k (des q)).card := by exact_mod_cast h4
      rw [div_le_div_iff₀ hC h5, one_mul]
      refine h6.trans (le_of_eq ?_)
      rw [card_filter]; push_cast; simp only [hf, true_and]; ring
    · simp [hf]
  have h7 : (k.factorial : ℝ) * ((tabs s).filter fun f => ND k (des f)).card ≤ w ^ k * nx s := by
    exact_mod_cast nd_upper hk hw
  have h8 := (h3.trans h1.ge).trans h2
  rw [div_le_iff₀ hC] at h8
  have h9 : (0 : ℝ) < k.factorial := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ h9]
  nlinarith [mul_le_mul_of_nonneg_left h8 h9.le, mul_le_mul_of_nonneg_left h7 hC.le]

/-- The simplified form of the bound. -/
theorem choose_bound {n k : ℕ} (hk : 1 ≤ k) (w : ℕ) :
    (n.choose k * w ^ k / k.factorial : ℝ) ≤ (Real.exp 1 ^ 2 * n * w / k ^ 2) ^ k := by
  have h1 : (n.choose k : ℝ) ≤ n ^ k / k.factorial := Nat.choose_le_pow_div k n
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (k : ℝ) ^ k / k.factorial ≤ Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp _ hk'.le k
  have h3 : (0 : ℝ) < k.factorial := by positivity
  have h4 : 1 / (k.factorial : ℝ) ≤ Real.exp 1 ^ k / k ^ k := by
    rw [div_le_div_iff₀ h3 (by positivity)]
    rw [div_le_iff₀ h3] at h2; linarith
  calc (n.choose k * w ^ k / k.factorial : ℝ) ≤ n ^ k / k.factorial * w ^ k / k.factorial := by
        gcongr
    _ = (n * w : ℝ) ^ k * (1 / k.factorial) * (1 / k.factorial) := by rw [mul_pow]; ring
    _ ≤ (n * w : ℝ) ^ k * (Real.exp 1 ^ k / k ^ k) * (Real.exp 1 ^ k / k ^ k) := by gcongr
    _ = _ := by rw [div_pow, mul_assoc (Real.exp 1 ^ 2), mul_pow (Real.exp 1 ^ 2), ← pow_mul, ← pow_mul]; ring

end BksSkewNormality
