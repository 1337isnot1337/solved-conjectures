import Conjectures.DeepIntersectingShadows.Chains
import Conjectures.DeepIntersectingShadows.Compress
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.SetFamily.LYM

/-!
# The matching bound on a band of levels

A `k`-Sperner family of sets with at most `r + 1` points can be moved to the levels `b, …, r + 1`,
where `b + k = r + 1`. Disjoint saturated chains then bound its size by the sizes of the levels
`b, …, r` and the deep shadow of its possible members on the level `r + 1`.
-/

open Finset

namespace DeepIntersectingShadows

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The sets on level `d` above a member of a family. -/
def above (d : ℕ) (E : Finset (Finset α)) : Finset (Finset α) :=
  univ.filter fun S => #S = d ∧ ∃ A ∈ E, A ⊆ S

lemma mem_above {d : ℕ} {E : Finset (Finset α)} {S : Finset α} :
    S ∈ above d E ↔ #S = d ∧ ∃ A ∈ E, A ⊆ S := by simp [above]

/-- The binomial coefficients increase up to the middle. -/
lemma choose_mono_half {n i d : ℕ} (hid : i ≤ d) (hd : 2 * d ≤ n) : n.choose i ≤ n.choose d := by
  induction d, hid using Nat.le_induction with
  | base => exact le_rfl
  | succ d _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Lubell's argument: an antichain below the middle has at most as many members as there are sets
above it on a higher level that is not above the middle. -/
lemma card_le_above {d : ℕ} {E : Finset (Finset α)} (hE : IsAntichain (· ⊆ ·) (E : Set (Finset α)))
    (hd : ∀ A ∈ E, #A ≤ d) (hdn : 2 * d ≤ Fintype.card α) : #E ≤ #(above d E) := by
  set n := Fintype.card α
  have hE' : IsAntichain (· ⊆ ·) ((E.image compl : Finset (Finset α)) : Set (Finset α)) := by
    intro X hX Y hY hne hXY
    obtain ⟨A, hA, rfl⟩ := mem_image.1 (mem_coe.1 hX)
    obtain ⟨B, hB, rfl⟩ := mem_image.1 (mem_coe.1 hY)
    exact hE hB hA (fun h => hne (by rw [h])) (compl_subset_compl.1 hXY)
  have h1 := le_card_falling_div_choose (𝕜 := ℚ) (k := d) (by omega) hE'
  have hC : (0 : ℚ) < n.choose (n - d) := by exact_mod_cast Nat.choose_pos (Nat.sub_le _ _)
  have h2 : ∀ i ∈ range (d + 1), (#((E.image compl).slice (n - i)) : ℚ) / n.choose (n - d) ≤
      (#((E.image compl).slice (n - i)) : ℚ) / n.choose (n - i) := fun i hi => by
    rw [mem_range] at hi
    refine div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast Nat.choose_pos (Nat.sub_le _ _)) ?_
    rw [Nat.choose_symm (by omega), Nat.choose_symm (by omega)]
    exact_mod_cast choose_mono_half (by omega : i ≤ d) hdn
  have h3 := (sum_le_sum h2).trans h1
  rw [← sum_div, div_le_div_iff_of_pos_right hC] at h3
  have h4 : #E = ∑ i ∈ range (d + 1), #((E.image compl).slice (n - i)) := by
    rw [← card_image_of_injective E compl_injective,
      card_eq_sum_card_fiberwise (f := fun X => n - #X) (t := range (d + 1))]
    · refine sum_congr rfl fun i hi => congrArg card ?_
      ext X
      rw [mem_filter, mem_slice]
      have := card_le_univ X
      rw [mem_range] at hi
      exact and_congr_right fun _ => by omega
    · intro X hX
      obtain ⟨A, hA, rfl⟩ := mem_image.1 (mem_coe.1 hX)
      have := hd A hA
      have := card_compl A
      have := card_le_univ A
      simp only [coe_range, Set.mem_Iio]; omega
  have h5 : #(falling (n - d) (E.image compl)) ≤ #(above d E) := by
    rw [← card_image_of_injective (falling (n - d) (E.image compl)) compl_injective]
    refine card_le_card fun S hS => ?_
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hS
    obtain ⟨⟨Y, hY, hXY⟩, h6⟩ := mem_falling.1 hX
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hY
    exact mem_above.2 ⟨by rw [card_compl, h6]; omega, A, hA, subset_compl_comm.1 hXY⟩
  refine le_trans ?_ h5
  rw [h4]
  exact_mod_cast h3

/-- Pushing up: the members of size less than `b` can be replaced. -/
lemma exists_push {k b r : ℕ} (hbk : b + k = r + 1) (hr : 2 * r ≤ Fintype.card α)
    {F : Finset (Finset α)} (hF : KSperner k F) (hF1 : ∀ A ∈ F, #A ≤ r + 1) :
    ∃ F' : Finset (Finset α), KSperner k F' ∧ #F ≤ #F' ∧ (∀ A ∈ F', b ≤ #A ∧ #A ≤ r + 1) ∧
      ∀ A ∈ F', #A = r + 1 → A ∈ F := by
  obtain ⟨h, h1, h2⟩ := kSperner_iff.1 hF
  let L : ℕ → Finset (Finset α) := fun i => F.filter fun A => h A = i ∧ #A < b + i
  let M : ℕ → Finset (Finset α) := fun i => F.filter fun A => h A = i ∧ b + i ≤ #A
  have hL : ∀ {i A}, A ∈ L i ↔ A ∈ F ∧ h A = i ∧ #A < b + i := by simp [L]
  have hM : ∀ {i A}, A ∈ M i ↔ A ∈ F ∧ h A = i ∧ b + i ≤ #A := by simp [M]
  let U : ℕ → Finset (Finset α) := fun i => above (b + i) (L i)
  -- membership in a new class determines its index
  have hUM : ∀ {i j S}, S ∈ U i → S ∈ M j → False := fun {i j S} hS hS' => by
    obtain ⟨h3, A, hA, h4⟩ := mem_above.1 hS
    obtain ⟨h5, h6, h7⟩ := hM.1 hS'
    obtain ⟨h8, h9, h10⟩ := hL.1 hA
    have := h2 A h8 S h5 (h4.ssubset_of_ne (by rintro rfl; omega))
    omega
  let N : ℕ → Finset (Finset α) := fun i => M i ∪ U i
  have hidx : ∀ {i j S}, S ∈ N i → S ∈ N j → i = j := fun {i j S} hS hS' => by
    rcases mem_union.1 hS with h3 | h3 <;> rcases mem_union.1 hS' with h4 | h4
    · exact (hM.1 h3).2.1.symm.trans (hM.1 h4).2.1
    · exact (hUM h4 h3).elim
    · exact (hUM h3 h4).elim
    · have := (mem_above.1 h3).1; have := (mem_above.1 h4).1; omega
  -- comparable members of the new family have increasing indices
  have hstep : ∀ {i j S R}, S ∈ N i → R ∈ N j → S ⊂ R → i < j := by
    intro i j S R hS hR hSR
    have hc := card_lt_card hSR
    have hd : ∃ A ∈ F, h A = i ∧ A ⊆ S := by
      rcases mem_union.1 hS with h3 | h3
      · exact ⟨S, (hM.1 h3).1, (hM.1 h3).2.1, Subset.rfl⟩
      · obtain ⟨-, A, hA, h4⟩ := mem_above.1 h3
        exact ⟨A, (hL.1 hA).1, (hL.1 hA).2.1, h4⟩
    rcases mem_union.1 hR with h4 | h4
    · obtain ⟨A, h5, h6, h7⟩ := hd
      obtain ⟨h8, h9, -⟩ := hM.1 h4
      have := h2 A h5 R h8 (h7.trans_ssubset hSR)
      omega
    · have h5 := (mem_above.1 h4).1
      have h6 : b + i ≤ #S := by
        rcases mem_union.1 hS with h3 | h3
        · exact (hM.1 h3).2.2
        · exact (mem_above.1 h3).1.ge
      omega
  refine ⟨(range k).biUnion N, ?_, ?_, fun A hA => ?_, fun A hA hA' => ?_⟩
  · have hex : ∀ A ∈ (range k).biUnion N, ∃ i < k, A ∈ N i := fun A hA => by simpa using hA
    choose! e he1 he2 using hex
    exact kSperner_iff.2 ⟨e, he1, fun A hA B hB hAB => hstep (he2 A hA) (he2 B hB) hAB⟩
  · rw [card_biUnion fun i _ j _ hij => disjoint_left.2 fun A hA hA' => hij (hidx hA hA'),
      card_eq_sum_card_fiberwise (f := h) (t := range k) fun A hA =>
        mem_coe.2 (mem_range.2 (h1 A hA))]
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    rw [card_union_of_disjoint (disjoint_left.2 fun S hS hS' => hUM hS' hS)]
    have h3 : #(L i) ≤ #(U i) := by
      refine card_le_above (fun A hA B hB hne hAB => ?_) (fun A hA => (hL.1 hA).2.2.le) (by omega)
      obtain ⟨h3, h4, -⟩ := hL.1 (mem_coe.1 hA)
      obtain ⟨h5, h6, -⟩ := hL.1 (mem_coe.1 hB)
      have := h2 A h3 B h5 (hAB.ssubset_of_ne hne)
      omega
    refine le_trans ?_ (Nat.add_le_add_left h3 _)
    refine (card_le_card fun A hA => ?_).trans (card_union_le _ _)
    obtain ⟨h4, h5⟩ := mem_filter.1 hA
    rw [mem_union, hM, hL]
    rcases lt_or_ge (#A) (b + i) with h6 | h6
    · exact Or.inr ⟨h4, h5, h6⟩
    · exact Or.inl ⟨h4, h5, h6⟩
  · obtain ⟨i, hi, h3⟩ := mem_biUnion.1 hA
    rw [mem_range] at hi
    rcases mem_union.1 h3 with h4 | h4
    · obtain ⟨h5, -, h6⟩ := hM.1 h4
      exact ⟨by omega, hF1 A h5⟩
    · have := (mem_above.1 h4).1; omega
  · obtain ⟨i, hi, h3⟩ := mem_biUnion.1 hA
    rw [mem_range] at hi
    rcases mem_union.1 h3 with h4 | h4
    · exact (hM.1 h4).1
    · have := (mem_above.1 h4).1; omega

omit [Fintype α] in
/-- The deficiency form of Hall's theorem for inclusion between two levels. -/
lemma exists_matching {b m : ℕ} {H : Finset (Finset α)}
    (hH : ∀ G ⊆ H, #G ≤ #(falling b G) + m) : ∃ U ⊆ H, #H ≤ #U + m ∧
      ∃ f : Finset α → Finset α, Set.InjOn f U ∧ ∀ A ∈ U, #(f A) = b ∧ f A ⊆ A := by
  classical
  let N : ↥H → Finset (Finset α ⊕ Fin m) := fun A => (falling b {(A : Finset α)}).disjSum univ
  obtain ⟨f, hf1, hf2⟩ := (all_card_le_biUnion_card_iff_exists_injective N).1 (by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    have h1 := hH (S.map (Function.Embedding.subtype _)) fun A hA => by
      obtain ⟨A', -, rfl⟩ := mem_map.1 hA; exact A'.2
    rw [card_map] at h1
    refine h1.trans ?_
    rw [← card_toLeft_add_card_toRight (u := S.biUnion N)]
    refine Nat.add_le_add (card_le_card fun B hB => ?_) ?_
    · obtain ⟨⟨A, hA, h2⟩, h3⟩ := mem_falling.1 hB
      obtain ⟨A', hA', rfl⟩ := mem_map.1 hA
      rw [mem_toLeft, mem_biUnion]
      exact ⟨A', hA', by simpa [N, mem_falling] using ⟨h2, h3⟩⟩
    · obtain ⟨A, hA⟩ := hS
      refine le_of_eq_of_le (by simp) (card_le_card (s := univ) fun i _ => ?_)
      rw [mem_toRight, mem_biUnion]
      exact ⟨A, hA, by simp [N]⟩)
  let V : Finset ↥H := univ.filter fun A => (f A).isLeft
  let f' : Finset α → Finset α := fun A => if hA : A ∈ H then ((f ⟨A, hA⟩).getLeft?).getD ∅ else ∅
  have hf' : ∀ A ∈ V, f A = .inl (f' A) := fun A hA => by
    have h1 := (mem_filter.1 hA).2
    obtain ⟨B, hB⟩ := Sum.isLeft_iff.1 h1
    simp [f', hB]
  refine ⟨V.map (Function.Embedding.subtype _), fun A hA => ?_, ?_, f', ?_, fun A hA => ?_⟩
  · obtain ⟨A', -, rfl⟩ := mem_map.1 hA; exact A'.2
  · rw [card_map]
    have h1 : #H = #V + #(univ.filter fun A : ↥H => ¬ (f A).isLeft) := by
      rw [card_filter_add_card_filter_not, card_univ, Fintype.card_coe]
    rw [h1]
    refine Nat.add_le_add_left ?_ _
    refine le_of_le_of_eq (card_le_card_of_injOn (t := (univ : Finset (Fin m)).map
      Function.Embedding.inr) f (fun A hA => ?_) hf1.injOn) (by simp)
    have h2 := (mem_filter.1 (mem_coe.1 hA)).2
    rcases h3 : f A with B | i
    · simp [h3] at h2
    · simp
  · intro A hA B hB hAB
    obtain ⟨A', hA', rfl⟩ := mem_map.1 (mem_coe.1 hA)
    obtain ⟨B', hB', rfl⟩ := mem_map.1 (mem_coe.1 hB)
    refine congrArg Subtype.val (hf1 ?_)
    rw [hf' A' hA', hf' B' hB']
    exact congrArg _ hAB
  · obtain ⟨A', hA', rfl⟩ := mem_map.1 hA
    have h1 := hf2 A'
    rw [hf' A' hA'] at h1
    have h2 : f' A' ⊆ A' ∧ #(f' A') = b := by simpa [N, mem_falling] using h1
    exact ⟨h2.2, h2.1⟩

/-- **The matching bound.** Let `H` contain the possible members of size `r + 1`. -/
theorem card_le_band {k b r m : ℕ} (hbk : b + k = r + 1) (hr : 2 * r ≤ Fintype.card α)
    {F H : Finset (Finset α)} (hF : KSperner k F) (hF1 : ∀ A ∈ F, #A ≤ r + 1)
    (hF2 : ∀ A ∈ F, #A = r + 1 → A ∈ H) (hH1 : ∀ A ∈ H, #A = r + 1)
    (hH : ∀ G ⊆ H, #G ≤ #(falling b G) + m) :
    #F ≤ ∑ j ∈ Ico b (r + 1), (Fintype.card α).choose j + m := by
  classical
  obtain ⟨F', h1, h2, h3, h4⟩ := exists_push hbk hr hF hF1
  obtain ⟨U, hU1, hU2, f, hf1, hf2⟩ := exists_matching hH
  -- number the matched pairs
  let e := U.equivFin
  let u : ℕ → Finset α := fun i => if hi : i < #U then e.symm ⟨i, hi⟩ else ∅
  have hu : ∀ i (hi : i < #U), u i = e.symm ⟨i, hi⟩ := fun i hi => by simp [u, hi]
  have huU : ∀ i ∈ range #U, u i ∈ U := fun i hi => by
    rw [hu i (mem_range.1 hi)]; exact (e.symm _).2
  have hui : Set.InjOn u (range #U) := fun i hi j hj hij => by
    rw [hu i (mem_range.1 hi), hu j (mem_range.1 hj)] at hij
    simpa using e.symm.injective (Subtype.ext hij)
  obtain ⟨c, hc⟩ := exists_chains #U (b := fun i => f (u i)) (u := u) (s := b) (d := k)
    (I := range #U) (card_range _)
    ⟨fun i hi j hj hij => hui hi hj (hf1 (huU i hi) (huU j hj) hij), hui,
      fun i hi => (hf2 _ (huU i hi)).1, fun i hi => by rw [hbk]; exact hH1 _ (hU1 (huU i hi)),
      fun i hi => (hf2 _ (huU i hi)).2⟩
  -- the band
  let B : Finset (Finset α) := (univ.filter fun A => b ≤ #A ∧ #A ≤ r) ∪ H
  have hB : #B ≤ ∑ j ∈ Ico b (r + 1), (Fintype.card α).choose j + #H := by
    refine (card_union_le _ _).trans (Nat.add_le_add_right (le_of_eq ?_) _)
    rw [card_eq_sum_card_fiberwise (f := card) (t := Ico b (r + 1)) fun A hA => by
      have := (mem_filter.1 (mem_coe.1 hA)).2
      simp only [coe_Ico, Set.mem_Ico]; omega]
    refine sum_congr rfl fun j hj => ?_
    rw [← card_univ, ← card_powersetCard]
    refine congrArg card ?_
    ext A
    rw [mem_Ico] at hj
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    omega
  have hF'B : F' ⊆ B := fun A hA => by
    have h5 := h3 A hA
    rcases Nat.lt_or_ge r #A with h6 | h6
    · have h7 : #A = r + 1 := by omega
      exact mem_union_right _ (hF2 A (h4 A hA h7) h7)
    · exact mem_union_left _ (by simp [h5.1, h6])
  -- every chain has a set outside the family
  have hmiss : ∀ i ∈ range #U, ∃ j ≤ k, c j i ∈ B \ F' := by
    intro i hi
    by_contra hcon
    push Not at hcon
    have h5 : ∀ j ≤ k, c j i ∈ F' := fun j hj => by
      by_contra h6
      refine hcon j hj (mem_sdiff.2 ⟨?_, h6⟩)
      rcases eq_or_lt_of_le hj with rfl | hj'
      · obtain ⟨i', hi', h7⟩ := mem_image.1 (hc.last i hi)
        exact mem_union_right _ (hU1 (h7 ▸ huU i' hi'))
      · have := hc.card j hj i hi
        exact mem_union_left _ (by simp [this]; omega)
    have h6 := h1 ((range (k + 1)).image fun j => c j i)
      (image_subset_iff.2 fun j hj => h5 j (by rw [mem_range] at hj; omega)) (by
        intro X hX Y hY _
        obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_coe.1 hX)
        obtain ⟨j', hj', rfl⟩ := mem_image.1 (mem_coe.1 hY)
        rw [mem_range] at hj hj'
        rcases le_total j j' with h7 | h7
        · exact Or.inl (hc.subset hi h7 (by omega))
        · exact Or.inr (hc.subset hi h7 (by omega)))
    rw [card_image_of_injOn, card_range] at h6
    · omega
    · intro j hj j' hj' h7
      simp only [coe_range, Set.mem_Iio] at hj hj'
      have h8 := hc.card j (by omega) i hi
      have h9 := hc.card j' (by omega) i hi
      simp only at h7
      rw [h7] at h8; omega
  choose! w hw1 hw2 using hmiss
  have h5 : #U ≤ #(B \ F') := by
    rw [← card_range #U]
    refine card_le_card_of_injOn (fun i => c (w i) i) (fun i hi => hw2 i hi) fun i hi j hj hij => ?_
    simp only at hij
    have h6 := hc.card _ (hw1 i hi) i hi
    have h7 := hc.card _ (hw1 j hj) j hj
    have h8 : w i = w j := by rw [hij] at h6; omega
    rw [h8] at hij
    exact hc.inj _ (hw1 j hj) hi hj hij
  have h6 := card_sdiff_add_card_eq_card hF'B
  omega

end DeepIntersectingShadows
