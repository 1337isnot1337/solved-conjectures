import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Conjectures.OneIntersectionCocliques.Cube

/-!
# The one-intersection graph on `k`-subsets and its largest cocliques

The graph, the 2-stars, the size bound for `k ≥ 3`, uniqueness for `k ≥ 4` and the resulting bound
on colourings.
-/

namespace OneIntersectionCocliques

open Finset

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- The graph on the `k`-subsets of `α` in which two different sets are adjacent when they have
exactly one common element. -/
def oneGraph (k : ℕ) : SimpleGraph (KSet α k) where
  Adj K L := K ≠ L ∧ (K.1 ∩ L.1).card = 1
  symm := ⟨fun K L h => ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {α}

/-- The 2-star: all `k`-sets that contain both `a` and `b`. -/
def twoStar (k : ℕ) (a b : α) : Finset (KSet α k) := univ.filter fun K => a ∈ K.1 ∧ b ∈ K.1

@[simp] theorem mem_twoStar {k : ℕ} {a b : α} {K : KSet α k} :
    K ∈ twoStar k a b ↔ a ∈ K.1 ∧ b ∈ K.1 := by simp [twoStar]

omit [Fintype α] in
/-- For `k ≠ 1` the condition `K ≠ L` in the definition of the graph is automatic. -/
theorem oneGraph_adj {k : ℕ} (hk : k ≠ 1) (K L : KSet α k) :
    (oneGraph α k).Adj K L ↔ (K.1 ∩ L.1).card = 1 := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rw [inter_self, K.2] at h
  exact hk h

omit [Fintype α] in
theorem isIndepSet_iff {k : ℕ} (hk : k ≠ 1) (I : Finset (KSet α k)) :
    (oneGraph α k).IsIndepSet (I : Set (KSet α k)) ↔
      ∀ K ∈ I, ∀ L ∈ I, (K.1 ∩ L.1).card ≠ 1 := by
  constructor
  · intro h K hK L hL hc
    have ha := (oneGraph_adj hk K L).2 hc
    exact h hK hL ha.1 ha
  · intro h K hK L hL _ ha
    exact h K hK L hL ha.2

theorem twoStar_isIndepSet {k : ℕ} (hk : k ≠ 1) {a b : α} (hab : a ≠ b) :
    (oneGraph α k).IsIndepSet (twoStar k a b : Set (KSet α k)) := by
  rw [isIndepSet_iff hk]
  intro K hK L hL h
  rw [mem_twoStar] at hK hL
  have : ({a, b} : Finset α) ⊆ K.1 ∩ L.1 := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hK, hL]
  have := card_le_card this
  rw [card_pair hab] at this
  omega

theorem card_twoStar {k : ℕ} (hk : 2 ≤ k) {a b : α} (hab : a ≠ b) :
    (twoStar k a b).card = (Fintype.card α - 2).choose (k - 2) := by
  have hS : ({a, b} : Finset α).card = 2 := card_pair hab
  have hc : (({a, b} : Finset α)ᶜ).card = Fintype.card α - 2 := by rw [card_compl, hS]
  rw [← hc, ← card_powersetCard]
  have hd : ∀ R ∈ powersetCard (k - 2) ({a, b} : Finset α)ᶜ, Disjoint {a, b} R := by
    intro R hR
    rw [disjoint_left]
    exact fun x hx hr => mem_compl.1 ((mem_powersetCard.1 hR).1 hr) hx
  have hsub : ∀ K : Finset α, a ∈ K ∧ b ∈ K ↔ {a, b} ⊆ K := by
    intro K; simp [insert_subset_iff]
  apply card_bij (fun K _ => K.1 \ {a, b})
  · intro K hK
    rw [mem_twoStar, hsub] at hK
    rw [mem_powersetCard, card_sdiff_of_subset hK, K.2, hS]
    exact ⟨fun x hx => mem_compl.2 (mem_sdiff.1 hx).2, rfl⟩
  · intro K hK L hL h
    rw [mem_twoStar, hsub] at hK hL
    apply Subtype.ext
    rw [← union_sdiff_of_subset hK, h, union_sdiff_of_subset hL]
  · intro R hR
    refine ⟨⟨{a, b} ∪ R, ?_⟩, ?_, ?_⟩
    · rw [card_union_of_disjoint (hd R hR), hS, (mem_powersetCard.1 hR).2]; omega
    · rw [mem_twoStar, hsub]; exact subset_union_left
    · exact union_sdiff_cancel_left (hd R hR)

/-- The size bound, for every `k ≥ 3`. -/
theorem card_le_of_isIndepSet {k : ℕ} (hk : 3 ≤ k) (hn : Fintype.card α = k ^ 2 - k + 1)
    {I : Finset (KSet α k)} (hI : (oneGraph α k).IsIndepSet (I : Set (KSet α k))) :
    I.card ≤ (Fintype.card α - 2).choose (k - 2) := by
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  have e : (q + 1) ^ 2 - (q + 1) + 1 = q ^ 2 + q + 1 := by
    have : (q + 1) ^ 2 = q ^ 2 + q + (q + 1) := by ring
    omega
  rw [e] at hn
  have := (ratio_bound q (by omega) hn I ((isIndepSet_iff (by omega) I).1 hI)).1
  rwa [hn, show q ^ 2 + q + 1 - 2 = q ^ 2 + q - 1 by omega, show q + 1 - 2 = q - 1 by omega]

/-- Uniqueness: a coclique of the largest size is a 2-star, for every `k ≥ 4`. -/
theorem eq_twoStar_of_card_eq {k : ℕ} (hk : 4 ≤ k) (hn : Fintype.card α = k ^ 2 - k + 1)
    {I : Finset (KSet α k)} (hI : (oneGraph α k).IsIndepSet (I : Set (KSet α k)))
    (hc : I.card = (Fintype.card α - 2).choose (k - 2)) :
    ∃ a b : α, a ≠ b ∧ I = twoStar k a b := by
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  have e : (q + 1) ^ 2 - (q + 1) + 1 = q ^ 2 + q + 1 := by
    have : (q + 1) ^ 2 = q ^ 2 + q + (q + 1) := by ring
    omega
  rw [e] at hn
  have hqq : 3 * q ≤ q ^ 2 := by nlinarith
  have hI' := (isIndepSet_iff (by omega) I).1 hI
  have hU := (ratio_bound q (by omega) hn I hI').2 (by
    rw [hc, hn, show q ^ 2 + q + 1 - 2 = q ^ 2 + q - 1 by omega, show q + 1 - 2 = q - 1 by omega])
  let 𝓕 : Finset (Finset α) := I.map (Function.Embedding.subtype _)
  have hmem : ∀ K : Finset α, K ∈ 𝓕 ↔ ∃ h : K.card = q + 1, (⟨K, h⟩ : KSet α (q + 1)) ∈ I := by
    intro K
    simp [𝓕]
  have hcube : CubeQuadratic (q + 1) fun K => if K ∈ 𝓕 then (1 : ℝ) else 0 := by
    have : (fun K => if K ∈ 𝓕 then (1 : ℝ) else 0) = ext0 (ind I) := by
      funext K
      unfold ext0
      by_cases h : K.card = q + 1 <;> simp [hmem, h]
    rw [this]
    exact cube_of_mem_U hU
  have hpos : 0 < I.card := by rw [hc]; exact Nat.choose_pos (by omega)
  obtain ⟨S, hS, hstar⟩ := contains_star (𝓕 := 𝓕) hk (by rw [hn]; nlinarith)
    (fun K hK => ((hmem K).1 hK).1)
    (fun K hK L hL => by
      obtain ⟨_, h1⟩ := (hmem K).1 hK
      obtain ⟨_, h2⟩ := (hmem L).1 hL
      exact hI' _ h1 _ h2) hcube
    (by rw [← card_pos, card_map]; exact hpos)
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hS
  refine ⟨a, b, hab, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro K hK
    rw [mem_twoStar] at hK
    exact ((hmem K.1).1 (hstar K.1 K.2 (by
      rw [insert_subset_iff, singleton_subset_iff]; exact hK))).2
  · rw [hc, card_twoStar (by omega) hab]

theorem indepNum_eq {k : ℕ} (hk : 3 ≤ k) (hn : Fintype.card α = k ^ 2 - k + 1) :
    (oneGraph α k).indepNum = (Fintype.card α - 2).choose (k - 2) := by
  have hkk : 3 * k ≤ k ^ 2 := by nlinarith
  apply le_antisymm
  · obtain ⟨I, hI⟩ := (oneGraph α k).exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    exact card_le_of_isIndepSet hk hn hI.isIndepSet
  · obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card α by omega)
    rw [← card_twoStar (by omega) hab]
    exact (twoStar_isIndepSet (by omega) hab).card_le_indepNum

theorem isMaximumIndepSet_iff {k : ℕ} (hk : 4 ≤ k) (hn : Fintype.card α = k ^ 2 - k + 1)
    (I : Finset (KSet α k)) :
    (oneGraph α k).IsMaximumIndepSet I ↔ ∃ a b : α, a ≠ b ∧ I = twoStar k a b := by
  constructor
  · intro h
    exact eq_twoStar_of_card_eq hk hn h.isIndepSet
      (((oneGraph α k).maximumIndepSet_card_eq_indepNum I h).trans (indepNum_eq (by omega) hn))
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨twoStar_isIndepSet (by omega) hab, fun J hJ => ?_⟩
    rw [card_twoStar (by omega) hab]
    exact card_le_of_isIndepSet (by omega) hn hJ

theorem card_mul_choose {k : ℕ} (hk : 2 ≤ k) :
    (k ^ 2 - k + 1) * (k ^ 2 - k + 1 - 2).choose (k - 2) = (k ^ 2 - k + 1).choose k := by
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  have e : (q + 1) ^ 2 - (q + 1) + 1 = q ^ 2 + q + 1 := by
    have : (q + 1) ^ 2 = q ^ 2 + q + (q + 1) := by ring
    omega
  rw [e, show q ^ 2 + q + 1 - 2 = q ^ 2 + q - 1 by omega, show q + 1 - 2 = q - 1 by omega]
  exact star_mul q (by omega)

/-- Two 2-stars have a common member when `4 ≤ k ≤ |α|`. -/
theorem twoStar_inter {k : ℕ} (hk : 4 ≤ k) (hn : k ≤ Fintype.card α) (a b c d : α) :
    ∃ K, K ∈ twoStar k a b ∧ K ∈ twoStar k c d := by
  obtain ⟨K, hK, _, hc⟩ := exists_subsuperset_card_eq (subset_univ ({a, b, c, d} : Finset α))
    (card_le_four.trans hk) (by rwa [card_univ])
  refine ⟨⟨K, hc⟩, ?_⟩
  simp only [mem_twoStar]
  refine ⟨⟨hK ?_, hK ?_⟩, hK ?_, hK ?_⟩ <;> simp

theorem not_colorable {k : ℕ} (hk : 4 ≤ k) (hn : Fintype.card α = k ^ 2 - k + 1) :
    ¬ (oneGraph α k).Colorable (k ^ 2 - k + 1) := by
  rintro ⟨C⟩
  have hkk : 4 * k ≤ k ^ 2 := by nlinarith
  set m := (k ^ 2 - k + 1 - 2).choose (k - 2) with hm
  let cls : Fin (k ^ 2 - k + 1) → Finset (KSet α k) := fun i => univ.filter fun K => C K = i
  have hind : ∀ i, (oneGraph α k).IsIndepSet (cls i : Set (KSet α k)) := by
    intro i K hK L hL _ ha
    have h1 : C K = i := by simpa [cls] using hK
    have h2 : C L = i := by simpa [cls] using hL
    exact C.valid ha (h1.trans h2.symm)
  have hle : ∀ i, (cls i).card ≤ m := by
    intro i
    have := card_le_of_isIndepSet (by omega) hn (hind i)
    rwa [hn] at this
  have hsum : ∑ i, (cls i).card = ∑ _i : Fin (k ^ 2 - k + 1), m := by
    rw [← card_eq_sum_card_fiberwise (f := C) (s := univ) (t := univ) (by simp)]
    rw [sum_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_finset_len, hn,
      smul_eq_mul, hm, card_mul_choose (by omega)]
  have heq := (sum_eq_sum_iff_of_le fun i _ => hle i).1 hsum
  have star : ∀ i, ∃ a b : α, a ≠ b ∧ cls i = twoStar k a b := by
    intro i
    apply eq_twoStar_of_card_eq hk hn (hind i)
    rw [heq i (mem_univ i), hn]
  obtain ⟨a, b, _, h1⟩ := star ⟨0, by omega⟩
  obtain ⟨c, d, _, h2⟩ := star ⟨1, by omega⟩
  obtain ⟨K, hK1, hK2⟩ := twoStar_inter hk (show k ≤ Fintype.card α by omega) a b c d
  rw [← h1] at hK1
  rw [← h2] at hK2
  have e1 : C K = ⟨0, by omega⟩ := by simpa [cls] using hK1
  have e2 : C K = ⟨1, by omega⟩ := by simpa [cls] using hK2
  have := congrArg Fin.val (e1.symm.trans e2)
  simp at this

end OneIntersectionCocliques
