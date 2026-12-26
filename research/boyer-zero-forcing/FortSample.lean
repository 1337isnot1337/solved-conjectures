import BoyerForts

/-!
# Sampling larger sets and deleting unsafe vertices

We formalise the double count from Cinna Davis's alteration argument in
`minimum-degree.md` for any lower bound on the minimum degree. The two
inequalities use the same deletion count. For minimum degree five, taking
the sample size equal to the set size gives a direct bound at sizes five
and six.
-/

namespace Boyer
open Finset

/-- Count incidences by the second coordinate. -/
private theorem incidence_bound {α β : Type*} (A : Finset α) (B : Finset β)
    (P : α → β → Prop) [∀ x, DecidablePred (P x)] (m : ℕ)
    (h : ∀ y ∈ B, #(A.filter fun x => P x y) ≤ m) :
    (∑ x ∈ A, #(B.filter (P x))) ≤ B.card * m := by
  simp only [card_filter] at h ⊢
  rw [sum_comm]
  simpa only [smul_eq_mul] using sum_le_card_nsmul B _ m h

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def removed (L : Finset V) : Finset V :=
  univ.filter fun v => v ∈ L ∧ #(G.neighborFinset v \ L) ≤ 1

/-- For a deleted vertex, either all designated neighbours occur or
exactly one is missing. Count the latter samples in a universe
with that missing neighbour removed. -/
private theorem deletion_count {n d l : ℕ} (hn : Fintype.card V = n)
    (hl : d ≤ l) (v : V) (hd : d ≤ G.degree v) :
    #((powersetCard l univ).filter fun L : Finset V =>
      v ∈ L ∧ #(G.neighborFinset v \ L) ≤ 1) ≤
      (if d + 1 ≤ l then (n - (d + 1)).choose (l - (d + 1)) else 0) +
        d * (n - (d + 1)).choose (l - d) := by
  rw [← G.card_neighborFinset_eq_degree] at hd
  obtain ⟨N, hN, cN⟩ := exists_subset_card_eq hd
  let D := insert v N
  have cD : D.card = d + 1 := by
    unfold D
    rw [card_insert_of_notMem, cN]
    exact fun hv => G.notMem_neighborFinset_self v (hN hv)
  let full := (powersetCard l univ).filter (D ⊆ ·)
  let miss (x : V) := (powersetCard l (univ.erase x)).filter (D.erase x ⊆ ·)
  -- At l = d, no sample can contain all d + 1 vertices.
  have cFull : full.card = (if d + 1 ≤ l then (n - (d + 1)).choose (l - (d + 1)) else 0) := by
    split
    · unfold full
      rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by omega),
        card_univ, hn, cD]
    · apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro L hL
      obtain ⟨hL, hD⟩ := mem_filter.mp hL
      have := (card_le_card hD).trans (mem_powersetCard_univ.mp hL).le
      omega
  have cMiss (x : V) (hx : x ∈ N) :
      (miss x).card = (n - (d + 1)).choose (l - d) := by
    have cx : (D.erase x).card = d := by
      rw [card_erase_of_mem (mem_insert_of_mem hx), cD, Nat.add_sub_cancel]
    have sub : D.erase x ⊆ univ.erase x :=
      subset_erase.mpr ⟨subset_univ _, notMem_erase _ _⟩
    unfold miss
    rw [card_filter_powersetCard_subset _ _ _ sub (by omega),
      card_erase_of_mem (mem_univ _), card_univ, hn, cx, Nat.sub_sub, Nat.add_comm 1 d]
  refine le_trans (card_le_card (t := full ∪ N.biUnion miss) ?_) ?_
  · intro L hL
    obtain ⟨hs, hv, hfew⟩ := mem_filter.mp hL
    by_cases h : N ⊆ L
    · exact mem_union_left _ (mem_filter.mpr ⟨hs, insert_subset hv h⟩)
    obtain ⟨x, hx, hxL⟩ := not_subset.mp h
    refine mem_union_right _ (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨?_, ?_⟩⟩)
    · exact mem_powersetCard.mpr
        ⟨subset_erase.mpr ⟨subset_univ _, hxL⟩, (mem_powersetCard.mp hs).2⟩
    intro y hy
    obtain ⟨hne, hyD⟩ := mem_erase.mp hy
    rcases mem_insert.mp hyD with rfl | hyN
    · exact hv
    by_contra hyL
    exact hne (card_le_one_iff.mp hfew (mem_sdiff.mpr ⟨hN hyN, hyL⟩)
      (mem_sdiff.mpr ⟨hN hx, hxL⟩))
  · refine (card_union_le _ _).trans (Nat.add_le_add cFull.le (card_biUnion_le.trans ?_))
    rw [sum_const_nat cMiss, cN]

/-- Every subset of the surviving vertices has its complement as a fort. -/
private theorem survivors_blocked {S L : Finset V} (hL : L.card < Fintype.card V)
    (hS : S ⊆ L \ removed G L) : Blocked G S := by
  have sub : S ⊆ L := hS.trans sdiff_subset
  refine ⟨Sᶜ, ⟨?_, ?_⟩, disjoint_compl_right⟩
  · rw [← card_pos, card_compl]
    exact Nat.sub_pos_of_lt ((card_le_card sub).trans_lt hL)
  intro v hv hone
  have hvS : v ∈ S := by simpa using hv
  obtain ⟨hvL, keep⟩ := mem_sdiff.mp (hS hvS)
  apply keep
  refine mem_filter.mpr ⟨mem_univ _, hvL, ?_⟩
  rw [← sdiff_eq_inter_compl] at hone
  exact (card_le_card (sdiff_subset_sdiff (Subset.refl _) sub)).trans hone.le

/-- The total number of deletions and the number of surviving marked
`k`-sets, both summed over all samples of size `l`. -/
theorem sample_bound_degree {n d k l : ℕ} (hn : Fintype.card V = n)
    (hd : ∀ v, d ≤ G.degree v) (hk : d ≤ k) (hkl : k ≤ l) (hln : l < n) :
    ∃ z : Finset V → ℕ,
      (∑ L ∈ powersetCard l (univ : Finset V), z L) ≤
        n * ((if d + 1 ≤ l then (n - (d + 1)).choose (l - (d + 1)) else 0) +
          d * (n - (d + 1)).choose (l - d)) ∧
      (∑ L ∈ powersetCard l (univ : Finset V), (l - z L).choose k) ≤
        (blockedSets G k).card * (n - k).choose (l - k) := by
  refine ⟨fun L => #(removed G L), ?_, ?_⟩
  · have h := incidence_bound (powersetCard l (univ : Finset V)) univ
      (fun L v => v ∈ L ∧ #(G.neighborFinset v \ L) ≤ 1) _
      (fun v _ => deletion_count G hn (hk.trans hkl) v (hd v))
    rw [card_univ, hn] at h
    exact h
  · have h := incidence_bound (powersetCard l (univ : Finset V)) (blockedSets G k)
      (fun L S => S ⊆ L) ((n - k).choose (l - k)) (by
        intro S hS
        have cS := ((mem_blockedSets G).mp hS).1
        rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (cS.le.trans hkl),
          card_univ, hn, cS])
    refine le_trans (sum_le_sum ?_) h
    intro L hL
    have cL := mem_powersetCard_univ.mp hL
    have sub : removed G L ⊆ L := fun _ hv => (mem_filter.mp hv).2.1
    rw [← cL, ← card_sdiff_of_subset sub, ← card_powersetCard]
    apply card_le_card
    intro S hS
    obtain ⟨hs, cs⟩ := mem_powersetCard.mp hS
    exact mem_filter.mpr ⟨(mem_blockedSets G).mpr
      ⟨cs, survivors_blocked G (by omega) hs⟩, hs.trans sdiff_subset⟩

/-- Degree-five specialisation for samples of size at least six. -/
theorem sample_bound_five {n k l : ℕ} (hn : Fintype.card V = n)
    (hd : ∀ v, 5 ≤ G.degree v) (hk : 5 ≤ k) (hkl : k ≤ l)
    (hl : 6 ≤ l) (hln : l < n) :
    ∃ z : Finset V → ℕ,
      (∑ L ∈ powersetCard l (univ : Finset V), z L) ≤
        n * ((n - 6).choose (l - 6) + 5 * (n - 6).choose (l - 5)) ∧
      (∑ L ∈ powersetCard l (univ : Finset V), (l - z L).choose k) ≤
        (blockedSets G k).card * (n - k).choose (l - k) := by
  simpa only [show 5 + 1 = 6 from rfl, ite_eq_left hl] using
    sample_bound_degree G hn hd hk hkl hln

/-- With fewer than five blue vertices, each blue vertex has at least two
neighbours outside the blue set. -/
theorem all_small {n k : ℕ} (hn : Fintype.card V = n)
    (hd : ∀ v, 5 ≤ G.degree v) (hk : k < 5) (hkn : 2 * k < n) :
    (n - k).choose k ≤ (blockedSets G k).card := by
  refine (Nat.choose_le_choose k (show n - k ≤ n by omega)).trans ?_
  rw [← hn, ← card_univ, ← card_powersetCard]
  apply card_le_card
  intro S hS
  have cs := mem_powersetCard_univ.mp hS
  refine (mem_blockedSets G).mpr ⟨cs, survivors_blocked G (L := S) (by omega) ?_⟩
  intro v hv
  refine mem_sdiff.mpr ⟨hv, ?_⟩
  intro h
  have few := (mem_filter.mp h).2.2
  have sub : G.neighborFinset v ∩ S ⊆ S.erase v :=
    subset_erase.mpr ⟨inter_subset_right,
      fun h => G.notMem_neighborFinset_self v (mem_inter.mp h).1⟩
  have inside := card_le_card sub
  rw [card_erase_of_mem hv, cs] at inside
  have count := card_sdiff_add_card_inter (G.neighborFinset v) S
  rw [G.card_neighborFinset_eq_degree] at count
  have := hd v
  omega

/-- At sample size `k`, a sample either contributes itself to the surviving
sets or incurs at least one deletion. -/
private theorem union_bound {n k : ℕ} (hn : Fintype.card V = n)
    (hd : ∀ v, 5 ≤ G.degree v) (hk : 5 ≤ k) (hkn : k < n) :
    n.choose k ≤ (blockedSets G k).card +
      n * ((if 6 ≤ k then (n - 6).choose (k - 6) else 0) + 5 * (n - 6).choose (k - 5)) := by
  obtain ⟨z, hz, hs⟩ := sample_bound_degree G hn hd hk le_rfl hkn
  rw [Nat.sub_self, Nat.choose_zero_right, Nat.mul_one] at hs
  refine le_trans ?_ (Nat.add_le_add hs hz)
  rw [← sum_add_distrib]
  calc
    n.choose k = ∑ _L ∈ powersetCard k (univ : Finset V), 1 := by simp [hn]
    _ ≤ _ := by
      refine sum_le_sum fun L _ => ?_
      by_cases h : z L = 0
      · simp [h]
      · omega

private theorem choose_four_bound {m : ℕ} (hm : 12 ≤ m) :
    25 * (m + 1) ≤ m.choose 4 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have step : 25 ≤ m.choose 3 :=
      (show 25 ≤ (12 : ℕ).choose 3 by decide).trans (Nat.choose_le_choose _ hm)
    have pascal : (m + 1).choose 4 = m.choose 3 + m.choose 4 := Nat.choose_succ_succ' m 3
    omega

/-- At sizes five and six, the union bound costs at most one term in
Pascal's identity for the total number of `k`-sets. -/
theorem five_or_six {n k : ℕ} (hn : Fintype.card V = n)
    (hd : ∀ v, 5 ≤ G.degree v) (hk : 5 ≤ k) (hk6 : k ≤ 6) (hkn : 5 * k ≤ 2 * n) :
    (n - k).choose k ≤ (blockedSets G k).card := by
  have union := union_bound G hn hd hk (by omega)
  have pascal := Nat.choose_succ_succ' (n - 1) (k - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ k)] at pascal
  have mono := Nat.choose_le_choose k (show n - k ≤ n - 1 by omega)
  have c4 := choose_four_bound (show 12 ≤ n - 1 by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at c4
  suffices cost : n * ((if 6 ≤ k then (n - 6).choose (k - 6) else 0) +
      5 * (n - 6).choose (k - 5)) ≤ (n - 1).choose (k - 1) by omega
  rcases show k = 5 ∨ k = 6 by omega with rfl | rfl
  · simp
    omega
  · simp
    -- Use 5 * choose (n - 1) 5 = (n - 5) * choose (n - 1) 4.
    have scale := Nat.mul_le_mul_right (n - 5) c4
    rw [Nat.mul_assoc] at scale
    have c5 := Nat.choose_succ_right_eq (n - 1) 4
    rw [Nat.sub_sub, show 4 + 1 = 5 from rfl] at c5
    calc
      n * (1 + 5 * (n - 6)) ≤ n * (5 * (n - 5)) := Nat.mul_le_mul_left _ (by omega)
      _ = 5 * (n * (n - 5)) := Nat.mul_left_comm ..
      _ ≤ (n - 1).choose 5 := by omega

end Boyer
