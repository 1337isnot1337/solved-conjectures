import Conjectures.ErdosNathansonSimultaneousOrders.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Auxiliary elements with the independence property (`stage.md`)
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Filter

/-- In an equality of two sums of at most ten terms from `O ∪ U ∪ (R ∩ [0, Y])`, with at most two
terms from `R` in total, every member of `U` occurs equally often on the two sides. -/
def Indep (R : Set ℕ) (O : Finset ℕ) (Y : ℕ) (U : Finset ℕ) [DecidablePred (· ∈ R)] : Prop :=
  ∀ A B : Multiset ℕ, A.card ≤ 10 → B.card ≤ 10 →
    (∀ a ∈ A + B, a ∈ O ∨ a ∈ U ∨ (a ∈ R ∧ a ≤ Y)) → (A + B).countP (· ∈ R) ≤ 2 →
    A.sum = B.sum → ∀ u ∈ U, A.count u = B.count u

/-- Adding one element outside a small set preserves the Sidon property. -/
lemma sidon_insert {G : Finset ℕ} {u : ℕ} (h : Sidon (↑G : Set ℕ)) (hu : u ∉ G)
    (h1 : ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, u + a ≠ b + c) (h2 : ∀ b ∈ G, ∀ c ∈ G, u + u ≠ b + c) :
    Sidon (↑(insert u G) : Set ℕ) := by
  intro a ha b hb c hc d hd hsum
  rw [coe_insert, Set.mem_insert_iff] at ha hb hc hd
  -- it suffices to treat a sum involving `u` on the left
  have key : ∀ x y z : ℕ, (y = u ∨ y ∈ (↑G : Set ℕ)) → (z = u ∨ z ∈ (↑G : Set ℕ)) →
      (x = u ∨ x ∈ (↑G : Set ℕ)) → u + x = y + z → (u = y ∧ x = z) ∨ (u = z ∧ x = y) := by
    intro x y z hy hz hx e
    by_cases hyu : y = u
    · exact Or.inl ⟨hyu.symm, by omega⟩
    by_cases hzu : z = u
    · exact Or.inr ⟨hzu.symm, by omega⟩
    have hy' := hy.resolve_left hyu
    have hz' := hz.resolve_left hzu
    rcases hx with rfl | hx
    · exact (h2 y hy' z hz' e).elim
    · exact (h1 x hx y hy' z hz' e).elim
  by_cases hau : a = u
  · subst hau
    rcases key b c d hc hd hb hsum with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  by_cases hbu : b = u
  · subst hbu
    rcases key a c d hc hd ha (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  by_cases hcu : c = u
  · subst hcu
    rcases key d a b ha hb hd hsum.symm with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  by_cases hdu : d = u
  · subst hdu
    rcases key c a b ha hb hc (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  exact h a (ha.resolve_left hau) b (hb.resolve_left hbu) c (hc.resolve_left hcu)
    d (hd.resolve_left hdu) hsum

/-- A sum of at most `n` members of a finite set containing `0`. -/
lemma sum_mem_image {S : Finset ℤ} (h0 : (0 : ℤ) ∈ S) {n : ℕ} (M : Multiset ℤ) (hn : M.card ≤ n)
    (hM : ∀ a ∈ M, a ∈ S) :
    M.sum ∈ (Fintype.piFinset fun _ : Fin n => S).image fun f => ∑ i, f i := by
  induction n generalizing M with
  | zero =>
    rw [Nat.le_zero, Multiset.card_eq_zero] at hn
    exact mem_image.2 ⟨fun i => i.elim0, Fintype.mem_piFinset.2 fun i => i.elim0, by simp [hn]⟩
  | succ n ih =>
    obtain ⟨a, M', ha, hM', hsum, hn'⟩ : ∃ a, ∃ M' : Multiset ℤ, a ∈ S ∧ (∀ b ∈ M', b ∈ S) ∧
        M.sum = a + M'.sum ∧ M'.card ≤ n := by
      rcases M.empty_or_exists_mem with rfl | ⟨a, ha⟩
      · exact ⟨0, 0, h0, by simp, by simp, by simp⟩
      · obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem ha
        rw [Multiset.card_cons] at hn
        exact ⟨a, M', hM a ha, fun b hb => hM b (Multiset.mem_cons_of_mem hb),
          Multiset.sum_cons a M', by omega⟩
    obtain ⟨f, hf, hfs⟩ := mem_image.1 (ih M' hn' hM')
    refine mem_image.2 ⟨Fin.cons a f, Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
    · induction i using Fin.cases with
      | zero => simpa using ha
      | succ i => simpa using Fintype.mem_piFinset.1 hf i
    · rw [Fin.sum_cons, hfs, hsum]

/-- The signed values of a finite set of naturals, together with `0`. -/
def signed (F : Finset ℕ) : Finset ℤ :=
  insert 0 (F.image (fun n : ℕ => (n : ℤ)) ∪ F.image (fun n : ℕ => -(n : ℤ)))

lemma card_signed (F : Finset ℕ) : (signed F).card ≤ 2 * F.card + 1 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_union_le _ _).trans ?_
  rw [two_mul]
  exact Nat.add_le_add card_image_le card_image_le

/-- **The greedy step.** All values which destroy independence or the Sidon property when added to
`U` lie in a set of size `O(|R ∩ [0, Y]|² + 1)`. -/
lemma exists_bad_set (R : Set ℕ) [DecidablePred (· ∈ R)] (O U I : Finset ℕ) (Y : ℕ)
    (hdisj : ∀ n ∈ O ∪ U, n ∉ R) (hI : Indep R O Y U) (hS : Sidon (↑(O ∪ U ∪ I) : Set ℕ)) (N : ℕ) (hN : (O ∪ U).card ≤ N) :
    ∃ Bad : Finset ℕ,
      Bad.card ≤ 21 * ((2 * N + 1) ^ 20 * (2 * ((range (Y + 1)).filter (· ∈ R)).card + 1) ^ 2) +
        ((N + I.card) ^ 3 + (N + I.card) ^ 2 + (N + I.card)) ∧
      ∀ u, u ∉ Bad → u ∉ R → Indep R O Y (insert u U) ∧
        Sidon (↑(O ∪ insert u U ∪ I) : Set ℕ) ∧ u ∉ O ∪ U ∪ I := by
  classical
  set G := O ∪ U ∪ I with hG
  set RY := (range (Y + 1)).filter (· ∈ R) with hRY
  set E := (Fintype.piFinset fun _ : Fin 20 => signed (O ∪ U)).image fun f => ∑ i, f i with hE
  set F := (Fintype.piFinset fun _ : Fin 2 => signed RY).image fun f => ∑ i, f i with hF
  set B1 : Finset ℕ := (Finset.Icc (-10 : ℤ) 10 ×ˢ (E ×ˢ F)).image
    (fun p => ((p.2.1 + p.2.2) / p.1).toNat) with hB1
  set B2 : Finset ℕ := (G ×ˢ G ×ˢ G).image (fun p => p.2.1 + p.2.2 - p.1) ∪
    (G ×ˢ G).image (fun p => (p.1 + p.2) / 2) ∪ G with hB2
  refine ⟨B1 ∪ B2, ?_, fun u hu huR => ?_⟩
  · refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine card_image_le.trans ?_
      rw [card_product, card_product]
      refine Nat.mul_le_mul (le_of_eq (by simp)) (Nat.mul_le_mul ?_ ?_)
      · refine card_image_le.trans ?_
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
        exact Nat.pow_le_pow_left ((card_signed _).trans (by omega)) _
      · refine card_image_le.trans ?_
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
        exact Nat.pow_le_pow_left (card_signed _) _
    · have hGc : G.card ≤ N + I.card := (card_union_le _ _).trans (Nat.add_le_add_right hN _)
      refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) hGc)
      · refine card_image_le.trans ?_
        rw [card_product, card_product, pow_three]
        exact Nat.mul_le_mul hGc (Nat.mul_le_mul hGc hGc)
      · refine card_image_le.trans ?_
        rw [card_product, sq]
        exact Nat.mul_le_mul hGc hGc
  rw [mem_union, not_or] at hu
  obtain ⟨hu1, hu2⟩ := hu
  have huG : u ∉ G := fun h => hu2 (mem_union_right _ h)
  refine ⟨?_, ?_, huG⟩
  swap
  · have : O ∪ insert u U ∪ I = insert u G := by
      rw [hG, union_insert, insert_union]
    rw [this]
    refine sidon_insert hS huG (fun a ha b hb c hc h => ?_) (fun b hb c hc h => ?_)
    · exact hu2 (mem_union_left _ (mem_union_left _ (mem_image.2
        ⟨(a, b, c), mem_product.2 ⟨ha, mem_product.2 ⟨hb, hc⟩⟩, by dsimp only; omega⟩)))
    · exact hu2 (mem_union_left _ (mem_union_right _ (mem_image.2
        ⟨(b, c), mem_product.2 ⟨hb, hc⟩, by dsimp only; omega⟩)))
  intro A B hA hB hmem hR2 hsum v hv
  have huOU : u ∉ O ∪ U := fun h => huG (mem_union_left _ h)
  set A' := A.filter (· ≠ u) with hA'
  set B' := B.filter (· ≠ u) with hB'
  have hsplit : ∀ C : Multiset ℕ, C = C.filter (· ≠ u) + Multiset.replicate (C.count u) u := by
    intro C
    rw [← Multiset.filter_eq' C u, add_comm]
    exact (Multiset.filter_add_not (fun x => x = u) C).symm
  have hsA : A.sum = A'.sum + A.count u * u := by
    conv_lhs => rw [hsplit A]
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
  have hsB : B.sum = B'.sum + B.count u * u := by
    conv_lhs => rw [hsplit B]
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
  have hle : A' + B' ≤ A + B := add_le_add (Multiset.filter_le _ _) (Multiset.filter_le _ _)
  have hmem' : ∀ a ∈ A' + B', a ∈ O ∨ a ∈ U ∨ (a ∈ R ∧ a ≤ Y) := by
    intro a ha
    have hne : a ≠ u := by
      rcases Multiset.mem_add.1 ha with h | h
      exacts [(Multiset.mem_filter.1 h).2, (Multiset.mem_filter.1 h).2]
    rcases hmem a (Multiset.mem_of_le hle ha) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ((mem_insert.1 h).resolve_left hne))
    · exact Or.inr (Or.inr h)
  have hR2' : (A' + B').countP (· ∈ R) ≤ 2 := le_trans (Multiset.countP_le_of_le _ hle) hR2
  have hA'c : A'.card ≤ 10 := (Multiset.card_le_card (Multiset.filter_le _ _)).trans hA
  have hB'c : B'.card ≤ 10 := (Multiset.card_le_card (Multiset.filter_le _ _)).trans hB
  -- the new element occurs equally often
  have hk : A.count u = B.count u := by
    by_contra hk
    refine hu1 (mem_image.2 ?_)
    set k : ℤ := (A.count u : ℤ) - B.count u with hkdef
    have hk0 : k ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hk)
    set S : Multiset ℤ := B'.map (fun n : ℕ => (n : ℤ)) + A'.map (fun n : ℕ => -(n : ℤ)) with hS'
    have hSsum : S.sum = k * u := by
      have h1 : (A'.sum : ℤ) + (A.count u : ℤ) * (u : ℤ) =
          (B'.sum : ℤ) + (B.count u : ℤ) * (u : ℤ) := by
        have := hsum
        rw [hsA, hsB] at this
        generalize A'.sum = a, B'.sum = b at this ⊢
        exact_mod_cast this
      have h2 : (B'.map (fun n : ℕ => (n : ℤ))).sum = (B'.sum : ℤ) := by
        exact (Nat.cast_multiset_sum B').symm
      have h3 : (A'.map (fun n : ℕ => -(n : ℤ))).sum = -(A'.sum : ℤ) := by
        rw [Multiset.sum_map_neg]
        exact congrArg _ (Nat.cast_multiset_sum A').symm
      rw [hS', Multiset.sum_add, h2, h3, hkdef, sub_mul]
      linarith
    set SR := (B'.filter (· ∈ R)).map (fun n : ℕ => (n : ℤ)) +
      (A'.filter (· ∈ R)).map (fun n : ℕ => -(n : ℤ)) with hSR
    set SO := (B'.filter (· ∉ R)).map (fun n : ℕ => (n : ℤ)) +
      (A'.filter (· ∉ R)).map (fun n : ℕ => -(n : ℤ)) with hSO
    have hsplitS : S.sum = SO.sum + SR.sum := by
      have h : ∀ (C : Multiset ℕ) (g : ℕ → ℤ),
          (C.map g).sum = ((C.filter (· ∈ R)).map g).sum + ((C.filter (· ∉ R)).map g).sum := by
        intro C g
        conv_lhs => rw [← Multiset.filter_add_not (· ∈ R) C]
        rw [Multiset.map_add, Multiset.sum_add]
      rw [hS', hSR, hSO, Multiset.sum_add, Multiset.sum_add, Multiset.sum_add, h B', h A']
      ring
    have hSRc : SR.card ≤ 2 := by
      rw [Multiset.countP_add, Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
        at hR2'
      rw [hSR, Multiset.card_add, Multiset.card_map, Multiset.card_map]
      omega
    have hSOc : SO.card ≤ 20 := by
      rw [hSO, Multiset.card_add, Multiset.card_map, Multiset.card_map]
      have h1 := Multiset.card_le_card (Multiset.filter_le (· ∉ R) B')
      have h2 := Multiset.card_le_card (Multiset.filter_le (· ∉ R) A')
      omega
    have hsigned : ∀ (T : Finset ℕ) (n : ℕ), n ∈ T →
        (n : ℤ) ∈ signed T ∧ -(n : ℤ) ∈ signed T := by
      intro T n hn
      exact ⟨mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hn)),
        mem_insert_of_mem (mem_union_right _ (mem_image_of_mem (fun n : ℕ => -(n : ℤ)) hn))⟩
    have hmemR : ∀ n, n ∈ A' + B' → n ∈ R → n ∈ RY := by
      intro n hn hnR
      refine mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le ?_), hnR⟩
      rcases hmem' n hn with h | h | h
      · exact (hdisj n (mem_union_left _ h) hnR).elim
      · exact (hdisj n (mem_union_right _ h) hnR).elim
      · exact h.2
    have hmemO : ∀ n, n ∈ A' + B' → n ∉ R → n ∈ O ∪ U := by
      intro n hn hnR
      rcases hmem' n hn with h | h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ h
      · exact (hnR h.1).elim
    have hSOm : SO.sum ∈ E := by
      refine sum_mem_image (mem_insert_self _ _) SO hSOc fun a ha => ?_
      rcases Multiset.mem_add.1 ha with h | h <;> obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.1 h <;>
        obtain ⟨hn1, hn2⟩ := Multiset.mem_filter.1 hn
      · exact (hsigned _ _ (hmemO n (Multiset.mem_add.2 (Or.inr hn1)) hn2)).1
      · exact (hsigned _ _ (hmemO n (Multiset.mem_add.2 (Or.inl hn1)) hn2)).2
    have hSRm : SR.sum ∈ F := by
      refine sum_mem_image (mem_insert_self _ _) SR hSRc fun a ha => ?_
      rcases Multiset.mem_add.1 ha with h | h <;> obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.1 h <;>
        obtain ⟨hn1, hn2⟩ := Multiset.mem_filter.1 hn
      · exact (hsigned _ _ (hmemR n (Multiset.mem_add.2 (Or.inr hn1)) hn2)).1
      · exact (hsigned _ _ (hmemR n (Multiset.mem_add.2 (Or.inl hn1)) hn2)).2
    refine ⟨(k, SO.sum, SR.sum), mem_product.2 ⟨mem_Icc.2 ?_, mem_product.2 ⟨hSOm, hSRm⟩⟩, ?_⟩
    · have h1 := Multiset.count_le_card u A
      have h2 := Multiset.count_le_card u B
      rw [hkdef]
      omega
    · dsimp only
      rw [← hsplitS, hSsum, Int.mul_ediv_cancel_left _ hk0, Int.toNat_natCast]
  rcases mem_insert.1 hv with rfl | hv
  · exact hk
  have hvu : v ≠ u := fun h => huOU (mem_union_right _ (h ▸ hv))
  have hsum' : A'.sum = B'.sum := by
    rw [hsA, hsB, hk] at hsum
    exact Nat.add_right_cancel hsum
  have h := hI A' B' hA'c hB'c hmem' hR2' hsum' v hv
  rwa [hA', hB', Multiset.count_filter_of_pos (p := fun x => x ≠ u) hvu,
    Multiset.count_filter_of_pos (p := fun x => x ≠ u) hvu] at h

end ErdosNathansonSimultaneousOrders
