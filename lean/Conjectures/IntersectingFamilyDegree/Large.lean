import Mathlib.Data.Nat.Choose.Vandermonde
import Conjectures.IntersectingFamilyDegree.Linear
import Conjectures.IntersectingFamilyDegree.Shift
import Conjectures.IntersectingFamilyDegree.Upper

/-!
# The range where `n` is much larger than `k`

For `n ≥ 300k` the theorem for `k` follows from the theorem for `⌊k/2⌋` on the `k + 2` points of
large degree. This replaces the earlier published linear bound that the written proof cites.
-/

open Finset

namespace IntersectingFamilyDegree

lemma choose_mono_half {w i j : ℕ} (hij : i ≤ j) (hj : 2 * j ≤ w) : w.choose i ≤ w.choose j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine (ih (by omega)).trans ?_
    have h := Nat.choose_succ_right_eq w j
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos j)
    rw [Nat.succ_eq_add_one, h]
    exact Nat.mul_le_mul_left _ (by omega)

/-- The sets whose trace on `T` is rare are negligible. -/
lemma rare_le {k w : ℕ} (hk : 9 ≤ k) (hw : 257 * k ≤ w) :
    2 ^ (k + 2) * (2 ^ k * w.choose (k / 2)) ≤ w.choose (k - 2) := by
  have step : ∀ r, k / 2 + r ≤ k → 256 ^ r * w.choose (k / 2) ≤ w.choose (k / 2 + r) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have h := Nat.choose_succ_right_eq w (k / 2 + r)
      refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < k / 2 + r + 1)
      rw [← add_assoc, h]
      calc 256 ^ (r + 1) * w.choose (k / 2) * (k / 2 + r + 1)
          = (256 ^ r * w.choose (k / 2)) * (256 * (k / 2 + r + 1)) := by ring
        _ ≤ w.choose (k / 2 + r) * (w - (k / 2 + r)) :=
            Nat.mul_le_mul (ih (by omega)) (by omega)
  have h := step (k - 2 - k / 2) (by omega)
  rw [show k / 2 + (k - 2 - k / 2) = k - 2 by omega] at h
  refine le_trans ?_ h
  rw [← mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  rw [← pow_add, show 256 = 2 ^ 8 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

variable {α : Type*} [DecidableEq α]

/-- The number of members with a given trace on `T`. -/
def trace (F : Finset (Finset α)) (T S : Finset α) : ℕ := #(F.filter fun A => A ∩ T = S)

variable [Fintype α]

lemma card_outside {T : Finset α} {k : ℕ} (hT : #T = k + 2) :
    #(univ \ T) = Fintype.card α - k - 2 := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, hT]; omega

omit [Fintype α] in
lemma outside_injOn (F : Finset (Finset α)) (T S : Finset α) :
    Set.InjOn (fun A => A \ T) (F.filter fun A => A ∩ T = S : Finset (Finset α)) := by
  intro A hA B hB h
  have a1 := (mem_filter.1 (mem_coe.1 hA)).2
  have a2 := (mem_filter.1 (mem_coe.1 hB)).2
  rw [← sdiff_union_inter A T, ← sdiff_union_inter B T, a1, a2]
  simp only at h
  rw [h]

namespace Counterexample

variable {F : Finset (Finset α)} {T : Finset α} {k : ℕ} (h : Counterexample F T k)

include h

lemma card_outside_eq {A S : Finset α} (hA : A ∈ F) (hS : A ∩ T = S) : #(A \ T) = k - #S := by
  have := card_sdiff_add_card_inter A T
  rw [hS, h.mem_card hA] at this; omega

lemma trace_le (S : Finset α) : trace F T S ≤ (Fintype.card α - k - 2).choose (k - #S) := by
  rw [trace, ← card_outside h.card_T, ← card_powersetCard, ← card_image_of_injOn (outside_injOn F T S)]
  refine card_le_card fun L hL => ?_
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hL
  rw [mem_filter] at hA
  exact mem_powersetCard.2 ⟨sdiff_subset_sdiff (subset_univ _) subset_rfl,
    h.card_outside_eq hA.1 hA.2⟩

/-- In a stable family, two members with disjoint traces meet in many points outside `T`. -/
lemma outside_large (hs : Stable F T) {A B : Finset α} (hA : A ∈ F) (hB : B ∈ F)
    (hd : Disjoint (A ∩ T) (B ∩ T)) : k + 3 ≤ #((A ∩ B) \ T) + #(A ∩ T) + #(B ∩ T) := by
  by_contra hh
  have hU : #(T \ ((A ∩ T) ∪ (B ∩ T))) = k + 2 - (#(A ∩ T) + #(B ∩ T)) := by
    rw [card_sdiff_of_subset (union_subset inter_subset_right inter_subset_right),
      card_union_of_disjoint hd, h.card_T]
  obtain ⟨D, hD, hDc⟩ := exists_subset_card_eq (s := T \ ((A ∩ T) ∪ (B ∩ T)))
    (n := #((A ∩ B) \ T)) (by rw [hU]; omega)
  have hD' : ∀ z ∈ D, z ∈ T ∧ z ∉ A ∧ z ∉ B := by
    intro z hz
    have := hD hz
    simp only [mem_sdiff, mem_union, mem_inter, not_or, not_and] at this
    exact ⟨this.1, fun hzA => this.2.1 hzA this.1, fun hzB => this.2.2 hzB this.1⟩
  have h1 := hs.exchange (E := (A ∩ B) \ T) (D := D) hA
    (fun z hz => (mem_inter.1 (mem_sdiff.1 hz).1).1) sdiff_disjoint (fun z hz => (hD' z hz).1)
    (disjoint_left.2 fun z hz => (hD' z hz).2.1) hDc
  refine h.inter (mem_coe.2 h1) (mem_coe.2 hB) (disjoint_left.2 fun z hz hzB => ?_)
  rcases mem_union.1 hz with hz | hz
  · rw [mem_sdiff] at hz
    by_cases hzT : z ∈ T
    · exact disjoint_left.1 hd (mem_inter.2 ⟨hz.1, hzT⟩) (mem_inter.2 ⟨hzB, hzT⟩)
    · exact hz.2 (mem_sdiff.2 ⟨mem_inter.2 ⟨hz.1, hzB⟩, hzT⟩)
  · exact (hD' z hz).2.2 hzB

/-- A trace disjoint from a small nonempty trace is rare. -/
lemma trace_rare (hs : Stable F T) (hk : 6 ≤ k) (hn : 4 * k ≤ Fintype.card α) {S₁ : Finset α}
    {B : Finset α} (hB : B ∈ F) (hd : Disjoint S₁ (B ∩ T)) (hB2 : #(B ∩ T) ≤ k / 2) :
    trace F T S₁ ≤ 2 ^ k * (Fintype.card α - k - 2).choose (k / 2) := by
  obtain ⟨t, ht⟩ : ∃ t, t = k + 3 - #S₁ - #(B ∩ T) := ⟨_, rfl⟩
  have hlarge : ∀ A ∈ F, A ∩ T = S₁ → t ≤ #((A \ T) ∩ (B \ T)) ∧ #S₁ ≤ k := by
    intro A hA hAS
    have h1 := h.outside_large hs hA hB (by rw [hAS]; exact hd)
    rw [hAS] at h1
    have e : (A \ T) ∩ (B \ T) = (A ∩ B) \ T := by ext; simp only [mem_inter, mem_sdiff]; tauto
    rw [e]
    refine ⟨by omega, ?_⟩
    rw [← hAS, ← h.mem_card hA]; exact card_le_card inter_subset_left
  by_cases h3 : 3 ≤ #(B ∩ T) ∧ #S₁ ≤ k
  swap
  · have : F.filter (fun A => A ∩ T = S₁) = ∅ := by
      rw [filter_eq_empty_iff]
      intro A hA hAS
      obtain ⟨h1, h2⟩ := hlarge A hA hAS
      have h4 := card_le_card (inter_subset_left (s₁ := A \ T) (s₂ := B \ T))
      rw [h.card_outside_eq hA hAS] at h4
      omega
    rw [trace, this, card_empty]; exact Nat.zero_le _
  have hsub : (F.filter fun A => A ∩ T = S₁).image (fun A => A \ T)
      ⊆ (powersetCard t (B \ T)).biUnion
        fun J => (powersetCard (k - #S₁) (univ \ T)).filter fun L => J ⊆ L := by
    intro L hL
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hL
    rw [mem_filter] at hA
    obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq (hlarge A hA.1 hA.2).1
    rw [mem_biUnion]
    refine ⟨J, mem_powersetCard.2 ⟨hJ.trans inter_subset_right, hJc⟩, ?_⟩
    rw [mem_filter, mem_powersetCard]
    exact ⟨⟨sdiff_subset_sdiff (subset_univ _) subset_rfl, h.card_outside_eq hA.1 hA.2⟩,
      hJ.trans inter_subset_left⟩
  rw [trace, ← card_image_of_injOn (outside_injOn F T S₁)]
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have hterm : ∀ J ∈ powersetCard t (B \ T),
      #((powersetCard (k - #S₁) (univ \ T)).filter fun L => J ⊆ L)
        ≤ (Fintype.card α - k - 2).choose (k / 2) := by
    intro J hJ
    rw [mem_powersetCard] at hJ
    rw [card_supersets (hJ.1.trans (sdiff_subset_sdiff (subset_univ _) subset_rfl)) _
      (by rw [hJ.2]; omega), card_outside h.card_T]
    refine (Nat.choose_le_choose _ (Nat.sub_le _ _)).trans ?_
    exact choose_mono_half (by omega) (by omega)
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, card_powersetCard, smul_eq_mul, h.card_outside_eq hB rfl]
  refine Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans ?_)
  exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)

omit h in
/-- The frequent small traces. -/
lemma exists_frequent (F : Finset (Finset α)) (T : Finset α) (k : ℕ) : ∃ G : Finset (Finset α), ∀ S, S ∈ G ↔
    (S ⊆ T ∧ #S ≤ k / 2) ∧ 2 ^ k * (Fintype.card α - k - 2).choose (k / 2) < trace F T S :=
  ⟨T.powerset.filter fun S => #S ≤ k / 2 ∧
    2 ^ k * (Fintype.card α - k - 2).choose (k / 2) < trace F T S, fun S => by
      rw [mem_filter, mem_powerset, and_assoc]⟩

/-- The degree of a point that lies in few frequent traces of each size. -/
lemma degree_le_of_levels (hk : 9 ≤ k) (hn : 300 * k ≤ Fintype.card α) {G : Finset (Finset α)}
    (hG : ∀ S, S ∈ G ↔ (S ⊆ T ∧ #S ≤ k / 2) ∧
      2 ^ k * (Fintype.card α - k - 2).choose (k / 2) < trace F T S) {i : α} (hi : i ∈ T)
    (hlev : ∀ j, #(G.filter fun S => i ∈ S ∧ #S = j) ≤ if 3 ≤ j then k.choose (j - 2) else 0) :
    degree F i ≤ (Fintype.card α - 2).choose (k - 2) := by
  obtain ⟨w, hw⟩ : ∃ w, w = Fintype.card α - k - 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = T.powerset.filter fun S => i ∈ S := ⟨_, rfl⟩
  have h1 : degree F i = ∑ S ∈ P, trace F T S := by
    rw [degree, card_eq_sum_card_fiberwise (f := fun A => A ∩ T) (t := P)]
    · refine sum_congr rfl fun S hS => ?_
      rw [trace, filter_filter]
      congr 1
      refine filter_congr fun A _ => ⟨fun hh => hh.2, fun hh => ⟨?_, hh⟩⟩
      rw [hP, mem_filter] at hS
      rw [← hh] at hS
      exact (mem_inter.1 hS.2).1
    · intro A hA
      rw [mem_coe, mem_filter] at hA
      rw [mem_coe, hP, mem_filter, mem_powerset]
      exact ⟨inter_subset_right, mem_inter.2 ⟨hA.2, hi⟩⟩
  have hrare : ∀ S ∈ P.filter (fun S => S ∉ G), trace F T S ≤ 2 ^ k * w.choose (k / 2) := by
    intro S hS
    rw [mem_filter, hP, mem_filter, mem_powerset, hG, ← hw] at hS
    by_cases hc : #S ≤ k / 2
    · by_contra hh
      exact hS.2 ⟨⟨hS.1.1, hc⟩, not_le.1 hh⟩
    · refine (h.trace_le S).trans ?_
      rw [← hw]
      refine (choose_mono_half (j := k / 2) (by omega) (by omega)).trans ?_
      exact Nat.le_mul_of_pos_left _ (by positivity)
  have hPc : #P ≤ 2 ^ (k + 2) := by
    rw [hP, ← h.card_T, ← card_powerset]; exact card_filter_le _ _
  have h2 : ∑ S ∈ P.filter (fun S => S ∉ G), trace F T S ≤ w.choose (k - 2) := by
    refine (sum_le_sum hrare).trans ?_
    rw [sum_const, smul_eq_mul]
    refine (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hPc)).trans ?_
    exact rare_le hk (by omega)
  have h3 : ∑ S ∈ P.filter (fun S => S ∈ G), trace F T S
      ≤ ∑ j ∈ range (k + 1), (if 3 ≤ j then k.choose (j - 2) else 0) * w.choose (k - j) := by
    have hPG : P.filter (fun S => S ∈ G) = G.filter fun S => i ∈ S := by
      ext S
      rw [mem_filter, mem_filter, hP, mem_filter, mem_powerset]
      exact ⟨fun hh => ⟨hh.2, hh.1.2⟩, fun hh => ⟨⟨((hG S).1 hh.1).1.1, hh.2⟩, hh.1⟩⟩
    rw [hPG]
    refine (sum_le_sum fun S _ => h.trace_le S).trans ?_
    rw [← hw, ← sum_fiberwise_of_maps_to (s := G.filter fun S => i ∈ S) (t := range (k + 1))
      (g := fun S => #S) (fun S hS => by
        have := ((hG S).1 (mem_filter.1 hS).1).1.2
        exact mem_range.2 (by omega))]
    refine sum_le_sum fun j _ => ?_
    rw [sum_congr rfl (g := fun _ => w.choose (k - j)) fun S hS => by rw [(mem_filter.1 hS).2],
      sum_const, smul_eq_mul, filter_filter]
    exact Nat.mul_le_mul_right _ (hlev j)
  have h4 : ∑ j ∈ range (k + 1), (if 3 ≤ j then k.choose (j - 2) else 0) * w.choose (k - j)
      + w.choose (k - 2) = (Fintype.card α - 2).choose (k - 2) := by
    obtain ⟨q, rfl⟩ : ∃ q, k = q + 2 := ⟨k - 2, by omega⟩
    rw [show Fintype.card α - 2 = (q + 2) + w by omega, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', sum_range_succ',
      sum_range_succ', Nat.add_sub_cancel, sum_range_succ' _ q]
    simp only [zero_add, Nat.reduceAdd, Nat.reduceLeDiff, ite_false, zero_mul, add_zero,
      Nat.choose_zero_right, one_mul, Nat.sub_zero]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [ite_true]
    congr 2
    omega
  rw [h1, ← sum_filter_add_sum_filter_not P (fun S => S ∈ G)]
  omega

end Counterexample

omit [Fintype α] in
/-- The theorem for rank `m`, applied to an intersecting family of `m`-subsets of `T`. -/
lemma exists_low_degree {T : Finset α} {k m : ℕ} (hT : #T = k + 2) (hmk : m ≤ k)
    {𝒬 : Finset (Finset α)} (h𝒬 : 𝒬 ⊆ powersetCard m T) (hI : (𝒬 : Set (Finset α)).Intersecting)
    (hlin : ∀ (F : Finset (Finset T)) (T' : Finset T), ¬ Counterexample F T' m) :
    ∃ i ∈ T, degree 𝒬 i ≤ k.choose (m - 2) := by
  obtain ⟨e, he⟩ : ∃ e : T ↪ α, e = Function.Embedding.subtype _ := ⟨_, rfl⟩
  have he' : ∀ x : T, e x = x.1 := fun x => by rw [he]; rfl
  obtain ⟨𝒬', h𝒬'⟩ : ∃ 𝒬' : Finset (Finset T), 𝒬' = univ.filter fun S => S.map e ∈ 𝒬 := ⟨_, rfl⟩
  have hdeg : ∀ i : T, degree 𝒬 i.1 = degree 𝒬' i := by
    intro i
    rw [degree, degree]
    symm
    refine card_bij (fun S _ => S.map e) ?_ ?_ ?_
    · intro S hS
      rw [mem_filter, h𝒬', mem_filter] at hS
      rw [mem_filter]
      exact ⟨hS.1.2, by rw [← he' i]; exact mem_map_of_mem e hS.2⟩
    · intro S _ S' _ hh; exact map_injective e hh
    · intro S hS
      rw [mem_filter] at hS
      have hST := (mem_powersetCard.1 (h𝒬 hS.1)).1
      have hm : (S.subtype (· ∈ T)).map e = S := by
        rw [he]; exact subtype_map_of_mem fun x hx => hST hx
      refine ⟨S.subtype (· ∈ T), ?_, hm⟩
      rw [mem_filter, h𝒬', mem_filter]
      exact ⟨⟨mem_univ _, by rw [hm]; exact hS.1⟩, mem_subtype.2 hS.2⟩
  have hcard : Fintype.card T = k + 2 := by rw [Fintype.card_coe, hT]
  by_contra hh
  push Not at hh
  obtain ⟨T', -, hT'⟩ := exists_subset_card_eq (s := (univ : Finset T)) (n := m + 2)
    (by rw [card_univ, hcard]; omega)
  refine hlin 𝒬' T' ⟨fun S hS => ?_, ?_, hT', fun i _ => ?_⟩
  · rw [h𝒬', mem_filter] at hS
    refine mem_powersetCard.2 ⟨subset_univ _, ?_⟩
    rw [← card_map e]; exact (mem_powersetCard.1 (h𝒬 hS.2)).2
  · intro S hS S' hS' hd
    rw [mem_coe, h𝒬', mem_filter] at hS hS'
    exact hI (mem_coe.2 hS.2) (mem_coe.2 hS'.2) ((disjoint_map e).2 hd)
  · rw [← hdeg, hcard, Nat.add_sub_cancel]
    exact hh i.1 i.2

namespace Counterexample

variable {F : Finset (Finset α)} {T : Finset α} {k : ℕ} (h : Counterexample F T k)

include h

/-- Not all members contain one point. -/
lemma exists_notMem (hk : 2 ≤ k) (z : α) : ∃ A ∈ F, z ∉ A := by
  by_contra hh
  push Not at hh
  obtain ⟨j, hj⟩ : (T.erase z).Nonempty := by
    have := pred_card_le_card_erase (s := T) (a := z)
    rw [h.card_T] at this
    exact card_pos.1 (by omega)
  rw [mem_erase] at hj
  refine absurd (h.large j hj.2) (not_lt.2 ?_)
  have h1 : F.filter (fun K => j ∈ K) ⊆ (powersetCard k univ).filter fun K => {j, z} ⊆ K := by
    intro K hK
    rw [mem_filter] at hK ⊢
    exact ⟨h.sized hK.1, insert_subset hK.2 (singleton_subset_iff.2 (hh K hK.1))⟩
  have h2 := card_le_card h1
  rw [card_supersets (subset_univ _) k (by rw [card_pair hj.1]; exact hk), card_pair hj.1,
    card_univ] at h2
  exact h2

/-- There is no stable counterexample if the theorem holds for `⌊k/2⌋` on `T`. -/
lemma not_stable (hs : Stable F T) (hk : 12 ≤ k) (hn : 300 * k ≤ Fintype.card α)
    (hlin : ∀ (F : Finset (Finset T)) (T' : Finset T), ¬ Counterexample F T' (k / 2)) : False := by
  obtain ⟨G, hG⟩ := exists_frequent F T k
  have hGne : ∀ S ∈ G, ∃ B ∈ F, B ∩ T = S := by
    intro S hS
    have h1 := ((hG S).1 hS).2
    obtain ⟨B, hB⟩ := card_pos.1 ((Nat.zero_le _).trans_lt h1)
    exact ⟨B, (mem_filter.1 hB).1, (mem_filter.1 hB).2⟩
  have hGI : ∀ S ∈ G, ∀ S' ∈ G, ¬ Disjoint S S' := by
    intro S hS S' hS' hd
    obtain ⟨B, hB, hBS⟩ := hGne S' hS'
    have h1 := ((hG S).1 hS).2
    refine absurd h1 (not_lt.2 (h.trace_rare hs (by omega) (by omega) hB (by rwa [hBS]) ?_))
    rw [hBS]; exact ((hG S').1 hS').1.2
  obtain ⟨m, hm⟩ : ∃ m, m = k / 2 := ⟨_, rfl⟩
  rw [← hm] at hG hlin
  have hGm : ∀ S ∈ G, S ⊆ T ∧ #S ≤ m := fun S hS => ((hG S).1 hS).1
  obtain ⟨i, hi, hideg⟩ := exists_low_degree (𝒬 := up T G m) h.card_T (by omega)
    (filter_subset _ _) (by
      intro A hA B hB hd
      obtain ⟨-, S, hS, hSA⟩ := mem_up.1 (mem_coe.1 hA)
      obtain ⟨-, S', hS', hSB⟩ := mem_up.1 (mem_coe.1 hB)
      exact hGI S hS S' hS' (disjoint_of_subset_left hSA (disjoint_of_subset_right hSB hd))) hlin
  by_cases hpair : ∃ z ∈ T, z ≠ i ∧ {z, i} ∈ G
  · obtain ⟨z, hz, hzi, hzG⟩ := hpair
    -- every frequent trace contains `z`
    have hall : ∀ S ∈ G, z ∈ S := by
      intro S hS
      by_contra hzS
      have hiS : i ∈ S := by
        by_contra hiS
        refine hGI S hS _ hzG (disjoint_left.2 fun x hx hx' => ?_)
        rcases mem_insert.1 hx' with rfl | hx'
        · exact hzS hx
        · exact hiS (mem_singleton.1 hx' ▸ hx)
      -- extend `S` inside `T` without `z`
      obtain ⟨R, hSR, hRT, hRm⟩ := exists_subsuperset_card_eq (s := S) (t := T.erase z) (n := m)
        (subset_erase.2 ⟨(hGm S hS).1, hzS⟩) (hGm S hS).2 (by
          rw [card_erase_of_mem hz, h.card_T]; omega)
      have h1 : insert R ((powersetCard m T).filter fun A => {z, i} ⊆ A)
          ⊆ (up T G m).filter fun A => i ∈ A := by
        refine insert_subset ?_ fun A hA => ?_
        · exact mem_filter.2 ⟨mem_up.2 ⟨⟨hRT.trans (erase_subset _ _), hRm⟩, S, hS, hSR⟩, hSR hiS⟩
        · rw [mem_filter, mem_powersetCard] at hA
          exact mem_filter.2 ⟨mem_up.2 ⟨hA.1, _, hzG, hA.2⟩,
            hA.2 (mem_insert_of_mem (mem_singleton_self _))⟩
      have h2 := card_le_card h1
      have hRn : R ∉ (powersetCard m T).filter fun A => {z, i} ⊆ A := by
        intro hh
        have h3 : z ∈ R := (mem_filter.1 hh).2 (mem_insert_self _ _)
        exact (mem_erase.1 (hRT h3)).1 rfl
      rw [card_insert_of_notMem hRn, card_supersets (hGm _ hzG).1 m (by
          rw [card_pair hzi]; omega), card_pair hzi, h.card_T, Nat.add_sub_cancel] at h2
      rw [degree] at hideg
      omega
    by_cases hstar : ∀ j ∈ T, j ≠ z → {z, j} ∈ G
    · -- every member contains `z`
      obtain ⟨A, hA, hzA⟩ := h.exists_notMem (by omega) z
      have hAc := h.mem_card hA
      have hin : #(A \ T) + #(A ∩ T) = k := by rw [← hAc]; exact card_sdiff_add_card_inter A T
      have hfree : #((T.erase z) \ (A ∩ T)) = k + 1 - #(A ∩ T) := by
        rw [card_sdiff_of_subset (fun x hx => mem_erase.2
          ⟨fun hh => hzA (by rw [← hh]; exact (mem_inter.1 hx).1), (mem_inter.1 hx).2⟩), card_erase_of_mem hz,
          h.card_T]; rfl
      obtain ⟨D, hD, hDc⟩ := exists_subset_card_eq (s := (T.erase z) \ (A ∩ T)) (n := #(A \ T))
        (by rw [hfree]; omega)
      have hD' : ∀ x ∈ D, x ≠ z ∧ x ∈ T ∧ x ∉ A := by
        intro x hx
        have := hD hx
        rw [mem_sdiff, mem_erase, mem_inter, not_and] at this
        exact ⟨this.1.1, this.1.2, fun hxA => this.2 hxA this.1.2⟩
      have h1 := hs.exchange (E := A \ T) (D := D) hA sdiff_subset sdiff_disjoint
        (fun x hx => (hD' x hx).2.1) (disjoint_left.2 fun x hx => (hD' x hx).2.2) hDc
      have h2 : (A \ (A \ T)) ∪ D ⊆ T.erase z := by
        intro x hx
        rcases mem_union.1 hx with hx | hx
        · rw [mem_sdiff, mem_sdiff, not_and, not_not] at hx
          exact mem_erase.2 ⟨fun hh => hzA (hh ▸ hx.1), hx.2 hx.1⟩
        · exact mem_erase.2 ⟨(hD' x hx).1, (hD' x hx).2.1⟩
      obtain ⟨j, hj⟩ : (T.erase z \ ((A \ (A \ T)) ∪ D)).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset h2, card_erase_of_mem hz, h.card_T, h.mem_card h1]
        omega
      rw [mem_sdiff, mem_erase] at hj
      obtain ⟨B, hB, hBT⟩ := hGne _ (hstar j hj.1.2 hj.1.1)
      refine h.inter (mem_coe.2 h1) (mem_coe.2 hB) (disjoint_left.2 fun x hx hxB => ?_)
      have hx2 := mem_erase.1 (h2 hx)
      have : x ∈ B ∩ T := mem_inter.2 ⟨hxB, hx2.2⟩
      rw [hBT, mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact hx2.1 rfl
      · exact hj.2 hx
    · push Not at hstar
      obtain ⟨j, hj, hjz, hjG⟩ := hstar
      refine absurd (h.large j hj) (not_lt.2 (h.degree_le_of_levels (by omega) hn
        (by rw [← hm]; exact hG) hj fun s => ?_))
      have hsub : (G.filter fun S => j ∈ S ∧ #S = s) ⊆ (powersetCard s T).filter fun S => {z, j} ⊆ S := by
        intro S hS
        rw [mem_filter] at hS ⊢
        exact ⟨mem_powersetCard.2 ⟨(hGm S hS.1).1, hS.2.2⟩,
          insert_subset (hall S hS.1) (singleton_subset_iff.2 hS.2.1)⟩
      split_ifs with h3
      · refine (card_le_card hsub).trans (le_of_eq ?_)
        rw [card_supersets (insert_subset hz (singleton_subset_iff.2 hj)) s
          (by rw [card_pair hjz.symm]; omega), card_pair hjz.symm, h.card_T, Nat.add_sub_cancel]
      · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
        rintro S hS ⟨h4, h5⟩
        have h6 : {z, j} ⊆ S := insert_subset (hall S hS) (singleton_subset_iff.2 h4)
        have h7 : {z, j} = S := eq_of_subset_of_card_le h6 (by rw [card_pair hjz.symm]; omega)
        exact hjG (h7 ▸ hS)
  · push Not at hpair
    refine absurd (h.large i hi) (not_lt.2 (h.degree_le_of_levels (by omega) hn
      (by rw [← hm]; exact hG) hi fun s => ?_))
    have hYc : #(T.erase i) = k + 1 := by rw [card_erase_of_mem hi, h.card_T]; rfl
    -- the link of `i`
    obtain ⟨ℒ, hℒ⟩ : ∃ ℒ, ℒ = (G.filter fun S => i ∈ S ∧ #S = s).image fun S => S.erase i :=
      ⟨_, rfl⟩
    have hℒc : #ℒ = #(G.filter fun S => i ∈ S ∧ #S = s) := by
      rw [hℒ]
      refine card_image_of_injOn fun S hS S' hS' hh => ?_
      have a1 := (mem_filter.1 (mem_coe.1 hS)).2.1
      have a2 := (mem_filter.1 (mem_coe.1 hS')).2.1
      have := congrArg (insert i) hh
      simpa only [insert_erase a1, insert_erase a2] using this
    have hℒs : ℒ ⊆ powersetCard (s - 1) (T.erase i) := by
      intro L hL
      rw [hℒ] at hL
      obtain ⟨S, hS, rfl⟩ := mem_image.1 hL
      rw [mem_filter] at hS
      exact mem_powersetCard.2 ⟨erase_subset_erase _ (hGm S hS.1).1, by
        rw [card_erase_of_mem hS.2.1, hS.2.2]⟩
    have hlink : ∀ (L : Finset α), i ∉ L → L ⊆ T → #L = m - 1 → (∃ M ∈ ℒ, M ⊆ L) →
        insert i L ∈ (up T G m).filter fun A => i ∈ A := by
      rintro L hiL hLT hLm ⟨M, hM, hML⟩
      rw [hℒ] at hM
      obtain ⟨S, hS, rfl⟩ := mem_image.1 hM
      rw [mem_filter] at hS
      refine mem_filter.2 ⟨mem_up.2 ⟨⟨insert_subset hi hLT, ?_⟩, S, hS.1, ?_⟩, mem_insert_self _ _⟩
      · rw [card_insert_of_notMem hiL, hLm]; omega
      · rw [← insert_erase hS.2.1]; exact insert_subset_insert _ hML
    have hupper : #(up (T.erase i) ℒ (m - 1)) ≤ k.choose (m - 2) := by
      refine le_trans ?_ hideg
      refine card_le_card_of_injOn (fun L => insert i L) (fun L hL => ?_) (fun L hL L' hL' hh => ?_)
      · obtain ⟨⟨h1, h2⟩, h3⟩ := mem_up.1 (mem_coe.1 hL)
        exact hlink L (fun hh => (mem_erase.1 (h1 hh)).1 rfl) (h1.trans (erase_subset _ _)) h2 h3
      · have a1 : i ∉ L := fun hh => (mem_erase.1 ((mem_up.1 (mem_coe.1 hL)).1.1 hh)).1 rfl
        have a2 : i ∉ L' := fun hh => (mem_erase.1 ((mem_up.1 (mem_coe.1 hL')).1.1 hh)).1 rfl
        have := congrArg (·.erase i) hh
        simpa only [erase_insert a1, erase_insert a2] using this
    rw [← hℒc]
    split_ifs with h3
    · by_contra hh
      push Not at hh
      obtain ⟨L, hL⟩ := card_pos.1 ((Nat.zero_le _).trans_lt hh)
      have hsm : s ≤ m := by
        rw [hℒ] at hL
        obtain ⟨S, hS, -⟩ := mem_image.1 hL
        rw [mem_filter] at hS
        rw [← hS.2.2]; exact (hGm S hS.1).2
      have h1 := up_gt hYc hℒs (by omega) (by rwa [show s - 1 - 1 = s - 2 by omega]) (b := m - 1)
        (by omega) (by omega)
      rw [show m - 1 - 1 = m - 2 by omega] at h1
      omega
    · -- a trace of size at most two that contains `i` is `{i}`
      rw [Nat.le_zero, hℒc, card_eq_zero, filter_eq_empty_iff]
      rintro S hS ⟨h4, h5⟩
      have hS1 : S = {i} := by
        by_contra hS1
        obtain ⟨z, hz, hzi⟩ : ∃ z ∈ S, z ≠ i := by
          by_contra hh
          push Not at hh
          exact hS1 (eq_singleton_iff_unique_mem.2 ⟨h4, hh⟩)
        have h7 : {z, i} = S := eq_of_subset_of_card_le
          (insert_subset hz (singleton_subset_iff.2 h4)) (by rw [card_pair hzi]; omega)
        exact hpair z ((hGm S hS).1 hz) hzi (h7 ▸ hS)
      have h6 : #(powersetCard (m - 1) (T.erase i)) ≤ k.choose (m - 2) := by
        refine le_trans (card_le_card fun L hL => ?_) hupper
        rw [mem_powersetCard] at hL
        refine mem_up.2 ⟨hL, ∅, ?_, empty_subset _⟩
        rw [hℒ, mem_image]
        exact ⟨S, mem_filter.2 ⟨hS, h4, h5⟩, by rw [hS1]; simp⟩
      rw [card_powersetCard, hYc, show m - 1 = m - 2 + 1 by omega, Nat.choose_succ_succ'] at h6
      have := Nat.choose_pos (n := k) (k := m - 2 + 1) (by omega)
      omega

end Counterexample

/-- **The range of large `n`.** -/
theorem large_range : ∃ k₀ : ℕ, ∀ {α : Type} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {T : Finset α} {k : ℕ}, k₀ ≤ k → 300 * k ≤ Fintype.card α →
    ¬ Counterexample F T k := by
  obtain ⟨k₁, h₁⟩ := linear_range 3
  refine ⟨2 * k₁ + 12, ?_⟩
  intro α _ _ F T k hk hn h
  obtain ⟨F', h', hs⟩ := h.exists_stable
  refine h'.not_stable hs (by omega) hn fun G T' => h₁ (by omega) ?_ ?_
  · rw [Fintype.card_coe, h.card_T]; omega
  · rw [Fintype.card_coe, h.card_T]; omega

/-- **The theorem for sufficiently large `k`**, in terms of counterexamples. -/
theorem no_counterexample : ∃ k₀ : ℕ, ∀ {α : Type} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {T : Finset α} {k : ℕ}, k₀ ≤ k → 2 * k + 2 ≤ Fintype.card α →
    ¬ Counterexample F T k := by
  obtain ⟨k₁, h₁⟩ := linear_range 300
  obtain ⟨k₂, h₂⟩ := large_range
  refine ⟨k₁ + k₂, ?_⟩
  intro α _ _ F T k hk hn
  rcases le_total (Fintype.card α) (300 * k) with h | h
  · exact h₁ (by omega) hn h
  · exact h₂ (by omega) h

end IntersectingFamilyDegree
