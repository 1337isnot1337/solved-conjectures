import Conjectures.DeepIntersectingShadows.Shift
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching across the disjointness graph

The counting part of the transfer lemma. The family `D` consists of `i`-sets of a set of
`2 i + d` points, and `p = q + 1` and `q` are the last two points.
-/

open Finset

namespace DeepIntersectingShadows

/-- The assumptions on the family of complements of central pivotal traces. -/
structure Cross (i d q : ℕ) (D : Finset (Finset ℕ)) : Prop where
  two : 2 ≤ i
  points : q + 2 = 2 * i + d
  sub : ∀ I ∈ D, I ⊆ range (q + 2)
  card : ∀ I ∈ D, #I = i
  order : ∀ I ∈ D, ∀ x ∈ I, ∀ y < q + 2, x < y → y ∉ I → sw x y I ∉ D →
    ∀ J ∈ D, ¬ Disjoint (sw x y I) J
  nbhd : ∀ S ⊆ D, (∀ I ∈ S, ∀ J ∈ S, ¬ Disjoint I J) →
    #S ≤ #(D.filter fun J => ∃ I ∈ S, Disjoint I J)

lemma disjoint_sw {x y : ℕ} {I J : Finset ℕ} : Disjoint (sw x y I) (sw x y J) ↔ Disjoint I J := by
  rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, ← sw_inter, ← card_eq_zero, card_sw,
    card_eq_zero]

variable {i d q : ℕ} {D : Finset (Finset ℕ)}

/-- The points below `q` in `I` whose exchange with `q + 1` leaves the family. -/
def ein (q : ℕ) (D : Finset (Finset ℕ)) (I : Finset ℕ) : Finset ℕ :=
  (range q ∩ I).filter fun x => sw x (q + 1) I ∉ D

/-- The points below `q` outside `J` whose exchange with `q + 1` leaves the family. -/
def fout (q : ℕ) (D : Finset (Finset ℕ)) (J : Finset ℕ) : Finset ℕ :=
  (range q \ J).filter fun x => sw x (q + 1) J ∉ D

/-- The members with prescribed membership of the last two points. -/
def cls (q : ℕ) (D : Finset (Finset ℕ)) (b b' : Prop) [Decidable b] [Decidable b'] :
    Finset (Finset ℕ) := D.filter fun I => (q + 1 ∈ I ↔ b) ∧ (q ∈ I ↔ b')

lemma mem_cls {b b' : Prop} [Decidable b] [Decidable b'] {I : Finset ℕ} :
    I ∈ cls q D b b' ↔ I ∈ D ∧ (q + 1 ∈ I ↔ b) ∧ (q ∈ I ↔ b') := mem_filter

lemma sdiff_card {I : Finset ℕ} : #(range q \ I) + #(range q ∩ I) = q := by
  rw [card_sdiff_add_card_inter, card_range]

/-- Counting the exchanges with `q + 1` inside the family from both sides. -/
lemma sum_exchange (b : Prop) [Decidable b] :
    ∑ I ∈ cls q D False b, #((range q ∩ I).filter fun x => sw x (q + 1) I ∈ D) =
      ∑ J ∈ cls q D True b, #((range q \ J).filter fun x => sw x (q + 1) J ∈ D) := by
  rw [← card_sigma, ← card_sigma]
  have hq : ∀ {x} {I : Finset ℕ}, x < q → (q ∈ sw x (q + 1) I ↔ q ∈ I) := fun hx =>
    mem_sw_of_ne (by omega) (by omega)
  refine card_nbij' (fun z => ⟨sw z.2 (q + 1) z.1, z.2⟩) (fun z => ⟨sw z.2 (q + 1) z.1, z.2⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨I, x⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_cls, mem_filter, mem_inter, mem_range,
      mem_sdiff, left_mem_sw, right_mem_sw, sw_sw] at h ⊢
    obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := h
    exact ⟨⟨h6, by simp [h5], by rwa [hq h4]⟩, ⟨h4, by simpa using h2⟩, h1⟩
  · rintro ⟨I, x⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_cls, mem_filter, mem_inter, mem_range,
      mem_sdiff, left_mem_sw, right_mem_sw, sw_sw] at h ⊢
    obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := h
    exact ⟨⟨h6, by simp [h5], by rwa [hq h4]⟩, ⟨h4, by simpa using h2⟩, h1⟩
  · rintro ⟨I, x⟩ _; simp [sw_sw]
  · rintro ⟨I, x⟩ _; simp [sw_sw]

namespace Cross

variable (h : Cross i d q D)
include h

lemma split_card {I : Finset ℕ} (hI : I ∈ D) :
    #(range q ∩ I) + (if q ∈ I then 1 else 0) + (if q + 1 ∈ I then 1 else 0) = i := by
  rw [← h.card I hI]
  have h1 : range (q + 2) ∩ I = I := inter_eq_right.2 (h.sub I hI)
  conv_rhs => rw [← h1, range_add_one, range_add_one]
  have e : ∀ {x : ℕ} {s : Finset ℕ}, x ∉ s → #(insert x s ∩ I) = #(s ∩ I) + if x ∈ I then 1 else 0 := by
    intro x s hx
    split_ifs with hxI
    · rw [insert_inter_of_mem hxI, card_insert_of_notMem (by simp [hx])]
    · rw [insert_inter_of_notMem hxI, add_zero]
  rw [e (by simp), e (by simp)]

/-- The two exchange identities. -/
lemma exchange (b : Prop) [Decidable b] :
    ((i : ℝ) - if b then 1 else 0) * #(cls q D False b) - ∑ I ∈ cls q D False b, (#(ein q D I) : ℝ) =
      (i + d - 1 + if b then 1 else 0) * #(cls q D True b) -
        ∑ J ∈ cls q D True b, (#(fout q D J) : ℝ) := by
  have h1 := sum_exchange (q := q) (D := D) b
  have h2 : ∀ I ∈ cls q D False b, (#(ein q D I) : ℝ) = ((i : ℝ) - if b then 1 else 0) -
      #((range q ∩ I).filter fun x => sw x (q + 1) I ∈ D) := fun I hI => by
    obtain ⟨h3, h4, h5⟩ := mem_cls.1 hI
    have h6 := h.split_card h3
    have h7 := card_filter_add_card_filter_not (s := range q ∩ I) fun x => sw x (q + 1) I ∈ D
    rw [ein]
    simp only [h4, h5, ite_false, add_zero] at h6
    have h8 : (#(range q ∩ I) : ℝ) + (if b then 1 else 0) = i := by exact_mod_cast h6
    have h9 : (#((range q ∩ I).filter fun x => sw x (q + 1) I ∈ D) : ℝ) +
      #((range q ∩ I).filter fun x => sw x (q + 1) I ∉ D) = #(range q ∩ I) := by exact_mod_cast h7
    linarith
  have h2' : ∀ I ∈ cls q D True b, (#(fout q D I) : ℝ) = ((i : ℝ) + d - 1 + if b then 1 else 0) -
      #((range q \ I).filter fun x => sw x (q + 1) I ∈ D) := fun I hI => by
    obtain ⟨h3, h4, h5⟩ := mem_cls.1 hI
    have h6 := h.split_card h3
    have h7 := card_filter_add_card_filter_not (s := range q \ I) fun x => sw x (q + 1) I ∈ D
    have h10 := sdiff_card (q := q) (I := I)
    have h11 := h.points
    rw [fout]
    simp only [h4, h5, ite_true] at h6
    have h8 : (#(range q ∩ I) : ℝ) + (if b then 1 else 0) + 1 = i := by exact_mod_cast h6
    have h9 : (#((range q \ I).filter fun x => sw x (q + 1) I ∈ D) : ℝ) +
      #((range q \ I).filter fun x => sw x (q + 1) I ∉ D) = #(range q \ I) := by exact_mod_cast h7
    have h10' : (#(range q \ I) : ℝ) + #(range q ∩ I) = q := by exact_mod_cast h10
    have h11' : (q : ℝ) + 2 = 2 * i + d := by exact_mod_cast h11
    linarith
  rw [sum_congr rfl h2, sum_congr rfl h2']
  have h1' : (∑ I ∈ cls q D False b, (#((range q ∩ I).filter fun x => sw x (q + 1) I ∈ D) : ℝ)) =
      ∑ J ∈ cls q D True b, (#((range q \ J).filter fun x => sw x (q + 1) J ∈ D) : ℝ) := by
    exact_mod_cast h1
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, h1']
  ring

/-- The class with only `q` is not larger than the class with only `q + 1`. -/
lemma card_le : #(cls q D False True) ≤ #(cls q D True False) := by
  set S := (cls q D False True).filter fun I => sw q (q + 1) I ∉ D with hS
  set S' := (cls q D True False).filter fun I => sw q (q + 1) I ∉ D with hS'
  have h1 : #S ≤ #S' := by
    refine (h.nbhd S (fun I hI => (mem_cls.1 (mem_filter.1 hI).1).1) fun I hI J hJ => ?_).trans
      (card_le_card fun J hJ => ?_)
    · have h2 := (mem_cls.1 (mem_filter.1 hI).1).2.2.2 trivial
      have h3 := (mem_cls.1 (mem_filter.1 hJ).1).2.2.2 trivial
      exact fun hd => disjoint_left.1 hd h2 h3
    · obtain ⟨hJD, I, hI, hIJ⟩ := mem_filter.1 hJ
      obtain ⟨hI1, hI2⟩ := mem_filter.1 hI
      obtain ⟨hID, hIp, hIq⟩ := mem_cls.1 hI1
      have hIp' : q + 1 ∉ I := by simpa using hIp
      have hIq' : q ∈ I := by simpa using hIq
      have key := h.order I hID q hIq' (q + 1) (by omega) (by omega) hIp' hI2
      have hJq : q ∉ J := disjoint_left.1 hIJ hIq'
      refine mem_filter.2 ⟨mem_cls.2 ⟨hJD, ?_, by simp [hJq]⟩, fun hJ' => key _ hJ' (disjoint_sw.2 hIJ)⟩
      simp only [iff_true]
      by_contra hJp
      apply key J hJD
      rw [← sw_eq_self (p := q) (q := q + 1) (X := J) (by simp [hJq, hJp])]
      exact disjoint_sw.2 hIJ
  have h2 : #((cls q D False True).filter fun I => sw q (q + 1) I ∈ D) =
      #((cls q D True False).filter fun I => sw q (q + 1) I ∈ D) := by
    refine card_nbij' (sw q (q + 1)) (sw q (q + 1)) ?_ ?_ ?_ ?_
    · intro I hI
      simp only [coe_filter, mem_cls, Set.mem_ofPred_eq, left_mem_sw, right_mem_sw, sw_sw] at hI ⊢
      exact ⟨⟨hI.2, hI.1.2.2, hI.1.2.1⟩, hI.1.1⟩
    · intro I hI
      simp only [coe_filter, mem_cls, Set.mem_ofPred_eq, left_mem_sw, right_mem_sw, sw_sw] at hI ⊢
      exact ⟨⟨hI.2, hI.1.2.2, hI.1.2.1⟩, hI.1.1⟩
    · intro I _; simp [sw_sw]
    · intro I _; simp [sw_sw]
  have h3 : _ + #S = _ := card_filter_add_card_filter_not fun I => sw q (q + 1) I ∈ D
  have h4 : _ + #S' = _ := card_filter_add_card_filter_not fun I => sw q (q + 1) I ∈ D
  omega

/-- A neighbour of a member without `q + 1` that has an outgoing exchange contains `q + 1`. -/
lemma mem_of_ein {I J : Finset ℕ} (hI : I ∈ D) (hIp : q + 1 ∉ I) (he : (ein q D I).Nonempty)
    (hJ : J ∈ D) (hd : Disjoint I J) : q + 1 ∈ J := by
  obtain ⟨x, hx⟩ := he
  obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
  obtain ⟨hx3, hx4⟩ := mem_inter.1 hx1
  rw [mem_range] at hx3
  by_contra hJp
  refine h.order I hI x hx4 (q + 1) (by omega) (by omega) hIp hx2 J hJ ?_
  have : x ∉ J := disjoint_left.1 hd hx4
  rw [← sw_eq_self (p := x) (q := q + 1) (X := J) (by simp [this, hJp])]
  exact disjoint_sw.2 hd

/-- The outgoing exchanges of two matched members. -/
lemma ein_le_fout {I J : Finset ℕ} (hI : I ∈ D) (hIp : q + 1 ∉ I) (he : (ein q D I).Nonempty)
    (hJ : J ∈ D) (hd : Disjoint I J) :
    #(ein q D I) + (if q ∈ J then d else 0) ≤ #(fout q D J) := by
  have hJp := h.mem_of_ein hI hIp he hJ hd
  have h1 : ein q D I ∪ (range q \ (I ∪ J)) ⊆ fout q D J := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      obtain ⟨hx3, hx4⟩ := mem_inter.1 hx1
      refine mem_filter.2 ⟨mem_sdiff.2 ⟨hx3, disjoint_left.1 hd hx4⟩, fun hJ' => ?_⟩
      rw [mem_range] at hx3
      exact h.order I hI x hx4 (q + 1) (by omega) (by omega) hIp hx2 _ hJ' (disjoint_sw.2 hd)
    · rw [mem_sdiff, mem_union, not_or] at hx
      refine mem_filter.2 ⟨mem_sdiff.2 ⟨hx.1, hx.2.2⟩, fun hJ' => ?_⟩
      have h2 : Disjoint I (sw x (q + 1) J) := by
        rw [← sw_eq_self (p := x) (q := q + 1) (X := I) (by simp [hx.2.1, hIp])]
        exact disjoint_sw.2 hd
      have h3 := h.mem_of_ein hI hIp he hJ' h2
      rw [right_mem_sw] at h3
      exact hx.2.2 h3
  have h2 := card_le_card h1
  rw [card_union_of_disjoint] at h2
  · split_ifs with hq
    · have h3 := h.split_card hI
      have h4 := h.split_card hJ
      have hIq : q ∉ I := disjoint_right.1 hd hq
      simp only [hIq, hIp, hq, hJp, ite_true, ite_false] at h3 h4
      have h5 : #(range q ∩ (I ∪ J)) ≤ #(range q ∩ I) + #(range q ∩ J) := by
        rw [inter_union_distrib_left]; exact card_union_le _ _
      have h6 := sdiff_card (q := q) (I := I ∪ J)
      have h7 := h.points
      omega
    · omega
  · exact disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx').2
      (mem_union_left _ (mem_inter.1 (mem_filter.1 hx).1).2)

/-- The weight of a member in the comparison of exchanges. -/
lemma weights {U V : ℝ} (hU : 0 < U) (hUV : U ≤ V) (hs : V * i ≤ U * (i + d)) :
    U / i * ∑ I ∈ cls q D False False, (#(ein q D I) : ℝ) +
        V / (i + d) * ∑ I ∈ cls q D False True, (#(ein q D I) : ℝ) ≤
      U / i * ∑ J ∈ cls q D True False, (#(fout q D J) : ℝ) +
        V / (i + d) * ∑ J ∈ cls q D True True, (#(fout q D J) : ℝ) := by
  have hi : (0 : ℝ) < i := by exact_mod_cast (by have := h.two; omega : 0 < i)
  have hd0 : (0 : ℝ) ≤ d := by positivity
  set α := U / i with hα
  set β := V / (i + d) with hβ
  have hα0 : 0 < α := by positivity
  have hβ0 : 0 < β := by have : 0 < V := by linarith
                         positivity
  have hβα : β ≤ α := by rw [hα, hβ, div_le_div_iff₀ (by positivity) hi]; linarith
  let ω : Finset ℕ → ℝ := fun I => if q ∈ I then β else α
  have hω : ∀ I, 0 < ω I := fun I => by simp only [ω]; split_ifs <;> assumption
  have hsum : ∀ (b : Prop) [Decidable b] (F : Finset ℕ → ℝ),
      ∑ I ∈ D.filter (fun I => q + 1 ∈ I ↔ b), ω I * F I =
        α * ∑ I ∈ cls q D b False, F I + β * ∑ I ∈ cls q D b True, F I := fun b _ F => by
    rw [← sum_filter_add_sum_filter_not _ (fun I => q ∉ I), mul_sum, mul_sum]
    congr 1
    · refine sum_congr ?_ fun I hI => ?_
      · ext I; simp only [mem_filter, mem_cls, iff_false, and_assoc]
      · have := (mem_cls.1 hI).2.2
        simp only [ω]; rw [ite_eq_right (by simpa using this)]
    · refine sum_congr ?_ fun I hI => ?_
      · ext I; simp only [mem_filter, mem_cls, iff_true, and_assoc, not_not]
      · have := (mem_cls.1 hI).2.2
        simp only [ω]; rw [ite_eq_left (by simpa using this)]
  rw [← hsum False, ← hsum True]
  set S := (D.filter fun I => q + 1 ∈ I ↔ False).filter fun I => (ein q D I).Nonempty with hS
  have hSm : ∀ {I}, I ∈ S → I ∈ D ∧ q + 1 ∉ I ∧ (ein q D I).Nonempty := fun hI => by
    simp only [hS, mem_filter, iff_false] at hI
    exact ⟨hI.1.1, hI.1.2, hI.2⟩
  -- Hall's theorem
  obtain ⟨φ, hφ1, hφ2⟩ := (all_card_le_biUnion_card_iff_exists_injective
    fun I : S => D.filter fun J => Disjoint (I : Finset ℕ) J).1 (fun s => by
      have := h.nbhd (s.map (Function.Embedding.subtype _)) (fun I hI => by
        obtain ⟨I', -, rfl⟩ := mem_map.1 hI; exact (hSm I'.2).1) (fun I hI J hJ hd => by
        obtain ⟨I', -, rfl⟩ := mem_map.1 hI
        obtain ⟨J', -, rfl⟩ := mem_map.1 hJ
        obtain ⟨h1, h2, h3⟩ := hSm I'.2
        obtain ⟨h4, h5, h6⟩ := hSm J'.2
        exact h5 (h.mem_of_ein h1 h2 h3 h4 hd))
      rw [card_map] at this
      refine this.trans (card_le_card fun J hJ => ?_)
      obtain ⟨h1, I, hI, h2⟩ := mem_filter.1 hJ
      obtain ⟨I', hI', rfl⟩ := mem_map.1 hI
      exact mem_biUnion.2 ⟨I', hI', mem_filter.2 ⟨h1, h2⟩⟩)
  have hφ3 : ∀ I : S, φ I ∈ D ∧ Disjoint (I : Finset ℕ) (φ I) := fun I => mem_filter.1 (hφ2 I)
  have hpt : ∀ I : S, ω I * #(ein q D I) ≤ ω (φ I) * #(fout q D (φ I)) := fun I => by
    obtain ⟨h1, h2, h3⟩ := hSm I.2
    obtain ⟨h4, h5⟩ := hφ3 I
    have h6 := h.ein_le_fout h1 h2 h3 h4 h5
    have h7 : #(ein q D I) ≤ i := by
      rw [← h.card _ h1]
      exact card_le_card ((filter_subset _ _).trans inter_subset_right)
    have h7' : (#(ein q D I) : ℝ) ≤ i := by exact_mod_cast h7
    have e0 : (0 : ℝ) ≤ #(ein q D I) := by positivity
    simp only [ω]
    by_cases hq : q ∈ φ I
    · have hqI : q ∉ (I : Finset ℕ) := disjoint_right.1 h5 hq
      rw [ite_eq_left hq] at h6
      rw [ite_eq_right hqI, ite_eq_left hq]
      have h6' : (#(ein q D I) : ℝ) + d ≤ #(fout q D (φ I)) := by exact_mod_cast h6
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h6' hβ0.le)
      rw [hα, hβ, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hi (by positivity)]
      have h8 : (#(ein q D I) : ℝ) * (i + d) ≤ (#(ein q D I) + d) * i := by nlinarith
      calc U * #(ein q D I) * (i + d) = U * (#(ein q D I) * (i + d)) := by ring
        _ ≤ V * ((#(ein q D I) + d) * i) := mul_le_mul hUV h8 (by positivity) (by linarith)
        _ = _ := by ring
    · rw [ite_eq_right hq, add_zero] at h6
      rw [ite_eq_right hq]
      have h6' : (#(ein q D I) : ℝ) ≤ #(fout q D (φ I)) := by exact_mod_cast h6
      refine mul_le_mul ?_ h6' e0 hα0.le
      split_ifs <;> linarith
  calc ∑ I ∈ D.filter (fun I => q + 1 ∈ I ↔ False), ω I * (#(ein q D I) : ℝ)
      = ∑ I ∈ S, ω I * (#(ein q D I) : ℝ) := by
        symm
        refine sum_subset (filter_subset _ _) fun I hI hI' => ?_
        have : ein q D I = ∅ := by
          by_contra hne
          exact hI' (mem_filter.2 ⟨hI, nonempty_iff_ne_empty.2 hne⟩)
        rw [this]; simp
    _ = ∑ I : S, ω I * (#(ein q D I) : ℝ) := (sum_coe_sort S _).symm
    _ ≤ ∑ I : S, ω (φ I) * (#(fout q D (φ I)) : ℝ) := sum_le_sum fun I _ => hpt I
    _ = ∑ J ∈ univ.map ⟨φ, hφ1⟩, ω J * (#(fout q D J) : ℝ) := by rw [sum_map]; rfl
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_) fun J _ _ => by
          have := (hω J).le; positivity
        obtain ⟨I, -, rfl⟩ := mem_map.1 hJ
        obtain ⟨h1, h2, h3⟩ := hSm I.2
        obtain ⟨h4, h5⟩ := hφ3 I
        exact mem_filter.2 ⟨h4, by simpa using h.mem_of_ein h1 h2 h3 h4 h5⟩

/-- The loss of the central edit at the last point is carried by the class that contains only the
last point. -/
theorem loss {U V : ℝ} (hU : 0 < U) (hUV : U ≤ V) (hs : V * i ≤ U * (i + d)) :
    U * #(D.filter fun I => q + 1 ∉ I) - V * #(D.filter fun I => q + 1 ∈ I) ≤
      (2 * i + d - 1) * ((i + d) * U - i * V) / (i * (i + d)) * #(cls q D True False) := by
  have hi2 : (2 : ℝ) ≤ i := by exact_mod_cast h.two
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have h1 := h.exchange False
  have h2 := h.exchange True
  have h3 := h.weights hU hUV hs
  have h4 : (#(cls q D False True) : ℝ) ≤ #(cls q D True False) := by exact_mod_cast h.card_le
  simp only [ite_true, ite_false, sub_zero, add_zero] at h1 h2
  have hsplit : ∀ (b : Prop) [Decidable b], (#(D.filter fun I => q + 1 ∈ I ↔ b) : ℝ) =
      #(cls q D b False) + #(cls q D b True) := fun b _ => by
    norm_cast
    rw [← card_filter_add_card_filter_not (fun I => q ∉ I)]
    congr 2 <;> ext I <;> simp only [mem_filter, mem_cls, iff_false, iff_true, and_assoc, not_not]
  have e1 := hsplit False
  have e2 := hsplit True
  simp only [iff_false, iff_true] at e1 e2
  rw [e1, e2]
  set A : ℝ := (#(cls q D True True) : ℝ)
  set B : ℝ := (#(cls q D True False) : ℝ)
  set C : ℝ := (#(cls q D False True) : ℝ)
  set E : ℝ := (#(cls q D False False) : ℝ)
  set sE : ℝ := ∑ I ∈ cls q D False False, (#(ein q D I) : ℝ)
  set sC : ℝ := ∑ I ∈ cls q D False True, (#(ein q D I) : ℝ)
  set sB : ℝ := ∑ I ∈ cls q D True False, (#(fout q D I) : ℝ)
  set sA : ℝ := ∑ I ∈ cls q D True True, (#(fout q D I) : ℝ)
  obtain ⟨α, hα⟩ : ∃ α, α = U / i := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = V / (i + d) := ⟨_, rfl⟩
  rw [← hα, ← hβ] at h3
  have hUα : U = α * i := by rw [hα]; field_simp
  have hVβ : V = β * (i + d) := by rw [hβ]; field_simp
  have hβα : β ≤ α := by
    rw [hα, hβ, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hα0 : 0 < α := by rw [hα]; positivity
  have h5 : U * (E + C) - V * (B + A) ≤
      (α * (i + d - 1) - β * (i + d)) * B + (α * i - β * (i - 1)) * C := by
    rw [hUα, hVβ]
    have k1 : α * (i * E - sE) = α * ((i + d - 1) * B - sB) := by rw [h1]
    have k2 : β * ((i - 1) * C - sC) = β * ((i + d - 1 + 1) * A - sA) := by rw [h2]
    linarith
  have h6 : 0 ≤ α * i - β * (i - 1) := by
    have := mul_le_mul_of_nonneg_right hβα (by linarith : (0 : ℝ) ≤ i - 1)
    linarith
  have h7 := mul_le_mul_of_nonneg_left h4 h6
  have h8 : (2 * i + d - 1) * ((i + d) * U - i * V) / (i * (i + d)) = (2 * i + d - 1) * (α - β) := by
    rw [hUα, hVβ]; field_simp
  rw [h8]
  linarith

end Cross

end DeepIntersectingShadows
