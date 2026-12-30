import Conjectures.PureOUnimodality.Core
import Mathlib.Data.Nat.Choose.Basic

/-!
# Cores with few vertices

Lemma 6 of the written proof. The number of cubics divisible by a missing quadric is bounded below by
counting pairs of missing quadrics with a common vertex.
-/

namespace PureOUnimodality

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

theorem common_multiple {u u' m : Multiset V} {k : ℕ} (hu : u.card = k) (hu' : u'.card = k)
    (hne : u ≠ u') (hm : m.card = k + 1) (h : u ≤ m) (h' : u' ≤ m) : m = u ∪ u' := by
  refine (Multiset.eq_of_le_of_card_le (Multiset.union_le h h') ?_).symm
  rw [hm]
  by_contra hlt
  have h1 : u = u ∪ u' := Multiset.eq_of_le_of_card_le Multiset.le_union_left (by omega)
  have h2 : u' = u ∪ u' := Multiset.eq_of_le_of_card_le Multiset.le_union_right (by omega)
  exact hne (h1.trans h2.symm)

/-- The multiples of `u` of one degree more, in the variables `A`. -/
def up (A : Finset V) (u : Multiset V) : Finset (Multiset V) := A.image fun v => v ::ₘ u

theorem card_up (A : Finset V) (u : Multiset V) : (up A u).card = A.card :=
  card_image_of_injective _ fun a b h => by simpa using h

theorem le_of_mem_up {A : Finset V} {u m : Multiset V} (h : m ∈ up A u) : u ≤ m := by
  obtain ⟨v, -, rfl⟩ := mem_image.1 h
  exact Multiset.le_cons_self _ _

theorem card_of_mem_up {A : Finset V} {u m : Multiset V} (h : m ∈ up A u) :
    m.card = u.card + 1 := by
  obtain ⟨v, -, rfl⟩ := mem_image.1 h
  simp

theorem choose_two_succ (d : ℕ) : (d + 1).choose 2 = d.choose 2 + d := by
  rw [Nat.choose_succ_succ' d 1, Nat.choose_one_right, add_comm]

/-- The multiples of the members of `M`, counted from below. -/
theorem card_hit {A : Finset V} {M : Finset (Multiset V)} (hM : M ⊆ mon A 2) :
    A.card * M.card ≤ (M.biUnion (up A)).card + ∑ v ∈ A, (dg M v).choose 2 := by
  induction M using Finset.induction_on with
  | empty => simp
  | insert u M hu ih =>
  have ih := ih ((subset_insert _ _).trans hM)
  have hu2 := mem_mon.1 (hM (mem_insert_self _ _))
  have h1 : (up A u ∩ M.biUnion (up A)).card ≤ ∑ z ∈ u.toFinset, dg M z := by
    refine le_trans ?_ (card_biUnion_le (s := u.toFinset) (t := fun z => M.filter (z ∈ ·)))
    refine card_le_card_of_surjOn (fun u' => u ∪ u') fun m hm => ?_
    rw [mem_coe, mem_inter, mem_biUnion] at hm
    obtain ⟨hm1, u', hu', hm2⟩ := hm
    have hu2' := mem_mon.1 (hM (mem_insert_of_mem hu'))
    have hne : u ≠ u' := fun h => hu (h ▸ hu')
    have he := common_multiple hu2.1 hu2'.1 hne (by rw [card_of_mem_up hm1, hu2.1])
      (le_of_mem_up hm1) (le_of_mem_up hm2)
    refine ⟨u', ?_, he.symm⟩
    have hint : 0 < (u ∩ u').card := by
      have h3 := congrArg Multiset.card (Multiset.union_add_inter u u')
      rw [Multiset.card_add, Multiset.card_add, ← he, card_of_mem_up hm1, hu2.1, hu2'.1] at h3
      omega
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 hint
    rw [Multiset.mem_inter] at hz
    simp only [coe_biUnion, Set.mem_iUnion, mem_coe, Multiset.mem_toFinset, mem_filter]
    exact ⟨z, hz.1, hu', hz.2⟩
  have h2 : ∀ v ∈ A, (dg (insert u M) v).choose 2 =
      (dg M v).choose 2 + if v ∈ u then dg M v else 0 := fun v _ => by
    rw [dg, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem fun h => hu (mem_filter.1 h).1, choose_two_succ, dg]
    · rfl
  have h3 : ∑ v ∈ A, (if v ∈ u then dg M v else 0) = ∑ z ∈ u.toFinset, dg M z := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext v
    simp only [mem_filter, Multiset.mem_toFinset, and_iff_right_iff_imp]
    exact hu2.2 v
  rw [sum_congr rfl h2, sum_add_distrib, h3, biUnion_insert, card_insert_of_notMem hu]
  have h4 := card_union_add_card_inter (up A u) (M.biUnion (up A))
  rw [card_up] at h4
  linarith

theorem mem_nb_mem_vs {B : Finset (Multiset V)} {y z : V} (h : z ∈ nb B y) : z ∈ vs B :=
  mem_vs.2 ⟨_, mem_nb.1 h, by simp⟩

section
variable {Γ : Finset (Multiset V)}

/-- The quadrics on the vertex set that are not edges. -/
def miss (Γ : Finset (Multiset V)) : Finset (Multiset V) := mon (vs (sh Γ)) 2 \ sh Γ

theorem edges_subset (hΓ : Cubics Γ) : sh Γ ⊆ mon (vs (sh Γ)) 2 := fun u hu =>
  mem_mon.2 ⟨hΓ.sh u hu, fun _ ha => mem_vs.2 ⟨u, hu, ha⟩⟩

theorem triangles_subset (hΓ : Cubics Γ) : Γ ⊆ mon (vs (sh Γ)) 3 := fun γ hγ => by
  refine mem_mon.2 ⟨hΓ γ hγ, fun a ha => ?_⟩
  have := erase_mem_mon hΓ hγ ha
  rw [mem_mon] at this
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < (γ.erase a).card)
  exact mem_nb_mem_vs (mem_nb_comm.1 (this.2 z hz))

theorem card_miss (hΓ : Cubics Γ) :
    (miss Γ).card + (sh Γ).card = (vs (sh Γ)).card.multichoose 2 := by
  rw [← card_mon]
  exact card_sdiff_add_card_eq_card (edges_subset hΓ)

theorem dg_miss (hΓ : Cubics Γ) {y : V} (hy : y ∈ vs (sh Γ)) :
    dg (miss Γ) y + dg (sh Γ) y = (vs (sh Γ)).card := by
  have h1 : (mon (vs (sh Γ)) 2).filter (y ∈ ·) = up (vs (sh Γ)) {y} := by
    ext u
    simp only [mem_filter, up, mem_image, mem_mon]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨z, rfl⟩ := eq_pair h1 h3
      exact ⟨z, h2 z (by simp), Multiset.pair_comm _ _⟩
    · rintro ⟨z, hz, rfl⟩
      simp [hy, hz]
  rw [← card_up (vs (sh Γ)) {y}, ← h1, dg, dg, ← card_union_of_disjoint, ← filter_union, miss,
    sdiff_union_of_subset (edges_subset hΓ)]
  exact disjoint_filter_filter sdiff_disjoint

/-- Triangles avoid the multiples of the missing quadrics. -/
theorem card_triangles (hΓ : Cubics Γ) : Γ.card + (vs (sh Γ)).card * (miss Γ).card ≤
    (vs (sh Γ)).card.multichoose 3 + ∑ v ∈ vs (sh Γ), (dg (miss Γ) v).choose 2 := by
  have h1 := card_hit (A := vs (sh Γ)) (M := miss Γ) sdiff_subset
  have h2 : Γ.card + ((miss Γ).biUnion (up (vs (sh Γ)))).card ≤
      (vs (sh Γ)).card.multichoose 3 := by
    rw [← card_mon, ← card_union_of_disjoint]
    · refine card_le_card (union_subset (triangles_subset hΓ) fun m hm => ?_)
      obtain ⟨u, hu, hm⟩ := mem_biUnion.1 hm
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hm
      exact cons_mem_mon.2 ⟨hv, (mem_sdiff.1 hu).1⟩
    · rw [Finset.disjoint_left]
      intro m hm hm'
      obtain ⟨u, hu, hm'⟩ := mem_biUnion.1 hm'
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hm'
      exact (mem_sdiff.1 hu).2 (mem_sh.2 ⟨v, hm⟩)
  omega

/-- The hypotheses on a core. -/
structure Good (Γ : Finset (Multiset V)) : Prop where
  cubics : Cubics Γ
  four : ∀ y ∈ vs (sh Γ), 4 ≤ dg (sh Γ) y

theorem Good.two_mul (h : Good Γ) :
    4 * ((vs (sh Γ)).card : ℤ) + loops (sh Γ) ≤ 2 * (sh Γ).card := by
  have h1 := sum_dg h.cubics.sh
  have h2 := card_nsmul_le_sum (vs (sh Γ)) (fun y => (dg (sh Γ) y : ℤ)) 4
    fun y hy => by exact_mod_cast h.four y hy
  rw [nsmul_eq_mul] at h2
  linarith

theorem Good.card_ge (h : Good Γ) (hne : Γ.Nonempty) : 4 ≤ (vs (sh Γ)).card := by
  obtain ⟨y, hy⟩ := vs_nonempty h.cubics hne
  have h1 := h.four y hy
  have h2 := dg_miss h.cubics hy
  omega

theorem Good.dg_miss_le (h : Good Γ) {y : V} (hy : y ∈ vs (sh Γ)) :
    dg (miss Γ) y + 4 ≤ (vs (sh Γ)).card := by
  have h1 := h.four y hy
  have h2 := dg_miss h.cubics hy
  omega

theorem Good.of_four (h : Good Γ) (h1 : 1 ≤ chi Γ) (ha : (vs (sh Γ)).card = 4) :
    sh Γ = mon (vs (sh Γ)) 2 ∧ Γ = mon (vs (sh Γ)) 3 := by
  have h2 := h.two_mul
  have h3 := card_miss h.cubics
  have h4 : miss Γ = ∅ := by
    by_contra hne
    obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 hne
    have hu' := mem_mon.1 (mem_sdiff.1 hu).1
    obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < u.card)
    have h5 := h.dg_miss_le (hu'.2 y hy)
    have h6 : 0 < dg (miss Γ) y := card_pos.2 ⟨u, mem_filter.2 ⟨hu, hy⟩⟩
    omega
  have h5 : sh Γ = mon (vs (sh Γ)) 2 :=
    (edges_subset h.cubics).antisymm (sdiff_eq_empty_iff_subset.1 h4)
  refine ⟨h5, eq_of_subset_of_card_le (triangles_subset h.cubics) ?_⟩
  rw [h4, card_empty, ha] at h3
  rw [card_mon, ha]
  unfold chi at h1
  rw [ha] at h1
  simp only [Nat.multichoose] at h3 ⊢
  omega

theorem Good.of_five (h : Good Γ) (h1 : 1 ≤ chi Γ) (ha : (vs (sh Γ)).card = 5) :
    (sh Γ).card = 15 ∧ 31 ≤ Γ.card ∨ (sh Γ).card = 14 ∧ 28 ≤ Γ.card := by
  have h2 := card_triangles h.cubics
  have h3 := card_miss h.cubics
  have h4 : ∑ v ∈ vs (sh Γ), (dg (miss Γ) v).choose 2 = 0 := sum_eq_zero fun v hv => by
    have := h.dg_miss_le hv
    exact Nat.choose_eq_zero_of_lt (by omega)
  unfold chi at h1
  rw [h4, ha] at h2
  rw [ha] at h1 h3
  simp only [Nat.multichoose] at h2 h3
  omega

theorem Good.of_six (h : Good Γ) (h1 : 1 ≤ chi Γ) (ha : (vs (sh Γ)).card = 6) :
    17 ≤ (sh Γ).card := by
  have h2 := card_triangles h.cubics
  have h3 := card_miss h.cubics
  have h4 : 2 * ∑ v ∈ vs (sh Γ), (dg (miss Γ) v).choose 2 ≤ ∑ v ∈ vs (sh Γ), dg (miss Γ) v := by
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    have := h.dg_miss_le hv
    have h5 : dg (miss Γ) v ≤ 2 := by omega
    generalize dg (miss Γ) v = d at h5
    interval_cases d <;> simp [Nat.choose]
  have h5 : ∑ v ∈ vs (sh Γ), dg (miss Γ) v ≤ 2 * (miss Γ).card := by
    have hq : Quads (miss Γ) := fun u hu => (mem_mon.1 (mem_sdiff.1 hu).1).1
    have h6 := sum_dg hq
    have h7 : ∑ v ∈ vs (sh Γ), dg (miss Γ) v = ∑ v ∈ vs (miss Γ), dg (miss Γ) v := by
      refine (sum_subset (fun v hv => ?_) fun v _ hv => ?_).symm
      · obtain ⟨u, hu, hvu⟩ := mem_vs.1 hv
        exact (mem_mon.1 (mem_sdiff.1 hu).1).2 v hvu
      · by_contra h0
        exact hv (dg_pos.1 (Nat.pos_of_ne_zero h0))
    rw [h7]
    rw [← Nat.cast_sum] at h6
    omega
  unfold chi at h1
  rw [ha] at h1 h2 h3
  simp only [Nat.multichoose] at h2 h3
  omega

theorem Good.of_seven (h : Good Γ) (h1 : 1 ≤ chi Γ) (ha : (vs (sh Γ)).card = 7) :
    15 ≤ (sh Γ).card := by
  by_contra hlt
  have h2 := h.two_mul
  rw [ha] at h2
  have h3 : loops (sh Γ) = 0 := by omega
  have hl : ∀ y, ({y, y} : Multiset V) ∉ sh Γ := fun y hy => by
    rw [loops, card_eq_zero] at h3
    have : ({y, y} : Multiset V) ∈ (sh Γ).filter fun u => u.toFinset.card = 1 :=
      mem_filter.2 ⟨hy, by simp⟩
    rw [h3] at this
    simp at this
  -- each triangle has three edges, and each edge lies in at most five triangles
  have h4 : Γ.card * 3 ≤ (sh Γ).card * 5 := by
    refine card_mul_le_card_mul (fun (γ : Multiset V) u => u ≤ γ) (fun γ hγ => ?_) fun u hu => ?_
    · have hnd : γ.Nodup := by
        rw [Multiset.nodup_iff_ne_cons_cons]
        rintro a t rfl
        have : t.card = 1 := by simpa using h.cubics _ hγ
        obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 this
        refine hl a (mem_sh.2 ⟨b, ?_⟩)
        rw [Multiset.insert_eq_cons, Multiset.cons_swap, ← Multiset.insert_eq_cons b,
          Multiset.pair_comm]
        exact hγ
      have hc : γ.toFinset.card = 3 := by
        rw [Multiset.toFinset_card_of_nodup hnd, h.cubics _ hγ]
      rw [← hc]
      refine card_le_card_of_injOn (fun v => γ.erase v) (fun v hv => ?_) ?_
      · have hv := Multiset.mem_toFinset.1 hv
        exact mem_filter.2 ⟨mem_sh.2 ⟨v, by rwa [Multiset.cons_erase hv]⟩, Multiset.erase_le _ _⟩
      · intro a ha b hb hab
        have hab : γ.erase a = γ.erase b := hab
        have h5 := Multiset.cons_erase (Multiset.mem_toFinset.1 ha)
        rw [hab] at h5
        have h6 := h5.trans (Multiset.cons_erase (Multiset.mem_toFinset.1 hb)).symm
        simpa using h6
    · obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.1
        (by rw [h.cubics.sh u hu]; omega : 0 < u.card)
      obtain ⟨z, rfl⟩ := eq_pair (h.cubics.sh u hu) hy
      have hyz : y ≠ z := by
        rintro rfl
        exact hl y hu
      have h5 : (((vs (sh Γ)).erase y).erase z).card = 5 := by
        rw [card_erase_of_mem, card_erase_of_mem, ha]
        · exact mem_vs.2 ⟨_, hu, by simp⟩
        · exact mem_erase.2 ⟨hyz.symm, mem_vs.2 ⟨_, hu, by simp⟩⟩
      rw [← h5]
      refine (card_le_card fun γ hγ => ?_).trans (card_image_le (f := fun v => v ::ₘ {y, z}))
      obtain ⟨h6, h7⟩ := mem_filter.1 hγ
      obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.1 h7
      have h8 : t.card = 1 := by
        have := h.cubics _ h6
        rw [Multiset.card_add, h.cubics.sh _ hu] at this
        omega
      obtain ⟨v, rfl⟩ := Multiset.card_eq_one.1 h8
      rw [add_comm, Multiset.singleton_add] at h6
      refine mem_image.2 ⟨v, ?_, by rw [add_comm, Multiset.singleton_add]⟩
      have h9 := (mem_mon.1 (triangles_subset h.cubics h6)).2 v (Multiset.mem_cons_self _ _)
      refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, h9⟩⟩
      · rintro rfl
        refine hl v (mem_sh.2 ⟨y, ?_⟩)
        simp only [Multiset.insert_eq_cons] at h6 ⊢
        rwa [Multiset.cons_swap]
      · rintro rfl
        refine hl v (mem_sh.2 ⟨z, ?_⟩)
        rw [Multiset.insert_eq_cons, Multiset.cons_swap, ← Multiset.insert_eq_cons z,
          Multiset.pair_comm]
        exact h6
  unfold chi at h1
  rw [ha] at h1
  omega

end

end PureOUnimodality
