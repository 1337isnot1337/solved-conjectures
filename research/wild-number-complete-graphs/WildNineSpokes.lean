import WildSevenAverage
import WildTeamsCounts

/-!
# One exterior vertex and the triples supporting its new collisions

Forget the colour of a new collision and erase the exterior vertex. Repeated
triples cost only one place in the resulting family. If there are none, all
eight spoke colours cross the cut and the seven other colours are internal.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] (F : Factorization V C) {O : Finset V}

/-- Equality of collision counts forces every spoke colour to be absent on O. -/
private theorem zero_spokes (nc : Fintype.card C = 15) (size : O.card = 8)
    {e : V} (he : e ∉ O) (eq : (F.collisions (insert e O)).card = (F.collisions O).card) :
    (F.mixedTeam O).card = 0 := by
  let w (S : Finset V) (c : C) := (F.ends S c).card * ((F.ends S c).card - 2)
  have le (c : C) (_ : c ∈ univ) : w O c ≤ w (insert e O) c := by
    have h : (F.ends O c).card ≤ (F.ends (insert e O) c).card := by
      rw [F.insert_count he]
      exact Nat.le_add_right _ _
    exact Nat.mul_le_mul h (Nat.sub_le_sub_right h _)
  have sum : (∑ c, w O c) = ∑ c, w (insert e O) c := by
    unfold w
    rw [← F.collision_mass, ← F.collision_mass, eq]
  have across : O.card ≤ (F.acrossTeam O).card := by
    have ne (x : V) (hx : x ∈ O) : e ≠ x := fun h => he (h.symm ▸ hx)
    refine card_le_card_of_injOn (F.colour e) ?_
      (fun x hx y hy => F.colour_inj (ne x hx) (ne y hy))
    intro x hx
    change x ∈ O at hx
    apply F.mem_acrossTeam.mpr
    have same := (sum_eq_sum_iff_of_le le).mp sum (F.colour e x) (mem_univ _)
    have mate := (F.edge (F.colour e x) e x (ne x hx)).mp rfl
    let n := (F.ends O (F.colour e x)).card
    have weak : n * (n - 2) ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    unfold w at same
    rw [F.insert_count he, mate, ite_eq_left hx, Nat.add_sub_cancel, Nat.add_mul] at same
    change n * (n - 2) = n * n + 2 * n at same
    change n = 0
    omega
  have cost (c : C) (_ : c ∈ univ) :
      (F.ends O c).card + 8 * (if (F.ends O c).card = 0 then 1 else 0) +
        (if (F.ends O c).card ≠ 0 ∧ (F.ends O c).card ≠ 8 then 1 else 0) ≤ 8 := by
    have h : (F.ends O c).card ≤ O.card := card_filter_le _ _
    split_ifs <;> omega
  have bound := sum_le_sum cost
  rw [sum_add_distrib, sum_add_distrib, F.mass, ← mul_sum, ← card_filter,
    ← card_filter, sum_const, nsmul_eq_mul, card_univ, nc, size] at bound
  unfold acrossTeam at across
  unfold mixedTeam
  omega

private theorem extend_collisions {U W : Finset V} (sub : U ⊆ W) :
    F.collisions U ⊆ F.collisions W := by
  rintro ⟨c, A⟩ h
  obtain ⟨⟨inc, size⟩, closed⟩ := F.mem_collisions.mp h
  exact F.mem_collisions.mpr ⟨⟨inc.trans sub, size⟩, closed⟩

variable [Fintype V] [DecidableEq C]

/-- At a lightest exterior extension, the number of distinct triples
supporting new collisions is at most half the deficit from weight 42.
Every three-point deletion meeting all these triples removes all the new
collisions. The zero-increment case gives a regular cut. -/
theorem nine_spoke_family (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (size : O.card = 8) :
    (F.mixedTeam O).card = 0 ∨
      ∃ e ∉ O, ∃ H : Finset (Finset V), H ⊆ O.powersetCard 3 ∧ 0 < H.card ∧
        2 * H.card + (F.collisions O).card ≤ 42 ∧
        ∀ I ∈ O.powersetCard 3, (¬ ∃ T ∈ H, Disjoint T I) →
          (F.collisions (insert e (O \ I))).card = (F.collisions (O \ I)).card := by
  have outside : Oᶜ.card = 8 := by rw [card_compl, nv, size]
  obtain ⟨e, out, least⟩ := exists_min_image Oᶜ
    (fun x => (F.collisions (insert x O)).card) (card_pos.mp (by omega))
  have he := mem_compl.mp out
  by_cases eq : (F.collisions (insert e O)).card = (F.collisions O).card
  · exact Or.inl (F.zero_spokes nc size he eq)
  let D := F.collisions (insert e O) \ F.collisions O
  let H := D.image fun p => p.2.erase e
  have sub := F.extend_collisions (subset_insert e O)
  have count : D.card + (F.collisions O).card = (F.collisions (insert e O)).card :=
    card_sdiff_add_card_eq_card sub
  refine Or.inr ⟨e, he, H, ?_, ?_, ?_, ?_⟩
  · intro T ht
    obtain ⟨⟨c, A⟩, hp, rfl⟩ := mem_image.mp ht
    obtain ⟨inside, new⟩ := mem_sdiff.mp hp
    obtain ⟨⟨inc, sz⟩, closed⟩ := F.mem_collisions.mp inside
    have rest : A.erase e ⊆ O := by
      intro x hx
      obtain ⟨ne, mem⟩ := mem_erase.mp hx
      exact (mem_insert.mp (inc mem)).resolve_left ne
    have present : e ∈ A := by
      by_contra none
      rw [erase_eq_of_notMem none] at rest
      exact new (F.mem_collisions.mpr ⟨⟨rest, sz⟩, closed⟩)
    exact mem_powersetCard.mpr ⟨rest, by rw [card_erase_of_mem present, sz]⟩
  · exact card_pos.mpr ((card_pos.mp (show 0 < D.card by omega)).image _)
  · have total := F.extension_sum (T := O) (by omega)
    rw [outside, size] at total
    have lo := sum_le_sum least
    rw [sum_const, nsmul_eq_mul, outside] at lo
    have few : H.card ≤ D.card := card_image_le
    omega
  intro I _ meet
  apply congrArg Finset.card
  refine Subset.antisymm ?_ (F.extend_collisions (subset_insert _ _))
  rintro ⟨c, A⟩ h
  obtain ⟨⟨inc, sz⟩, closed⟩ := F.mem_collisions.mp h
  have clear : Disjoint (A.erase e) I := by
    refine disjoint_left.mpr fun x hx => ?_
    obtain ⟨ne, mem⟩ := mem_erase.mp hx
    exact (mem_sdiff.mp ((mem_insert.mp (inc mem)).resolve_left ne)).2
  have old : (c, A) ∈ F.collisions O := by
    by_contra new
    have present : (c, A) ∈ D := mem_sdiff.mpr
      ⟨F.extend_collisions (insert_subset_insert e sdiff_subset) h, new⟩
    exact meet ⟨A.erase e, mem_image_of_mem (fun p : C × Finset V => p.2.erase e) present, clear⟩
  refine F.mem_collisions.mpr ⟨⟨?_, sz⟩, closed⟩
  intro x hx
  exact (mem_insert.mp (inc hx)).resolve_left fun eq =>
    he (eq ▸ (F.mem_collisions.mp old).1.1 hx)

end WildFour.Factorization
