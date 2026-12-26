import WildElevenSplit

/-!
# The final triangle obstruction

Fix a deletion from the five-vertex part. Give each pair of full
vertices the number of surviving mixed collisions using that pair.
Every triangle has total seven or eight, which is incompatible with
the two-colour Ramsey theorem on six vertices.
-/

namespace WildFour.Factorization.Eleven
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {O : Finset V}


variable (F O) in
def surviving (u x y : V) : ℕ :=
  ((mixed F O x y).filter fun p => u ∉ p.2).card

namespace Dense

variable (d : Dense F O)
include d

theorem surviving_sum {x y : V} (hx : x ∈ full F O) (hy : y ∈ full F O) (ne : x ≠ y) :
    ∑ u ∈ rest F O, surviving F O u x y = 12 := by
  have each (p : C × Finset V) (hp : p ∈ mixed F O x y) :
      ∑ u ∈ rest F O, (if u ∉ p.2 then 1 else 0) = 3 := by
    obtain ⟨h, eq⟩ := mem_filter.mp hp
    obtain ⟨⟨sub, sz⟩, _⟩ := F.mem_collisions.mp h
    have q : rest F O ∩ p.2 = p.2 \ full F O := by
      ext v
      simp only [rest, mem_inter, mem_sdiff]
      exact ⟨fun e => ⟨e.2, e.1.2⟩, fun e => ⟨⟨sub e.1, e.2⟩, e.1⟩⟩
    have r := card_sdiff_add_card_inter p.2 (full F O)
    rw [eq, card_pair ne, sz] at r
    have s := card_sdiff_add_card_inter (rest F O) p.2
    rw [q, d.size_rest] at s
    rw [← card_filter, filter_notMem_eq_sdiff]
    omega
  unfold surviving
  simp_rw [card_filter]
  rw [sum_comm, sum_const_nat each, d.mixed_card hx hy ne]

omit d [Fintype C] [DecidableEq C] in
private theorem distinct_pairs {x y z : V} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (∅ : Finset V) ∉ ({ {x,y}, {x,z}, {y,z} } : Finset (Finset V)) ∧
      ({x,y} : Finset V) ∉ ({ {x,z}, {y,z} } : Finset (Finset V)) ∧
      ({x,z} : Finset V) ≠ {y,z} := by
  have a : ({x,y} : Finset V) ≠ {x,z} := by
    intro e
    have : y ∈ ({x,z} : Finset V) := e ▸ (by simp : y ∈ ({x,y} : Finset V))
    simp [xy.symm, yz] at this
  have b : ({x,y} : Finset V) ≠ {y,z} := by
    intro e
    have : x ∈ ({y,z} : Finset V) := e ▸ (by simp : x ∈ ({x,y} : Finset V))
    simp [xy, xz] at this
  have c : ({x,z} : Finset V) ≠ {y,z} := by
    intro e
    have : x ∈ ({y,z} : Finset V) := e ▸ (by simp : x ∈ ({x,z} : Finset V))
    simp [xy, xz] at this
  have empty_ne (u v : V) : (∅ : Finset V) ≠ {u, v} :=
    fun e => notMem_empty u (e.symm ▸ (by simp : u ∈ ({u,v} : Finset V)))
  exact ⟨by simp [empty_ne], by simp [a,b], c⟩

omit d [Fintype C] [DecidableEq C] in
private theorem triple_pairs (x y z : V) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    insert (∅ : Finset V) (({x,y,z} : Finset V).powersetCard 2) =
      {∅, {x,y}, {x,z}, {y,z}} := by
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff, mem_powersetCard, xy, xz, yz]
  rw [card_insert_of_notMem (by simp [mem_powersetCard]), card_powersetCard,
    card_insert_of_notMem (by simp [xy, xz]), card_pair yz]
  obtain ⟨a,b,c⟩ := distinct_pairs xy xz yz
  rw [card_insert_of_notMem a, card_insert_of_notMem b, card_pair c]
  decide

omit d in
private theorem fiber {T : Finset V} {u : V} (hu : u ∈ rest F O) (st : T ⊆ full F O)
    (I : Finset V) (hi : I ⊆ T) :
    ((F.collisions (T ∪ (rest F O).erase u)).filter fun p => p.2 ∩ full F O = I) =
      ((F.collisions O).filter fun p => p.2 ∩ full F O = I).filter fun p => u ∉ p.2 := by
  rw [restrict F (union_subset (st.trans (full_sub _ _))
    ((erase_subset u _).trans (rest_sub _ _)))]
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hp, sub⟩, e⟩
    refine ⟨⟨hp, e⟩, fun m => ?_⟩
    exact (mem_union.mp (sub m)).elim (fun w => rest_out hu (st w)) (notMem_erase _ _)
  rintro ⟨⟨hp, e⟩, miss⟩
  refine ⟨⟨hp, ?_⟩, e⟩
  intro v hv
  by_cases m : v ∈ full F O
  · exact mem_union_left _ (hi (e ▸ (mem_inter.mpr ⟨hv, m⟩ : v ∈ p.2 ∩ full F O)))
  exact mem_union_right _ (mem_erase.mpr ⟨fun he => miss (he ▸ hv),
    mem_sdiff.mpr ⟨(F.mem_collisions.mp hp).1.1 hv, m⟩⟩)

omit d in
private theorem empty_fiber {u : V} :
    ((F.collisions O).filter (fun p => p.2 ∩ full F O = ∅)).filter (fun p => u ∉ p.2) =
      F.collisions ((rest F O).erase u) := by
  rw [restrict F ((erase_subset u _).trans (rest_sub F O))]
  ext p
  rw [mem_filter, mem_filter, mem_filter]
  unfold rest
  constructor
  · rintro ⟨⟨hp, he⟩, hu⟩
    refine ⟨hp, fun x hx => mem_erase.mpr ⟨fun h => hu (h ▸ hx),
      mem_sdiff.mpr ⟨(F.mem_collisions.mp hp).1.1 hx, fun w => ?_⟩⟩⟩
    exact (notMem_empty x) (he ▸ (mem_inter.mpr ⟨hx, w⟩ : x ∈ p.2 ∩ full F O))
  rintro ⟨hp, sub⟩
  exact ⟨⟨hp, eq_empty_iff_forall_notMem.mpr fun _ hx =>
    (mem_sdiff.mp (mem_erase.mp (sub (mem_inter.mp hx).1)).2).2 (mem_inter.mp hx).2⟩,
    fun h => notMem_erase _ _ (sub h)⟩

private theorem triangle_low {x y z u : V} (hx : x ∈ full F O) (hy : y ∈ full F O)
    (hz : z ∈ full F O) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (hu : u ∈ rest F O) :
    7 ≤ surviving F O u x y + surviving F O u x z + surviving F O u y z := by
  let T : Finset V := {x, y, z}
  have st : T ⊆ full F O := by simp [T, insert_subset_iff, hx, hy, hz]
  have sz : T.card = 3 := by simp [T, xy, xz, yz]
  have su : ((rest F O).erase u).card = 4 := by rw [card_erase_of_mem hu, d.size_rest]
  have dis : Disjoint T ((rest F O).erase u) := disjoint_left.mpr fun _ h k =>
    rest_out (mem_erase.mp k).2 (st h)
  let S := T ∪ (rest F O).erase u
  have ss : S ⊆ O := union_subset (st.trans (full_sub _ _))
    ((erase_subset u _).trans (rest_sub _ _))
  have low := d.seven S ss (by unfold S; rw [card_union_of_disjoint dis, sz, su])
  have maps : Set.MapsTo (fun p : C × Finset V => p.2 ∩ full F O)
      (F.collisions S : Set (C × Finset V))
      (↑(insert (∅ : Finset V) (T.powersetCard 2)) : Set (Finset V)) := by
    intro p hp
    change p ∈ F.collisions S at hp
    have sub := (F.mem_collisions.mp hp).1.1
    have h : p.2 ∩ full F O ⊆ T := by
      intro v hv
      obtain ⟨m, f⟩ := mem_inter.mp hv
      exact (mem_union.mp (sub m)).resolve_right (fun e => rest_out (mem_erase.mp e).2 f)
    have big : p ∈ F.collisions O := by
      rw [restrict F ss] at hp
      exact (mem_filter.mp hp).1
    have le := card_le_card h
    rcases d.split_collision big with k | k | k
    · exact mem_insert.mpr (.inl (card_eq_zero.mp k))
    · exact mem_insert.mpr (.inr (mem_powersetCard.mpr ⟨h, k⟩))
    · omega
  have eq := card_eq_sum_card_fiberwise maps
  obtain ⟨a,b,c⟩ := distinct_pairs xy xz yz
  rw [show insert (∅ : Finset V) (T.powersetCard 2) = {∅, {x,y}, {x,z}, {y,z}} from
    triple_pairs x y z xy xz yz, sum_insert a, sum_insert b,
    sum_insert (by simp [c]), sum_singleton] at eq
  unfold S at eq
  rw [fiber hu st ∅ (empty_subset _), empty_fiber,
    d.rest_four _ (erase_subset u _) su, fiber hu st {x,y} (by simp [T, insert_subset_iff]),
    fiber hu st {x,z} (by simp [T, insert_subset_iff]),
    fiber hu st {y,z} (by simp [T])] at eq
  unfold S at low
  unfold surviving mixed
  omega

theorem triangle {x y z u : V} (hx : x ∈ full F O) (hy : y ∈ full F O)
    (hz : z ∈ full F O) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (hu : u ∈ rest F O) :
    7 ≤ surviving F O u x y + surviving F O u x z + surviving F O u y z ∧
    surviving F O u x y + surviving F O u x z + surviving F O u y z ≤ 8 := by
  let f (w : V) := surviving F O w x y + surviving F O w x z + surviving F O w y z
  have total : ∑ w ∈ rest F O, f w = 36 := by
    unfold f
    rw [sum_add_distrib, sum_add_distrib, d.surviving_sum hx hy xy,
      d.surviving_sum hx hz xz, d.surviving_sum hy hz yz]
  have low : (∑ _ ∈ (rest F O).erase u, (7 : ℕ)) ≤ ∑ w ∈ (rest F O).erase u, f w :=
    sum_le_sum fun _ hw => d.triangle_low hx hy hz xy xz yz (mem_erase.mp hw).2
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hu, d.size_rest] at low
  rw [← add_sum_erase _ _ hu] at total
  exact ⟨d.triangle_low hx hy hz xy xz yz hu, show f u ≤ 8 by omega⟩

end Dense
end WildFour.Factorization.Eleven
