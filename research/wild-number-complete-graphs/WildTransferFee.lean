import WildTransferDefs

/-! # Contributions from rooted rainbow five-sets and the nested case

Each contributing five-set omits one ordinary point on every old
double. In row 5 the ordinary double covers all three ordinary points
of the rooted double. Both persist in each triple-free extension,
while every new double uses the added point.
-/

namespace WildFour.Factorization.Rooted.Transfer
open Finset WildExtensions

variable {V C : Type*} [DecidableEq V] [Fintype C]
  {F : Factorization V C} {z x : V} {U : Finset V}
  {d : ℕ} {r : Row} {f : ℕ → V} {a b : C}

private def hits (d : ℕ) (r : Row) : Finset ℕ :=
  vertices.toFinset.filter fun i => i ≠ 1 ∧
    (1 ≤ d → i ∈ bits (r.first.1 ||| r.first.2)) ∧
    (2 ≤ d → i ∈ bits (r.second.1 ||| r.second.2))

def upper (d : ℕ) (r : Row) : ℕ := (3 - d) * (hits d r).card

private theorem old_bits (std : Standard d r) :
    64 ∉ bits (r.first.1 ||| r.first.2) ∧ 64 ∉ bits (r.second.1 ||| r.second.2) := by
  rcases std with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨_, h⟩
  · decide
  · decide
  · decide
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem from_decode (m : Model F z U d r f a b) {i e : ℕ}
    (hi : i ∈ vertices.toFinset) (out : 64 ∉ bits e)
    (h : f i ∈ decode f e) : i ∈ bits e := by
  obtain ⟨j,hj,eq⟩ := mem_image.mp h
  have hj' : j ∈ vertices.toFinset := by
    have mem := (mem_filter.mp hj).1
    rw [List.toFinset_cons, mem_insert] at mem
    exact mem.resolve_left (fun h => out (h ▸ hj))
  exact m.inj hj' hi eq ▸ hj

omit [Fintype C] in
private theorem one_or_none [Fintype V] {W : Finset V}
    (rain : W ∈ F.rainbowFives univ) (c : C) :
    (F.ends W c).card = 0 ∨ (F.ends W c).card = 2 := by
  classical
  rw [rainbowFives, mem_filter] at rain
  exact rain.2 c

private theorem on_double [Fintype V] {W : Finset V}
    (rain : W ∈ F.rainbowFives univ) (out : x ∉ W)
    (eq : insert x W = U) {c : C} (hc : c ∈ F.doubles U) : x ∈ F.ends U c := by
  have old := one_or_none rain c
  have four := (mem_filter.mp hc).2
  rw [← eq, F.insert_count out] at four
  have inside : F.mate c x ∈ W := by
    by_contra miss
    rw [ite_eq_right miss] at four
    omega
  rw [← eq]
  exact mem_filter.mpr ⟨mem_insert_self .., mem_insert_of_mem inside⟩

theorem surplus_le [Fintype V] (m : Model F z U d r f a b) (size : U.card = 6) :
    surplus F z U ≤ upper d r := by
  classical
  let R := (U.powersetCard 5).filter fun W => W ∈ F.rainbowFives univ ∧ z ∈ W
  have sub : R ⊆ (hits d r).image (fun i => U.erase (f i)) := by
    intro W hW
    obtain ⟨inside, rain, root⟩ := mem_filter.mp hW
    obtain ⟨sub,five⟩ := mem_powersetCard.mp inside
    obtain ⟨y,hy,out⟩ := exists_mem_notMem_of_card_lt_card (show W.card < U.card by omega)
    have eq : insert y W = U := eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hy,sub⟩) (by rw [card_insert_of_notMem out]; omega)
    rw [← m.image] at hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, ?_, ?_, ?_⟩, ?_⟩
    · rintro rfl
      exact out (m.root.symm ▸ root)
    · intro hd
      apply from_decode m hi (old_bits m.standard).1
      rw [← m.fst hd]
      exact on_double rain out eq ((m.old a).mpr (.inl ⟨hd,rfl⟩))
    · intro hd
      apply from_decode m hi (old_bits m.standard).2
      rw [← m.snd hd]
      exact on_double rain out eq ((m.old b).mpr (.inr ⟨hd,rfl⟩))
    · rw [← eq, erase_insert out]
  unfold surplus upper
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, m.size, mul_comm]
  exact Nat.mul_le_mul_left _ ((card_le_card sub).trans card_image_le)

theorem fee_two (h : (F.doubles U).card ≤ 2) (out : x ∉ U) :
    2 ≤ fee F z (insert x U) x := by
  rw [fee, erase_insert out, ite_eq_left h]
  split <;> decide

private theorem persists (nt : F.NoTriple (insert x U))
    {c : C} (hc : c ∈ F.doubles U) : F.ends (insert x U) c = F.ends U c := by
  symm
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨m,n⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_insert_of_mem m, mem_insert_of_mem n⟩
  rw [(mem_filter.mp hc).2]
  have := nt c
  omega

private theorem survives (out : x ∉ U) (ne : x ≠ z)
    (nt : F.NoTriple (insert x U)) (c : C) :
    (c ∈ F.doubles (insert x U) ∧ x ∈ omittedBy F z (insert x U) c) ↔
      c ∈ F.doubles U := by
  constructor
  · rintro ⟨hd,miss⟩
    have away : F.mate c x ∉ U :=
      fun h => (mem_sdiff.mp miss).2
        (mem_filter.mpr ⟨mem_insert_self .., mem_insert_of_mem h⟩)
    have four := (mem_filter.mp hd).2
    rw [F.insert_count out, ite_eq_right away, Nat.add_zero] at four
    exact mem_filter.mpr ⟨mem_univ _, four⟩
  intro hc
  have eq := persists nt hc
  exact ⟨mem_filter.mpr ⟨mem_univ _, by rw [eq, (mem_filter.mp hc).2]⟩,
    mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,mem_insert_self ..⟩, by
      rw [eq]
      exact fun h => out (mem_filter.mp h).1⟩⟩

private theorem row5_ends (m : Model F z U 2 row5 f a b)
    (nt : F.NoTriple (insert x U)) :
    z ∈ F.ends (insert x U) a ∧ z ∉ F.ends (insert x U) b ∧
    (F.ends (insert x U) a).erase z ⊆ F.ends (insert x U) b := by
  have ha : a ∈ F.doubles U := (m.old a).mpr (.inl ⟨by decide,rfl⟩)
  have hb : b ∈ F.doubles U := (m.old b).mpr (.inr ⟨by decide,rfl⟩)
  rw [persists nt ha, persists nt hb, m.fst (by decide), m.snd le_rfl, ← m.root]
  change f 1 ∈ decode f 15 ∧ f 1 ∉ decode f 30 ∧ (decode f 15).erase (f 1) ⊆ decode f 30
  refine ⟨mem_image.mpr ⟨1,by decide,rfl⟩, ?_, ?_⟩
  · intro h
    exact (show 1 ∉ bits 30 by decide) (from_decode m (by decide) (by decide) h)
  intro y hy
  obtain ⟨ne,mem⟩ := mem_erase.mp hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
  have h : i ∈ (bits 15).erase 1 := mem_erase.mpr ⟨fun eq => ne (congrArg f eq), hi⟩
  exact mem_image.mpr ⟨i, (show (bits 15).erase 1 ⊆ bits 30 by decide) h, rfl⟩

/-- The exceptional row satisfies the actual nesting condition on every
triple-free extension. -/
theorem fee_three (m : Model F z U 2 row5 f a b) (out : x ∉ U)
    (nt : F.NoTriple (insert x U)) : 3 ≤ fee F z (insert x U) x := by
  classical
  have root : z ∈ U := m.image ▸ mem_image.mpr ⟨1, by decide, m.root⟩
  have ne : x ≠ z := fun e => out (e.symm ▸ root)
  obtain ⟨ha, hb, sub⟩ := row5_ends m nt
  have old (c : C) :
      (c ∈ F.doubles (insert x U) ∧ x ∈ omittedBy F z (insert x U) c) ↔
        c = a ∨ c = b := by
    rw [survives out ne nt, m.old]
    simp
  have left (c : C) :
      (c ∈ rootedD F z (insert x U) ∧ x ∈ omittedBy F z (insert x U) c) ↔ c = a := by
    rw [rootedD, mem_filter, and_right_comm, old]
    constructor
    · rintro ⟨h | rfl, hit⟩
      · exact h
      exact (hb hit).elim
    · rintro rfl
      exact ⟨Or.inl rfl, ha⟩
  have right (c : C) :
      (c ∈ ordinaryD F z (insert x U) ∧ x ∈ omittedBy F z (insert x U) c) ↔ c = b := by
    rw [ordinaryD, mem_filter, and_right_comm, old]
    constructor
    · rintro ⟨rfl | h, away⟩
      · exact (away ha).elim
      exact h
    · rintro rfl
      exact ⟨Or.inr rfl, hb⟩
  have nest : Nested F z (insert x U) x := by
    refine ⟨card_eq_one.mpr ⟨a, ?_⟩, card_eq_one.mpr ⟨b, ?_⟩, ?_⟩
    · ext c
      rw [mem_filter, left, mem_singleton]
    · ext c
      rw [mem_filter, right, mem_singleton]
    intro c hc mc e he me
    rw [(left c).mp ⟨hc,mc⟩, (right e).mp ⟨he,me⟩]
    intro y hy
    obtain ⟨inside, away⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨inside, fun hit =>
      away (sub (mem_erase.mpr ⟨(mem_erase.mp inside).1,hit⟩))⟩
  rw [fee, erase_insert out, ite_eq_left m.size.le, ite_eq_left nest]

end WildFour.Factorization.Rooted.Transfer
