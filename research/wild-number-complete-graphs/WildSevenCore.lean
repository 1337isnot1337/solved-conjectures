import WildSevenCoreSplit

/-!
# Forcing a six-set of weight three inside a ten-set

We use two lower bounds as hypotheses. In the equality configuration
from the ten-set average, swap an ordinary vertex for an exterior one.
Every removed spoke loses at least one collision, while the six new
spokes contribute at most two collisions in total.
-/

namespace WildFour.Factorization
open Finset Eleven Seven

variable {V C : Type*} [DecidableEq V] [Fintype C] {F : Factorization V C}
  {O A T : Finset V}

/-- An insertion contributes half the internal endpoint count of each
spoke colour, since a pair of spokes cannot repeat a colour. -/
private theorem insertion (F : Factorization V C) {x : V} (out : x ∉ T) :
    2 * (F.collisions (insert x T)).card = 2 * (F.collisions T).card +
      ∑ y ∈ T, (F.ends T (F.colour x y)).card := by
  have cost (c : C) : (F.ends (insert x T) c).card * ((F.ends (insert x T) c).card - 2) =
      (F.ends T c).card * ((F.ends T c).card - 2) +
        4 * (if F.mate c x ∈ T then (F.ends T c).card else 0) := by
    rw [F.insert_count out]
    split
    · have eq := F.endpoints_even T c
      by_cases zero : (F.ends T c).card = 0
      · simp [zero]
      have sub : (F.ends T c).card - 2 + 2 = (F.ends T c).card := by omega
      rw [Nat.add_sub_cancel]
      nlinarith
    simp
  have all := sum_congr (s₁ := univ) rfl (fun c _ => cost c)
  have sum : (∑ c ∈ hit F T x, (F.ends T c).card) =
      ∑ y ∈ T, (F.ends T (F.colour x y)).card := by
    refine sum_bij (fun c _ => F.mate c x) (fun _ h => mem_hit.mp h)
      (fun _ _ _ _ eq => F.colour_mate_inj x eq) ?_ (fun c _ => by rw [F.mate_colour])
    intro y hy
    have h := (F.edge (F.colour x y) x y (fun e => out (e.symm ▸ hy))).mp rfl
    exact ⟨_, mem_hit.mpr (h.symm ▸ hy), h⟩
  unfold hit at sum
  rw [sum_add_distrib, ← F.collision_mass, ← F.collision_mass, ← mul_sum, ← sum_filter, sum] at all
  omega

omit [Fintype C] in
private theorem ends_mono (F : Factorization V C) (sub : A ⊆ O) (c : C) :
    F.ends A c ⊆ F.ends O c := by
  intro y hy
  obtain ⟨h,m⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨sub h, sub m⟩

namespace Seven.Half

variable [DecidableEq C] (s : Half F O A)
include s

private theorem removal {a u v : V} (ha : a ∈ A) (hu : u ∈ O \ A) (hv : v ∈ O \ A)
    (ne : u ≠ v) (eq : T = A.erase a ∪ {u,v}) (out : a ∉ T)
    (y : V) (hy : y ∈ T) : 2 ≤ (F.ends T (F.colour a y)).card := by
  let c := F.colour a y
  have ay : F.mate c a = y := (F.edge c a y (fun h => out (h.symm ▸ hy))).mp rfl
  have inside : ∀ x ∈ A, x ≠ a → x ∈ T := fun x hx h => by
    rw [eq]
    exact mem_union_left _ (mem_erase.mpr ⟨h, hx⟩)
  by_cases freq : c ∈ colours F O 10
  · have valid : u ∈ T ∧ v ∈ T := by simp [eq]
    have h : (F.ends T c).Nonempty := by
      by_cases ua : F.mate c u = a
      · have va : F.mate c v ≠ a := fun e => ne (F.mate_inj c (ua.trans e.symm))
        exact ⟨v, mem_filter.mpr ⟨valid.2, inside _ (s.mate_across freq hv) va⟩⟩
      exact ⟨u, mem_filter.mpr ⟨valid.1, inside _ (s.mate_across freq hu) ua⟩⟩
    have := card_pos.mpr h
    have := F.endpoints_even T c
    change 2 ≤ (F.ends T c).card
    omega
  have yt : y ∈ O := by
    rw [eq] at hy
    rcases mem_union.mp hy with h | h
    · exact s.sub (mem_of_mem_erase h)
    rcases mem_insert.mp h with rfl | h
    · exact (mem_sdiff.mp hu).1
    exact (mem_singleton.mp h).symm ▸ (mem_sdiff.mp hv).1
  have localC : c ∈ localColours F O A := mem_biUnion.mpr
    ⟨a,ha,mem_sdiff.mpr ⟨mem_hit.mpr (ay.symm ▸ yt),freq⟩⟩
  have sub : F.ends O c ⊆ F.ends (insert a T) c := by
    have incl (x : V) (hx : x ∈ F.ends O c) : x ∈ insert a T :=
      mem_insert.mpr (or_iff_not_imp_left.mpr (inside x ((s.endpoints localC).2 hx)))
    intro x hx
    refine mem_filter.mpr ⟨incl x hx, incl _ ?_⟩
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2, by rw [F.invol]; exact (mem_filter.mp hx).1⟩
  have le := card_le_card sub
  rw [s.rare freq, F.insert_count out, ay, ite_eq_left hy] at le
  change 2 ≤ (F.ends T c).card
  omega

/-- A new spoke into the first part uses a colour of the opposite
part. The only such internal edge is uv, whose colour was reserved for ea. -/
private theorem new_zero {e a u v : V} (he : e ∉ O) (ha : a ∈ A)
    (free : ∀ x ∈ A, F.colour e x ∉ localColours F O A)
    (ne : u ≠ v) (edge : F.colour u v = F.colour e a)
    (eq : T = A.erase a ∪ {u,v}) (sub : T ⊆ O) (x : V) (hx : x ∈ A.erase a) :
    (F.ends T (F.colour e x)).card = 0 := by
  obtain ⟨xa, inA⟩ := mem_erase.mp hx
  let c := F.colour e x
  have off : F.colour u v ≠ c := by
    rw [edge]
    intro h
    exact xa (F.colour_inj (x := e) (fun h => he (h.symm ▸ s.sub inA))
      (fun h => he (h.symm ▸ s.sub ha)) h.symm)
  have pair (y : V) (hy : y ∈ F.ends T c) : y = u ∨ y = v := by
    have outside := (mem_sdiff.mp (s.other_ends inA he free (ends_mono F sub c hy))).2
    have yt := (mem_filter.mp hy).1
    rw [eq] at yt
    have h := (mem_union.mp yt).resolve_left (fun h => outside (mem_of_mem_erase h))
    simpa only [mem_insert, mem_singleton] using h
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hh : F.mate c y ∈ F.ends T c :=
    mem_filter.mpr ⟨(mem_filter.mp hy).2, by rw [F.invol]; exact (mem_filter.mp hy).1⟩
  have h := pair _ hh
  have colour := F.mate_colour c y
  rcases pair _ hy with rfl | rfl
  · rw [h.resolve_left (F.ne c _)] at colour
    exact off colour
  rw [h.resolve_right (F.ne c _), F.symm] at colour
  exact off colour

private theorem swap_bound {a e u v : V} (ha : a ∈ A) (he : e ∉ O)
    (free : ∀ x ∈ A, F.colour e x ∉ localColours F O A)
    (hu : u ∈ O \ A) (hv : v ∈ O \ A) (ne : u ≠ v)
    (edge : F.colour u v = F.colour e a)
    (mu : F.mate (F.colour e u) a ∈ O) (mv : F.mate (F.colour e v) a ∈ O) :
    ∃ T ⊆ O, T.card = 6 ∧ (F.collisions (insert e T)).card ≤ 6 := by
  let T := A.erase a ∪ {u,v}
  have dis : Disjoint (A.erase a) {u,v} := by
    apply disjoint_left.mpr
    intro x hx h
    have xa := mem_of_mem_erase hx
    rcases mem_insert.mp h with rfl | h
    · exact (mem_sdiff.mp hu).2 xa
    exact (mem_sdiff.mp hv).2 (mem_singleton.mp h ▸ xa)
  have size : T.card = 6 := by
    unfold T
    rw [card_union_of_disjoint dis, card_erase_of_mem ha, s.size, card_pair ne]
  have sub : T ⊆ O := union_subset ((erase_subset _ _).trans s.sub)
    (by simp [insert_subset_iff, (mem_sdiff.mp hu).1, (mem_sdiff.mp hv).1])
  have out : a ∉ T := by
    have au : a ≠ u := fun h => (mem_sdiff.mp hu).2 (h ▸ ha)
    have av : a ≠ v := fun h => (mem_sdiff.mp hv).2 (h ▸ ha)
    simp [T, au, av]
  have no : e ∉ T := fun h => he (sub h)
  have base := insertion F out
  rw [s.tight.seven _ (insert_subset (s.sub ha) sub)
    (by rw [card_insert_of_notMem out, size])] at base
  have cost := sum_le_sum (s.removal (T := T) ha hu hv ne rfl out)
  rw [sum_const, nsmul_eq_mul, size] at cost
  have gain (y : V) (hy : y ∈ O) (m : F.mate (F.colour e y) a ∈ O) :
      (F.ends T (F.colour e y)).card ≤ 2 := by
    have le := card_le_card (ends_mono F (show T ⊆ O.erase a from
      fun x hx => mem_erase.mpr ⟨fun h => out (h ▸ hx),sub hx⟩) (F.colour e y))
    have count := erase_ends F (s.sub ha) (F.colour e y)
    rw [s.rare (s.outside_rare he hy), ite_eq_left m] at count
    omega
  have ug := gain u (mem_sdiff.mp hu).1 mu
  have vg := gain v (mem_sdiff.mp hv).1 mv
  have zero := sum_eq_zero (s.new_zero (T := T) he ha free ne edge rfl sub)
  have added := insertion F no
  rw [sum_union dis, zero, sum_pair ne] at added
  exact ⟨T,sub,size,by omega⟩

end Seven.Half

variable [Fintype V] [DecidableEq C]

/-- Every ten-set has a six-subset of weight at most three, or contains
a six-subset which extends outside the ten-set to weight at most six. -/
theorem ten_alternatives (F : Factorization V C) (nv : Fintype.card V = 16)
    (nc : Fintype.card C = 15) {O : Finset V} (size : O.card = 10) :
    (∃ T ⊆ O, T.card = 6 ∧ (F.collisions T).card ≤ 3) ∨
    ∃ T ⊆ O, T.card = 6 ∧ ∃ e ∉ O, (F.collisions (insert e T)).card ≤ 6 := by
  apply or_iff_not_imp_left.mpr
  intro no
  have six (T : Finset V) (sub : T ⊆ O) (sz : T.card = 6) : 4 ≤ (F.collisions T).card :=
    Nat.lt_of_not_ge fun le => no ⟨T, sub, sz, le⟩
  obtain ⟨A, s⟩ := (tight_of_four nv nc size six).half
  obtain ⟨e, he, free⟩ := s.outside nv
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by rw [s.size]; decide)
  obtain ⟨u, hu, v, hv, ne, edge, mu, mv⟩ := s.opposite_edge ha he free
  obtain ⟨T, sub, sz, bound⟩ := s.swap_bound ha he free hu hv ne edge mu mv
  exact ⟨T, sub, sz, e, he, bound⟩

/-- With the two lower bounds from the one-exception reduction, the
ordinary six-set bound is attained. -/
theorem three_of_ten (F : Factorization V C) (nv : Fintype.card V = 16)
    (nc : Fintype.card C = 15) {O : Finset V} (size : O.card = 10)
    (six : ∀ S ⊆ O, S.card = 6 → 3 ≤ (F.collisions S).card)
    (one : ∀ S ⊆ O, S.card = 6 → ∀ x ∉ O, 7 ≤ (F.collisions (insert x S)).card) :
    ∃ S ⊆ O, S.card = 6 ∧ (F.collisions S).card = 3 := by
  rcases F.ten_alternatives nv nc size with ⟨T, sub, sz, low⟩ | ⟨T, sub, sz, e, he, low⟩
  · exact ⟨T, sub, sz, low.antisymm (six T sub sz)⟩
  have := one T sub sz e he
  omega

end WildFour.Factorization
