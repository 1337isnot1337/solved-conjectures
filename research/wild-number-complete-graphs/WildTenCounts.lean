import WildTenDefs

/-!
# Seven ordinary vertices of maximum weight

An internal colour pairs at most six vertices and contributes at most
one collision per matching edge. Equality forces three matching edges
in each of the seven colours used. Each of these colours then crosses
the cut once, leaving at least two exterior vertices with no such spoke.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] (F : Factorization V C)
  {O : Finset V}

/-- Equality in the weight bound forces all used colours to be tripled. -/
theorem ten_full (size : O.card = 7) (weight : 21 ≤ (F.collisions O).card) :
    F.TenFull O := by
  let n (c : C) := (F.ends O c).card
  have cases (c : C) : n c = 0 ∨ n c = 2 ∨ n c = 4 ∨ n c = 6 := by
    have : n c % 2 = 0 := F.endpoints_even O c
    have : n c ≤ O.card := card_filter_le _ _
    omega
  have low (c : C) (_ : c ∈ univ) : n c * (n c - 2) ≤ 4 * n c := by
    rcases cases c with h | h | h | h <;> rw [h] <;> decide
  have eq : ∑ c, n c * (n c - 2) = ∑ c, 4 * n c := by
    refine le_antisymm (sum_le_sum low) ?_
    unfold n
    rw [← F.collision_mass, ← mul_sum, F.mass, size]
    omega
  intro c
  have same := (sum_eq_sum_iff_of_le low).mp eq c (mem_univ _)
  change n c = 0 ∨ n c = 6
  rcases cases c with h | h | h | h <;> rw [h] at same ⊢ <;> omega

/-- The 42 endpoints give seven colours with six endpoints each. -/
theorem ten_triples (size : O.card = 7) (full : F.TenFull O) : (F.triples O).card = 7 := by
  have eq (c : C) (_ : c ∈ univ) :
      (F.ends O c).card = 6 * (if (F.ends O c).card = 6 then 1 else 0) := by
    rcases full c with h | h <;> rw [h] <;> decide
  have total := sum_congr rfl eq
  rw [F.mass, size, ← mul_sum, ← card_filter] at total
  unfold triples
  omega

/-- The other eight colours have no edge in O. -/
theorem ten_missing (nc : Fintype.card C = 15) (size : O.card = 7) (full : F.TenFull O) :
    (F.missing O).card = 8 := by
  have no : (F.doubles O).card = 0 := by
    rw [card_eq_zero, doubles, filter_eq_empty_iff]
    intro c _
    have := full c
    omega
  have count := (F.seven_counts nc size).1
  rw [no, F.ten_triples size full] at count
  omega

/-- Internal colours also appearing on a spoke of e. -/
def tenRow (O : Finset V) (e : V) : Finset C :=
  (F.triples O).filter fun c => F.mate c e ∈ O

theorem ten_row_empty (full : F.TenFull O) {e : V} (he : e ∉ O) :
    (F.tenRow O e).card = 0 ↔ F.TenEmpty O e := by
  rw [card_eq_zero, tenRow, filter_eq_empty_iff]
  constructor
  · intro no
    refine ⟨he, ?_⟩
    intro x hx
    apply (full (F.colour e x)).resolve_right
    intro h
    apply no (mem_filter.mpr ⟨mem_univ _, h⟩)
    rwa [(F.edge _ _ _ (show e ≠ x from fun eq => he (eq.symm ▸ hx))).mp rfl]
  intro empty c hc crossed
  have hz := empty.2 _ crossed
  rw [F.mate_colour, (mem_filter.mp hc).2] at hz
  omega

/-- Conversely, seven tripled colours give twenty-one collisions. -/
theorem ten_weight (size : O.card = 7) (full : F.TenFull O) :
    (F.collisions O).card = 21 := by
  have eq (c : C) (_ : c ∈ univ) :
      (F.ends O c).card * ((F.ends O c).card - 2) = 4 * (F.ends O c).card := by
    rcases full c with h | h <;> rw [h]
  have total := sum_congr rfl eq
  rw [← F.collision_mass, ← mul_sum, F.mass, size] at total
  omega

variable {e f : V}

/-- Each ordinary vertex supplies one distinct spoke colour. -/
theorem ten_spoke_count (hf : f ∉ O) :
    (univ.filter fun c => F.mate c f ∈ O).card = O.card := by
  refine card_bij (fun c _ => F.mate c f) (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ eq => F.colour_mate_inj f eq) ?_
  intro x hx
  have h := (F.edge (F.colour f x) f x (fun eq => hf (eq.symm ▸ hx))).mp rfl
  exact ⟨F.colour f x, mem_filter.mpr ⟨mem_univ _, h.symm ▸ hx⟩, h⟩

/-- A spoke in an internal colour contributes three new collisions. -/
theorem ten_weight_one (size : O.card = 7) (full : F.TenFull O) (hf : f ∉ O) :
    (F.collisions (insert f O)).card = 21 + 3 * (F.tenRow O f).card := by
  have eq (c : C) (_ : c ∈ univ) :
      (F.ends (insert f O) c).card * ((F.ends (insert f O) c).card - 2) =
        (F.ends O c).card * ((F.ends O c).card - 2) +
          24 * (if (F.ends O c).card = 6 ∧ F.mate c f ∈ O then 1 else 0) := by
    rw [F.insert_count hf]
    rcases full c with h | h <;> by_cases hit : F.mate c f ∈ O <;> simp [h, hit]
  have total := sum_congr rfl eq
  rw [← F.collision_mass, sum_add_distrib, ← F.collision_mass, F.ten_weight size full,
    ← mul_sum, ← card_filter] at total
  rw [tenRow, triples, filter_filter]
  omega

/-- If ef has a missing colour, it completes the seven spokes of an
empty row to exactly the eight missing colours. -/
theorem ten_completed (nc : Fintype.card C = 15) (size : O.card = 7) (full : F.TenFull O)
    (he : F.TenEmpty O e) (hf : f ∉ O) (ne : e ≠ f) (zero : (F.ends O (F.colour e f)).card = 0)
    (c : C) : F.mate c e ∈ insert f O ↔ (F.ends O c).card = 0 := by
  have out : e ∉ insert f O := by simp [ne, he.1]
  have eq : (univ.filter fun d => F.mate d e ∈ insert f O) = F.missing O := by
    apply eq_of_subset_of_card_le
    · intro d hd
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_insert.mp (mem_filter.mp hd).2 with edge | spoke
      · rwa [← (F.edge d e f ne).mpr edge]
      have h := he.2 _ spoke
      rwa [F.mate_colour] at h
    rw [F.ten_spoke_count out, card_insert_of_notMem hf, size, F.ten_missing nc size full]
  simpa only [missing, mem_filter, mem_univ, true_and] using Finset.ext_iff.mp eq c

/-- When the join completes the empty row, each spoke of f contributes
one collision in a missing colour or three in an internal colour. -/
theorem ten_weight_two (nc : Fintype.card C = 15) (size : O.card = 7) (full : F.TenFull O)
    (he : F.TenEmpty O e) (hf : f ∉ O) (ne : e ≠ f) (zero : (F.ends O (F.colour e f)).card = 0) :
    (F.collisions (insert e (insert f O))).card = 28 + 2 * (F.tenRow O f).card := by
  have out : e ∉ insert f O := by simp [ne, he.1]
  have eq (c : C) (_ : c ∈ univ) :
      (F.ends (insert e (insert f O)) c).card * ((F.ends (insert e (insert f O)) c).card - 2) =
        (F.ends O c).card * ((F.ends O c).card - 2) +
          16 * (if (F.ends O c).card = 6 ∧ F.mate c f ∈ O then 1 else 0) +
          8 * (if F.mate c f ∈ O then 1 else 0) := by
    rw [F.insert_count out, F.insert_count hf]
    have complete := F.ten_completed nc size full he hf ne zero c
    rcases full c with h | h <;> by_cases hit : F.mate c f ∈ O <;> simp [complete, h, hit]
  have total := sum_congr rfl eq
  rw [← F.collision_mass, sum_add_distrib, sum_add_distrib, ← F.collision_mass,
    F.ten_weight size full, ← mul_sum, ← mul_sum, ← card_filter, ← card_filter,
    F.ten_spoke_count hf, size] at total
  rw [tenRow, triples, filter_filter]
  omega

variable [Fintype V]

/-- A tripled colour has a unique crossing edge. -/
theorem ten_row_sum (size : O.card = 7) (full : F.TenFull O) :
    ∑ e ∈ Oᶜ, (F.tenRow O e).card = 7 := by
  unfold tenRow
  simp_rw [card_filter]
  rw [sum_comm]
  have eq (c : C) (hc : c ∈ F.triples O) : (Oᶜ.filter fun e => F.mate c e ∈ O).card = 1 := by
    have h := F.cross O c
    rw [(mem_filter.mp hc).2, size] at h
    omega
  simp_rw [← card_filter]
  rw [sum_const_nat eq, F.ten_triples size full]

/-- Seven incidences among nine exterior vertices leave at least two empty rows. -/
theorem ten_empty_pair (nv : Fintype.card V = 16) (size : O.card = 7) (full : F.TenFull O) :
    ∃ e f, e ≠ f ∧ F.TenEmpty O e ∧ F.TenEmpty O f := by
  let R := Oᶜ.filter fun e => (F.tenRow O e).card = 0
  have high (e : V) (_ : e ∈ Oᶜ) :
      (if (F.tenRow O e).card = 0 then 1 else 0) + (F.tenRow O e).card ≥ 1 := by
    split <;> omega
  have many := sum_le_sum high
  rw [sum_add_distrib, ← card_filter, F.ten_row_sum size full, sum_const, nsmul_eq_mul,
    card_compl, nv, size] at many
  obtain ⟨e, he, f, hf, ne⟩ := one_lt_card.mp (show 1 < R.card by unfold R; omega)
  have good (x : V) (hx : x ∈ R) : F.TenEmpty O x :=
    (F.ten_row_empty full (mem_compl.mp (mem_filter.mp hx).1)).mp (mem_filter.mp hx).2
  exact ⟨e, f, ne, good e he, good f hf⟩

/-- The two marked rows use the entire excess above seven. Their common
entry is at most eight, forcing some excess into a third row by symmetry. -/
theorem marked_sum {V : Type*} [DecidableEq V] {O : Finset V} {i j : V}
    (w : V → V → ℕ) (size : O.card = 7) (sym : ∀ x y, w x y = w y x)
    (low : ∀ x ∈ O, ∀ y ∈ O.erase x, 7 ≤ w x y)
    (total : (∑ x ∈ O, ∑ y ∈ O.erase x, w x y) = 298)
    (hi : i ∈ O) (hj : j ∈ O.erase i) (ri : 44 ≤ ∑ y ∈ O.erase i, w i y)
    (rj : 44 ≤ ∑ y ∈ O.erase j, w j y) (pair : w i j ≤ 8) : False := by
  let row (x : V) := ∑ y ∈ O.erase x, w x y
  have other (x : V) (hx : x ∈ (O.erase i).erase j) : 35 + w i x ≤ row x := by
    obtain ⟨xi, xo⟩ := mem_erase.mp (mem_erase.mp hx).2
    have ix := mem_erase.mpr ⟨xi.symm, hi⟩
    have bound := sum_le_sum (s := (O.erase x).erase i)
      (fun y hy => low x xo y (mem_erase.mp hy).2)
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem ix, card_erase_of_mem xo, size] at bound
    unfold row
    rw [← sum_erase_add _ _ ix, sym i x]
    exact Nat.add_le_add_right bound _
  have rest := sum_le_sum other
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_erase_of_mem hj,
    card_erase_of_mem hi, size] at rest
  change (∑ x ∈ O, row x) = 298 at total
  rw [← sum_erase_add _ _ hi, ← sum_erase_add _ _ hj] at total
  have split := sum_erase_add _ (w i) hj
  change 44 ≤ row i at ri
  change 44 ≤ row j at rj
  change _ + _ = row i at split
  omega

end WildFour.Factorization
