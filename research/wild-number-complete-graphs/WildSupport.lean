import WildRootBasic

/-!
# The distinct rooted triples of a one-factorization

Use the root, support and matching multiplicities of WildRootDefs and
the three labels per pair proved in WildRootBasic (#3128). The pair
extension bijection follows its face_sum proof. Counts are unnormalised.
The 33 ordinary points at orders 33 and 34 give 528 labels.
-/

namespace WildFour.Factorization.Rooted.Design
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
  (F : Factorization V C) (z : V)

abbrev blocks := faces F z (pool z)

def through (P : Finset V) := (blocks F z).filter (P ⊆ ·)

def degree (x : V) := (through F z {x}).card

def hist (j : ℕ) := ((blocks F z).filter fun T => wt F z T = j).card

theorem size (nv : Fintype.card V = 34) : (pool z).card = 33 := by
  rw [pool, card_erase_of_mem (mem_univ _), card_univ, nv]

theorem block {T : Finset V} (ht : T ∈ blocks F z) :
    T ⊆ pool z ∧ T.card = 3 ∧ 1 ≤ wt F z T := by
  obtain ⟨h,p⟩ := mem_filter.mp ht
  exact ⟨(mem_powersetCard.mp h).1, (mem_powersetCard.mp h).2, p⟩

/-- Sum over a prescribed part of each supported triple. -/
theorem incidence (k : ℕ) (f : Finset V → Finset V → ℕ) :
    (∑ P ∈ (pool z).powersetCard k, ∑ T ∈ through F z P, f P T) =
      ∑ T ∈ blocks F z, ∑ P ∈ T.powersetCard k, f P T := by
  simp only [through, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun T ht => ?_
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext P
  simp only [mem_filter, mem_powersetCard]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (block F z ht).1,h.2⟩,h.1⟩⟩

theorem incidences (k : ℕ) (w : Finset V → ℕ) :
    (∑ P ∈ (pool z).powersetCard k, ∑ T ∈ through F z P, w T) =
      Nat.choose 3 k * ∑ T ∈ blocks F z, w T := by
  rw [incidence F z k (fun _ T => w T), mul_sum]
  refine sum_congr rfl fun T ht => ?_
  rw [sum_const_nat (fun _ _ => rfl), card_powersetCard, (block F z ht).2.1]

theorem degrees :
    (∑ x ∈ pool z, degree F z x) = 3 * (blocks F z).card := by
  simpa [powersetCard_one, degree] using incidences F z 1 (fun _ => 1)

variable [DecidableEq C]

theorem pair_labels {P : Finset V} (hp : P ∈ (pool z).powersetCard 2) :
    (∑ T ∈ through F z P, wt F z T) = 3 := by
  obtain ⟨sub, two⟩ := mem_powersetCard.mp hp
  rw [through, blocks, faces, filter_comm,
    sum_filter_of_ne (fun _ _ ne => Nat.pos_of_ne_zero ne)]
  refine Eq.trans ?_ (pair_mass F z hp)
  symm
  refine sum_bij (fun a _ => insert a P) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    obtain ⟨hin,out⟩ := mem_sdiff.mp ha
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hin sub,
      by rw [card_insert_of_notMem out,two]⟩, subset_insert ..⟩
  · intro a ha b _ eq
    exact (mem_insert.mp (eq ▸ mem_insert_self a P : a ∈ insert b P)).resolve_right
      (mem_sdiff.mp ha).2
  · intro T ht
    obtain ⟨h,pt⟩ := mem_filter.mp ht
    obtain ⟨inPool,three⟩ := mem_powersetCard.mp h
    obtain ⟨a,ha,out⟩ := exists_mem_notMem_of_card_lt_card (show P.card < T.card by omega)
    exact ⟨a,mem_sdiff.mpr ⟨inPool ha,out⟩,eq_of_subset_of_card_le (insert_subset ha pt)
      (by rw [card_insert_of_notMem out]; omega)⟩

theorem labels (nv : Fintype.card V = 34) :
    (∑ T ∈ blocks F z, wt F z T) = 528 := by
  have h := incidences F z 2 (wt F z)
  rw [sum_const_nat (fun _ hp => pair_labels F z hp), card_powersetCard, size z nv,
    show Nat.choose 33 2 = 528 by decide, show Nat.choose 3 2 = 3 by decide] at h
  omega

omit [DecidableEq C] in
/-- A point contributes twice in the sum over incident ordinary pairs. -/
theorem point_sum {x : V} (w : Finset V → ℕ) :
    (∑ P ∈ ((pool z).powersetCard 2).filter ({x} ⊆ ·), ∑ T ∈ through F z P, w T) =
      2 * ∑ T ∈ through F z {x}, w T := by
  rw [sum_filter]
  simp_rw [ite_sum_zero]
  rw [incidence F z 2 (fun P T => if {x} ⊆ P then w T else 0), through, sum_filter, mul_sum]
  refine sum_congr rfl fun T ht => ?_
  rw [← sum_filter, sum_const_nat (fun _ _ => rfl)]
  split
  next h =>
    rw [card_filter_powersetCard_subset _ _ _ h (by simp), (block F z ht).2.1, card_singleton]
    rfl
  next h =>
    have e : (T.powersetCard 2).filter ({x} ⊆ ·) = ∅ :=
      filter_eq_empty_iff.mpr fun _ hp hx => h (hx.trans (mem_powersetCard.mp hp).1)
    rw [e,card_empty,zero_mul,mul_zero]

theorem point_labels (nv : Fintype.card V = 34) {x : V} (hx : x ∈ pool z) :
    (∑ T ∈ through F z {x}, wt F z T) = 48 := by
  have h := point_sum F z (x := x) (wt F z)
  rw [sum_const_nat (fun _ hp => pair_labels F z (mem_filter.mp hp).1),
    card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr hx) (by simp),
    size z nv, card_singleton, show Nat.choose (33-1) (2-1) = 32 by decide] at h
  omega

theorem weight_bounds {S : Finset (Finset V)} (sub : S ⊆ blocks F z) :
    S.card ≤ ∑ T ∈ S, wt F z T ∧ (∑ T ∈ S, wt F z T) ≤ 3 * S.card := by
  have lo := sum_le_sum (s := S) fun T ht => (block F z (sub ht)).2.2
  have hi := sum_le_sum (s := S) fun T ht => wt_le F z (mem_filter.mp (sub ht)).1
  simpa [Nat.mul_comm] using And.intro lo hi

theorem block_bounds (nv : Fintype.card V = 34) :
    176 ≤ (blocks F z).card ∧ (blocks F z).card ≤ 528 := by
  have h := weight_bounds F z (show blocks F z ⊆ blocks F z from Subset.rfl)
  rw [labels F z nv] at h
  omega

theorem degree_bounds (nv : Fintype.card V = 34) {x : V} (hx : x ∈ pool z) :
    16 ≤ degree F z x ∧ degree F z x ≤ 48 := by
  have h := weight_bounds F z (show through F z {x} ⊆ blocks F z from filter_subset ..)
  rw [point_labels F z nv hx] at h
  unfold degree
  omega

/-- Local histogram identities, also used on the blocks through a fixed pair. -/
theorem distribution {S : Finset (Finset V)} (sub : S ⊆ blocks F z) :
    let n := fun j => (S.filter fun T => wt F z T = j).card
    S.card = n 1 + n 2 + n 3 ∧
    (∑ T ∈ S, wt F z T) = n 1 + 2 * n 2 + 3 * n 3 ∧
    (∑ T ∈ S, (wt F z T).choose 2) = n 2 + 3 * n 3 := by
  have cases (T) (ht : T ∈ S) : wt F z T = 1 ∨ wt F z T = 2 ∨ wt F z T = 3 := by
    have := (block F z (sub ht)).2.2
    have := wt_le F z (mem_filter.mp (sub ht)).1
    omega
  dsimp only
  simp only [card_filter, mul_sum, ← sum_add_distrib]
  rw [show S.card = ∑ _ ∈ S, 1 by simp]
  refine ⟨sum_congr rfl ?_, sum_congr rfl ?_, sum_congr rfl ?_⟩ <;>
    intro T ht <;> rcases cases T ht with h|h|h <;> rw [h] <;> decide

/-- Two bounds for the mean squared degree. Divide by
33 times 48 squared to get s² ≤ p ≤ 1 - 4δ/3. -/
theorem degree_moment (nv : Fintype.card V = 34) :
    (3 * (blocks F z).card)^2 ≤ 33 * ∑ x ∈ pool z, degree F z x ^ 2 ∧
    (∑ x ∈ pool z, degree F z x ^ 2) + 33 * 768 ≤ 192 * (blocks F z).card := by
  constructor
  · have h := sum_mul_sq_le_sq_mul_sq (pool z) (fun _ => 1) (degree F z)
    simpa [size z nv, degrees F z] using h
  have h := sum_le_sum (s := pool z) (f := fun x => degree F z x ^ 2 + 768)
      (g := fun x => 64 * degree F z x) fun x hx => by
    obtain ⟨lo,hi⟩ := degree_bounds F z nv hx
    nlinarith
  rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), size z nv,
    ← mul_sum, degrees F z] at h
  omega

end WildFour.Factorization.Rooted.Design
