import GrekosShortDefs

/-! Counting independent copies of a short tuple and excluding collisions. -/
namespace GrekosScalar
open Finset

variable {H : Type*} [DecidableEq H] {m n b k J : ℕ}

/-- A diagonal pair records a forbidden mark. A pair of different positions
records equal marks. Changing the first coordinate freely gives an injection
from the bad tuples for this pair times the side into the whole array. -/
private theorem prune (hn : 0 < n) (room : 2*m^2*J ≤ n)
    (x : Fin m → Fin n → H) (inj : ∀ i, Function.Injective (x i)) (c : H)
    (U : Finset (Fin m → Fin n)) (dense : Fintype.card (Fin m → Fin n) ≤ J*U.card) :
    ∃ V ⊆ U, Fintype.card (Fin m → Fin n) ≤ 2*J*V.card ∧
      ∀ t ∈ V, Function.Injective (fun i => x i (t i)) ∧ ∀ i, x i (t i) ≠ c := by
  let bad (p : Fin m × Fin m) := univ.filter fun t : Fin m → Fin n =>
    x p.1 (t p.1) = if p.2 = p.1 then c else x p.2 (t p.2)
  have each (p : Fin m × Fin m) : (bad p).card*n ≤ Fintype.card (Fin m → Fin n) := by
    suffices h : ((bad p) ×ˢ (univ : Finset (Fin n))).card ≤ (univ : Finset (Fin m → Fin n)).card by
      simpa using h
    refine card_le_card_of_injOn (fun q => Function.update q.1 p.1 q.2)
      (fun _ _ => mem_univ _) ?_
    rintro ⟨s,a⟩ hs ⟨t,d⟩ ht eq
    change Function.update s p.1 a = Function.update t p.1 d at eq
    have rest (j) (hj : j ≠ p.1) : s j = t j := by
      simpa only [Function.update_of_ne hj] using congrFun eq j
    refine Prod.ext (funext fun j => ?_) (by simpa using congrFun eq p.1)
    by_cases hj : j = p.1
    · subst j
      apply inj
      rw [(mem_filter.mp (mem_product.mp hs).1).2, (mem_filter.mp (mem_product.mp ht).1).2]
      split
      · rfl
      · rename_i ne
        exact congrArg (x p.2) (rest _ ne)
    exact rest j hj
  let B := univ.biUnion bad
  have bound : B.card*n ≤ m^2*Fintype.card (Fin m → Fin n) := by
    refine (Nat.mul_le_mul_right n card_biUnion_le).trans ?_
    rw [sum_mul]
    simpa [sq] using sum_le_sum (s := univ) (fun p _ => each p)
  have loss : 2*J*B.card ≤ Fintype.card (Fin m → Fin n) := by
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      _ = 2*J*(B.card*n) := mul_assoc _ _ _
      _ ≤ 2*J*(m^2*Fintype.card (Fin m → Fin n)) := Nat.mul_le_mul_left _ bound
      _ = Fintype.card (Fin m → Fin n)*(2*m^2*J) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ room
  refine ⟨U \ B, sdiff_subset, ?_, ?_⟩
  · have le := dense.trans (Nat.mul_le_mul_left J
      (card_le_card_sdiff_add_card (s := U) (t := B)))
    rw [mul_add] at le
    rw [mul_assoc 2] at loss ⊢
    omega
  intro t ht
  have safe (i j : Fin m) : x i (t i) ≠ if j = i then c else x j (t j) :=
    fun eq => (mem_sdiff.mp ht).2 (mem_biUnion.mpr
      ⟨(i,j), mem_univ _, mem_filter.mpr ⟨mem_univ _, eq⟩⟩)
  refine ⟨fun i j eq => ?_, fun i => by simpa using safe i i⟩
  by_contra ne
  exact safe i j (by rw [ite_eq_right (Ne.symm ne)]; exact eq)

/-- Independent choices of b short tuples and the remaining entries
give distinct full tuples, even if the side maps are repeated. -/
private theorem repeat_count (bk : b*k ≤ m)
    (e : (Fin b × Fin k) ⊕ Fin (m-b*k) ≃ Fin m) (S : Finset (Fin k → Fin n))
    (dense : Fintype.card (Fin k → Fin n) ≤ J*S.card) :
    ∃ U : Finset (Fin m → Fin n), Fintype.card (Fin m → Fin n) ≤ J^b*U.card ∧
      ∀ a ∈ U, ∀ j : Fin b, (fun i : Fin k => a (e (.inl (j,i)))) ∈ S := by
  let build (p : (Fin b → S) × (Fin (m-b*k) → Fin n)) (i : Fin m) :=
    Sum.elim (fun t : Fin b × Fin k => (p.1 t.1).val t.2) p.2 (e.symm i)
  have inj : Function.Injective build := by
    intro p q eq
    refine Prod.ext (funext fun j => Subtype.ext (funext fun i => ?_)) (funext fun i => ?_)
    · simpa [build] using congrFun eq (e (.inl (j,i)))
    · simpa [build] using congrFun eq (e (.inr i))
  refine ⟨univ.image build, ?_, ?_⟩
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_prod]
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at dense ⊢
    calc
      n^m = (n^k)^b * n^(m-b*k) := by
        rw [← pow_mul, mul_comm k, ← pow_add, Nat.add_sub_of_le bk]
      _ ≤ (J*S.card)^b * n^(m-b*k) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left dense b)
      _ = _ := by rw [mul_pow, mul_assoc]
  intro a ha j
  obtain ⟨p, _, rfl⟩ := mem_image.mp ha
  simp [build]

open GrekosGroupOrders (Sums)
variable [AddCommGroup H] {A : Set H} {pool : Finset H}

/-- Repeat a short representation on disjoint blocks of positions.
After deleting rows with collisions, the filler marks avoid c. -/
theorem blocks (hn : 0 < n) (space : 2*m^2*J^b ≤ n)
    (short : Short A pool m n b J) :
    ∃ (x : Fin m → Fin n → H) (s c : H) (V : Finset (Fin m → Fin n)) (k : ℕ),
      b*k ≤ m ∧ (∀ i a, x i a ∈ pool) ∧ (∀ i, Function.Injective (x i)) ∧ c ∈ pool ∧
      Fintype.card (Fin m → Fin n) ≤ 2*J^b*V.card ∧
      ∀ a ∈ V, Function.Injective (fun i => x i (a i)) ∧
        ∃ (g : Fin b → H) (z : H), (∀ i, Good A k (g i) c) ∧
          z ∈ Sums ((↑pool : Set H) \ {c}) (m-b*k) ∧ s + total x a = (∑ i, g i) + z := by
  obtain ⟨k, y, s, c, S, hk, bk, mem, inj, hc, dense, good⟩ := short
  let e : (Fin b × Fin k) ⊕ Fin (m-b*k) ≃ Fin m := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, Nat.add_sub_of_le bk])
  let side (i : Fin m) : Fin k := Sum.elim Prod.snd (fun _ => ⟨0,hk⟩) (e.symm i)
  let x (i : Fin m) := y (side i)
  obtain ⟨U, size, parts⟩ := repeat_count bk e S dense
  obtain ⟨V, sub, bound, clean⟩ := prune hn space x (fun i => inj (side i)) c U size
  refine ⟨x, b • s, c, V, k, bk, fun i => mem (side i), fun i => inj (side i), hc, bound, ?_⟩
  intro a ha
  let g (j : Fin b) := s + total y (fun i => a (e (.inl (j,i))))
  let fill (i : Fin (m-b*k)) := x (e (.inr i)) (a (e (.inr i)))
  refine ⟨(clean _ ha).1, g, ∑ i, fill i, fun j => good _ (parts a (sub ha) j), ?_, ?_⟩
  · refine ⟨(univ : Finset (Fin (m-b*k))).val.map fill, by simp, ?_, rfl⟩
    intro z hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    exact ⟨mem _ _, (clean _ ha).2 (e (.inr i))⟩
  unfold total
  rw [← Equiv.sum_comp e (fun i => x i (a i)), Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [g, total, sum_add_distrib, x, side, fill, add_assoc]

end GrekosScalar
