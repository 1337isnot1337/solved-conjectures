import StarMaxima

/-!
# A shared class of sums for any odd number of pairs

Following the shared class construction of GSFourLowerSums.lean, pair
the coordinates at rank 2b and prescribe all b pair sums in one
common class. In a prefix of odd length b some pair has exactly one
known coordinate. If the first coordinate has its mate in the prefix,
that complete pair determines the class used to fill the split pair.
-/

namespace Stars.FirstAny
open Finset

variable {r b n A B : ℕ} {d : ℕ → ℕ}

private theorem split_pair (p : Fin b × Bool ≃ Fin r) (odd : Odd b)
    (P : Finset (Fin r)) (count : P.card = b) :
    ∃ i u, p (i,u) ∈ P ∧ p (i,!u) ∉ P := by
  by_contra none
  let I := univ.filter fun i => p (i,false) ∈ P
  have same (i : Fin b) (u : Bool) : p (i,u) ∈ P ↔ p (i,false) ∈ P := by
    cases u
    · rfl
    constructor
    · intro left; by_contra right; exact none ⟨i,true,left,right⟩
    · intro left; by_contra right; exact none ⟨i,false,left,right⟩
  have eq : P = (I ×ˢ univ).map p.toEmbedding := by
    ext x
    obtain ⟨⟨i,u⟩,rfl⟩ := p.surjective x
    simpa [I] using same i u
  rw [eq, card_map, card_product, card_univ, Fintype.card_bool] at count
  obtain ⟨k,hk⟩ := odd
  omega

section Sums
variable [NeZero n] {p : Fin b × Bool ≃ Fin r} {e : Fin A × Fin B ↪ Fin n}
    {R : Finset (Fin r → Fin n)}

/-- Each pair sum belongs to the class indexed by t, in either orientation. -/
private def Shared (p : Fin b × Bool ≃ Fin r) (e : Fin A × Fin B ↪ Fin n)
    (R : Finset (Fin r → Fin n)) : Prop :=
  ∀ x ∈ R, ∃ t, ∀ i u, ∃ v, x (p (i,u)) + x (p (i,!u)) = e (t,v)

private theorem pair_relation (p : Fin b × Bool ≃ Fin r) (e : Fin A × Fin B ↪ Fin n)
    (positive : 1 ≤ b) :
    ∃ R, Shared p e R ∧ R.card = n^b * (A*B) * B^(b-1) := by
  let Payload := Fin A × (Fin b → Fin B) × (Fin b → Fin n)
  let row (a : Payload) (x : Fin r) :=
    let i := (p.symm x).1
    if (p.symm x).2 then e (a.1,a.2.1 i) - a.2.2 i else a.2.2 i
  have total (a : Payload) (i : Fin b) (u : Bool) :
      row a (p (i,u)) + row a (p (i,!u)) = e (a.1,a.2.1 i) := by
    cases u <;> simp [row, add_comm]
  have inj : Function.Injective row := by
    intro a a' eq
    have same (i : Fin b) : (a.1,a.2.1 i) = (a'.1,a'.2.1 i) := by
      apply e.injective
      rw [← total a i false, ← total a' i false, eq]
    have tag := congrArg Prod.fst (same ⟨0,positive⟩)
    have privateEq (i) := congrArg Prod.snd (same i)
    refine Prod.ext tag (Prod.ext (funext privateEq) ?_)
    funext i
    simpa [row] using congrFun eq (p (i,false))
  refine ⟨univ.image row, ?_, ?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact ⟨a.1, fun i u => ⟨a.2.1 i,total a i u⟩⟩
  rw [card_image_of_injective _ inj, card_univ]
  simp only [Payload, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [show B^b = B^(b-1)*B by rw [← pow_succ, Nat.sub_add_cancel positive]]
  ring

private theorem translate {S : Finset (Fin r)} {x : Fin r → Fin n} {i : Fin b} {u : Bool}
    (known : p (i,u) ∈ S) (M : Finset (Fin n))
    (sums : ∀ z ∈ fiber R S x, z (p (i,u)) + z (p (i,!u)) ∈ M) :
    ((fiber R S x).image fun z => z (p (i,!u))).card ≤ M.card := by
  apply le_trans _ (show (M.image (fun w => w-x (p (i,u)))).card ≤ M.card from card_image_le)
  apply card_le_card
  intro w hw
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  refine mem_image.mpr ⟨_,sums z hz,?_⟩
  rw [(mem_fiber.mp hz).2 _ known, add_sub_cancel_left]

private theorem broad (shared : Shared p e R) {S : Finset (Fin r)} {i : Fin b} {u : Bool}
    (known : p (i,u) ∈ S) : conditionalSupport R S (p (i,!u)) ≤ A*B := by
  rw [conditionalSupport_le]
  intro x _
  apply le_trans _ (show (univ.image e).card ≤ A*B from card_image_le.trans (by simp))
  apply translate known
  intro z hz
  obtain ⟨t,all⟩ := shared z (mem_fiber.mp hz).1
  obtain ⟨v,hv⟩ := all i u
  exact mem_image.mpr ⟨(t,v), mem_univ _, hv.symm⟩

private theorem narrow (shared : Shared p e R) {S : Finset (Fin r)} {i j : Fin b} {u v : Bool}
    (left : p (i,u) ∈ S) (right : p (i,!u) ∈ S) (known : p (j,v) ∈ S) :
    conditionalSupport R S (p (j,!v)) ≤ B := by
  rw [conditionalSupport_le]
  intro x hx
  obtain ⟨t,all⟩ := shared x hx
  let values := fun z => e (t,z)
  apply le_trans _ (show (univ.image values).card ≤ B from card_image_le.trans (by simp))
  apply translate known
  intro z hz
  obtain ⟨mem,agree⟩ := mem_fiber.mp hz
  obtain ⟨t',all'⟩ := shared z mem
  obtain ⟨a,ha⟩ := all i u
  obtain ⟨a',ha'⟩ := all' i u
  have eq : e (t,a) = e (t',a') := by rw [← ha, ← ha', agree _ left, agree _ right]
  have same : t = t' := congrArg Prod.fst (e.injective eq)
  subst t'
  obtain ⟨y,hy⟩ := all' j v
  exact mem_image.mpr ⟨y,mem_univ _,hy.symm⟩

end Sums

/-- A shared sum class gives the extra lower bound at every odd middle split. -/
theorem odd_lower (size : r = b + b) (low : 3 ≤ b) (odd : Odd b)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (small : d 1 * d b ≤ n) :
    ∃ R : Finset (Fin r → Fin n), Obstructing R d ∧ R.card = n^b * (d 1 * d b) * d b^(b-1) := by
  have first := ((active 1).mp (by simp)).2.2
  have middle := ((active b).mp (by simp)).2.2
  have npos := (Nat.mul_pos (Nat.zero_lt_of_lt first) (Nat.zero_lt_of_lt middle)).trans_le small
  let : NeZero n := ⟨npos.ne'⟩
  let p : Fin b × Bool ≃ Fin r := Fintype.equivOfCardEq (by simp [size, mul_two])
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (d 1) × Fin (d b)) ≤ Fintype.card (Fin n) by simpa using small)
  obtain ⟨R,shared,count⟩ := pair_relation p e (by omega)
  refine ⟨R,?_,count⟩
  rw [obstructing_iff]
  intro l nd all
  have len : l.length = r := by
    rw [← List.toFinset_card_of_nodup nd, all, card_univ, Fintype.card_fin]
  let P := (l.take b).toFinset
  have pre : P.card = b := by
    rw [List.toFinset_card_of_nodup nd.take, List.length_take]; omega
  have later (y : Fin r) (out : y ∉ P) : ∃ j, b < j ∧ j ≤ r ∧ l[j-1]? = some y := by
    have tail : y ∈ l.drop b := by
      have mem : y ∈ (l.take b).toFinset ∨ y ∈ l.drop b := by
        rw [List.mem_toFinset, ← List.mem_append, List.take_append_drop, ← List.mem_toFinset, all]
        exact mem_univ _
      exact mem.resolve_left out
    obtain ⟨k,entry⟩ := List.mem_iff_getElem?.mp tail
    rw [List.getElem?_drop] at entry
    have := (List.getElem?_eq_some_iff.mp entry).choose
    exact ⟨b+k+1, by omega, by omega, entry⟩
  have nonempty : (l.take 1).toFinset.Nonempty := by
    rw [← card_pos, List.toFinset_card_of_nodup nd.take, List.length_take]; omega
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨⟨i,u⟩,rfl⟩ := p.surjective x
  have left : p (i,u) ∈ P := List.mem_toFinset.mpr
    ((List.take_sublist_take_left (by omega : 1 ≤ b)).subset (List.mem_toFinset.mp hx))
  by_cases right : p (i,!u) ∈ P
  · obtain ⟨k,v,known,out⟩ := split_pair p odd P pre
    obtain ⟨j,bj,jr,entry⟩ := later _ out
    refine ⟨b,j,by omega,bj,jr,middle,_,entry,(narrow shared left right known).trans ?_⟩
    rw [← prod_singleton (f := d) b]
    apply prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr (mem_Ico.mpr ⟨le_rfl,bj⟩))
    intro a ha _
    have := mem_Ico.mp ha
    exact pos a (mem_Ico.mpr ⟨by omega,by omega⟩)
  obtain ⟨j,bj,jr,entry⟩ := later _ right
  refine ⟨1,j,le_rfl,by omega,jr,first,_,entry,(broad shared hx).trans ?_⟩
  rw [← show ∏ k ∈ ({1,b} : Finset ℕ), d k = d 1*d b by simp [show 1 ≠ b by omega]]
  apply prod_le_prod_of_subset_of_one_le
  · exact insert_subset_iff.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩,
      singleton_subset_iff.mpr (mem_Ico.mpr ⟨by omega,bj⟩)⟩
  intro a ha _
  obtain ⟨lo,hi⟩ := mem_Ico.mp ha
  exact pos a (mem_Ico.mpr ⟨lo,hi.trans_le jr⟩)

end Stars.FirstAny
