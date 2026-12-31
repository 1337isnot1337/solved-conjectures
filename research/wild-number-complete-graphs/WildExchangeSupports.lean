import WildTwoExchanges

/-!
# Repairs with different failed supports

The support is a set of points, not a set of positions. To make it a
union of blocks in one exchange we must swap the two minority points.
-/

namespace WildExchange
open Finset WildFour

variable {V C : Type*} {X : Finset Block} {s t : Move}

def support (P : Layout V) (U : Finset (Option Block)) : Set V :=
  {x | (P.symm x).map Prod.fst ∈ U}

private theorem belongs (P : Layout V) (U : Finset (Option Block)) (p : Option Port) :
    P p ∈ support P U ↔ p.map Prod.fst ∈ U := by
  simp [support]

private theorem sides (h : s ∈ cross X) : s.1.1 ∈ X ∧ s.2.1 ∉ X :=
  ⟨(mem_product.mp (mem_product.mp h).1).1,
    (mem_sdiff.mp (mem_product.mp (mem_product.mp h).2).1).2⟩

private theorem still (L : Layout V) (hs : s ∈ cross X) (ht : t ∈ cross X)
    (b : Option Block) :
    ∃ p : Option Port, p.map Prod.fst = b ∧ change L s p = L p ∧ change L t p = L p := by
  obtain ⟨as',bs⟩ := sides hs
  obtain ⟨at',bt⟩ := sides ht
  have three : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide +kernel
  cases b with
  | none => exact ⟨none,rfl,change_root L s,change_root L t⟩
  | some b =>
    by_cases h : b ∈ X
    · obtain ⟨k,ks,kt⟩ := three s.1.2 t.1.2
      have ls : (b,k) ≠ s.1 := fun e => ks (congrArg Prod.snd e)
      have lt : (b,k) ≠ t.1 := fun e => kt (congrArg Prod.snd e)
      have rs : (b,k) ≠ s.2 := fun e => bs ((congrArg Prod.fst e) ▸ h)
      have rt : (b,k) ≠ t.2 := fun e => bt ((congrArg Prod.fst e) ▸ h)
      exact ⟨some (b,k),rfl,by simp [change,Equiv.swap_apply_def,ls,rs],
        by simp [change,Equiv.swap_apply_def,lt,rt]⟩
    · obtain ⟨k,ks,kt⟩ := three s.2.2 t.2.2
      have ls : (b,k) ≠ s.1 := fun e => h ((show s.1.1 = b from (congrArg Prod.fst e).symm) ▸ as')
      have lt : (b,k) ≠ t.1 := fun e => h ((show t.1.1 = b from (congrArg Prod.fst e).symm) ▸ at')
      have rs : (b,k) ≠ s.2 := fun e => ks (congrArg Prod.snd e)
      have rt : (b,k) ≠ t.2 := fun e => kt (congrArg Prod.snd e)
      exact ⟨some (b,k),rfl,by simp [change,Equiv.swap_apply_def,ls,rs],
        by simp [change,Equiv.swap_apply_def,lt,rt]⟩

/-- A support made into a union of blocks by two distinct exchanges
across a fixed cut was already a union of blocks. -/
theorem support_unique (L : Layout V) (hs : s ∈ cross X) (ht : t ∈ cross X) (ne : s ≠ t)
    {U W : Finset (Option Block)}
    (e : support (change L s) U = support (change L t) W) :
    support (change L s) U = support L U := by
  have both (p : Option Port) : change L t p ∈ support (change L s) U ↔
      p.map Prod.fst ∈ W := by rw [e, belongs]
  have eq : U = W := by
    ext b
    obtain ⟨p,rfl,es,et⟩ := still L hs ht b
    rw [← belongs (change L s), ← both p, es, et]
  subst W
  have one : L (some s.1) ∈ support (change L s) U ↔
      L (some s.2) ∈ support (change L s) U := by
    obtain ⟨a,b⟩ := sides hs
    obtain ⟨c,d⟩ := sides ht
    by_cases x : s.1 = t.1
    · have y : s.2 ≠ t.2 := fun he => ne (Prod.ext x he)
      have z : s.2 ≠ t.1 := fun he => b (he.symm ▸ c)
      have atY := both (some s.2)
      simp only [change, Equiv.trans_apply, Equiv.swap_apply_def, Option.some.injEq,
        ite_eq_right z, ite_eq_right y] at atY
      have endY := belongs (change L s) U (some s.2)
      rw [show change L s (some s.2) = L (some s.1) by simp [change]] at endY
      exact endY.trans atY.symm
    · have z : s.1 ≠ t.2 := fun he => d (he ▸ a)
      have startX := both (some s.1)
      rw [show change L t (some s.1) = L (some s.1) by
        simp [change,Equiv.swap_apply_def,x,z]] at startX
      have endX := belongs (change L s) U (some s.1)
      rw [show change L s (some s.1) = L (some s.2) by simp [change]] at endX
      exact startX.trans endX.symm
  ext v
  obtain ⟨p,rfl⟩ := L.surjective v
  rw [belongs, ← belongs (change L s)]
  simp only [change, Equiv.trans_apply, Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> first | exact Iff.rfl | exact one | exact one.symm

variable [Fintype C] [DecidableEq C] {F : Factorization V C} {L : Layout V} {c d : C}

/-- No failed support from one repair occurs even as a union of blocks
at another. This holds whether or not the same colour fails again. -/
theorem break_support (start : bad F L = {c}) (hs : s ∈ repairs F L c X)
    (ht : t ∈ repairs F L c X) (ne : s ≠ t) (U : Finset (Option Block))
    (hu : U.Nonempty) (proper : U ≠ univ)
    (closed : ∀ x ∈ support (change L s) U, F.mate d x ∈ support (change L s) U)
    (W : Finset (Option Block)) :
    support (change L s) U ≠ support (change L t) W := by
  intro e
  have fail : d ∈ after F L s := by
    apply (mem_bad _ _ _).mpr
    exact ⟨U,hu,proper, fun p hp => closed _ ((belongs _ _ _).mpr hp)⟩
  rw [support_unique L (repaired hs).1 (repaired ht).1 ne e] at closed
  have old : d ∈ bad F L := by
    apply (mem_bad _ _ _).mpr
    exact ⟨U,hu,proper, fun p hp => closed _ ((belongs _ _ _).mpr hp)⟩
  rw [start,mem_singleton] at old
  exact (repaired hs).2 (old ▸ fail)

/-- Among thirteen moves of cost one, at least four can follow the
reverse of a specified one with a different pair of blocks. -/
theorem another_pair
    (hs : s ∈ cheap (repairs F L c X) (after F L))
    (many : 13 ≤ (cheap (repairs F L c X) (after F L)).card) :
    ∃ T ⊆ cheap (repairs F L c X) (after F L), 4 ≤ T.card ∧
      ∀ t ∈ T, t ≠ s ∧ (t.1.1 ≠ s.1.1 ∨ t.2.1 ≠ s.2.1) ∧
        (t.1.1 ≠ s.2.1 ∧ t.2.1 ≠ s.1.1) := by
  let A := cheap (repairs F L c X) (after F L)
  change 13 ≤ A.card at many
  let B := same s.1 ×ˢ same s.2
  have small : B.card = 9 := by rw [card_product,card_same,card_same]
  refine ⟨A \ B,sdiff_subset,le_trans (by omega : 4 ≤ A.card - B.card)
    (le_card_sdiff _ _),?_⟩
  intro t ht
  obtain ⟨ha,hb⟩ := mem_sdiff.mp ht
  obtain ⟨sp,sq⟩ := sides (repaired (mem_filter.mp hs).1).1
  obtain ⟨tp,tq⟩ := sides (repaired (mem_filter.mp ha).1).1
  have other : t.1.1 ≠ s.1.1 ∨ t.2.1 ≠ s.2.1 := by
    by_cases h : t.1.1 = s.1.1
    · exact Or.inr (fun e => hb (mem_product.mpr
        ⟨(mem_same _ _).mpr h, (mem_same _ _).mpr e⟩))
    · exact Or.inl h
  have ne : t ≠ s := by rintro rfl; simp at other
  exact ⟨ne,other,fun e => sq (e ▸ tp),fun e => tq (e.symm ▸ sp)⟩

end WildExchange
