import WildExchangeLift

/-!
# A common end point for the two sharp values

A successful rooted layout on an arbitrary 34-element type certifies
both the full graph and the restriction off the prescribed root.
The names of the 33 ordinary points may be chosen in advance.
-/

namespace WildExchange
open WildFour

variable {U V C : Type*}

private theorem sameMate (F : Factorization V C) (G : Factorization (Option U) C)
    (e : Option U ≃ V) (same : ∀ x y, G.colour (some x) (some y) =
      F.colour (e (some x)) (e (some y))) (d : C) (p : Option U) :
    e (G.mate d p) = F.mate d (e p) := by
  have away (x : U) : G.mate d (some x) = e.symm (F.mate d (e (some x))) := by
    have iffSome (y : U) :
        G.mate d (some x) = some y ↔ e.symm (F.mate d (e (some x))) = some y := by
      by_cases h : some x = some y
      · rw [e.symm_apply_eq,← h]
        exact iff_of_false (G.ne d _) (F.ne d _)
      rw [e.symm_apply_eq,← G.edge d _ _ h,← F.edge d _ _ (e.injective.ne h),same]
    cases left : G.mate d (some x) with
    | some y => exact ((iffSome y).mp left).symm
    | none =>
      cases right : e.symm (F.mate d (e (some x))) with
      | some y => exact left.symm.trans ((iffSome y).mpr right)
      | none => rfl
  cases p with
  | some x => exact e.eq_symm_apply.mp (away x)
  | none =>
    apply F.mate_inj d
    rw [F.invol]
    cases hit : G.mate d none with
    | none => exact (G.ne d none hit).elim
    | some x =>
      rw [← e.eq_symm_apply.mp (away x),← hit,G.invol]

variable [Fintype U] [Fintype V] [Fintype C] [DecidableEq U] [DecidableEq V]

theorem sharp_both (F : Factorization V C) (e : Option U ≃ V)
    (nu : Fintype.card U = 33) (nc : Fintype.card C = 33)
    (P : Layout V) (root : P none = e none) (ok : bad F P = ∅) :
    HasWildNumber F.colour 22 ∧
    HasWildNumber (fun x y => F.colour (e (some x)) (e (some y))) 22 := by
  have nv : Fintype.card V = 34 := by
    rw [← Fintype.card_congr e,Fintype.card_option,nu]
  constructor
  · obtain ⟨G,same,back⟩ := order34 F.colour nv nc F.symm
      (fun _ _ _ => F.colour_inj)
    apply (back P).2.2.2
    have eq : G.mate = F.mate := by
      funext c v
      exact (F.edge c _ _ (G.ne c v).symm).mp (by rw [← same,G.mate_colour]) |>.symm
    have eq' : bad G P = bad F P := by
      ext c
      simp only [mem_bad,Fails,eq]
    exact eq'.trans ok
  · obtain ⟨G,same,back⟩ := order33 (fun x y => F.colour (e (some x)) (e (some y)))
      nu nc (fun _ _ => F.symm _ _) (fun x y w a b h =>
        Option.some.inj (e.injective (F.colour_inj
          (e.injective.ne (mt Option.some.inj a)) (e.injective.ne (mt Option.some.inj b)) h)))
    apply (back (P.trans e.symm) (e.symm_apply_eq.mpr root)).2.2.2
    have eq : bad G (P.trans e.symm) = bad F P := by
      ext c
      simp only [mem_bad,Fails,Equiv.symm_trans_apply,Equiv.trans_apply,
        Equiv.symm_symm,sameMate F G e same,Equiv.apply_symm_apply]
    exact eq.trans ok

end WildExchange
