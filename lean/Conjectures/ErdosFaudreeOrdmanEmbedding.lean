import Conjectures.ErdosFaudreeOrdmanCopies

/-! Fit vertices of each type independently into the cells of the
blown-up template. Empty types need no exceptions. -/

namespace ErdosFaudreeOrdmanRectangle.Lift
open Finset ErdosFaudreeOrdmanCliqueRatio
open scoped Classical
noncomputable section

variable {I W V X A F : Type} [Fintype W] [Fintype V] [Fintype X]

def bucket (f : W → I) (i : I) := univ.filter fun w => f w = i

theorem fit (f : W → I) (g : V → I)
    (size : ∀ i, (bucket f i).card ≤ (bucket g i).card * Fintype.card X) :
    ∃ e : W ↪ V × X, ∀ w, g (e w).1 = f w := by
  have select (i : I) : Nonempty (↥(bucket f i) ↪ ↥(bucket g i) × X) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe]
      exact size i)
  let s (i : I) := (select i).some
  let b (w : W) : ↥(bucket f (f w)) := ⟨w,by simp [bucket]⟩
  let e (w : W) : V × X := ((s _ (b w)).1.val,(s _ (b w)).2)
  have ok (w : W) : g (e w).1 = f w := (mem_filter.mp (s _ (b w)).1.property).2
  have inj : Function.Injective e := by
    intro u v h
    have eq : f u = f v := (ok u).symm.trans ((congrArg (fun z => g z.1) h).trans (ok v))
    let z : ↥(bucket f (f u)) := ⟨v,by simp [bucket,eq]⟩
    have hv : e v = ((s _ z).1.val,(s _ z).2) := by
      have same (i : I) (hi : f v = i) :
          e v = ((s i ⟨v,by simp [bucket,hi]⟩).1.val,(s i ⟨v,by simp [bucket,hi]⟩).2) := by
        subst i
        rfl
      exact same _ eq.symm
    have p : s _ (b u) = s _ z := Prod.ext (Subtype.ext (congrArg Prod.fst (h.trans hv)))
      (congrArg (fun p : V × X => p.2) (h.trans hv))
    exact congrArg Subtype.val ((s _).injective p)
  exact ⟨⟨e,inj⟩,ok⟩

variable [Field F] [Fintype F] [Fintype A] [LinearOrder V] [Nontrivial V] [DecidableEq W]

theorem capacity (G : SimpleGraph W) (R : I → I → Prop)
    (node : Sym2 V ↪ F) (K : A → Finset V) (k : ℕ) (f : W → I) (g : V → I)
    (valid : ∀ a, ∀ i ∈ K a, ∀ j ∈ K a, i ≠ j → R (g i) (g j))
    (size : ∀ i j, i ≠ j → R (g i) (g j) → (fibre K i j).card = Fintype.card F)
    (adj : ∀ i j, i ≠ j → (G.Adj i j ↔ R (f i) (f j)))
    (room : ∀ i, (bucket f i).card ≤ (bucket g i).card * Fintype.card (Clone V F k)) :
    Fintype.card F * cp G ≤ Fintype.card F * Fintype.card V +
      Fintype.card A * Fintype.card (Clone V F k) ^ 2 := by
  obtain ⟨e,h⟩ := fit f g room
  apply copies G (fun u v => R (g u) (g v)) node K k valid size
    (fun i => (e i).1) (fun i => (e i).2) e.injective
  intro i j ne
  rw [h,h]
  exact adj i j ne

end
end ErdosFaudreeOrdmanRectangle.Lift
