import Conjectures.PostageScreen

namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

def Design (P : Pair T) (o : Fin h) (a : Fin h ↪ T)
    (σ : Equiv.Perm (Cell h T)) (f : Data h T) :=
  (∀ i, kind P a i ≠ .plain → σ i = aim P o a i) ∧ ∀ i r, f (key a i,r) = dot (σ i) r

theorem exists_design (P : Pair T) (o : Fin h) (a : Fin h ↪ T) :
    ∃ σ f, Design P o a σ f := by
  obtain ⟨σ,hσ⟩ := extend P o a
  let f : Data h T := fun z => ∑ i, if key a i = z.1 then dot (σ i) z.2 else 0
  exact ⟨σ,f,hσ,fun i r => by simp [f,(key_inj a).eq_iff]⟩

omit [Fintype T] in
theorem Design.fixed (hd : Design P o a σ f) (hi : root P a i) :
    σ i = aim P o a i := by
  obtain ⟨A,hA,_⟩ := hi
  exact hd.1 i (by simp [hA])

omit [Fintype T] in
theorem Design.exposed (hd : Design P o a σ f) (hi : kind P a i = .plain) :
    ¬ buried P o a (σ i) := by
  rintro ⟨j,hj,he⟩
  obtain rfl := σ.injective ((hd.1 j (gone_fixed hj)).trans he)
  exact gone_fixed hj hi

theorem Design.ordinary (hd : Design P o a σ f) (hi : ¬root P a i) (r : Cell h T) :
    screen P o a f r i = dot (σ i) r := by
  unfold screen
  cases hk : kind P a i with
  | plain =>
    by_cases hr : r = σ i
    · subst r
      simp [hd.exposed hk,hd.2]
    simp [hd.2,dot,Ne.symm hr]
  | tag => rw [hd.1 i (by simp [hk])]
  | assist A =>
    have h : ¬(A ≠ labels a ∧ a i.1 = P.pivot A) := fun h => hi ⟨A,hk,h⟩
    simp [h,hd.1 i (by simp [hk])]

theorem Design.pivot (hd : Design P o a σ f) (hi : root P a i) :
    ∃ A, kind P a i = .assist A ∧ panel P o A (σ i) ∧
      ∀ r, screen P o a f r i = stripe P o A r := by
  obtain ⟨A,hA,hB,hv,hp⟩ := root_spec hi o
  exact ⟨A,hA,hd.fixed hi ▸ hp,fun r => by simp [screen,hA,hB,hv]⟩

end
end Postage.Signed
