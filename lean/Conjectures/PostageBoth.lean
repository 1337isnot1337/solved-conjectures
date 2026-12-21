import Conjectures.PostageRecovery

namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

variable {n p H D : ℕ} {ℓ : Fin n → ℤ}

variable {x y : Word h T n}

variable {M : Moduli (Cell h T)}

structure Tags (P : Pair T) (a : Fin h ↪ T) (i j : Cell h T) : Prop where
  l : kind P a i = .tag
  r : kind P a j = .tag
  hl : a i.1 = P.l
  hr : a j.1 = P.r

omit [Fintype T] in
theorem tags (hb : P.both (labels a)) : ∃ i j, Tags P a i j := by
  obtain ⟨i,hi,he⟩ := has_tag hb.1 (P:=P) (Or.inl rfl)
  obtain ⟨j,hj,hf⟩ := has_tag hb.2 (P:=P) (Or.inr rfl)
  exact ⟨i,j,hi,hj,he,hf⟩

omit [Fintype T] in
theorem Tags.both (ht : Tags P a i j) : P.both (labels a) :=
  ⟨ht.hl ▸ inside a i.1,ht.hr ▸ inside a j.1⟩

omit [Fintype T] in
theorem Tags.diff (ht : Tags P a i j) : i.1 ≠ j.1 :=
  fun h => P.ne (ht.hl.symm.trans ((congrArg a h).trans ht.hr))

omit [Fintype T] in
theorem Tags.hidden (ht : Tags P a i j) (k : Cell h T) :
    gone P a k ↔ k = i ∨ k = j := by
  constructor
  · intro hk
    cases h : kind P a k with
    | plain => exact (gone_fixed hk h).elim
    | assist A =>
      have hu : A = labels a := by simpa [gone,h] using hk
      exact ((assist_iff.mp h).2.1.2 (hu.symm ▸ ht.both)).elim
    | tag =>
      rcases (tag_iff.mp h).2 with hl|hr
      · exact Or.inl (tag_same h ht.l (hl.trans ht.hl.symm))
      exact Or.inr (tag_same h ht.r (hr.trans ht.hr.symm))
  rintro (rfl|rfl) <;> simp [gone,ht.l,ht.r,ht.both]

theorem Tags.reduced (hg : Tags P a i j) (he : Match P o f ℓ M a x y)
    (ht : ∀ i, ¬gone P a i → digit x i = digit y i) (r : Cell h T) :
    (M.m r:ℤ) ∣
    ((signal P o f ℓ a x r i + signal P o f ℓ a x r j) -
      (signal P o f ℓ a y r i + signal P o f ℓ a y r j)) := by
  let d (k : Cell h T) := signal P o f ℓ a x r k - signal P o f ℓ a y r k
  have hne : i ≠ j := fun h => hg.diff (congrArg Prod.fst h)
  have hh := he.rest ht r (fun k => (if k = i then d i else 0) + (if k = j then d j else 0))
    (by
      intro k hk
      rcases (hg.hidden k).mp hk with rfl|rfl <;> simp [d,hne,hne.symm])
    (by
      intro k hk
      rw [hg.hidden,not_or] at hk
      simp [hk.1,hk.2])
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,d] at hh
  convert hh using 1
  ring

end
end Postage.Signed
