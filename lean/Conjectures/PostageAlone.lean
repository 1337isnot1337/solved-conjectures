import Conjectures.PostageSingle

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

omit [Fintype T] in
theorem read_assist (hi : kind P a i = .assist A) (x : Word h T n) :
    signal P o f ℓ a x r i = help P o A (a i.1) r * (digit x i).val := by
  change duty P h (a i.1) i.2 = .assist A at hi
  simp [signal,read,hi]

theorem Match.alone (he : Match P o f ℓ M a x y) (hf : Frame o M p D)
    (hn : n < p) (ht : ∀ i, ¬gone P a i → digit x i = digit y i)
    (hb : ¬P.both (labels a)) (i : Cell h T) (hi : gone P a i) :
    digit x i = digit y i := by
  have hz (r : Cell h T) : n ≤ M.m r := le_trans (by omega) (hf.lower r)
  have h₀ (j : Cell h T) (hj : gone P a j) (hp : a j.1 = P.pivot (labels a)) :
      digit x j = digit y j := by
    apply he.one ht hj _ _ (hz (low o))
    · simp only [read_assist (lone_kind hb hj),help_lo,hp,ite_true,one_mul]
    intro k hk hkj
    have hne : a k.1 ≠ P.pivot (labels a) :=
      fun hu => hkj (assist_same (lone_kind hb hk) (lone_kind hb hj) (hu.trans hp.symm))
    simp [read_assist (lone_kind hb hk),help_lo,hne]
  by_cases hp : a i.1 = P.pivot (labels a)
  · exact h₀ i hi hp
  have hh := help_hi P o (inside a i.1) hp
  apply he.one ht hi _ _ (hz (side o (labels a) (a i.1)))
  · simp [read_assist (lone_kind hb hi),hh]
  intro j hj hji
  have hne : a j.1 ≠ a i.1 := fun hu =>
    hji (assist_same (lone_kind hb hj) (lone_kind hb hi) hu)
  by_cases h : a j.1 = P.pivot (labels a)
  · simp only [signal,h₀ j hj h]
  simp [read_assist (lone_kind hb hj),hh,h,hne]

end
end Postage.Signed
