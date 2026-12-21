import Conjectures.PostageRead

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

theorem shown {A : Finset T} (ha : kind P a i = .assist A)
    (hr : ¬ buried P o a r) :
    screen P o a f r i * showDigit P a x i = signal P o f ℓ a x r i := by
  have hl : low o ≠ r := fun he => hr (he ▸ hide_low P o a)
  have h₁ : duty P h (a i.1) i.2 = .assist A := ha
  simp only [signal,read,h₁,screen,ha,showDigit,gone]
  by_cases ht : A = labels a
  · subst A
    obtain ⟨_,hA,hv⟩ := assist_iff.mp ha
    have hz : dot (posRow P o (labels a) (a i.1)) r = 0 := by
      have hh : posRow P o (labels a) (a i.1) ≠ r := fun he => hr (he ▸ hide_pos o hv hA.2)
      simp [dot,hh]
    have hs : ¬ panel P o (labels a) r := by
      rintro ⟨v,hv,hn,rfl⟩
      exact hr (by simpa [posRow,hn] using hide_pos o hv hA.2)
    have hw : help P o (labels a) (a i.1) r = 0 := by
      unfold help
      rw [show stripe P o (labels a) r = 0 by simp [stripe,hs],add_zero]
      unfold posRow at hz
      split at hz <;> simp_all
    simp [hw]
  by_cases hv : a i.1 = P.pivot A
  · simp [ht,hv,help,dot,hl]
  simp [ht,hv,aim,ha,auxRow,help]

theorem screen_open (hr : ¬buried P o a r) (i : Cell h T) :
    screen P o a f r i * showDigit P a x i = signal P o f ℓ a x r i := by
  cases ha : kind P a i with
  | plain =>
    have h₁ : duty P h (a i.1) i.2 = .plain := ha
    simp [screen,ha,showDigit,gone,hr,signal,read,h₁,key]
  | tag =>
    have h₁ : duty P h (a i.1) i.2 = .tag := ha
    have hl : low o ≠ r := fun he => hr (he ▸ hide_low P o a)
    by_cases ht : P.both (labels a)
    · have hp : prime o ≠ r := fun he => hr (he ▸ hide_prime o ht)
      simp [showDigit,gone,ha,ht,signal,read,h₁,dot,hl,hp]
    simp [screen,aim,tagRow,showDigit,gone,ha,ht,signal,read,h₁,dot,hl]
  | assist A => exact shown ha hr

theorem screen_shut (hr : buried P o a r) (i : Cell h T) :
    screen P o a f r i * showDigit P a x i = 0 := by
  by_cases hi : gone P a i
  · simp [showDigit,hi]
  by_cases hk : kind P a i = .plain
  · simp [screen,hk,hr]
  have ht : aim P o a i ≠ r := fun he => hi ((bury_iff hk).mp (he.symm ▸ hr))
  unfold screen
  cases ha : kind P a i with
  | plain => exact (hk ha).elim
  | tag => simp [dot,ht]
  | assist A =>
    have hb : A ≠ labels a := by simpa [gone,ha] using hi
    have hs : ¬panel P o A r := by
      rintro ⟨v,_,_,rfl⟩
      exact other_side hb P o v hr
    simp [stripe,hs,dot,ht]

end
end Postage.Signed
