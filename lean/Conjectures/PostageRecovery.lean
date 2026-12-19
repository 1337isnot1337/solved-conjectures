import Conjectures.PostageMask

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

/-- The actual moduli and the grid used after dropping the low row. -/
structure Frame (o : Fin h) (M : Moduli (Cell h T)) (p D : ℕ) : Prop where
  lo : M.m (low o) = p-1
  hi : M.m (prime o) = p
  grid : ∃ N, Cluster N p D ∧ ∀ r ≠ low o, M.m r = N.m r

variable {M : Moduli (Cell h T)}

theorem Frame.lower (hf : Frame o M p D) (r : Cell h T) : p-1 ≤ M.m r := by
  by_cases hr : r = low o
  · rw [hr,hf.lo]
  obtain ⟨N,hN,he⟩ := hf.grid
  rw [he r hr]
  exact (Nat.sub_le _ _).trans (hN r).1

def Match (P : Pair T) (o : Fin h) (f : Data h T) (ℓ : Fin n → ℤ)
    (M : Moduli (Cell h T)) (a : Fin h ↪ T) (x y : Word h T n) :=
  ∀ r, (M.m r:ℤ) ∣ (∑ i, signal P o f ℓ a x r i) - (∑ i, signal P o f ℓ a y r i)

theorem visible (hs : Safe (fun a => screen P o a f) D H)
    (hf : Frame o M p D) (hn : n+H ≤ p)
    (he : Match P o f ℓ M a x y) :
    ∀ i, ¬gone P a i → digit x i = digit y i := by
  obtain ⟨N,hN,hh⟩ := hf.grid
  have hu : showDigit P a x = showDigit P a y := by
    apply hs.solve hN hn a (view_tight P a x y)
    intro r
    by_cases hr : buried P o a r
    · simp only [act,screen_shut hr,sum_const_zero,sub_self,dvd_zero]
    have hl : r ≠ low o := fun h => hr (h.symm ▸ hide_low P o a)
    rw [← hh _ hl]
    simp only [act,screen_open (ℓ:=ℓ) hr]
    exact he r
  exact fun i hi => uncover hi (congrFun hu i)

theorem Match.rest (he : Match P o f ℓ M a x y)
    (ht : ∀ i, ¬gone P a i → digit x i = digit y i) (r : Cell h T)
    (z : Cell h T → ℤ)
    (ha : ∀ i, gone P a i → signal P o f ℓ a x r i - signal P o f ℓ a y r i = z i)
    (hb : ∀ i, ¬gone P a i → z i = 0) :
    (M.m r:ℤ) ∣ ∑ i, z i := by
  have hh := he r
  rw [← sum_sub_distrib] at hh
  refine hh.trans (dvd_of_eq (sum_congr rfl (fun i _ => ?_)))
  by_cases hi : gone P a i
  · exact ha i hi
  simp only [signal,ht _ hi,sub_self,hb _ hi]

end
end Postage.Signed
