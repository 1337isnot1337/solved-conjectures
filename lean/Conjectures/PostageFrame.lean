import Conjectures.PostageRecovery
import Conjectures.PostageProgression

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

theorem frames (o : Fin h) (hd : Dirichlet) (hD : 0 < D) (h₂ : 2 ∣ D)
    (hF : (Fintype.card (Cell h T)).factorial ∣ D) (k : ℕ) :
    ∃ p > k, p.Prime ∧ ∃ M : Moduli (Cell h T), Frame o M p D := by
  let b : Cell h T := prime o
  let u := numbering b
  obtain ⟨p,hp,hq,hg,hc⟩ := shifted_prime hd hD h₂ u k
  let N : Moduli (Cell h T) :=
    { m := fun i => p + u i * D
      pos := fun i => (hq.pos.trans_le (Nat.le_add_right _ _))
      cop := by
        intro i j h
        rcases lt_or_gt_of_ne ((numbering_inj b).ne h) with hl|hl
        · exact stride_coprime hl (numbering_le b j) hF hg hq.pos
        exact (stride_coprime hl (numbering_le b i) hF hg hq.pos).symm }
  let M : Moduli (Cell h T) :=
    { m := fun i => if i = low o then p-1 else N.m i
      pos := fun i => by
        split
        · exact Nat.sub_pos_of_lt hq.one_lt
        exact N.pos i
      cop := by
        intro i j h
        by_cases hi : i = low o
        · have hj : j ≠ low o := fun e => h (hi.trans e.symm)
          simp only [hi,hj,ite_true,ite_false]
          exact hc j
        by_cases hj : j = low o
        · simp only [hi,hj,ite_true,ite_false]
          exact (hc i).symm
        simp only [hi,hj,ite_false]
        exact N.cop h }
  refine ⟨p,hp,hq,M,?_,?_,N,clustered hq.pos hg (numbering_le b) (fun _ => rfl),?_⟩
  · simp [M]
  · simp [M,N,u,numbering,b,low,prime]
  intro r hr
  simp [M,hr]

theorem Frame.size (hf : Frame o M p D) :
    (p-1)^Fintype.card (Cell h T) ≤ M.volume ∧
    M.volume ≤ (p+Fintype.card (Cell h T)*D)^Fintype.card (Cell h T) := by
  have he (x : ℕ) : (∏ _ : Cell h T, x) = x^Fintype.card (Cell h T) := by simp
  rw [← he,← he,Moduli.volume]
  refine ⟨prod_le_prod (fun r _ => hf.lower r),prod_le_prod (fun r _ => ?_)⟩
  obtain ⟨N,hn,hh⟩ := hf.grid
  by_cases hr : r = low o
  · rw [hr,hf.lo]
    omega
  rw [hh _ hr]
  exact (hn r).2.1

end
end Postage.Signed
