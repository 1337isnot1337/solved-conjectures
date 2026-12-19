import Conjectures.PostageDesign

namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

theorem Design.diagonal (hd : Design P o a σ f) (i : Cell h T) :
    screen P o a f (σ i) i = 1 := by
  by_cases hi : root P a i
  · obtain ⟨A,_,hp,hr⟩ := hd.pivot hi
    simp [hr,stripe,hp]
  simp [hd.ordinary hi,dot]

theorem Design.off (hd : Design P o a σ f) (hi : root P a i) (hj : root P a j)
    (hne : j ≠ i) : screen P o a f (σ i) j = 0 := by
  obtain ⟨A,ha,hp,_⟩ := hd.pivot hi
  obtain ⟨B,hb,_,hr⟩ := hd.pivot hj
  have hu : ¬panel P o B (σ i) := by
    intro h
    obtain rfl := panel_unique hp h
    exact hne (root_unique hj hi hb ha)
  simp [hr,stripe,hu]

theorem Design.triangular (hd : Design P o a σ f) {x : Cell h T → ℝ}
    (hx : ran (screen P o a f) x = 0) (i : Cell h T)
    (hh : ∀ j, root P a j → root P a i ∨ x j = 0) : x i = 0 := by
  have hu := congrFun hx (σ i)
  unfold ran at hu
  rw [sum_eq_single i,hd.diagonal,Int.cast_one,one_mul] at hu
  · exact hu
  · intro j _ hj
    by_cases hp : root P a j
    · rcases hh _ hp with h|h
      · rw [hd.off h hp hj,Int.cast_zero,zero_mul]
      rw [h,mul_zero]
    simp [hd.ordinary hp,dot,σ.injective.eq_iff,hj]
  simp

theorem Design.injective (hd : Design P o a σ f) : Function.Injective (ran (screen P o a f)) := by
  intro x y he
  have hh : ran (screen P o a f) (x-y) = 0 := by rw [ran_sub,he,sub_self]
  apply sub_eq_zero.mp
  funext i
  exact hd.triangular hh i (fun j hj => Or.inr (hd.triangular hh j (fun _ _ => Or.inl hj)))

theorem free (P : Pair T) (o : Fin h) :
    ∃ (f : Data h T) (D H : ℕ), Safe (fun a => screen P o a f) D H := by
  obtain ⟨f,hf⟩ := specialize (F:=screen P o) rfl (screen_poly P o)
    (fun a => by
      obtain ⟨_,f,h⟩ := exists_design P o a
      exact ⟨f,h.injective⟩)
  exact ⟨f,guard hf⟩

end
end Postage.Signed
