import GrekosDensityDefs

/-! Two insertions and two sign changes after the choice of predecessor labels. -/
namespace GrekosDensity

private theorem positive_offset {H : Type*} [AddCommGroup H] {m n : ℕ}
    {I : Finset (Fin n)} {f : Entry H n m} (hf : Positive I f) (u : Grid m → H) :
    Positive I (fun t w => f t w + u w) := by
  intro t w i hi c
  rw [add_right_comm, hf t w i hi c, add_right_comm]

/-- With arbitrary predecessor offsets `u`, change them by `-v + v'`.
Only the two insertions decrease the quota. The flips restore the row term. -/
theorem expand {H : Type*} [AddCommGroup H] [DecidableEq H] {m n j : ℕ}
    {q : Quota} {pool : Finset H} {A : Set H} {S : Fin n → Finset H}
    (hm : 2 ≤ m) (moves : Moves pool A m S) (I K : Finset (Fin n)) (f : Row H n → H)
    (hi : I.card = P m) (hk : K.card = P m)
    (hp : Positive I (fun t (_ : Grid m) => f t))
    (hn : Positive K (fun t (_ : Grid m) => -f t))
    (u v v' : Grid m → H) (hv : ∀ w, v w ∈ A) (hv' : ∀ w, v' w ∈ A)
    (hj : j + 4 ≤ J m)
    (act : Active pool A m S j (enlarge m q) (fun t w => f t + u w)) :
    Active pool A m S (j + 4) (cycleQ m q) (fun t w => f t + (u w - v w + v' w)) := by
  have h₁ := moves.step (j := j) (loss' := decay m (enlarge m q)) I (fun _ w => v w)
    (by omega) ((sizes hm).1.trans hi.ge) hi.le (positive_offset hp u)
    (fun _ _ w => hv w) (Or.inr ⟨hi, rfl⟩) act
  have h₂ := moves.flip (j := j + 1) (by omega) h₁
  have hn' : Positive K (fun t w => -(f t + u w - v w)) := by
    convert positive_offset hn (fun w => v w - u w) using 1
    funext t w
    abel
  have h₃ := moves.step (j := j + 2) (loss' := cycleQ m q) K (fun _ w => v' w)
    (by omega) ((sizes hm).1.trans hk.ge) hk.le hn'
    (fun _ _ w => hv' w) (Or.inr ⟨hk, rfl⟩) h₂
  convert moves.flip (j := j + 3) (by omega) h₃ using 1
  funext t w
  abel

end GrekosDensity
