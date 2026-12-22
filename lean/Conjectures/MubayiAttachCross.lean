import Conjectures.MubayiAttachStep
import Conjectures.MubayiSpan

/-! A chain of tree decisions with a uniform gap gives a closed
subinterval of non-jumps strictly between the indicated test bounds. -/
namespace LiuMubayiNonjump.Canopy

theorem attach_cross {δ : ℝ} (hd : 0 < δ) (hf : Flexible δ)
    {n : ℕ} (hn : n = 8 ∨ n = 16) :
    ∃ a b : ℝ, (2/9)*attachLo n < a ∧ a < b ∧ b < (2/9)*attachHi n ∧
      ∀ x ∈ Set.Icc a b, ¬ IsJump 3 x := by
  choose f h using peak_exists hn
  have pos : 0 ≤ attachLo n / 27 := by
    rcases hn with rfl|rfl <;> norm_num [attachLo]
  let d := (1/10000:ℝ)^3*δ
  have dp : 0 < d := by unfold d; positivity
  have ch : ∀ ε : ℝ, 0 < ε → ∃ A B, d ≤ f B - f A ∧
      Relation.ReflTransGen (Step ε) A B := by
    intro ε hε
    obtain ⟨A,B,gap,hc⟩ := hf ε hε
    exact ⟨A,B,peak_gap (h A).1 (h B).1 hd gap,hc⟩
  obtain ⟨y,lo,hi,full⟩ := span_interval (f := f) (s := Step) pos
    (fun i => (h i).2.2) (fun i => (h i).2.1)
    (fun {ε i j} he s => peak_step (h i).1 (h j).1 he s) ch
  refine ⟨6*y+d,6*y+5*d,by linarith,by linarith,by linarith,?_⟩
  rintro x ⟨ha,hb⟩
  have c := full (x/6) (by linarith) (by linarith)
  rwa [show 6*(x/6)=x by ring] at c

end LiuMubayiNonjump.Canopy
