import Conjectures.FourierEdgesLaw

namespace FourierDim.Edges
open Finset Info
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {S X : Finset G} {s : ℝ}

def target (S : Finset G) (s : ℝ) (u : ↥X) (e : Quad G) : ↥X :=
  if h : e ∈ row (cut S s X) u.val then ⟨e.2.1,(mem_cut.mp (mem_row.mp h).1).2.2⟩ else u

def Core.first (h : Core S s X) (u : ↥X) (e : Quad G) : ↥S :=
  if he : e ∈ row (cut S s X) u.val then
    ⟨e.2.2.1,(mem_edges.mp (cut_sub (mem_row.mp he).1)).2.2.1⟩
  else ⟨u.val,h.sub u.property⟩

def Core.second (h : Core S s X) (u : ↥X) (e : Quad G) : ↥S :=
  if he : e ∈ row (cut S s X) u.val then
    ⟨e.2.2.2,(mem_edges.mp (cut_sub (mem_row.mp he).1)).2.2.2.1⟩
  else ⟨u.val,h.sub u.property⟩

theorem Core.equation [Module (ZMod 2) G] (h : Core S s X) (u : ↥X) (e : Quad G) :
    (target S s u e).val + (h.first u e).val = u.val + (h.second u e).val := by
  by_cases he : e ∈ row (cut S s X) u.val
  · simp only [target,first,second,dite_eq_left he]
    obtain ⟨hf,eq⟩ := mem_row.mp he
    rw [← eq]
    exact cross (mem_edges.mp (cut_sub hf)).2.2.2.2.2.1
  simp only [target,first,second,dite_eq_right he]

variable [Fintype G]

theorem target_push (S : Finset G) (s : ℝ) (u v : ↥X) :
    push (uniform (row (cut S s X) u.val)) (target S s u) v =
      (((row (cut S s X) u.val).filter fun e => e.2.1 = v.val).card:ℝ) /
        (row (cut S s X) u.val).card :=
  uniform_push (row (cut S s X) u.val) (target S s u) (fun e => e.2.1) (fun e he => by simp only [target,dite_eq_left he]) v

theorem Core.first_push (h : Core S s X) (u : ↥X) (x : ↥S) :
    push (uniform (row (cut S s X) u.val)) (h.first u) x =
      (((row (cut S s X) u.val).filter fun e => e.2.2.1 = x.val).card:ℝ) /
        (row (cut S s X) u.val).card :=
  uniform_push (row (cut S s X) u.val) (h.first u) (fun e => e.2.2.1) (fun e he => by simp only [first,dite_eq_left he]) x

theorem Core.second_push (h : Core S s X) (u : ↥X) (y : ↥S) :
    push (uniform (row (cut S s X) u.val)) (h.second u) y =
      (((row (cut S s X) u.val).filter fun e => e.2.2.2 = y.val).card:ℝ) /
        (row (cut S s X) u.val).card :=
  uniform_push (row (cut S s X) u.val) (h.second u) (fun e => e.2.2.2) (fun e he => by simp only [second,dite_eq_left he]) y

end
end FourierDim.Edges
