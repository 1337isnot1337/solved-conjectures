import Conjectures.CageShiftStep

namespace MooreGap.Cage.Shift
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {r R j k : ℕ} {x y z a : V}

def Close (G : SimpleGraph V) (R : ℕ) (x y : V) : Prop :=
  ∃ p : G.Walk x y, p.length ≤ R

theorem Close.mono (h : Close G k x y) (le : k ≤ R) : Close G R x y := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,hp.trans le⟩

theorem Close.link (h : Close G k x y) (e : G.Adj y z) : Close G (k+1) x z := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.concat e,by rw [SimpleGraph.Walk.length_concat]; omega⟩

theorem Close.join (h : Close G k x y) (seg : Segment G j y z) : Close G (k+j) x z := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,len,_⟩ := seg
  exact ⟨p.append q,by rw [SimpleGraph.Walk.length_append]; omega⟩

theorem Segment.shorten (seg : Segment G (j+1) x y) (hg : Long G r) (le : j+1 ≤ r) :
    Segment G j (toward G r x y) y := by
  obtain ⟨p,len,rp⟩ := seg
  rw [hg.turn (len.trans_le le) rp]
  cases p with
  | nil => simp at len
  | cons e p =>
    rw [SimpleGraph.Walk.snd_cons]
    exact ⟨p,Nat.succ.inj len,rp.2⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {d : ℕ} {D : Matrix V V ℝ}

theorem local_sum (hg : Long G r) (reg : G.IsRegularOfDegree d)
    (le : j+3 ≤ r) (seg : Segment G (j+1) x y)
    (comm : (G.adjMatrix ℝ * D) x y = (D * G.adjMatrix ℝ) x y) :
    ∑ q ∈ extensions G r (x,y), H G r D q = (↑(d-1:ℕ) : ℝ) * H G r D (x,y) := by
  have short : j+1 ≤ r := by omega
  have h : (∑ b ∈ outside G r y x, D x b) - ∑ a ∈ outside G r x y, D a y = H G r D (x,y) := by
    rw [adjMatrix_mul_apply,mul_adjMatrix_apply] at comm
    have l := sum_erase_add (G.neighborFinset x) (fun a => D a y)
      ((G.mem_neighborFinset _ _).mpr (seg.adj hg short))
    have t := sum_erase_add (G.neighborFinset y) (fun b => D x b)
      ((G.mem_neighborFinset _ _).mpr ((seg.rev hg short).adj hg short))
    unfold outside H
    dsimp only
    linarith
  calc
    _ = ∑ q ∈ extensions G r (x,y), (D x q.2 - D q.1 y) := by
      apply sum_congr rfl
      intro q hq
      have eq := (extend hg le (p:=(x,y)) (mem_shell.mpr seg) hq).2
      change D (inside G r q).1 q.2 - D q.1 (inside G r q).2 = _
      rw [eq]
    _ = _ := by
      rw [← h,extensions,sum_product]
      dsimp only
      simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
        outside_card reg hg short seg,outside_card reg hg short (seg.rev hg short),mul_sub]
end
end MooreGap.Cage.Shift
