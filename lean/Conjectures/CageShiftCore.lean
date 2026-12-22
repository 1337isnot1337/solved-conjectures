import Conjectures.CageShiftEdge
import Conjectures.CageShiftCard

namespace MooreGap.Cage.Shift
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d r j : ℕ} {x y : V} {D : Matrix V V ℝ}

variable {o u v : V} {R k t : ℕ}

theorem local_shift (hg : Long G r) (reg : G.IsRegularOfDegree d) (hd : 2 ≤ d)
    (comm : ∀ a b, Close G R o a → Close G R o b →
      (G.adjMatrix ℝ * D) a b = (D * G.adjMatrix ℝ) a b)
    (le : j+1+2*k ≤ r) (room : t+k+1 ≤ R) (cu : Close G t o u) (cv : Close G t o v)
    (seg : Segment G (j+1) u v)
    (zero : ∀ a b, Close G R o a → Close G R o b → Segment G (j+2*k) a b → D a b = 0) :
    H G r D (u,v) = 0 := by
  induction k generalizing j u v t with
  | zero =>
    have short : j+1 ≤ r := by omega
    have rev := seg.rev hg short
    have left := (cu.link (seg.adj hg short)).mono (show t+1 ≤ R by omega)
    have right := (cv.link (rev.adj hg short)).mono (show t+1 ≤ R by omega)
    have a := zero _ _ left (cv.mono (by omega)) (seg.shorten hg short)
    have b := zero _ _ (cu.mono (by omega)) right ((rev.shorten hg short).rev hg (by omega))
    exact sub_eq_zero.mpr (a.trans b.symm)
  | succ k ih =>
    have sum : ∑ q ∈ extensions G r (u,v), H G r D q = 0 := by
      apply sum_eq_zero
      intro q hq
      have h := (extend hg (j:=j) (p:=(u,v)) (by omega) (mem_shell.mpr seg) hq).1
      obtain ⟨e,f⟩ := mem_product.mp hq
      apply ih (j:=j+2) (t:=t+1) (by omega) (by omega)
        (cu.link (mem_outside.mp e).2) (cv.link (mem_outside.mp f).2) (mem_shell.mp h)
      rw [show j+2+2*k = j+2*(k+1) by omega]
      exact zero
    rw [local_sum hg reg (by omega : j+3 ≤ r) seg
      (comm u v (cu.mono (by omega)) (cv.mono (by omega)))] at sum
    have pos : 0 < d-1 := by omega
    exact (mul_eq_zero.mp sum).resolve_left (by positivity)

theorem near_bad {B : Finset V} (h : x ∈ around G B k) : ∃ y ∈ B, Close G k x y := by
  induction k generalizing x with
  | zero => exact ⟨x,h,.nil,le_rfl⟩
  | succ k ih =>
    rw [around] at h
    rcases mem_union.mp h with h|h
    · obtain ⟨y,hy,c⟩ := ih h
      exact ⟨y,hy,c.mono (by omega)⟩
    · obtain ⟨a,ha,e⟩ := mem_biUnion.mp h
      obtain ⟨y,hy,p,l⟩ := ih ha
      exact ⟨y,hy,p.cons ((G.mem_neighborFinset _ _).mp e).symm,Nat.succ_le_succ l⟩
end
end MooreGap.Cage.Shift
