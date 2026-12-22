import Conjectures.CageShiftDefs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace MooreGap.Cage.Shift
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d r j : ℕ} {x y : V} {D : Matrix V V ℝ}

theorem commute_step (hg : Long G r) (le : j+1 ≤ r) (seg : Segment G (j+1) x y)
    (comm : G.adjMatrix ℝ * D = D * G.adjMatrix ℝ) :
    (∑ b ∈ outside G r y x, D x b) - ∑ a ∈ outside G r x y, D a y = H G r D (x,y) := by
  have eq := congrArg (fun M : Matrix V V ℝ => M x y) comm
  change (G.adjMatrix ℝ * D) x y = (D * G.adjMatrix ℝ) x y at eq
  rw [adjMatrix_mul_apply,mul_adjMatrix_apply] at eq
  have l := sum_erase_add (G.neighborFinset x) (fun a => D a y)
    ((G.mem_neighborFinset _ _).mpr (seg.adj hg le))
  have t := sum_erase_add (G.neighborFinset y) (fun b => D x b)
    ((G.mem_neighborFinset _ _).mpr ((seg.rev hg le).adj hg le))
  unfold outside H
  dsimp only
  linarith

theorem extension_sum (hg : Long G r) (reg : G.IsRegularOfDegree d)
    (comm : G.adjMatrix ℝ * D = D * G.adjMatrix ℝ)
    (le : j+3 ≤ r) {p : V × V} (hp : p ∈ shell G j) :
    ∑ q ∈ extensions G r p, H G r D q = (↑(d-1:ℕ) : ℝ) * H G r D p := by
  obtain ⟨x,y⟩ := p
  have seg : Segment G (j+1) x y := mem_shell.mp hp
  have short : j+1 ≤ r := by omega
  calc
    _ = ∑ q ∈ extensions G r (x,y), (D x q.2 - D q.1 y) := by
      apply sum_congr rfl
      intro q hq
      have eq := (extend hg le hp hq).2
      change D (inside G r q).1 q.2 - D q.1 (inside G r q).2 = _
      rw [eq]
    _ = _ := by
      rw [← commute_step hg short seg comm,extensions,sum_product]
      dsimp only
      simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
        outside_card reg hg short seg,outside_card reg hg short (seg.rev hg short),mul_sub]

theorem extension_sq (hg : Long G r) (reg : G.IsRegularOfDegree d) (hd : 2 ≤ d)
    (comm : G.adjMatrix ℝ * D = D * G.adjMatrix ℝ)
    (le : j+3 ≤ r) {p : V × V} (hp : p ∈ shell G j) :
    H G r D p ^ 2 ≤ ∑ q ∈ extensions G r p, H G r D q ^ 2 := by
  have seg := mem_shell.mp hp
  have short : j+1 ≤ r := by omega
  have h := sum_mul_sq_le_sq_mul_sq (extensions G r p) (fun _ => (1:ℝ)) (H G r D)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,extension_sum hg reg comm le hp,
    mul_pow] at h
  rw [extensions,card_product,outside_card reg hg short seg,
    outside_card reg hg short (seg.rev hg short),Nat.cast_mul,← sq] at h
  have pos : 0 < d-1 := by omega
  exact le_of_mul_le_mul_left h (by positivity)

theorem extension_abs (hg : Long G r) (reg : G.IsRegularOfDegree d)
    (comm : G.adjMatrix ℝ * D = D * G.adjMatrix ℝ)
    (le : j+3 ≤ r) {p : V × V} (hp : p ∈ shell G j) :
    (↑(d-1:ℕ) : ℝ) * |H G r D p| ≤ ∑ q ∈ extensions G r p, |H G r D q| := by
  have h := abs_sum_le_sum_abs (H G r D) (extensions G r p)
  rwa [extension_sum hg reg comm le hp,abs_mul,Nat.abs_cast] at h
end
end MooreGap.Cage.Shift
