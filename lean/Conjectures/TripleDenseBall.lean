import Conjectures.PackingBoundedCodegree

open Finset

namespace PackingBoundedCodegree
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Separated images have no edges and no common neighbors. -/
def Separated (H : SimpleGraph V) (σ : Equiv.Perm V) (S : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ¬ H.Adj (σ x) (σ y) ∧ ∀ w, H.Adj w (σ x) → ¬ H.Adj w (σ y)

theorem separated_exists (H : SimpleGraph V) [DecidableRel H.Adj]
    {d : ℕ} (hh : ∀ w, H.degree w ≤ d) (S : Finset V)
    (room : S.card * (1+d+d*d) < Fintype.card V) :
    ∃ σ : Equiv.Perm V, Separated H σ S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp [Separated]⟩
  | @insert a S ha ih =>
    have prior := lt_of_le_of_lt
      (Nat.mul_le_mul_right (1+d+d*d) (card_le_card (subset_insert a S))) room
    obtain ⟨σ,sep⟩ := ih prior
    let U := S.biUnion (fun x => ball2 H (σ x))
    have size : U.card < Fintype.card V := by
      apply lt_of_le_of_lt _ prior
      calc
        _ ≤ ∑ x ∈ S, (ball2 H (σ x)).card := card_biUnion_le
        _ ≤ ∑ _ ∈ S, (1+d+d*d) := sum_le_sum fun _ _ => card_ball2_le H d hh _
        _ = _ := by rw [sum_const,smul_eq_mul]
    obtain ⟨w,_,out⟩ := exists_mem_notMem_of_card_lt_card
      (show U.card < (univ : Finset V).card by rwa [card_univ])
    have far (x : V) (hx : x ∈ S) := far_of_notMem_ball2 H (z0:=σ x) (w:=w)
      (fun m => out (mem_biUnion.mpr ⟨x,hx,m⟩))
    obtain ⟨π,eq,keep⟩ := exists_place σ S a ha w (fun x hx => (far x hx).1.symm)
    refine ⟨π,?_⟩
    intro x hx y hy n
    rcases mem_insert.mp hx with rfl|ux <;> rcases mem_insert.mp hy with rfl|uy
    · exact False.elim (n rfl)
    · rw [eq,keep _ uy]
      exact ⟨fun h => (far _ uy).2.1 h.symm,fun z hz h => (far _ uy).2.2 z h.symm hz⟩
    · rw [eq,keep _ ux]
      exact ⟨(far _ ux).2.1,fun z hz => (far _ ux).2.2 z hz.symm⟩
    rw [keep _ ux,keep _ uy]
    exact sep _ ux _ uy n

omit [DecidableEq V] in
theorem Separated.load {H : SimpleGraph V} [DecidableRel H.Adj]
    {σ : Equiv.Perm V} {S : Finset V} (s : Separated H σ S)
    (F : SimpleGraph V) [DecidableRel F.Adj] {D : ℕ} (hf : ∀ x, F.degree x ≤ D) (w : V) :
    ∑ x ∈ S.filter (fun x => H.Adj w (σ x)), F.degree x ≤ D := by
  have cap : (S.filter (fun x => H.Adj w (σ x))).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨u,e⟩ := mem_filter.mp hx
    obtain ⟨v,f⟩ := mem_filter.mp hy
    exact Classical.byContradiction fun n => (s x u y v n).2 w e f
  apply (sum_le_sum fun x _ => hf x).trans
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ cap).trans_eq (one_mul _)
end
end PackingBoundedCodegree
