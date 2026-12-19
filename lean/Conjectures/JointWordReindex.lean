import Conjectures.JointWordMeshKernel

/-! The finite marked transition respects any bijection of the slots,
including bijections depending on the observed array. At a split the
new slot is matched with the new slot. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

variable {P G : Type} {m : ℕ} [NeZero m]

def rearrange (σ : Perm P) (z : SlotState P G) : SlotState P G :=
  (z.1 ∘ σ,z.2 ∘ σ)

def SymmetricSlots (F : SlotTest P G) :=
  ∀ (σ : Perm P) (z : SlotState P G), F (rearrange σ z) = F z

omit [NeZero m] in
theorem pool_reindex [AddCommGroup G] (σ : Perm P) (x : P → G) (i j : P) :
    pool i j (x ∘ σ) = pool (σ i) (σ j) x ∘ σ := by
  funext t
  simp [pool]

omit [NeZero m] in
theorem branch_reindex [AddCommGroup G] (σ : Perm P) (x : P → G) (i : P) (a : G) :
    branch i a (x ∘ σ) = branch (σ i) a x ∘ Equiv.optionCongr σ := by
  funext t
  cases t <;> simp [branch,spike]

variable (e : Option P ≃ P)

theorem play_reindex [AddCommGroup G] (σ : Perm P) (z : SlotState P G) (p : P × P)
    (a : G) (u : ℝ) :
    ∃ τ : Perm P, play e p (rearrange σ z) u a =
      rearrange τ (play e (σ p.1,σ p.2) z u a) := by
  by_cases hi : p.1 = p.2
  · refine ⟨e.symm.trans ((Equiv.optionCongr σ).trans e),?_⟩
    simp only [play,hi,ite_true,rearrange,Function.comp_apply,branch_reindex]
    ext t <;> simp
  refine ⟨σ,?_⟩
  simp [play,hi,rearrange,pool_reindex]

variable {H : SlotTest P (ZMod m)}

omit [NeZero m] in
theorem SymmetricSlots.pair (h : SymmetricSlots H) (σ : Perm P)
    (z : SlotState P (ZMod m)) (p : P × P) (D : ℕ) :
    meshTerm e D H (rearrange σ z) p = meshTerm e D H z (σ p.1,σ p.2) := by
  have ht (a : ZMod m) (u : ℝ) : H (play e p (rearrange σ z) u a) =
      H (play e (σ p.1,σ p.2) z u a) := by
    obtain ⟨τ,hτ⟩ := play_reindex e σ z p a u
    rw [hτ,h]
  simp only [meshTerm,offsetPlay,ht]
  rfl

omit [NeZero m] in
theorem SymmetricSlots.K (h : SymmetricSlots H) (D : ℕ) :
    SymmetricSlots (meshKernel e D H) := by
  intro σ z
  unfold meshKernel
  simp_rw [h.pair e σ z]
  exact (Equiv.prodCongr σ σ).tsum_eq (meshTerm e D H z)

omit [NeZero m] in
theorem SymmetricSlots.iterate (h : SymmetricSlots H) (D r : ℕ) :
    SymmetricSlots ((meshKernel e D)^[r] H) := by
  induction r with
  | zero => exact h
  | succ r ih => rw [Function.iterate_succ_apply']; exact ih.K e D

end
end FerayNonpower.Joint
