import Conjectures.ABSSLabelFamily

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Board

def reach (G : Board V) : ℕ → V → V → Prop
  | 0, A, C => A = C
  | k+1, A, C => ∃ D, reach G k A D ∧ C ∈ Label.read G D

def ball (G : Board V) (k : ℕ) (A : V) := univ.filter (G.reach k A)

def Reads {T : Type} (G : Board V) (k : ℕ) (A : V) (E : (V → T) → Prop) : Prop :=
  ∀ x y, (∀ z, G.reach k A (G.g z) → x z = y z) → (E x ↔ E y)

variable {A C D : V} {k l : ℕ} {B d Q : ℝ}

@[simp] theorem mem_ball : C ∈ G.ball k A ↔ G.reach k A C := by simp [ball]

theorem reach_refl (G : Board V) (k : ℕ) (A : V) : G.reach k A A := by
  induction k with
  | zero => exact rfl
  | succ k ih => exact ⟨A,ih,by simp⟩

theorem reach_next (a : G.reach k A C) (b : G.linked C D) : G.reach (k+1) A D :=
  ⟨C,a,Label.mem_read.mpr (Or.inr b)⟩

theorem reach_linked (h : G.linked A C) : G.reach 1 A C :=
  reach_next (G.reach_refl 0 A) h

theorem reach_trans (a : G.reach k A C) (b : G.reach l C D) : G.reach (k+l) A D := by
  induction l generalizing D with
  | zero =>
    change C = D at b
    exact b ▸ a
  | succ l ih =>
    obtain ⟨c,hc,m⟩ := b
    exact ⟨c,ih hc,m⟩

theorem reach_symm (h : G.reach k A C) : G.reach k C A := by
  induction k generalizing C with
  | zero => exact Eq.symm h
  | succ k ih =>
    obtain ⟨c,hc,m⟩ := h
    have d : G.reach 1 C c := ⟨C,G.reach_refl 0 C,Label.read_sym G _ _ m⟩
    rw [Nat.add_comm]
    exact reach_trans d (ih hc)

theorem reach_mono (h : G.reach k A C) (s : k ≤ l) : G.reach l A C := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le s
  exact reach_trans h (G.reach_refl j C)

end Board

end
end ABSS
