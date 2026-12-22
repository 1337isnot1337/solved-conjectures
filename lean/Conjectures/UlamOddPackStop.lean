import Conjectures.UlamOddPackExtend

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}
open Duo

namespace Low
variable [DecidableEq V] {C T U : Finset V} {G M : System V} {p i j : ℕ} {u : Equiv.Perm V}

def Stop (r p : ℕ) (A B : System V) (T : Finset V) :=
  ∀ U : Finset V, U.card < r → Available A U.card p →
    ∀ M ⊆ avoid (around B U) T, Matching M → M.card < p

theorem stop (a : Uniform r A) (b : Uniform r B) (pr : 0 < r) (hp : 2*r ≤ p)
    (miss : ¬ Hit A B h) :
    ∃ W C T : Finset V, W.card ≤ r*h ∧ T.card ≤ r*h ∧ p*C.card ≤ 2*r*h ∧
      Stop r p (avoid A W) (avoid B C) T := by
  obtain ⟨F,⟨fs,⟨u,into⟩,C,thin,cap⟩,top⟩ := pack_max A B r p
  have l : F.card < h := lt_of_not_ge (fun g => miss
    (Hit.symm ⟨F,fs,u,into,by exact_mod_cast g⟩))
  have suppBound := (support_bound (F := F) (fun e he => b _ (fs he))).trans
    ((Nat.mul_le_mul_right r l.le).trans (mul_comm h r).le)
  refine ⟨(supp F).map u.toEmbedding,C,supp F,by rwa [card_map],suppBound,
    cap.trans (Nat.mul_le_mul_left _ l.le),?_⟩
  intro U lt av M sub mat
  by_contra! many
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < M.card by omega)
  have dis := (mem_avoid.mp (mem_around.mp (mem_avoid.mp (sub hf)).1).2).2
  have d : Disjoint U C := dis.mono_left subset_union_right
  have ms : M ⊆ avoid (around B U) (supp F) := by
    intro e he
    obtain ⟨i,j⟩ := mem_avoid.mp (sub he)
    obtain ⟨q,w⟩ := mem_around.mp i
    exact mem_avoid.mpr ⟨mem_around.mpr ⟨q,(mem_avoid.mp w).1⟩,j⟩
  obtain ⟨L,g,k⟩ := grow a b hp fs into thin cap d lt av ms mat many
  exact k.not_ge (top L g)

def outside (B : System V) (T U : Finset V) := avoid (around B U) T

theorem out_mem {e : Finset V} :
    e ∈ outside B T U ↔ (Disjoint e U ∧ e ∪ U ∈ B) ∧ Disjoint e T := by
  rw [outside,mem_avoid,mem_around]

theorem out_uniform (b : Uniform r B) (T U : Finset V) :
    Uniform (r-U.card) (outside B T U) := fun _ he => b.around U _ (mem_avoid.mp he).1

theorem out_mono {W : Finset V} (sub : T ⊆ W) : outside B W U ⊆ outside B T U :=
  avoid_small sub

end Low

end
end Ulam.Odd
