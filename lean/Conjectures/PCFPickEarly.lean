import Conjectures.PCFPickSwap

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {D : Type} [Fintype D] {S : Finset D} {w : Equiv.Perm D} {x : D} {J : ℕ}

def earlier (S : Finset D) (w : Equiv.Perm D) (x : D) :=
  S.filter fun y => rankAt w y < rankAt w x

def early (S : Finset D) (J : ℕ) (w : Equiv.Perm D) :=
  S.filter fun x => (earlier S w x).card < J

theorem early_size (S : Finset D) (J : ℕ) (w : Equiv.Perm D) : (early S J w).card ≤ J := by
  classical
  by_cases h : (early S J w).Nonempty
  · obtain ⟨x,hx,le⟩ := (early S J w).exists_max_image (rankAt w) h
    have sub : early S J w ⊆ insert x (earlier S w x) := by
      intro y hy
      rcases (le y hy).eq_or_lt with e|lt
      · exact mem_insert.mpr (Or.inl (rank_inj w e))
      exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨(mem_filter.mp hy).1,lt⟩))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (mem_filter.mp hx).2)
  simp [not_nonempty_iff_eq_empty.mp h]

theorem earlier_size (e : Equiv.Perm D) (h : ∀ i, i ∈ S ↔ e i ∈ S) :
    (earlier S (reorder e w) x).card = (earlier S w (e x)).card := by
  refine card_bij' (fun i _ => e i) (fun i _ => e.symm i) ?_ ?_
    (fun i _ => e.symm_apply_apply i) (fun i _ => e.apply_symm_apply i)
  · intro i hi
    exact mem_filter.mpr ⟨(h i).mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  · intro i hi
    have g := (mem_filter.mp hi).2
    apply mem_filter.mpr
    rw [h, e.apply_symm_apply]
    refine ⟨(mem_filter.mp hi).1,?_⟩
    change rankAt w (e (e.symm i)) < rankAt w (e x)
    rwa [e.apply_symm_apply]

end
end PCF
