import Conjectures.TripleRatio

open Finset

namespace PackingBoundedCodegree
open scoped Classical
noncomputable section



open Real Filter

theorem combine (large : Large) {t : ℕ} (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      (F H : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel H.Adj]
      (D d : ℕ), 1 ≤ D → 1 ≤ d →
      (∀ v, F.degree v ≤ D) → (∀ v, H.degree v ≤ d) → TripleCodegreeLE F t →
      (D:ℝ)+1+C*D*d/log ((D:ℝ)+2) ≤ Fintype.card V → Packs F H := by
  obtain ⟨N,regime⟩ := eventually_atTop.1 ((dense ht).and large)
  let M := N+(t+1)^2+2
  let C : ℝ := 8*M+2*10^13
  have m : 0 < M := by unfold M; omega
  have mp : (0:ℝ) < M := by exact_mod_cast m
  have high : 2*10^13 ≤ C := by unfold C; linarith
  refine ⟨C,by unfold C; positivity,?_⟩
  intro V _ _ F H _ _ D d hD hd hF hH hc size
  have base : (1:ℝ) ≤ D := by exact_mod_cast hD
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d from hd)
  by_cases small : F.maxDegree ≤ M
  · have room := switching_room base dp mp (show 8*(M:ℝ) ≤ C by unfold C; linarith) size
    exact packs_of_two_mul_lt F H M d hd (fun v => (F.degree_le_maxDegree v).trans small)
      hH rfl (by exact_mod_cast room)
  have deg := F.maxDegree_le_of_forall_degree_le D hF
  have cutoff : N ≤ D := by unfold M at small; omega
  obtain ⟨short,long⟩ := regime D cutoff
  rcases lt_or_ge (Fintype.card V:ℝ) ((D:ℝ)^(1.45:ℝ)) with few|many
  · exact short F H d hd hF hH hc (dense_relax base dp high size) few
  have good := sparseRows hc (by unfold M at small; omega)
  have more : (2:ℝ) ≤ D := by exact_mod_cast (show 2 ≤ D by unfold M at small; omega)
  exact long F H good many hF (fun v => (Nat.cast_le.mpr (hH v)).trans
    (large_rate more dp high size))
end
end PackingBoundedCodegree
