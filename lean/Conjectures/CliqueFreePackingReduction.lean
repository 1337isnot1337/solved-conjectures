import Conjectures.CliqueFreePackingPrefix
import Conjectures.CliqueFreePackingNeighborhood

/-! At the prescribed order, reduce the packing theorem to constructing
the histories of the surviving resources and the pruning estimates.
The stopping time and the degree bound for neighborhoods are derived here. -/

namespace CliqueFreePacking.Sampling
open Finset Iteration Real Filter
open scoped Classical
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}

def Finished (a d θ E : ℝ) (T : ℕ) (G : SimpleGraph V) (parts : B → Finset V)
    (D : B → Board k V) (x : Cell B k V → ℝ) : Prop :=
  (∀ b, (D b).part = parts b) ∧ SafeOld G D ∧
  (∀ t, 0 ≤ x t) ∧ (∀ t, d^(3/4:ℝ) * x t ≤ 1) ∧
  (∀ b, ∀ t ∈ support D b, 0 < x t → ∑ u ∈ conflicts G D (closed G D) t, x u ≤ log d) ∧
  (∀ b, Nonempty (Prefix a (log d) θ E T D x b))

theorem reduction (a : ℝ) (ha : 0 ≤ a) :
    ∀ᶠ d : ℝ in atTop,
      let C := 1000 * exp a
      let k := ⌈C*d/log d⌉₊
      let θ := d ^ (-(1/40) : ℝ)
      let E := θ ^ (3/2 : ℝ)
      ∃ T, FirstStop (log d) θ T ∧ Parameters a (log d) θ E T ∧
        0 < k ∧ C*d ≤ (k:ℝ)*log d ∧
        ∀ {B V : Type} [Fintype B] [Fintype V] (G : SimpleGraph V) (parts : B → Finset V),
          (∀ v, ∃! b, v ∈ parts b) → Degree G d →
          (∀ b t, b ≠ t → ∀ u ∈ parts t, ∀ v ∈ parts b, ∀ w ∈ parts b,
            G.Adj v u → G.Adj w u → v = w) →
          (∃ (D : B → Board k V) (x : Cell B k V → ℝ), Finished a d θ E T G parts D x) →
          ∃ P : Fin k → Set V, (∀ v, ∃! i, v ∈ P i) ∧
            (∀ i b, ∃! v, v ∈ P i ∧ v ∈ parts b) ∧
            (∀ i, (P i).Pairwise fun v u => ¬ G.Adj v u) := by
  filter_upwards [successful_prefix,stopping_parameters ha,
    order_size (show 0 < 1000 * exp a by positivity),eventually_ge_atTop (1:ℝ)]
    with d finish stop size hd
  obtain ⟨T,stop,_,_,params⟩ := stop
  obtain ⟨hk,upper,lower⟩ := size
  refine ⟨T,stop,params,hk,lower,?_⟩
  intro B V _ _ G parts unique degree matching history
  obtain ⟨D,x,eq,old,hx,cell,nbr,r⟩ := history
  have hp : ∀ v, ∃! b, v ∈ (D b).part := by simpa only [eq] using unique
  have hm : CoverMatching G D := by simpa only [CoverMatching,eq] using matching
  have ord := upper.trans (pow_le_pow_right₀ hd (show 2 ≤ (3:ℕ) by decide))
  have simp_deg (b : B) : ((closed G D b).card:ℝ) ≤ 1 + d^3 := by
    apply (closed_card hp degree b).trans
    rw [pow_succ]
    exact add_le_add_right (mul_le_mul_of_nonneg_right upper (by linarith : 0 ≤ d)) _
  obtain ⟨P,covers,transversals,indep,_⟩ := finish G D (closed G D) x params stop hp
    (closed_self G D) (fun _ _ => closed_sym) (local_of_safe old) hm simp_deg hk ord hx cell nbr
    (fun b => Classical.choice (r b))
  exact ⟨P,covers,by simpa only [eq] using transversals,indep⟩

end
end CliqueFreePacking.Sampling
