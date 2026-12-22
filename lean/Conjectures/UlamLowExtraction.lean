import Conjectures.UlamLowChoose
import Conjectures.UlamLowStats

/-! Combine the choices of roles for all k hosts in the low-degree alternative. -/

namespace Ulam.Low
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Many UnavoidablePartite UnavoidableBranching
variable {n m k : ℕ} {i j : Fin k} {A : System (Fin n)}
  {S : Side n} {x y z : Fin n} {u v w : ℝ}


theorem extraction (hk : 4 ≤ k) : Extract k := by
  filter_upwards [partner_margin hk,eventually_gt_atTop 1] with n bound hn
  intro m H h _ win i R sub size cap low
  have nn : 1 < (n:ℝ) := by exact_mod_cast hn
  have pl := log_pos nn
  have pc : 0 ≤ outer k n m := by unfold outer p; positivity
  have one (j : Fin k) :
      ∃ S : Side n, m ≤ 200*S.card ∧ Partite S ∧ (∀ f ∈ S, edge f ∈ H j) ∧
        (∀ x, ((S.filter fun f => f 1 = x).card:ℝ) ≤ yCap n m i j) ∧
        (∀ x, ((S.filter fun f => f 0 = x).card:ℝ) ≤ xCap n m i j) ∧
        (∀ x, ((S.filter fun f => f 2 = x).card:ℝ) ≤ xCap n m i j) ∧
        ∀ x z, ((S.filter fun f => f 0 = x ∧ f 2 = z).card:ℝ) ≤ pairCap n i j := by
    by_cases eq : j = i
    · subst j
      obtain ⟨S,cnt,part,into,middle⟩ := inner (h i).1 low
      simp only [yCap,xCap,pairCap,↓reduceIte]
      exact ⟨S,cnt,part,into,vertex_bound (u:=(s m)^2/log n) part into 1 (by positivity) middle,
        vertex_bound (u:=(n:ℝ)^2) part into 0 (by positivity) (fun _ _ => vertex_max (h i).1 _),
        vertex_bound (u:=(n:ℝ)^2) part into 2 (by positivity) (fun _ _ => vertex_max (h i).1 _),
        pair_bound part into (by positivity) (pair_max (h i).1 part)⟩
    have tr : Triple (R j) := fun _ he => (h j).1 _ (sub j he)
    obtain ⟨S,cnt,part,into,good⟩ := other tr nn (cap j eq) (size j) (bound win)
    simp only [yCap,xCap,pairCap,ite_eq_right eq]
    exact ⟨S,cnt,part,fun f hf => sub j (into f hf),
      vertex_bound part into 1 pc (fun _ _ => cap j eq _),
      vertex_bound part into 0 pc (fun _ _ => cap j eq _),
      vertex_bound part into 2 pc (fun _ _ => cap j eq _),
      pair_bound part into (by positivity) good⟩
  choose S size part fits ys xs zs pairs using one
  exact ⟨S,⟨size,ys,xs,zs,pairs⟩,part,fits⟩

end
end Ulam.Low
