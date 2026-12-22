import Conjectures.UlamPermute
import Conjectures.UnavoidablePartite

/-! Specialize the unavoidable hypergraph theorem to triples and extend
its injections to full vertex permutations on each host. -/

namespace Ulam
open Finset Filter
open scoped Classical
noncomputable section

theorem dense : ∃ c : ℝ, 0 < c ∧ ∀ {k n m : ℕ} {H : Fin k → System (Fin n)},
    Inputs H m → 0 < k → 1 < n → n^2 ≤ m →
      ∃ F, Piece H F ∧ c * min ((m:ℝ)^(3/2:ℝ)/n^(5/2:ℝ)) ((m:ℝ)^(1/3:ℝ)) ≤ F.card := by
  obtain ⟨c,pc,all⟩ :=
    UnavoidablePartite.lower_bound (r:=3) (c:=1) (by decide) (by norm_num)
  refine ⟨c,pc,?_⟩
  intro k n m H hosts hk hn hm
  have cap := hosts.bound hk
  rw [Fintype.card_fin] at cap
  obtain ⟨A,fi,T,_,_,size,copies⟩ := all n m hn
    (by norm_num; exact_mod_cast hm) cap
  obtain ⟨F,sub,eq⟩ := common_piece (H:=H) hk T
    (fun i => copies _ (hosts i).1 (hosts i).2)
  refine ⟨F,sub,?_⟩
  rw [eq]
  norm_num [UnavoidablePartite.target] at size
  exact size

end
end Ulam
