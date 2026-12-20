import Conjectures.YanPengSharpConnected
import Conjectures.YanPengSharpPigeonhole
import Conjectures.YanPengSharpGap
import Conjectures.YanPengSharpScales

/-! An explicit finite witness for every admissible t.
The number of parts is the ceiling of the (r−1)st root of t. -/

namespace YanPengSparsePerfection
namespace Sharp
open Finset

variable {r t h m n : ℕ} {U K : Finset (Fin t)}

theorem counterexample (hr : 3 ≤ r) (ht : r+1 ≤ t) (big : (2*r)^2 ≤ t) :
    ∃ U K : Finset (Fin t), U.card = coreSize r t ∧ K ⊆ U ∧ K.card + 1 = r ∧
      IsUniform r (pattern r U K) ∧ Connected (pattern r U K) ∧
      (∀ v, ∃ e ∈ pattern r U K, v ∈ e ∧ K ⊆ e) ∧
      ((pattern r U K).card:ℝ) ≤ ((2*(r:ℝ))^r+1)*(t:ℝ)^((r:ℝ)/(r-1)) ∧
      ¬ Embeds (pattern r U K) (host r ⌈root r t⌉₊ (r^2*t^2)) ∧
      dval r (t-1) < lagrangian r (host r ⌈root r t⌉₊ (r^2*t^2)) := by
  have pt : 1 ≤ t := by omega
  have fits : coreSize r t ≤ (univ : Finset (Fin t)).card := by
    simpa only [card_univ,Fintype.card_fin] using core_fits hr pt big
  obtain ⟨U,_,hu⟩ := exists_subset_card_eq fits
  have room : r ≤ U.card := hu.symm ▸ core_size_lower hr pt
  obtain ⟨K,sub,hk⟩ := exists_subset_card_eq (show r-1 ≤ U.card by omega)
  have size : K.card + 1 = r := by omega
  refine ⟨U,K,hu,sub,size,uniform sub size,connected (by omega) sub size room,
    hub sub size room,?_,forbidden ?_ K _,host_beats (by omega) ht (parts_ge hr t) le_rfl⟩
  · refine le_trans ?_ (scales hr pt)
    rw [← hu]
    exact_mod_cast pattern_le sub r
  rw [hu,coreSize]
  exact Nat.lt_succ_self _

end Sharp
end YanPengSparsePerfection
