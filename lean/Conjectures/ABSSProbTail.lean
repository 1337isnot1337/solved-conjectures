import Conjectures.ABSSProbLoss

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] {p : V → S → ℝ}
variable {I : Type} {T : Finset I} {c : I → ℝ} {kill : I → V → S → Prop} {b v t : ℝ}

theorem survive_upper
    (hp : ∀ z s, 0 ≤ p z s) (hs : ∀ z, ∑ s, p z s = 1) (hc : ∀ i ∈ T, 0 ≤ c i)
    (cap : ∀ z s, (∑ i ∈ T, if kill i z s then c i else 0) ≤ b)
    (charge : (∑ i ∈ T, c i * ∑ z, chance (p z) (kill i z)) ≤ v)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (small : t * b ≤ 1) (η : ℝ) :
    chance (law p) (fun ω => avg (law p) (survive T c kill) + η ≤ survive T c kill ω) ≤
      exp (t^2 * b * v - t * η) :=
  (survive_envelope hc kill).upper hp hs cap ((damage_total p T c kill).trans_le charge)
    hb ht small η

theorem survive_lower
    (hp : ∀ z s, 0 ≤ p z s) (hs : ∀ z, ∑ s, p z s = 1) (hc : ∀ i ∈ T, 0 ≤ c i)
    (cap : ∀ z s, (∑ i ∈ T, if kill i z s then c i else 0) ≤ b)
    (charge : (∑ i ∈ T, c i * ∑ z, chance (p z) (kill i z)) ≤ v)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (small : t * b ≤ 1) (η : ℝ) :
    chance (law p) (fun ω => survive T c kill ω ≤ avg (law p) (survive T c kill) - η) ≤
      exp (t^2 * b * v - t * η) :=
  (survive_envelope hc kill).lower hp hs cap ((damage_total p T c kill).trans_le charge)
    hb ht small η

theorem survive_tail
    (hp : ∀ z s, 0 ≤ p z s) (hs : ∀ z, ∑ s, p z s = 1) (hc : ∀ i ∈ T, 0 ≤ c i)
    (cap : ∀ z s, (∑ i ∈ T, if kill i z s then c i else 0) ≤ b)
    (charge : (∑ i ∈ T, c i * ∑ z, chance (p z) (kill i z)) ≤ v)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (small : t * b ≤ 1) (η : ℝ) :
    chance (law p) (fun ω => η ≤ |survive T c kill ω - avg (law p) (survive T c kill)|) ≤
      2 * exp (t^2 * b * v - t * η) :=
  (survive_envelope hc kill).tail hp hs cap ((damage_total p T c kill).trans_le charge)
    hb ht small η

end
end ABSS
