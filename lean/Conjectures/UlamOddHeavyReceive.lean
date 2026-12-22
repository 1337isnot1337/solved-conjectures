import Conjectures.UlamOddHeavySuccess
import Conjectures.UlamOddHeavyMap

namespace Ulam.Odd.Align.Heavy
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d K n j : ℕ} {C t z N : ℝ}

variable {V Ω : Type} [DecidableEq V] {R Q F : System V}
    {P : Batch V} {l : Finset V → Finset V} {b : Ω → Finset V}
    {p : Finset V × Finset V} {L : ℝ}

variable [Fintype V] [Nonempty V] [Nonempty ↥F] {G : ↥F → Finset V}

theorem receive (r : Uniform (d+1) R) (h : Labels d R l L) (lo : 1 ≤ j) (hi : j ≤ d)
    (u : Uniform (d+1) F) (sub : ∀ i, G i ⊆ i.val) (size : ∀ i, (G i).card = j)
    (q : Uniform (d+1) Q) (a : Prepared Q P d j)
    (center : (cores P).card*(((j:ℝ)+L^2)*(Fintype.card V:ℝ)^d/F.card) ≤ 1/4)
    (rest : ((d+1-j:ℕ)*(support P).card/(Fintype.card V:ℝ)) +
      P.card*(L^2/Fintype.card V) ≤ 1/4)
    {v : ℝ} (rich : ∀ i, v ≤ codegree R (G i))
    {w : ℝ} (mass : w ≤ P.card*(v/(Fintype.card V:ℝ)^(d+1-j)/2)) :
    Embed.Found Q R l (w/(4:ℝ)^(d+1)) := by
  let T (ω : (Finset V → ↥F) × (V → V)) := P.filter (success R l P G ω)
  obtain ⟨ω,_,best⟩ := exists_max_image univ (fun ω => ((T ω).card:ℝ)) univ_nonempty
  obtain ⟨g,m⟩ := place r hi size a ω l
  refine (m.output_bound q r).mono (Subset.refl _) (Subset.refl _)
    (div_le_div_of_nonneg_right ?_ (by positivity))
  have ub : avg (fun s => ((T s).card:ℝ)) ≤ (T ω).card :=
    le_trans (avg_mono fun s => best s (mem_univ _)) (avg_const _).le
  unfold T at ub
  rw [avg_filter] at ub
  refine le_trans mass (le_trans ?_ ub)
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  refine success_prob r h lo hi u sub size a hp center ?_ rich
  rwa [(a.sizes _ hp).2]

end
end Ulam.Odd.Align.Heavy
