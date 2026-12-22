import Conjectures.UlamOddHeavyMass
import Conjectures.UlamOddHeavyReceive

namespace Ulam.Odd.Align
open Finset Function Real Heavy
open scoped Classical
noncomputable section

/-- A large set of target edges on high-degree j-subsets gives a full-size
alignment. This applies without a prior assumption on the vertex degrees. -/
theorem concentrated {d K n j : ℕ} {C t z N : ℝ} {Q R F : System (Fin n)}
    {l : Finset (Fin n) → Finset (Fin n)}
    (s : Scale d K n C t z N) (a : Source d C t Q) (r : Target d K C t z R l)
    (lo : 1 ≤ j) (hi : j ≤ d) (sub : F ⊆ R) (large : (R.card:ℝ) ≤ 2*d*F.card)
    (marked : ∀ e ∈ F, ∃ b ⊆ e, b.card = j ∧
      (R.card:ℝ)*(t/n)^j/N^1000 ≤ codegree R b) :
    Embed.Found Q R l ((height n t:ℝ)/(4:ℝ)^(d+1)) := by
  have nn := s.npos
  have p := s.pos
  have t' := s.tpos
  have fp : (0:ℝ) < F.card := by
    have e := lt_of_lt_of_le (by positivity : 0 < (n:ℝ)^d*t^(d+1)) (marked_mass s r large)
    exact pos_of_mul_pos_right e (by positivity)
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by exact_mod_cast nn)
  let : Nonempty ↥F := Finset.nonempty_coe_sort.mpr (card_pos.mp (by exact_mod_cast fp))
  choose G B k using fun i : ↥F => marked i.val i.property
  obtain ⟨P,q,c,mass,cost⟩ := many s a lo hi
  have h : Labels d R l N := ⟨fun _ m => (r.light _ m).trans s.labels,
    fun v i m => (r.bound v i m).trans s.labels⟩
  refine receive r.uniform h lo hi (fun e he => r.uniform e (sub he)) B (fun i => (k i).1)
    a.uniform q ?_ ?_ (fun i => (k i).2) ?_
  · rw [Fintype.card_fin]
    exact center_error s r large hi c fp
  · rw [Fintype.card_fin]
    exact map_error s q cost
  rw [Fintype.card_fin]
  exact income s r hi mass

end
end Ulam.Odd.Align
