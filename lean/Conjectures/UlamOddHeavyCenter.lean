import Conjectures.UlamOddHeavyLabel
import Conjectures.UlamOddHeavyLaw

namespace Ulam.Odd.Align.Heavy
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d K n j : ℕ} {C t z N : ℝ}

variable {V Ω : Type} [DecidableEq V] {R Q F : System V}
    {P : Batch V} {l : Finset V → Finset V} {b : Ω → Finset V}
    {p : Finset V × Finset V} {L : ℝ}

variable [Fintype V] [Nonempty ↥F] {G : ↥F → Finset V}

omit [Nonempty ↥F] in
theorem bad_prob (r : Uniform (d+1) R) (h : Labels d R l L) (lo : 1 ≤ j) (hi : j ≤ d)
    (u : Uniform (d+1) F) (sub : ∀ i, G i ⊆ i.val)
    {S e : Finset V} (cs : S.card = j) (ce : e.card = d+1-j)
    {f : V → V} (hit' : hit R S e f) :
    prob (fun i => Bad R l S (e.image f) (G i)) ≤
      ((j:ℝ)+L^2)*(Fintype.card V:ℝ)^d/F.card := by
  have a : (e.image f).card = d+1-j := (card_image_of_injOn
    (hit.full r (by omega) hit').2).trans ce
  let J := univ.filter fun i => Bad R l S (e.image f) (G i)
  refine (prob_mono (F:=fun i => i ∈ J) (fun _ v => mem_filter.mpr ⟨mem_univ _,v⟩)).trans ?_
  rw [Embed.prob_mem,Fintype.card_coe]
  exact div_le_div_of_nonneg_right (bad_count r h lo hi a hit' cs u sub) (by positivity)

theorem center_fail (r : Uniform (d+1) R) (h : Labels d R l L) (lo : 1 ≤ j) (hi : j ≤ d)
    (u : Uniform (d+1) F) (sub : ∀ i, G i ⊆ i.val) (size : ∀ i, (G i).card = j)
    (ce : p.2.card = d+1-j) (P : Batch V) (f : V → V) :
    prob (fun g : Finset V → ↥F =>
      hit R (G (g p.1)) p.2 f ∧ ¬ GoodDraw R l P G p g f) ≤
      (cores P).card*(((j:ℝ)+L^2)*(Fintype.card V:ℝ)^d/F.card) *
        prob (fun g : Finset V → ↥F => hit R (G (g p.1)) p.2 f) := by
  let E (i) := hit R (G i) p.2 f
  let B (i k) := Bad R l (G i) (p.2.image f) (G k)
  let A (c : Finset V) (g : Finset V → ↥F) := c ≠ p.1 ∧ E (g p.1) ∧ B (g p.1) (g c)
  have cover (g : Finset V → ↥F) (v : hit R (G (g p.1)) p.2 f ∧ ¬ GoodDraw R l P G p g f) :
      ∃ c ∈ cores P, A c g := by
    obtain ⟨m,w⟩ := v
    unfold GoodDraw at w
    push Not at w
    obtain ⟨c,hc,ne,k⟩ := w
    exact ⟨c,hc,ne,m,k⟩
  refine (prob_mono cover).trans ((prob_exists _ A).trans ?_)
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro c _
  by_cases ne : c ≠ p.1
  · refine (prob_mono (E:=A c) (F:=fun g => E (g p.1) ∧ B (g p.1) (g c))
      (fun _ v => v.2)).trans (two_draws ne E B ?_)
    exact fun i a => bad_prob r h lo hi u sub (size i) ce a
  have z : prob (A c) = 0 := by simp [A,ne,prob,avg_const]
  rw [z]
  exact mul_nonneg (by positivity) (prob_nonneg _)

end
end Ulam.Odd.Align.Heavy
