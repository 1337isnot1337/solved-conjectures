import Conjectures.UlamEmbedBins

namespace Ulam.Embed
open Finset Function PCF Real
open scoped Classical
noncomputable section

theorem prob_not {Ω : Type} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    prob (fun x => ¬ E x) = 1 - prob E := by
  apply eq_sub_of_add_eq
  unfold prob
  rw [← avg_add]
  refine Eq.trans ?_ (avg_const (S:=Ω) 1)
  congr 1
  funext w
  by_cases h : E w <;> simp [h]

theorem hit_arith {m : ℕ} {p u : ℝ} (low : 0 ≤ p) (high : p ≤ 1)
    (a : u ≤ 1/2) (b : 2*u ≤ m*p) : u ≤ 1 - (1-p)^m := by
  have e : (1-p)^m ≤ exp (-(m*p)) := by
    rw [← mul_neg,exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith only [add_one_le_exp (-p)]) _
  let x : ℝ := m*p
  have xp : 0 ≤ x := by unfold x; positivity
  have f : (1+x)*exp (-x) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp x]
  have g : exp (-x) ≤ 1-u := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+x)
    exact f.trans (by nlinarith only [b,mul_le_mul_of_nonneg_left a xp,show x = m*p from rfl])
  linarith only [e,show exp (-(m*p)) ≤ 1-u from g]

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {D T : Finset V}
    {r : ℕ} {u : ℝ}

theorem one_hit (B T : Finset V)
    (a : u ≤ 1/2) (b : 2*u ≤ B.card*(T.card/(Fintype.card V:ℝ))) :
    u ≤ prob (fun w : V → V => ∃ x ∈ B, w x ∈ T) := by
  have h := prob_not (fun w : V → V => ∃ x ∈ B, w x ∈ T)
  simp only [not_exists,not_and] at h
  rw [prob_all B (fun _ x => x ∉ T),prod_const,prob_not (fun x => x ∈ T)] at h
  rw [← prob_mem] at b
  have m := hit_arith (m:=B.card) (prob_nonneg _) (prob_le_one _) a b
  linarith only [h,m]

def hits (D T : Finset V) (w : V → V) := D.filter fun x => w x ∈ T

theorem many_hits (hr : 0 < r) (hd : r ≤ D.card)
    (hu : 0 ≤ u) (a : u ≤ 1/2)
    (b : 4*r*u ≤ D.card*(T.card/(Fintype.card V:ℝ))) :
    u^r ≤ prob (fun w : V → V => r ≤ (hits D T w).card) := by
  obtain ⟨B,sub,size,dis⟩ := bins (Nat.mul_div_le D.card r)
  let E (i : Fin r) (w : V → V) := ∃ x ∈ B i, w x ∈ T
  have loc (i : Fin r) (_ : i ∈ univ) : Reads (B i) (E i) := by
    intro w v h
    exact exists_congr fun x => and_congr_right fun hx => by rw [h x hx]
  have good (i : Fin r) (_ : i ∈ univ) : u ≤ prob (E i) := by
    apply one_hit (B i) T a
    rw [size]
    have e : (D.card:ℝ) ≤ 2*↑(D.card/r : ℕ)*r := by exact_mod_cast bins_size hr hd
    apply le_of_mul_le_mul_left _ (by exact_mod_cast (Nat.mul_pos (by decide : 0<2) hr) :
      (0:ℝ) < 2*r)
    linarith only [b,mul_le_mul_of_nonneg_right e
      (by positivity : 0 ≤ T.card/(Fintype.card V:ℝ))]
  have all := prob_all_indep univ B E loc dis
  have prod := prod_le_prod₀ (f:=fun _ => u) (fun _ _ => hu) good
  rw [prod_const,card_univ,Fintype.card_fin] at prod
  refine prod.trans (all.symm.trans_le (prob_mono ?_))
  intro w h
  exact bins_hits sub dis (fun x => w x ∈ T) h

end
end Ulam.Embed
