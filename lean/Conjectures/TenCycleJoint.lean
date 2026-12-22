import Conjectures.TenCycleOne
import Conjectures.TenCycleRoutes

/-! Simultaneous size, degree and length-two route control for the
independent sample in the ten-cycle obstruction. -/
namespace DukeErdosRodlTenCycles.Sample
open Finset Real
noncomputable section

variable {Λ P : Type} [Fintype Λ] [DecidableEq Λ] [Fintype P] [DecidableEq P]
    {pts : Λ → Finset P} {r Q D s : ℕ} {p T d : ℝ}

omit [Fintype P] in
lemma degree_upper (h : Bounds r D s p T d)
    (deg : ∀ a, (univ.filter fun i => a ∈ pts i).card ≤ s) (a : P) :
    Pr p (fun ω => ¬ ((selected ω).filter fun i => a ∈ pts i).card ≤ 2*D) ≤
      exp (-(r:ℝ)) := by
  let S := univ.filter fun i => a ∈ pts i
  have e (ω : Λ → Bool) : S ∩ selected ω = (selected ω).filter fun i => a ∈ pts i := by
    ext i
    simp [S, and_comm]
  have hc : (S.card:ℝ) ≤ 1*s := by
    rw [one_mul]
    exact_mod_cast deg a
  refine (Pr_mono h.pos h.unit ?_).trans (count_upper h S le_rfl hc)
  intro ω hw
  rw [one_mul, count, e]
  exact_mod_cast (le_of_not_ge hw)

set_option maxHeartbeats 560000 in
lemma fail_bounds (lh : LineHyp pts r) (size : Fintype.card Λ = Q*s)
    (deg : ∀ a, (univ.filter fun ℓ => a ∈ pts ℓ).card ≤ s)
    (hq : 1 ≤ Q) (h : Bounds r D s p T d) :
    Pr p (fun ω => ¬Good pts r Q D (selected ω)) ≤
      (2 + (Fintype.card P : ℝ) + (Fintype.card P : ℝ)^2) * exp (-(r:ℝ)) := by
  let A := fun ω : Λ → Bool => ¬ Q*D ≤ 2*(selected ω).card
  let B := fun ω : Λ → Bool => ¬ (selected ω).card ≤ 2*(Q*D)
  let C := fun ω : Λ → Bool => ¬ ∀ a, ((selected ω).filter fun i => a ∈ pts i).card ≤ 2*D
  let E := fun ω : Λ → Bool => ¬ ∀ a b, a ≠ b →
    ((routes pts a b ω).card : ℝ) < (D:ℝ)/r^12
  have hq' : 1 ≤ (Q:ℝ) := by exact_mod_cast hq
  have hc : ((univ : Finset Λ).card : ℝ) = Q*s := by
    rw [card_univ]
    exact_mod_cast size
  have a : Pr p A ≤ exp (-(r:ℝ)) := by
    refine (Pr_mono h.pos h.unit ?_).trans (count_lower h _ hq' hc)
    intro ω hw
    rw [count, univ_inter, le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm _ (2:ℝ)]
    exact_mod_cast (le_of_not_ge hw)
  have b : Pr p B ≤ exp (-(r:ℝ)) := by
    refine (Pr_mono h.pos h.unit ?_).trans (count_upper h _ hq' hc.le)
    intro ω hw
    rw [count, univ_inter]
    exact_mod_cast (le_of_not_ge hw)
  have c : Pr p C ≤ (Fintype.card P:ℝ) * exp (-(r:ℝ)) := by
    rw [← card_univ]
    refine Pr_cover h.pos h.unit univ
      (fun a ω => ¬ ((selected ω).filter fun i => a ∈ pts i).card ≤ 2*D) ?_
      (fun a _ => degree_upper h deg a)
    intro ω hw
    obtain ⟨a, ha⟩ := not_forall.mp hw
    exact ⟨a, mem_univ _, ha⟩
  have e : Pr p E ≤ (Fintype.card P:ℝ)^2 * exp (-(r:ℝ)) := by
    rw [sq, ← Nat.cast_mul, ← Fintype.card_prod, ← card_univ]
    refine Pr_cover h.pos h.unit (univ : Finset (P × P))
      (fun ab ω => (D:ℝ)/r^12 ≤ ((routes pts ab.1 ab.2 ω).card : ℝ)) ?_
      (fun ab _ => route_upper lh deg h ab.1 ab.2)
    intro ω hw
    change ¬ ∀ a b, a ≠ b → ((routes pts a b ω).card : ℝ) < (D:ℝ)/r^12 at hw
    push Not at hw
    obtain ⟨x, y, -, he⟩ := hw
    exact ⟨(x, y), mem_univ _, he⟩
  have hab := (Pr_or h.pos h.unit A B).trans (add_le_add a b)
  have habc := (Pr_or h.pos h.unit _ C).trans (add_le_add hab c)
  have all := (Pr_or h.pos h.unit _ E).trans (add_le_add habc e)
  refine (Pr_mono h.pos h.unit ?_).trans (all.trans_eq (by ring))
  intro ω hw
  by_cases ha : A ω
  · exact Or.inl (Or.inl (Or.inl ha))
  by_cases hb : B ω
  · exact Or.inl (Or.inl (Or.inr hb))
  by_cases hs : C ω
  · exact Or.inl (Or.inr hs)
  exact Or.inr fun he => hw ⟨not_not.mp ha, not_not.mp hb, not_not.mp hs, he⟩

theorem fail (lh : LineHyp pts r) (size : Fintype.card Λ = Q*s)
    (deg : ∀ a, (univ.filter fun ℓ => a ∈ pts ℓ).card ≤ s)
    (hr : 2 ≤ r) (hq : 1 ≤ Q) (hd : r^60 ≤ D) (hs : s = D*r^20) :
    Pr (1/(r:ℝ)^20) (fun ω => ¬Good pts r Q D (selected ω)) ≤
      (2 + (Fintype.card P : ℝ) + (Fintype.card P : ℝ)^2) * exp (-(r:ℝ)) :=
  fail_bounds lh size deg hq (bounds hr hd hs)

end
end DukeErdosRodlTenCycles.Sample
