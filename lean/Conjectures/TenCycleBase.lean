import Conjectures.CliqueFreePackingSharpFreedman
import Conjectures.DukeErdosRodlTenCycles

/-! Independent retention of a finite set of lines, with the finite union
bound and the exact probability of retaining a specified subfamily. -/
namespace DukeErdosRodlTenCycles.Sample
open Finset CliqueFreePacking.Sharp CliqueFreePacking.Drift
open scoped Classical
noncomputable section

def coin (p : ℝ) (b : Bool) := if b then p else 1 - p

lemma coin_sum (p : ℝ) : ∑ b, coin p b = 1 := by
  simp [coin]

lemma coin_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : ∀ b, 0 ≤ coin p b := by
  intro b
  cases b <;> simp [coin, hp, hp']

variable {Λ : Type} [Fintype Λ]

def selected (ω : Λ → Bool) := univ.filter fun i => ω i = true

@[simp] theorem mem_selected {ω : Λ → Bool} {i : Λ} : i ∈ selected ω ↔ ω i = true := by
  simp [selected]

variable [DecidableEq Λ]

def Pr (p : ℝ) (E : (Λ → Bool) → Prop) :=
  ∑ ω, if E ω then groupLaw (coin p) ω else 0

variable {p : ℝ} {E F : (Λ → Bool) → Prop}

lemma Pr_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (E : (Λ → Bool) → Prop) : 0 ≤ Pr p E := by
  refine sum_nonneg fun ω _ => ?_
  split
  · exact groupLaw_nonneg (coin_nonneg hp hp') ω
  · exact le_rfl

theorem Pr_mono (hp : 0 ≤ p) (hp' : p ≤ 1) (h : ∀ ω, E ω → F ω) : Pr p E ≤ Pr p F := by
  refine sum_le_sum fun ω _ => ?_
  by_cases e : E ω
  · simp [e, h ω e]
  by_cases f : F ω <;> simp [e, f, groupLaw_nonneg (coin_nonneg hp hp') ω]

theorem Pr_or (hp : 0 ≤ p) (hp' : p ≤ 1) (E F : (Λ → Bool) → Prop) :
    Pr p (fun ω => E ω ∨ F ω) ≤ Pr p E + Pr p F := by
  unfold Pr
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  by_cases e : E ω <;> by_cases f : F ω <;>
    simp [e, f, groupLaw_nonneg (coin_nonneg hp hp') ω]

theorem exists_not (_hp : 0 ≤ p) (_hp' : p ≤ 1) (h : Pr p E < 1) : ∃ ω, ¬ E ω := by
  by_contra! hall
  have htop : Pr p E = 1 := by
    simpa [Pr, hall] using groupLaw_sum (A := Λ) (coin_sum p)
  exact not_le_of_gt h htop.ge

theorem Pr_exists (hp : 0 ≤ p) (hp' : p ≤ 1) {I : Type}
    (S : Finset I) (A : I → (Λ → Bool) → Prop) :
    Pr p (fun ω => ∃ i ∈ S, A i ω) ≤ ∑ i ∈ S, Pr p (A i) := by
  induction S using Finset.induction_on with
  | empty => simp [Pr]
  | @insert i S hi ih =>
    rw [sum_insert hi]
    simp only [exists_mem_insert]
    exact (Pr_or hp hp' _ _).trans (add_le_add le_rfl ih)

theorem Pr_cover (hp : 0 ≤ p) (hp' : p ≤ 1) {I : Type}
    (S : Finset I) (A : I → (Λ → Bool) → Prop) {w : ℝ}
    (h : ∀ ω, E ω → ∃ i ∈ S, A i ω) (b : ∀ i ∈ S, Pr p (A i) ≤ w) :
    Pr p E ≤ S.card*w := by
  refine (Pr_mono hp hp' h).trans ((Pr_exists hp hp' S A).trans ?_)
  simpa using sum_le_sum b

theorem Pr_all (p : ℝ) (T : Finset Λ) : Pr p (fun ω => T ⊆ selected ω) = p ^ T.card := by
  let f (i : Λ) (b : Bool) : ℝ := if i ∈ T then if b then 1 else 0 else 1
  have prod (ω : Λ → Bool) :
      (∏ i, f i (ω i)) = if T ⊆ selected ω then (1 : ℝ) else 0 := by
    by_cases h : T ⊆ selected ω
    · rw [ite_eq_left h]
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ T
      · simp [f, hi, mem_selected.mp (h hi)]
      simp [f, hi]
    rw [ite_eq_right h]
    obtain ⟨i, hi, hn⟩ := not_subset.mp h
    simp only [mem_selected, Bool.not_eq_true] at hn
    exact prod_eq_zero (mem_univ i) (by simp [f, hi, hn])
  have mf (i : Λ) : mean (coin p) (f i) = if i ∈ T then p else 1 := by
    by_cases hi : i ∈ T <;> simp [hi, mean, coin, f]
  rw [show Pr p (fun ω => T ⊆ selected ω) =
      mean (groupLaw (coin p)) (fun ω => ∏ i, f i (ω i)) by
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : T ⊆ selected ω <;> simp [prod, h]]
  rw [groupLaw_product]
  simp [mf]

end
end DukeErdosRodlTenCycles.Sample
