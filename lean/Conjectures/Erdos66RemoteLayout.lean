module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteLayout.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteAssembly

/-! The far part of the full tail. An input layout specifies the
dyadic scale separations, the actual digit positions in each rectangle,
and the test on the lowest digit. Its data do not depend on a target n. -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

inductive Lowest (Y : Finset ℕ) (Z : ℕ) (P : ℝ) : Prop where
  | free {q a : ℕ} (hq : 0 < q) (hz : Z ≤ q) (hy : ∀ y ∈ Y, y % q = a) : Lowest Y Z P
  | tested {q M : ℕ} {D : Finset ℕ} {H T : ℝ}
      (hq : 0 < q) (hz : Z ≤ M) (hm : (M : ℝ) ≤ √(q : ℝ))
      (hy : ∀ y ∈ Y, y % q ∈ D) (ht : 1 ≤ T) (hp : H + 20 ≤ P)
      (hh : CyclicBound q (range M) D (H + 20 * ((M : ℝ) / √(q : ℝ) / T))) :
      Lowest Y Z P

theorem Lowest.count {Y : Finset ℕ} {Z : ℕ} {P : ℝ}
    (h : Lowest Y Z P) (hp : 1 ≤ P) (n : ℕ) :
    ((sumPairs (range Z) Y n).card : ℝ) ≤ P := by
  cases h with
  | free hq hz hy => exact (lowest_free hq hz hy n).trans hp
  | tested hq hz hm hy ht hp' hh => exact (lowest_restricted hq hz hy ht hm hh n).trans hp'

theorem charge_power {R b K : ℝ} {a d : ℕ}
    (hr : 0 ≤ R) (hb : 0 ≤ b) (hb' : b ≤ R^a) (hK : K ≤ R^(2*d)) :
    b^(5*d)*K ≤ R^((5*a+2)*d) := by
  calc
    _ ≤ b^(5*d)*R^(2*d) := mul_le_mul_of_nonneg_left hK (by positivity)
    _ ≤ (R^a)^(5*d)*R^(2*d) := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_add, show a*(5*d)+2*d = (5*a+2)*d by ring]

variable {α β V I J Ω : Type*} {A : BipartiteLabels α β V} {p : V → ℝ}
    {s : ℝ} {X : α → Finset ℕ} {Y : β → Finset ℕ} {Z : ℕ} {L h ε : ℝ} {a d : ℕ}

/-- The costs b and r are the coarse and fine bounds for one position.
There are at most 5 d positions, including the entire top. -/
structure Layout (D : DyadicBlocks A p s I J) (X : α → Finset ℕ) (Y : β → Finset ℕ)
    (Z : ℕ) (L h : ℝ) (a d : ℕ) where
  b : ℝ
  r : ℝ
  T : ℝ
  steps : 0 < d
  slow : (d : ℝ) ≤ log (log L)
  many_old : (D.older.card : ℝ) ≤ L^2
  many_new : (D.later.card : ℝ) ≤ L^2
  sampling : s ≤ L^2
  old_free : ∀ i ∈ D.older, exp (4*h^80/(9*d)) ≤ D.u i
  new_free : ∀ j ∈ D.later, exp (L/(4*d)) ≤ D.v j
  gap : ∀ i ∈ D.older, ∀ j ∈ D.later, D.gap i j ≤ exp (-(L/(4*d)))
  coarse : b ∈ Set.Icc 1 (L^a)
  fine : 1 ≤ r
  fine_hi : 2*r ≤ (log L)^a
  hash : exp (h^96) ≤ T
  dx : Set.PairwiseDisjoint (A.left : Set α) X
  dy : Set.PairwiseDisjoint (A.right : Set β) Y
  align : ∀ i ∈ D.older, ∀ j ∈ D.later,
    Positioned (D.left i) (D.right j) X Y (D.u i) (D.v j) (D.gap i j)
      T b r ((log L)^(2*d)) d
  tiny : (Z : ℝ) ≤ exp (h^80)
  low : ∀ c ∈ A.right, Lowest (Y c) Z r

namespace Layout

variable {D : DyadicBlocks A p s I J} (E : Layout D X Y Z L h a d)
    (H : LargeScale L h (5*a+2) ε)

include E H

theorem sample_bound {c : β} (hc : c ∈ A.right) : p (A.r c) ≤ exp (-(h^90)) := by
  obtain ⟨j,hj,hc'⟩ := D.right_bands.locate hc
  refine H.sampling E.slow E.steps ((D.p_right j hj c hc').2.trans ?_)
  rw [div_eq_mul_inv, ← Real.sqrt_inv, exp_neg]
  exact mul_le_mul (E.sampling.trans H.quadratic_loss)
    (Real.sqrt_le_sqrt (inv_anti₀ (exp_pos _) (E.new_free j hj))) (Real.sqrt_nonneg _)
    (exp_pos _).le

theorem tables (n : ℕ) : D.tables (multiplicity X Y n) E.T (exp (h^10)) (h^5) := by
  have hL := H.L_pos
  have h1 := H.log_lo
  have hh := H.h_one
  have ht : 1 ≤ E.T := (Real.one_le_exp (by positivity)).trans E.hash
  intro i hi j hj
  refine (E.align i hi j hj).rectangle n
    (fun _ hx _ hy hne ↦ E.dx (D.left_bands.sub hi hx) (D.left_bands.sub hi hy) hne)
    (fun _ hx _ hy hne ↦ E.dy (D.right_bands.sub hj hx) (D.right_bands.sub hj hy) hne)
    E.coarse.1 E.fine ht
    ?_ ?_ (exp_pos _).le (by positivity)
  · exact (charge_power hL.le (zero_le_one.trans E.coarse.1) E.coarse.2
      (pow_le_pow_left₀ (zero_le_one.trans h1) (log_le_self hL.le) _)).trans
        (H.coarse_loss E.slow)
  · exact (charge_power (zero_le_one.trans h1) (by linarith only [E.fine])
      E.fine_hi le_rfl).trans (H.fine_loss E.slow)

theorem tiny_bound {c : β} (hc : c ∈ A.right) (n : ℕ) :
    ((sumPairs (range Z) (Y c) n).card : ℝ) ≤ h^5 := by
  refine ((E.low c hc).count E.fine n).trans ?_
  have ha : a ≤ (5*a+2)*d := by
    calc
      _ ≤ 5*a+2 := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ E.steps
  exact ((show E.r ≤ 2*E.r by linarith only [E.fine]).trans E.fine_hi).trans
    ((pow_le_pow_right₀ H.log_lo ha).trans (H.fine_loss E.slow))

/-- For the whole experiment the upper bound counts all targets including
the two endpoints and all earlier bands, with no threshold chosen per n. -/
theorem far {M : Ω → Set ℕ} {C : Ω → Finset V} {samples : Finset Ω} {w : Ω → ℝ}
    {U : Finset V} {t u v : ℕ} (law : SelectionLaw samples w C U p)
    (hU : A.vertices ⊆ U) (hz : Z ≤ t) (ht : t ≤ v)
    (hu : 0 < (u : ℝ)) (hlg : L = log (u : ℝ)) (hv : (↑(2*v : ℕ) : ℝ) ≤ exp (2*L))
    (hl : ∀ ω ∈ samples, ReadLeft A X (C ω) (M ω) Z t)
    (hr : ∀ ω ∈ samples, ReadRight A Y (C ω) (M ω) u v) :
    eventMass samples w (fun ω ↦ ¬∀ n : ℕ,
      conv (cut (memWeight (M ω)) 0 t) (cut (memWeight (M ω)) u v) n ≤ ε * log (u : ℝ))
      ≤ 1 / (u : ℝ)^2 := by
  have he := H.error
  rw [← H.eq] at hv he
  refine far_stage_good law.nonneg hu (H.eq.trans hlg) he ?_
  have hh := H.h_one
  exact D.stage_exponential law hU hz ht hl hr E.dy H.large
    (E.many_old.trans H.quadratic_loss) (E.many_new.trans H.quadratic_loss)
    (E.sampling.trans H.quadratic_loss) ⟨(exp_pos _).le, le_rfl⟩ ⟨by positivity, le_rfl⟩
    (fun i hi ↦ H.old_free E.slow E.steps (E.old_free i hi))
    (fun i hi j hj ↦ H.gap E.slow E.steps (E.gap i hi j hj)) E.hash
    (fun n _ ↦ E.tables H n) (fun n _ _ hc ↦ E.tiny_bound H hc n) (fun _ hc ↦ E.sample_bound H hc)
    E.tiny hv

end Layout
end Erdos66.Remote
