import Conjectures.CliqueFreePackingSharpOscillation
import Conjectures.CliqueFreePackingSharpReadMass

/-! Uniform bounds on the largest and total oscillations on a line.
The resource-specific survival factor is used only at first endpoints. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {D : B → Board k V} {f : Weights B k V} {q : Cell B k V → ℝ}
    {a : Rates} {U μ : ℝ} {b : B} {z : Fin k ⊕ V}

def sites (D : B → Board k V) (b : B) := (D b).rows.disjSum (D b).cols

structure Safety (D : B → Board k V) (f : Weights B k V) (q : Cell B k V → ℝ)
    (a : Rates) (U μ : ℝ) : Prop where
  tails : TailBounds a.R U μ a.θ a.E
  load : a.R ≤ U
  count : a.K ≤ U
  base : 0 ≤ a.R₀
  tiny : ∀ i, f.x i ≤ μ
  dom : ∀ i, q i ≤ 5*a.θ*f.x i
  size : 1 ≤ (k:ℝ)*μ
  lower : ∀ b z, z ∈ sites D b → 1 ≤ f.π b z * U
  upper : ∀ b z, z ∈ sites D b → f.π b z ≤ 1
  line : ∀ b z, z ∈ sites D b → LineData D f b z

namespace Safety
variable (h : Safety D f q a U μ)
include h

theorem positive (hz : z ∈ sites D b) : 0 < f.π b z :=
  pos_of_mul_pos_left (zero_lt_one.trans_le (h.lower b z hz))
    (by linarith only [h.tails.large])

theorem width (hz : z ∈ sites D b) : f.π b z * mass f.x (Sharp.line D b z) ≤ 2 := by
  simpa only [Weights.u,mass,mul_sum] using (h.line b z hz).upper

theorem mass_le (hz : z ∈ sites D b) : mass f.x (Sharp.line D b z) ≤ 2*U := by
  have pos : 0 < U := by linarith only [h.tails.large]
  apply le_of_mul_le_mul_left _ (h.positive hz)
  linarith only [h.width hz,h.lower b z hz]

theorem row_cap (i : Cell B k V) (hi : i ∈ support D i.1) :
    mass f.x (rowSet D i) ≤ 2*U :=
  h.mass_le (b:=i.1) (z:=.inl (row i)) (inl_mem_disjSum.mpr (supported_iff.mp hi).2.1)

theorem col_cap (i : Cell B k V) (hi : i ∈ support D i.1) :
    mass f.x (colSet D i) ≤ 2*U :=
  h.mass_le (b:=i.1) (z:=.inr (col i)) (inr_mem_disjSum.mpr (supported_iff.mp hi).2.2.1)

end Safety

variable [DecidableEq B] [DecidableEq V]
    {N : Cell B k V → Finset (Cell B k V)} {F : Finset (Finset (Cell B k V))}
    {g p : ℝ}

def groupCharge (N : Cell B k V → Finset (Cell B k V)) (D : B → Board k V)
    (f : Weights B k V) (a : Rates) (U : ℝ) (F : Finset (Finset (Cell B k V)))
    (b : B) (z : Fin k ⊕ V) (j : ↥F) :=
  let J := affectedBy N f.x U a.R F
  U^10*influence (Sharp.line D b z) N J J f.x (f.π b z) j

def flagCharge (N : Cell B k V → Finset (Cell B k V)) (D : B → Board k V)
    (f : Weights B k V) (U : ℝ) (b : B) (z : Fin k ⊕ V) (j : Cell B k V) :=
  U^10*influence (Sharp.line D b z) N (firstFlags N D z) (secondFlags N D) f.x (f.π b z) j

private theorem scaled {u w : ℝ} (hu : 10 ≤ U) (hw : 0 ≤ w) (he : u ≤ 40*U^2*w) :
    U^10*u ≤ U^20*w := by
  have large : 40*U^2 ≤ U^10 := by
    apply le_trans _ (Gap.power hu (i:=4) (by decide))
    have h : 40 ≤ U^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg U)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right large hw))
    (by positivity : 0 ≤ U^10)).trans_eq (by ring)

theorem Safety.charges (h : Safety D f q a U μ) (hz : z ∈ sites D b)
    (hn : Neighbors N D) (rare : Rare N q D a.θ) (hx : ∀ i, 0 ≤ f.x i)
    (light : ∀ i, mass f.x (N i) ≤ a.R) (hr : 0 < a.R) (hg : Groups N f.x p g F) :
    Charges q (groupCharge N D f a U F b z) (flagCharge N D f U b z) U μ a.θ := by
  have hp := (h.positive hz).le
  have hp' := h.upper b z hz
  have hm := h.tails.light.le
  have hu := h.tails.large
  have up : 0 < U := by linarith
  have hl := h.load
  have sq : 10*U ≤ U^2 := by nlinarith only [hu]
  have line_cost : f.π b z * (∑ i ∈ Sharp.line D b z, f.x i) +
      f.π b z * (∑ i ∈ Sharp.line D b z, f.x i * Drift.load N f.x i) ≤ 2+2*a.R := by
    refine add_le_add (h.width hz) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.width hz) hr.le)
    rw [mul_assoc,mass,sum_mul]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (light i) (hx i)) hp
  constructor
  · intro j
    apply scaled hu hm
    refine (hg.influence_bound hx light hr up (Sharp.line D b z) hn.symm
      (hn.disjoint (line_subset D b z)) hp hm h.tiny j).trans ?_
    rw [mul_comm μ]
    refine mul_le_mul_of_nonneg_right ?_ hm
    have le := mul_le_of_le_one_left (by positivity : 0 ≤ 1+U) hp'
    have le' := mul_le_of_le_one_left (by positivity : 0 ≤ a.R+U*a.R) hp'
    linarith only [le,le',sq,hu,hl,mul_le_mul_of_nonneg_left hl up.le]
  · intro j
    apply scaled hu hm
    refine (flag_influence hn hx hm up.le hr.le hp hp' h.tiny light h.row_cap h.col_cap b z j).trans ?_
    rw [mul_comm μ]
    exact mul_le_mul_of_nonneg_right (by linarith only [hp',sq,hu,hl]) hm
  · let J := affectedBy N f.x U a.R F
    have cc (i) : (∑ _ ∈ J i, (1:ℝ)) ≤ 1+U := by
      simpa using hg.cell_reads hx light hr up i
    have le := influence_rate (R:=Sharp.line D b z) (N:=N) (q:=fun _ => 1) hp hx
      (fun i _ => cc i) (fun _ _ j _ => cc j)
    simp only [one_mul] at le
    unfold groupCharge
    rw [← mul_sum]
    refine le_trans ?_ (mul_one (U^20)).le
    apply scaled hu zero_le_one
    rw [mul_one]
    exact (le.trans (mul_le_mul_of_nonneg_left line_cost
      (by positivity : 0 ≤ 1+U))).trans (by linarith only [sq,hu,hl,mul_le_mul_of_nonneg_left hl up.le])
  · have le := influence_rate (R:=Sharp.line D b z) (N:=N) hp hx
      (fun i _ => (rare.flag_rates h.dom light z i).1)
      (fun _ _ j _ => (rare.flag_rates h.dom light z j).2)
    simp only [flagCharge,mul_left_comm (q _) (U^10),← mul_sum]
    apply scaled hu rare.pos
    have ht := rare.pos
    have nn : 0 ≤ competition a.R a.θ := by unfold competition; positivity
    refine (le.trans (mul_le_mul_of_nonneg_left line_cost nn)).trans ?_
    rw [show competition a.R a.θ * (2+2*a.R) =
      (2+5*a.R)*(2+2*a.R)*a.θ by unfold competition; ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ hr.le hl 2]) ht

end
end CliqueFreePacking.Sharp
