import Conjectures.CliqueFreePackingSharpExpected
import Conjectures.CliqueFreePackingSharpScale

/-! Absorb the finite errors for all provisional statistics at the
round parameters. The remaining error allowance is available for
concentration, restoration and deterministic pruning. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

structure MeanScale (a : Rates) (U r μ ε : ℝ) : Prop where
  scale : Scale a.R U μ a.θ a.E
  large : 1000 ≤ r
  cap : r ≤ U
  counter : a.K ≤ U
  load : a.R ≤ r
  rate : a.β = a.θ*r^5
  tiny : ε = (r^100)⁻¹
  error : a.E = a.θ/r^12
  var : a.variance = 1024*a.θ*r^(7/4:ℝ)
  exposure : a.exposure = 1024*a.R^2/r^5

namespace MeanScale
variable {a : Rates} {U r μ ε : ℝ} (s : MeanScale a U r μ ε)
include s

theorem pos : 0 < r := by linarith only [s.large]

theorem nonneg : 0 ≤ ε := by rw [s.tiny]; have := s.pos; positivity

private theorem tolerance : U^(-113:ℤ) ≤ a.E/100 :=
  lower_div s.scale.large s.scale.err
    (PowerBound.constant s.scale.large (by norm_num) (by norm_num)) (by norm_num)

private theorem low {x : ℝ} (hx : PowerBound r (-14) x) :
    a.θ*x ≤ a.E/100 := by
  have rp : 0 < r := s.pos
  have e : r^(-12:ℤ) ≤ 1/r^12 := by
    rw [one_div,← zpow_natCast,← zpow_neg]
    exact le_rfl
  have c := lower_div s.large e
    (PowerBound.constant s.large (by norm_num : (0:ℝ) ≤ 100) (by norm_num)) (by norm_num)
  rw [s.error]
  exact (mul_le_mul_of_nonneg_left (hx.lower c (by decide)) s.scale.theta.nonneg).trans_eq
    (by ring)

private theorem cutoff : PowerBound r (-100) ε := by
  rw [s.tiny]
  exact ⟨s.large, s.tiny ▸ s.nonneg, by rw [← zpow_natCast,← zpow_neg]; exact le_rfl⟩

theorem mass_lower : 2*a.β*ε ≤ a.E/20 := by
  have t : PowerBound r 1 r := ⟨s.large,s.pos.le,by rw [zpow_one]⟩
  have e := s.low (((t.pow 5).mul s.cutoff).raise (by decide))
  rw [s.rate]
  linarith only [e,s.scale.error]

theorem row {p : ℝ} (hp : U⁻¹ ≤ p) : 2*a.θ^2/p ≤ a.E/20 := by
  have pu : 0 < U⁻¹ := inv_pos.mpr s.scale.pos
  have hi : PowerBound U 1 p⁻¹ :=
    ⟨s.scale.large,(inv_pos.mpr (pu.trans_le hp)).le, by
      rw [zpow_one]
      simpa only [inv_inv] using inv_anti₀ pu hp⟩
  have c : PowerBound U 1 2 := .constant s.scale.large (by norm_num) (by norm_num)
  rw [div_eq_mul_inv]
  exact ((c.mul (s.scale.theta.pow 2)).mul hi).lower s.scale.error_div (by decide)

theorem linear (ha : a.Valid) : 4*a.θ^2 ≤ a.E/20 ∧ 64*a.θ^2*a.R ≤ a.E/20 ∧
    4*a.θ^2*a.K ≤ a.E/20 ∧ 64*a.θ^2*a.K*a.R ≤ a.E/20 := by
  have c : PowerBound U 1 4 := .constant s.scale.large (by norm_num) (by norm_num)
  have d : PowerBound U 1 64 := .constant s.scale.large (by norm_num) (by norm_num)
  have k : PowerBound U 1 a.K := ⟨s.scale.large,ha.counter.le,by rw [zpow_one]; exact s.counter⟩
  have v : PowerBound U 1 a.R :=
    ⟨s.scale.large,ha.load.le,by rw [zpow_one]; exact s.scale.load_le⟩
  have x := c.mul (s.scale.theta.pow 2)
  have y := d.mul (s.scale.theta.pow 2)
  exact ⟨x.lower s.scale.error_div (by decide),(y.mul v).lower s.scale.error_div (by decide),
    (x.mul k).lower s.scale.error_div (by decide),
    ((y.mul k).mul v).lower s.scale.error_div (by decide)⟩

theorem quadratic : 2*penaltyError a r μ ε ≤ a.variance + a.E/20 := by
  have t : PowerBound r 1 r := ⟨s.large,s.pos.le,by rw [zpow_one]⟩
  have v : PowerBound r 1 a.R :=
    ⟨s.large,s.scale.load,by rw [zpow_one]; exact s.load⟩
  have w : PowerBound U 1 a.R :=
    ⟨s.scale.large,s.scale.load,by rw [zpow_one]; exact s.scale.load_le⟩
  have m : PowerBound U (-6000) μ := ⟨s.scale.large,s.scale.weight.le,s.scale.tiny⟩
  have c : PowerBound r 1 20 := .constant s.large (by norm_num) (by norm_num)
  have d : PowerBound U 1 392 := .constant s.scale.large (by norm_num) (by norm_num)
  have e : PowerBound U 1 128 := .constant s.scale.large (by norm_num) (by norm_num)
  have x := s.low ((((c.mul (t.pow 5)).mul s.cutoff).mul (v.pow 2)).raise (by decide))
  have y := ((d.mul (s.scale.theta.pow 2)).mul (w.pow 2)).lower s.tolerance (by decide)
  have z := (((e.mul s.scale.theta).mul m).mul w).lower s.tolerance (by decide)
  have p := mul_nonneg s.scale.theta.nonneg (Real.rpow_nonneg s.pos.le (7/4:ℝ))
  unfold penaltyError
  rw [s.rate,s.var]
  linarith only [x,y,z,p,s.scale.error]

theorem exposed {I : ℝ} (hi : 0 ≤ I) :
    320*a.θ*a.R^2*I ≤ a.exposure*(a.β*I) := by
  have rp := s.pos
  rw [s.exposure,s.rate]
  calc
    _ ≤ 1024*a.θ*a.R^2*I := by
      linarith only [mul_nonneg (mul_nonneg s.scale.theta.nonneg (sq_nonneg a.R)) hi]
    _ = _ := by field_simp

end MeanScale

variable {B V A S : Type} [Fintype B] [Fintype V] [Fintype A] [Fintype S]
    [DecidableEq B] [DecidableEq V] [DecidableEq A] {k : ℕ}
    {N : Cell B k V → Finset (Cell B k V)} {D : B → Board k V}
    {f : Weights B k V} {q d : Cell B k V → ℝ} {G : Finset (Cell B k V)}
    {π : S → ℝ} {M mark : Cell B k V → (A → S) → ℝ} {a : Rates} {ε U : ℝ}
    {b : B} {z : Fin k ⊕ V} {i j : Cell B k V}

variable {μ r : ℝ}

/-- Mean drift compared to the five old statistics, before restoration. -/
structure Expected (a : Rates) (old : Stats) (D A I : ℝ)
    {Ω : Type} [Fintype Ω] (P : Ω → ℝ) (v : Ω → Stats) : Prop where
  upper : mean P (fun ω => (v ω).W) ≤ old.W + a.E/20
  lower : old.W ≤ mean P (fun ω => (v ω).W) + a.α/a.R*D + a.E/20
  energy : mean P (fun ω => (v ω).Y) + (D+a.U*(a.β*A))/2 ≤ old.Y + a.E/20
  counter : mean P (fun ω => (v ω).J) ≤ old.J + a.β*A + a.E/20
  budget : mean P (fun ω => (v ω).B) + a.β*I ≤ old.B + a.E/20
  variance : mean P (fun ω => (v ω).Q) ≤ old.Q + 10*a.α*a.R*D + a.variance +
    a.exposure*(a.β*I) + a.E/20

omit [DecidableEq B] [DecidableEq V] in
private theorem trim_tally (H : SimpleGraph V) (D : B → Board k V) (f : Weights B k V)
    (b : B) (z : Fin k ⊕ V) (g : Cell B k V → Finset (Cell B k V) → ℝ) :
    tally D f b z (fun i => g i (trimmed H D i)) =
    tally D f b z (fun i => g i (boardNeighbors H D i)) := by
  unfold tally
  refine sum_congr rfl fun i hi => ?_
  simp only [trimmed,line_active hi,ite_true]

theorem LocalData.expected {H : SimpleGraph V}
    (h : LocalData (trimmed H D) D f q d G π M mark a ε U)
    (l : LineData D f b z) (v : VarianceData (trimmed H D) f q G a r μ)
    (s : MeanScale a U r μ ε) :
    Expected a (stats H D f a b z) (tally D f b z d)
      (tally D f b z (fun i => if i ∈ G then 1 else 0))
      (tally D f b z (fun i => Sharp.load (trimmed H D) f.x i G))
      (trialLaw π q) (tests (trimmed H D) D f q M mark a b z) := by
  obtain ⟨u,x,y,t⟩ := s.linear h.rates
  obtain ⟨up,lo⟩ := h.mass_test l s.nonneg
  have hY := h.pressure_test l
  have hB := h.budget_test l
  have hQ := h.penalty_test l v s.pos.le s.nonneg
  have e := trim_tally H D f b z (fun _ X => mass f.x X)
  have p := trim_tally H D f b z (fun _ X => penalty a.R₀ (mass f.x X))
  have c : tally D f b z (remaining (trimmed H D) f a.K) =
      tally D f b z (remaining (boardNeighbors H D) f a.K) :=
    trim_tally H D f b z (fun _ X => ∑ j ∈ X, f.x j * (a.K - f.counter j))
  rw [e] at hY
  rw [c] at hB
  rw [p] at hQ
  refine ⟨up.trans (add_le_add_right u _),lo.trans (add_le_add_right s.mass_lower _),
    hY.trans (add_le_add_right x _),(h.counter_test l).trans (add_le_add_right y _),
    hB.trans (add_le_add_right t _),hQ.trans ?_⟩
  have hi : 0 ≤ tally D f b z (fun i => Sharp.load (trimmed H D) f.x i G) :=
    sum_nonneg fun i hi => mul_nonneg (l.pos i hi) (load_nonneg h.pos _ _)
  change _ ≤ tally D f b z (fun i => penalty a.R₀ (mass f.x (boardNeighbors H D i))) + _ +
      _ + _ + _
  linarith only [s.exposed hi,s.quadratic]

theorem MeanScale.row_test (s : MeanScale a U r μ ε) (h : Rare N q D a.θ)
    (hk : 0 < k) (hb : ∀ j ∈ (D b).rows, U⁻¹ ≤ f.πr b j)
    (hπ : ∑ σ, π σ = 1) :
    let R := ∑ j ∈ (D b).rows, 1 / (k * f.πr b j)
    let E := mean (trialLaw (A:=A) π q) (fun ω => rowFlag q D f b ω.2)
    R ≤ E ∧ E ≤ R + a.E/20 := by
  dsimp only
  simp only [trialLaw_mean,expect_const _ (groupLaw_sum (A:=A) hπ)]
  obtain ⟨hl,hu⟩ := h.row_test hk (inv_pos.mpr s.scale.pos) hb
  exact ⟨hl,hu.trans (add_le_add_right (s.row le_rfl) _)⟩

end
end CliqueFreePacking.Sharp
