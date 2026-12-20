import Conjectures.CliqueFreePackingSharpRows

/-! Before cutoff deletions the updates in a fixed rectangle have
the old total as their mean. Disjoint neighborhoods give an exponent
proportional to the larger side of the rectangle. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

variable {S : Type} [Fintype S]

def rawBox {A I : Type} (N : I → Finset I) (w q : I → ℝ)
    (Z : I → (A → S) → ℝ) (X : Finset I) (u : Trial A I S) :=
  ∑ i ∈ X, w i * (Z i u.1 * flag q N i u.2)

structure Raw {I : Type} [DecidableEq I] (F : Finset (Finset I)) (π : S → ℝ)
    (Z : I → (↥F → S) → ℝ) (U : ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ π s
  total : ∑ s, π s = 1
  bounds : ∀ i σ, 0 ≤ Z i σ ∧ Z i σ ≤ U
  member : ∀ i σ τ, (∀ j ∈ memberOf F i, σ j = τ j) → Z i σ = Z i τ
  avg : ∀ i, mean (groupLaw π) (Z i) = 1

namespace Raw
variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V] {k : ℕ}
    {D : B → Board k V} {N : Cell B k V → Finset (Cell B k V)}
    {w q x : Cell B k V → ℝ} {F : Finset (Finset (Cell B k V))}
    {π : S → ℝ} {Z : Cell B k V → (↥F → S) → ℝ}
    {R U μ θ E p g : ℝ} {b : B} {X : Finset (Cell B k V)}
    (h : Raw F π Z U)
include h

theorem expected (rare : Rare N q D θ) (X : Finset (Cell B k V)) :
    mean (trialLaw π q) (rawBox N w q Z X) = ∑ i ∈ X, w i := by
  rw [show rawBox N w q Z X =
      (fun u => ∑ i ∈ X, w i * (Z i u.1 * flag q N i u.2)) from rfl,
    expect_tally (trialLaw π q) X w (fun i (u : Trial (↥F) (Cell B k V) S) => Z i u.1 * flag q N i u.2)]
  refine sum_congr rfl fun i _ => ?_
  have hf : mean (law q) (flag q N i) = 1 := factor_mean rare.lt_one (N i)
  rw [trialLaw_mul π q (Z i) (flag q N i),h.avg,hf,one_mul,mul_one]

private theorem smooth (rare : Rare N q D θ) (hw : ∀ i, 0 ≤ w i) (hu : 0 < U)
    (X : Finset (Cell B k V)) :
    Smooth (firstCost X (memberOf F) w (2*U)) (firstCost X N w (2*U)) (rawBox N w q Z X) := by
  have hb (ω) (σ) (i) (_ : i ∈ X) :
      0 ≤ Z i σ * flag q N i ω ∧ Z i σ * flag q N i ω ≤ 2*U := by
    obtain ⟨a,c⟩ := h.bounds i σ
    obtain ⟨d,e⟩ := rare.flag_bound i ω
    exact ⟨mul_nonneg a d,(mul_le_mul c e d hu.le).trans (by linarith)⟩
  constructor
  · intro ω j σ τ eq
    exact Gap.sum_gap hw (memberOf F) j (hb ω σ) (hb ω τ) fun i _ hi =>
      congrArg (· * _) (h.member i σ τ fun l hl => eq l (by rintro rfl; exact hi hl))
  intro σ j ω v eq
  exact Gap.sum_gap hw N j (hb ω σ) (hb v σ) fun i _ hi =>
    congrArg (_ * ·) (flag_reads q N i fun l hl => eq l (by rintro rfl; exact hi hl))

omit h [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V] in
private theorem rate_bound {t : ℝ} (hu : 10 ≤ U) (ht : 0 ≤ t)
    (sum : ∑ i ∈ X, w i ≤ 2*t) : 2*U*(∑ i ∈ X, w i) ≤ U^20*t := by
  have le : 4*U ≤ U^20 := le_trans (by nlinarith : 4*U ≤ U^2) (Gap.power hu (by decide))
  exact (mul_le_mul_of_nonneg_left sum (by linarith : 0 ≤ 2*U)).trans
    ((by ring : 2*U*(2*t) = 4*U*t).le.trans (mul_le_mul_of_nonneg_right le ht))

theorem rectangle_tail [Nonempty S] (rare : Rare N q D θ) (hn : Neighbors N D)
    (hg : Groups N x p g F) (bounds : TailBounds R U μ θ E)
    (hw : ∀ i, 0 ≤ w i) (sub : X ⊆ support D b) (small : ∀ i ∈ X, w i ≤ μ)
    {t : ℕ} (ht : 0 < t) (sum : ∑ i ∈ X, w i ≤ 2*t) :
    prob (trialLaw π q) (univ.filter fun u => E/20*t <
      |rawBox N w q Z X u - ∑ i ∈ X, w i|) ≤ 2*(tailBase U μ E)^t := by
  have hu : 0 < U := by linarith only [bounds.large]
  have he := bounds.err
  have htr : 0 < (t:ℝ) := by exact_mod_cast ht
  have hc : 0 ≤ 2*U := by positivity
  have cd : 2*U*(1*μ) ≤ cap U μ := by
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (twice_le bounds.large) bounds.light.le
  have tc := rate_bound bounds.large htr.le sum
  have td : ∑ j, q j * firstCost X N w (2*U) j ≤ U^20*t := by
    have e := first_rate (R:=X) (F:=N) (q:=q) hc hw
      fun i _ => (rare.conflicts i).trans (by norm_num : (1:ℝ)/10 ≤ 1)
    rw [one_mul] at e
    exact e.trans tc
  have tm : ∑ j, firstCost X (memberOf F) w (2*U) j ≤ U^20*t := by
    have e := first_rate (R:=X) (F:=memberOf F) (q:=fun _ => 1) hc hw (D:=1)
      (fun i _ => by simpa using hg.single i)
    simp only [one_mul] at e
    exact e.trans tc
  have dis := hn.disjoint sub
  have hh := (h.smooth rare hw hu X).concentration h.nonneg h.total rare.nonneg
    (fun i => (rare.lt_one i).le) bounds.cap_pos (by positivity : 0 < E/20*t)
    (fun j => (first_cap hc bounds.light.le small (hg.board_member X hn.symm dis j)).trans cd)
    (fun j => (first_cap hc bounds.light.le small (distinct_reads dis j)).trans cd)
    ((add_le_add tm td).trans_eq (by ring : U^20*(t:ℝ) + U^20*t = 2*U^20*t))
  rw [h.expected rare X] at hh
  refine hh.trans_eq ?_
  rw [tailBase,← Real.exp_nat_mul]
  congr 2
  rw [← add_mul,← mul_assoc (4*cap U μ)]
  rw [mul_pow, sq (t:ℝ),mul_assoc (4*cap U μ) (2*U^20+E/20) (t:ℝ)]
  field_simp

end Raw
end
end CliqueFreePacking.Sharp
