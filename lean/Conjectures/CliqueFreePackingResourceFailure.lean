import Conjectures.CliqueFreePackingResourceRates

/-!
# Failure probability at a row or column

The score already includes the mass penalty. The third test bounds
the common restoration cost used by both statistics. It depends
only on proposals, so its estimate lifts to the same sample space.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {v : A → ℝ} {q : I → ℝ} {r C S : ℝ}

theorem lift_right_prob (v : A → ℝ) (q : I → ℝ) (P : (I → Bool) → Prop) [DecidablePred P] :
    prob (law (Sum.elim v q)) (univ.filter fun σ => P (fun i => σ (.inr i))) =
      prob (law q) (univ.filter P) := by
  have h := together_mean v q (fun _ ω => if P ω then 1 else 0)
  unfold together jointMean mean at h
  rw [← sum_mul,law_sum,one_mul] at h
  simpa only [prob,sum_filter,mul_ite,mul_zero,mul_one] using h

def tailCost (C S r : ℝ) := 2*exp (-(r^2/(4*C*(S+r))))

def close (v : A → ℝ) (q : I → ℝ) (r : ℝ)
    (f : (A → Bool) → (I → Bool) → ℝ) (z : A → Bool) (ω : I → Bool) :=
  |f z ω - jointMean (law v) (law q) f| ≤ r

private theorem tail_close {f : (A → Bool) → (I → Bool) → ℝ} {c : A ⊕ I → ℝ}
    (hv : ∀ a, 0 ≤ v a) (hv' : ∀ a, v a ≤ 1) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (osc : Oscillation c (together f)) (b : Budget (Sum.elim v q) c C S)
    (hC : 0 < C) (hr : 0 < r) :
    prob (law (Sum.elim v q)) (univ.filter fun σ =>
      ¬close v q r f (fun a => σ (.inl a)) (fun i => σ (.inr i))) ≤ tailCost C S r := by
  simp only [close,not_le,← together_mean]
  exact sparse_tail (Sum.rec hv hq) (Sum.rec hv' hq') osc hC hr b.cap b.rate

omit [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I] in
theorem three_tests {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ σ, 0 ≤ w σ)
    (P Q R : Ω → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    {ok : Ω → Prop} [DecidablePred ok] (cover : ∀ σ, P σ → Q σ → R σ → ok σ)
    {a b c : ℝ}
    (first : prob w (univ.filter fun σ => ¬P σ) ≤ a)
    (second : prob w (univ.filter fun σ => ¬Q σ) ≤ b)
    (third : prob w (univ.filter fun σ => ¬R σ) ≤ c) :
    prob w (univ.filter fun σ => ¬ok σ) ≤ a+b+c := by
  refine le_trans ?_ (add_le_add (add_le_add first second) third)
  simp only [prob,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  have h := cover σ
  split_ifs <;> first | linarith only [hw σ] | tauto

variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {t : B}
    {q x : Cell B k V → ℝ} {R : Finset (Cell B k V)}
    {T : Cell B k V → Finset (Cell B k V)}
    {M : Cell B k V → (A → Bool) → ℝ} {J : Cell B k V → Finset A}
    {p θ τ Λ μ K L H P Z u α : ℝ}

def resourceGood (G : SimpleGraph V) (D : B → Board k V)
    (R : Finset (Cell B k V)) (T : Cell B k V → Finset (Cell B k V))
    (v : A → ℝ) (q x : Cell B k V → ℝ) (M : Cell B k V → (A → Bool) → ℝ)
    (K θ p Λ r u : ℝ) (z : A → Bool) (ω : Cell B k V → Bool) :=
  let N := boardNeighbors G D
  close v q r (massTest N T q x M θ p R) z ω ∧
  close v q r (scoreTest G D T q x M K θ p Λ R) z ω ∧
  rejectedCost (rivals G D) (influence R N T (both D) x p) ω ≤ u

def failureBound (C S L Λ H r u α : ℝ) :=
  let m := 8*L
  let f := scoreFactor L Λ H
  tailCost (m*C) (m*S) r + tailCost (f*C) (f*S) r +
    7*(exp (-(3-exp 1)*(u/4)*α/4) + exp (-(3-exp 1)*(u/8)*α/4))

theorem resource_failure (s : Site G D t R T q x θ τ p μ Λ)
    (hv : ∀ a, 0 ≤ v a) (hv' : ∀ a, v a ≤ 1)
    (hm : ∀ i z, 0 ≤ M i z ∧ M i z ≤ 2*L)
    (hK : 0 < K) (hL : 0 < L) (hH : 0 ≤ H) (hlog : log (K*(16*L*μ)) ≤ H)
    (reads : ∀ i ∈ support D i.1, ∀ z z', (∀ a ∈ J i, z a = z' a) → M i z = M i z')
    (count : ∀ a, readsCount (support D t) J a ≤ P)
    (weight : ∀ a, ∑ i, x i * incident (J i) a ≤ P)
    (hZ : 0 ≤ Z) (rate : ∀ i, ∑ a ∈ J i, v a ≤ Z)
    (hC : 0 < nextCap μ p P Λ) (hr : 0 < r) (hu : 0 ≤ u)
    (small : (2*θ+τ*Λ)*(2*θ*(2+2*Λ)) ≤ u/32)
    (ha : 0 ≤ α) (h₁ : α*(μ*(p+4)) ≤ 1) (h₂ : α*((2*θ+τ*Λ)*(μ*(p+4))) ≤ 1) :
    prob (law (Sum.elim v q)) (univ.filter fun σ =>
      ¬resourceGood G D R T v q x M K θ p Λ r u (fun a => σ (.inl a)) (fun i => σ (.inr i))) ≤
    failureBound (nextCap μ p P Λ) (totalRate Z θ τ Λ) L Λ H r u α := by
  have b := s.proposals
  have hq' := fun i => (b.q_lt i).le
  have budget := s.joint_budget count weight hZ rate
  obtain ⟨mass,score⟩ := provisional_oscillation b s.other hm s.hp hK hL.le s.hΛ hH hlog
    s.hx s.cap (fun i hi => s.light i (s.active i hi)) reads
  have hΛ := s.hΛ
  have hf : 0 < scoreFactor L Λ H := by unfold scoreFactor; positivity
  have h₃ := tail_close hv hv' b.q_nonneg hq' mass
    (budget.scale (by positivity : 0 ≤ 8*L)) (by positivity) hr
  have h₄ := tail_close hv hv' b.q_nonneg hq' score (budget.scale hf.le) (mul_pos hf hC) hr
  have c := s.restoration_budget
  have ma := mul_nonneg s.hμ (add_nonneg s.hp (by norm_num : (0:ℝ) ≤ 4))
  have h₅ := board_rejection_tail b s.hΛ s.light c.nonneg c.cap ma c.rate hu small ha h₁ h₂
  let Y := fun ω => rejectedCost (rivals G D) (influence R (boardNeighbors G D) T (both D) x p) ω
  have h₆ := lift_right_prob v q (fun ω => ¬Y ω ≤ u)
  simp only [not_le] at h₆
  have h₇ := h₆.le.trans h₅
  unfold failureBound
  refine three_tests (law_nonneg (Sum.rec hv b.q_nonneg) (Sum.rec hv' hq')) _ _
    (fun σ => Y (fun i => σ (.inr i)) ≤ u) (fun _ e f g => ⟨e,f,g⟩) h₃ h₄ ?_
  simpa only [not_le] using h₇

end
end CliqueFreePacking.Drift
