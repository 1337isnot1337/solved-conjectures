import Conjectures.CliqueFreePackingSharpPairs

/-! Linear provisional statistics, before concentration and restoration. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

section
variable {I Ω : Type} [Fintype Ω] (w : Ω → ℝ)

theorem expect_sum (T : Finset I) (g : I → Ω → ℝ) :
    mean w (fun ω => ∑ i ∈ T, g i ω) = ∑ i ∈ T, mean w (g i) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

theorem expect_scale (u : ℝ) (g : Ω → ℝ) :
    mean w (fun ω => u * g ω) = u * mean w g := by
  simp only [mean,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem expect_plus (f g : Ω → ℝ) :
    mean w (fun ω => f ω + g ω) = mean w f + mean w g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem expect_sub (f g : Ω → ℝ) :
    mean w (fun ω => f ω - g ω) = mean w f - mean w g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem expect_const (hw : ∑ ω, w ω = 1) (x : ℝ) : mean w (fun _ => x) = x := by
  rw [mean,← sum_mul,hw,one_mul]

theorem expect_le (hw : ∀ ω, 0 ≤ w ω) {g f : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    mean w f ≤ mean w g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hw ω)

theorem expect_nn (hw : ∀ ω, 0 ≤ w ω) {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) :
    0 ≤ mean w f :=
  sum_nonneg fun ω _ => mul_nonneg (hw ω) (h ω)

theorem expect_tally (T : Finset I) (u : I → ℝ) (g : I → Ω → ℝ) :
    mean w (fun ω => ∑ i ∈ T, u i * g i ω) = ∑ i ∈ T, u i * mean w (g i) := by
  rw [expect_sum w T (fun i ω => u i * g i ω)]
  simp only [expect_scale]

end

variable {B V A S : Type} [Fintype B] [Fintype V] [Fintype A] [Fintype S]
    [DecidableEq B] [DecidableEq V] [DecidableEq A] {k : ℕ}
    {N : Cell B k V → Finset (Cell B k V)} {D : B → Board k V}
    {f : Weights B k V} {q d : Cell B k V → ℝ} {G : Finset (Cell B k V)}
    {π : S → ℝ} {M mark : Cell B k V → (A → S) → ℝ} {a : Rates} {ε U : ℝ}
    {b : B} {z : Fin k ⊕ V} {i j : Cell B k V}

structure LocalData (N : Cell B k V → Finset (Cell B k V)) (D : B → Board k V)
    (f : Weights B k V) (q d : Cell B k V → ℝ) (G : Finset (Cell B k V))
    (π : S → ℝ) (M mark : Cell B k V → (A → S) → ℝ) (a : Rates) (ε U : ℝ) : Prop where
  rates : a.Valid
  rare : Rare N q D a.θ
  graph : Neighbors N D
  moments : Sharp.Moments N f.x G (groupLaw π) M mark d a.R a.α a.β ε U a.U
  pos : ∀ i, 0 ≤ f.x i
  cap : ∀ i, mass f.x (N i) ≤ a.R
  count : ∀ i ∈ support D i.1, (f.counter i : ℝ) + 1 ≤ a.K

structure LineData (D : B → Board k V) (f : Weights B k V) (b : B) (z : Fin k ⊕ V) :
    Prop where
  pos : ∀ i ∈ line D b z, 0 ≤ f.u b z i
  upper : ∑ i ∈ line D b z, f.u b z i ≤ 2

def tests (N : Cell B k V → Finset (Cell B k V)) (D : B → Board k V)
    (f : Weights B k V) (q : Cell B k V → ℝ) (M mark : Cell B k V → (A → S) → ℝ)
    (a : Rates) (b : B) (z : Fin k ⊕ V) (ω : (A → S) × (Cell B k V → Bool)) : Stats :=
  provisional N q D f a b z (fun i => M i ω.1) (fun i => mark i ω.1) ω.2

omit [DecidableEq B] [DecidableEq V] in
theorem line_active (hi : i ∈ line D b z) : i ∈ support D i.1 := by
  have hs : i ∈ support D b := by
    cases z <;> exact (resource_iff.mp hi).1
  rw [(supported_iff.mp hs).1]
  exact hs

private theorem scaled_error {m t c δ : ℝ}
    (m0 : 0 ≤ m) (mc : m ≤ c) (ht : t ≤ 1+δ) (hδ : 0 ≤ δ) :
    m*t ≤ m + δ*c := by
  linarith only [mul_le_mul_of_nonneg_left ht m0,mul_le_mul_of_nonneg_left mc hδ]

namespace LocalData
variable (h : LocalData N D f q d G π M mark a ε U)
include h

theorem mass_cell (z : Fin k ⊕ V) (i : Cell B k V) :
    let e := mean (trialLaw π q) (fun ω => M i ω.1 * testFlag N q D z i ω.2)
    1-a.α*d i/a.R-a.β*ε ≤ e ∧ e ≤ 1+2*a.θ^2 := by
  dsimp only
  rw [trialLaw_mul π q (M i) (testFlag N q D z i)]
  have e0 := expect_nn (groupLaw π) h.moments.nn (f:=M i) fun σ => (h.moments.bounds i σ).1
  have m1 : mean (groupLaw π) (M i) ≤ 1 := h.moments.upper i
  obtain ⟨lo,up⟩ := h.rare.test_mean h.graph z i
  refine ⟨(h.moments.lower i).trans ?_,?_⟩
  · exact le_mul_of_one_le_right e0 lo
  exact (mul_le_mul m1 up (zero_le_one.trans lo) zero_le_one).trans (one_mul _).le

theorem counter_cell (z : Fin k ⊕ V) (hi : i ∈ support D i.1) :
    mean (trialLaw π q) (fun ω => M i ω.1 * testFlag N q D z i ω.2 *
      (f.counter i + mark i ω.1)) ≤
        f.counter i + a.β*(if i ∈ G then 1 else 0) + 2*a.θ^2*a.K := by
  let n : ℝ := f.counter i
  let g := fun σ => M i σ * (n + mark i σ)
  have nn : 0 ≤ n := Nat.cast_nonneg _
  have h0 : 0 ≤ mean (groupLaw π) g := by
    apply expect_nn _ h.moments.nn
    intro σ
    exact mul_nonneg (h.moments.bounds i σ).1 (add_nonneg nn
      (by rcases h.moments.marks i σ with e|e <;> simp [e]))
  have hk : mean (groupLaw π) g ≤ a.K := by
    calc
      _ ≤ mean (groupLaw π) (fun σ => a.K * M i σ) := by
        apply expect_le _ h.moments.nn
        intro σ
        rw [mul_comm a.K]
        exact mul_le_mul_of_nonneg_left
          ((add_le_add_right (show mark i σ ≤ 1 by
            rcases h.moments.marks i σ with e|e <;> simp [e]) _).trans (h.count i hi))
            (h.moments.bounds i σ).1
      _ ≤ _ := by
        rw [expect_scale _ a.K (M i)]
        exact mul_le_of_le_one_right h.rates.counter.le (h.moments.upper i)
  have he : mean (groupLaw π) g ≤ n + a.β*(if i ∈ G then 1 else 0) := by
    have e : g = fun σ => n * M i σ + M i σ * mark i σ := by funext σ; unfold g; ring
    rw [e,expect_plus _ (fun σ => n*M i σ) (fun σ => M i σ * mark i σ),expect_scale _ n (M i)]
    exact add_le_add (mul_le_of_le_one_right nn (h.moments.upper i)) (h.moments.update i)
  have e : (fun ω : (A → S) × (Cell B k V → Bool) =>
      M i ω.1 * testFlag N q D z i ω.2 * (f.counter i + mark i ω.1)) =
      fun ω => g ω.1 * testFlag N q D z i ω.2 := by
    funext ω
    unfold g n
    ring
  rw [e,trialLaw_mul π q g (testFlag N q D z i)]
  exact (scaled_error h0 hk (h.rare.test_mean h.graph z i).2 (by positivity)).trans
    (add_le_add_left he _)


theorem mass_test (l : LineData D f b z) (he : 0 ≤ ε) :
    let W := ∑ i ∈ line D b z, f.u b z i
    let W' := mean (trialLaw π q) (fun ω => (tests N D f q M mark a b z ω).W)
    W' ≤ W + 4*a.θ^2 ∧ W ≤ W' + a.α/a.R * tally D f b z d + 2*a.β*ε := by
  dsimp only [tests,provisional,retained,scores]
  simp only [mul_assoc]
  rw [expect_tally (trialLaw π q) _ _ (fun i ω => M i ω.1 * testRetained N q D z i ω.2 ω.2)]
  simp only [show ∀ i ω, testRetained N q D z i ω ω = testFlag N q D z i ω from fun _ _ => rfl]
  constructor
  · have hu := sum_le_sum (s:=line D b z) (fun i hi =>
      mul_le_mul_of_nonneg_left (h.mass_cell z i).2 (l.pos i hi))
    rw [← sum_mul] at hu
    linarith only [hu,mul_le_mul_of_nonneg_right l.upper (sq_nonneg a.θ)]
  have hl := sum_le_sum (s:=line D b z) (fun i hi =>
      mul_le_mul_of_nonneg_left (h.mass_cell z i).1 (l.pos i hi))
  have e (i : Cell B k V) :
      f.u b z i * (1-a.α*d i/a.R-a.β*ε) =
      f.u b z i - a.α/a.R * (f.u b z i*d i) - f.u b z i*(a.β*ε) := by ring
  simp only [e,sum_sub_distrib,← mul_sum,← sum_mul] at hl
  unfold tally
  linarith only [hl,mul_le_mul_of_nonneg_right l.upper (mul_nonneg h.rates.group.le he)]

theorem counter_test (l : LineData D f b z) :
    mean (trialLaw π q) (fun ω => (tests N D f q M mark a b z ω).J) ≤
      tally D f b z (fun i => f.counter i) +
      a.β*tally D f b z (fun i => if i ∈ G then 1 else 0) + 4*a.θ^2*a.K := by
  dsimp only [tests,provisional,retained,scores]
  simp only [mul_assoc]
  rw [expect_tally (trialLaw π q) _ _ (fun i ω => M i ω.1 *
    (testRetained N q D z i ω.2 ω.2 * (f.counter i + mark i ω.1)))]
  simp only [show ∀ i ω, testRetained N q D z i ω ω = testFlag N q D z i ω from fun _ _ => rfl]
  have hu := sum_le_sum (s:=line D b z) (fun i hi =>
      mul_le_mul_of_nonneg_left (h.counter_cell z (line_active hi)) (l.pos i hi))
  have e (i : Cell B k V) :
      f.u b z i * (f.counter i + a.β*(if i ∈ G then 1 else 0) + 2*a.θ^2*a.K) =
      f.u b z i * f.counter i + a.β * (f.u b z i*(if i ∈ G then 1 else 0)) +
      f.u b z i*(2*a.θ^2*a.K) := by ring
  simp only [e,sum_add_distrib,← mul_sum,← sum_mul] at hu
  unfold tally
  simp only [mul_assoc] at hu ⊢
  linarith only [hu,mul_le_mul_of_nonneg_right l.upper
    (mul_nonneg (sq_nonneg a.θ) h.rates.counter.le)]

end LocalData

theorem Rare.row_test {θ p : ℝ} (h : Rare N q D θ) (hk : 0 < k) (hp : 0 < p)
    (hb : ∀ r ∈ (D b).rows, p ≤ f.πr b r) :
    let R := ∑ r ∈ (D b).rows, 1 / (k * f.πr b r)
    R ≤ mean (law q) (rowFlag q D f b) ∧ mean (law q) (rowFlag q D f b) ≤ R + 2*θ^2/p := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  dsimp only
  unfold rowFlag
  simp only [div_eq_inv_mul]
  rw [expect_tally (law q) _ _ (fun r => retain q (line D b (.inl r)))]
  constructor
  · exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
      (h.retain_mean (h.rate b (.inl r))).1 (inv_nonneg.mpr
        (mul_nonneg kp.le (hp.le.trans (hb r hr))))
  have hc : ((D b).rows.card : ℝ) ≤ k := by
    exact_mod_cast (show (D b).rows.card ≤ k from
      (card_le_univ _).trans (Fintype.card_fin k).le)
  calc
    _ ≤ ∑ r ∈ (D b).rows, (((k:ℝ) * f.πr b r)⁻¹*1 + (k*p : ℝ)⁻¹*(2*θ^2)) := by
      refine sum_le_sum fun r hr => ?_
      have ht := (h.retain_mean (h.rate b (.inl r))).2
      have hr' := mul_le_mul_of_nonneg_left (hb r hr) kp.le
      have c := (mul_pos kp hp).trans_le hr'
      exact (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr c.le)).trans (by
        rw [mul_add]
        exact add_le_add_right (mul_le_mul_of_nonneg_right
          (inv_anti₀ (mul_pos kp hp) hr')
          (by positivity)) _)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      refine add_le_add_right ?_ _
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp)

end
end CliqueFreePacking.Sharp
