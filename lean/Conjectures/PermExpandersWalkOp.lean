import Conjectures.PermExpandersAccounting
import Conjectures.PermExpandersSpectral
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operator-Valued Walk Amplification for Noncommuting Multipliers

Unconditional Lean 4 formalization of `results/permutation-group-expanders/accuracy.md`
§"A walk with freely chosen multipliers" (working directly on the vector-valued space
`I → (G → ℝ)` with `L²₀(G)` fibers, requiring zero representation theory):
1. Vector-valued `L²` operator-norm calculus `OpBound` (`opBound_comp`, `opBound_add`,
   `opBound_sum`, `opBound_liftScalar`, `opBound_diagAct`).
2. `accuracy.md` §"Labels for matrices":
   - `opBound_sandwich_contraction`: `‖P D P‖ ≤ b + 2 τ` (giving `7/8 + 2/64 = 29/32` for
     `τ ≤ 1/64`, `b ≤ 7/8`).
   - `opBound_alternating_pow`: iterated alternating contraction `‖(P D P)^r‖ ≤ ρ^r` for
     `2r`-step walks.
   - `block_multiplier_layer_bias`: averaging over `P₀`-blocks (`‖P₀ - J‖ ≤ θ/2`) of a
     `2θ`-biased labeling yields operator norm `≤ 3θ` on `L²₀(G)` invariant under ARBITRARY
     left multipliers `u_B ∈ G` on every block!
3. Double conflict-free register schedule `regSchedule` (`IsDoubleConflictFree` via
   `regSchedule_isDoubleConflictFree` on every contiguous interval of length `≥ 2`), and
   the projection-expansion exponent inequality.
4. `RegisterWalkSystem.matrix_walk_bias_bound` / `matrix_walk_hasBias` (`accuracy.md`
   §"Why the same decay holds"):
   For any `RegisterWalkSystem` (`‖K - P‖ ≤ λ`, `‖A_i - J_X‖ ≤ θ`, layer bias `≤ 3θ`,
   `5 θ ≤ λ^4`, double conflict-free schedule `c : Fin t → Fin k`), the `2^t` expansion of
   `P V_{t-1} (P + Z) ⋯ V_0 (P + Z)` bounds EVERY term by `λ^(t - 1)`, proving
   `HasBias wordOut (2 ^ t * λ ^ (t - 1))` for **EVERY** choice of multipliers `(b, u)`!
-/

namespace PermExpanders

open scoped BigOperators

/-! ## 1. Vector-Valued `L²(I, L²₀(G))` Operator Calculus -/

section VecL2Ops

variable {I G : Type*} [Fintype I] [Fintype G]

/-- Unnormalized `L²` inner product on `I → (G → ℝ)`. -/
def vecInner (F H : I → G → ℝ) : ℝ :=
  ∑ i : I, innerProd (F i) (H i)

/-- Squared `L²` norm on `I → (G → ℝ)`. -/
def vecNormSq (F : I → G → ℝ) : ℝ :=
  vecInner F F

/-- Fiberwise zero-mean condition (`F i ∈ L²₀(G)` for every `i : I`). -/
def IsVecZeroMean (F : I → G → ℝ) : Prop :=
  ∀ i : I, IsZeroMean (F i)

/-- Operator-norm bound `‖T F‖₂ ≤ c ‖F‖₂` on fiberwise zero-mean functions. -/
def OpBound (T : (I → G → ℝ) → (I → G → ℝ)) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ F : I → G → ℝ, IsVecZeroMean F → vecNormSq (T F) ≤ c ^ 2 * vecNormSq F

/-- Operator preserves fiberwise zero-mean functions. -/
def PreservesZM (T : (I → G → ℝ) → (I → G → ℝ)) : Prop :=
  ∀ F : I → G → ℝ, IsVecZeroMean F → IsVecZeroMean (T F)

lemma vecNormSq_eq_sum (F : I → G → ℝ) : vecNormSq F = ∑ i : I, normSq (F i) := rfl

lemma vecNormSq_nonneg (F : I → G → ℝ) : 0 ≤ vecNormSq F :=
  Finset.sum_nonneg fun i _ => normSq_nonneg (F i)

lemma vecInner_sq_le (F H : I → G → ℝ) :
    (vecInner F H) ^ 2 ≤ vecNormSq F * vecNormSq H := by
  have habs_le : |vecInner F H| ≤ ∑ i : I, Real.sqrt (normSq (F i)) * Real.sqrt (normSq (H i)) := by
    calc
      |vecInner F H| ≤ ∑ i : I, |innerProd (F i) (H i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : I, Real.sqrt (normSq (F i)) * Real.sqrt (normSq (H i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hcs := innerProd_sq_le (F i) (H i)
        have hsq : (Real.sqrt (normSq (F i)) * Real.sqrt (normSq (H i))) ^ 2 =
            normSq (F i) * normSq (H i) := by
          rw [mul_pow, Real.sq_sqrt (normSq_nonneg _), Real.sq_sqrt (normSq_nonneg _)]
        have hnn : 0 ≤ Real.sqrt (normSq (F i)) * Real.sqrt (normSq (H i)) := by positivity
        rw [abs_le]; constructor <;> nlinarith
  -- Real Cauchy–Schwarz on `I`.
  let a : I → ℝ := fun i => Real.sqrt (normSq (F i))
  let b : I → ℝ := fun i => Real.sqrt (normSq (H i))
  have hcsI : (∑ i : I, a i * b i) ^ 2 ≤ (∑ i : I, (a i) ^ 2) * (∑ i : I, (b i) ^ 2) := by
    have hnn : 0 ≤ ∑ i : I, ∑ j : I, (a i * b j - a j * b i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i : I, ∑ j : I, (a i * b j - a j * b i) ^ 2 =
        2 * ((∑ i : I, (a i) ^ 2) * (∑ j : I, (b j) ^ 2) - (∑ i : I, a i * b i) ^ 2) := by
      calc
        ∑ i : I, ∑ j : I, (a i * b j - a j * b i) ^ 2
            = ∑ i : I, ∑ j : I,
                ((a i) ^ 2 * (b j) ^ 2 - 2 * ((a i * b i) * (a j * b j)) + (a j) ^ 2 * (b i) ^ 2) := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring
        _ = (∑ i : I, ∑ j : I, (a i) ^ 2 * (b j) ^ 2) -
              2 * (∑ i : I, ∑ j : I, (a i * b i) * (a j * b j)) +
              (∑ i : I, ∑ j : I, (a j) ^ 2 * (b i) ^ 2) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = (∑ i : I, (a i) ^ 2) * (∑ j : I, (b j) ^ 2) -
              2 * (∑ i : I, a i * b i) ^ 2 +
              (∑ j : I, (a j) ^ 2) * (∑ i : I, (b i) ^ 2) := by
              simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
        _ = _ := by ring
    linarith
  have ha2 : ∑ i : I, (a i) ^ 2 = vecNormSq F :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (normSq_nonneg _)
  have hb2 : ∑ i : I, (b i) ^ 2 = vecNormSq H :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (normSq_nonneg _)
  rw [ha2, hb2] at hcsI
  have hsq_abs : (vecInner F H) ^ 2 ≤ (∑ i : I, a i * b i) ^ 2 := by
    rw [← sq_abs (vecInner F H)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  exact hsq_abs.trans hcsI

lemma vecNormSq_add_le {F H : I → G → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {M : ℝ} (hM : 0 ≤ M) (hF : vecNormSq F ≤ a ^ 2 * M) (hH : vecNormSq H ≤ b ^ 2 * M) :
    vecNormSq (fun i x => F i x + H i x) ≤ (a + b) ^ 2 * M := by
  have hexp : vecNormSq (fun i x => F i x + H i x) =
      vecNormSq F + 2 * vecInner F H + vecNormSq H := by
    simp only [vecNormSq, vecInner]
    have h1 : ∀ i : I, innerProd (fun x => F i x + H i x) (fun x => F i x + H i x) =
        normSq (F i) + 2 * innerProd (F i) (H i) + normSq (H i) := fun i => normSq_add (F i) (H i)
    simp_rw [h1, Finset.sum_add_distrib, Finset.mul_sum]
    rfl
  have hcs := vecInner_sq_le F H
  have hip : vecInner F H ≤ a * b * M := by
    have hprod : vecNormSq F * vecNormSq H ≤ (a * b * M) ^ 2 := by
      calc
        vecNormSq F * vecNormSq H ≤ (a ^ 2 * M) * (b ^ 2 * M) :=
          mul_le_mul hF hH (vecNormSq_nonneg H) (by positivity)
        _ = (a * b * M) ^ 2 := by ring
    have hnn : 0 ≤ a * b * M := by positivity
    nlinarith
  rw [hexp]
  nlinarith

lemma opBound_id : OpBound (id : (I → G → ℝ) → (I → G → ℝ)) 1 :=
  ⟨by norm_num, fun F _ => by simp⟩

lemma opBound_mono {T : (I → G → ℝ) → (I → G → ℝ)} {c₁ c₂ : ℝ}
    (hT : OpBound T c₁) (hle : c₁ ≤ c₂) : OpBound T c₂ :=
  ⟨hT.1.trans hle, fun F hF =>
    (hT.2 F hF).trans (mul_le_mul_of_nonneg_right (by nlinarith [hT.1]) (vecNormSq_nonneg F))⟩

lemma opBound_comp {T₁ T₂ : (I → G → ℝ) → (I → G → ℝ)} {c₁ c₂ : ℝ}
    (h₁ : OpBound T₁ c₁) (h₂ : OpBound T₂ c₂) (hzm₂ : PreservesZM T₂) :
    OpBound (fun F => T₁ (T₂ F)) (c₁ * c₂) := by
  refine ⟨mul_nonneg h₁.1 h₂.1, fun F hF => ?_⟩
  calc
    vecNormSq (T₁ (T₂ F)) ≤ c₁ ^ 2 * vecNormSq (T₂ F) := h₁.2 (T₂ F) (hzm₂ F hF)
    _ ≤ c₁ ^ 2 * (c₂ ^ 2 * vecNormSq F) := mul_le_mul_of_nonneg_left (h₂.2 F hF) (sq_nonneg _)
    _ = (c₁ * c₂) ^ 2 * vecNormSq F := by ring

lemma opBound_add {T₁ T₂ : (I → G → ℝ) → (I → G → ℝ)} {c₁ c₂ : ℝ}
    (h₁ : OpBound T₁ c₁) (h₂ : OpBound T₂ c₂) :
    OpBound (fun F i x => T₁ F i x + T₂ F i x) (c₁ + c₂) :=
  ⟨add_nonneg h₁.1 h₂.1, fun F hF =>
    vecNormSq_add_le h₁.1 h₂.1 (vecNormSq_nonneg F) (h₁.2 F hF) (h₂.2 F hF)⟩

lemma opBound_sum {α : Type*} [DecidableEq α] (s : Finset α)
    (T : α → (I → G → ℝ) → (I → G → ℝ)) (c : α → ℝ)
    (hT : ∀ a ∈ s, OpBound (T a) (c a)) :
    OpBound (fun F i x => ∑ a ∈ s, T a F i x) (∑ a ∈ s, c a) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun F _ => ?_⟩
    simp [vecNormSq, vecInner, innerProd]
  | insert a s ha ih =>
    have hTa := hT a (Finset.mem_insert_self a s)
    have hTs := ih (fun b hb => hT b (Finset.mem_insert_of_mem hb))
    have hadd := opBound_add hTa hTs
    refine ⟨by rw [Finset.sum_insert ha]; exact hadd.1, fun F hF => ?_⟩
    rw [Finset.sum_insert ha]
    have hfun : (fun i x => ∑ b ∈ insert a s, T b F i x) =
        fun i x => T a F i x + ∑ b ∈ s, T b F i x := by
      ext i x; exact Finset.sum_insert ha
    dsimp only
    rw [hfun]
    exact hadd.2 F hF

/-- Diagonal group-action operator `D_f F i = regAction (f i) (F i)` is an isometry. -/
def diagAct [Group G] (f : I → G) (F : I → G → ℝ) : I → G → ℝ :=
  fun i => regAction (f i) (F i)

omit [Fintype I] in
lemma diagAct_preservesZM [Group G] (f : I → G) : PreservesZM (diagAct f) :=
  fun _ hF i => regAction_zeroMean (f i) (hF i)

lemma diagAct_vecNormSq [Group G] (f : I → G) (F : I → G → ℝ) :
    vecNormSq (diagAct f F) = vecNormSq F :=
  Finset.sum_congr rfl fun i _ => regAction_normSq (f i) (F i)

lemma opBound_diagAct [Group G] (f : I → G) : OpBound (diagAct f) 1 :=
  ⟨by norm_num, fun F _ => by rw [diagAct_vecNormSq]; simp⟩

/-- Lift ANY scalar linear operator `K : (I → ℝ) → (I → ℝ)` pointwise across the `G` fibers. -/
def liftScalar (K : (I → ℝ) → (I → ℝ)) (F : I → G → ℝ) : I → G → ℝ :=
  fun i x => K (fun j => F j x) i

omit [Fintype I] in
lemma liftScalar_preservesZM {K : (I → ℝ) → (I → ℝ)}
    (hK_lin : ∀ (f : I → G → ℝ) (i : I), ∑ x : G, K (fun j => f j x) i = K (fun j => ∑ x : G, f j x) i)
    (hK_zero : K 0 = 0) :
    PreservesZM (liftScalar K : (I → G → ℝ) → (I → G → ℝ)) := by
  intro F hF i
  unfold IsZeroMean liftScalar
  rw [hK_lin F i]
  have hz : (fun j : I => ∑ x : G, F j x) = 0 := funext hF
  rw [hz, hK_zero]; rfl

lemma opBound_liftScalar {K : (I → ℝ) → (I → ℝ)} {c : ℝ} (hc : 0 ≤ c)
    (hK : ∀ g : I → ℝ, ∑ i : I, (K g i) ^ 2 ≤ c ^ 2 * ∑ i : I, (g i) ^ 2) :
    OpBound (liftScalar K : (I → G → ℝ) → (I → G → ℝ)) c := by
  refine ⟨hc, fun F _ => ?_⟩
  simp only [vecNormSq_eq_sum, normSq_eq_sum_sq, liftScalar]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i x => (F i x) ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => hK (fun j => F j x)

/-- Uniform index-averaging projection `J_I` on `I → (G → ℝ)`. -/
noncomputable def avgOp [Nonempty I] (F : I → G → ℝ) : I → G → ℝ :=
  fun _ x => (∑ j : I, F j x) / (Fintype.card I : ℝ)

lemma avgOp_preservesZM [Nonempty I] : PreservesZM (avgOp (I := I) (G := G)) := by
  intro F hF _
  unfold IsZeroMean avgOp
  rw [← Finset.sum_div, Finset.sum_comm]
  have h0 : ∀ j : I, ∑ x : G, F j x = 0 := hF
  simp [h0]

lemma opBound_avgOp [Nonempty I] : OpBound (avgOp (I := I) (G := G)) 1 := by
  have hIpos : (0 : ℝ) < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsc : ∀ g : I → ℝ,
      ∑ _i : I, ((∑ j : I, g j) / (Fintype.card I : ℝ)) ^ 2 ≤ (1 : ℝ) ^ 2 * ∑ i : I, (g i) ^ 2 := by
    intro g
    have hcs : (∑ j : I, g j) ^ 2 ≤ (Fintype.card I : ℝ) * ∑ j : I, (g j) ^ 2 := by
      have hnn : 0 ≤ ∑ i : I, ∑ j : I, (g i - g j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ i : I, ∑ j : I, (g i - g j) ^ 2 =
          2 * ((Fintype.card I : ℝ) * ∑ i : I, (g i) ^ 2 - (∑ i : I, g i) ^ 2) := by
        calc
          ∑ i : I, ∑ j : I, (g i - g j) ^ 2
              = ∑ i : I, ∑ j : I, ((g i) ^ 2 - 2 * (g i * g j) + (g j) ^ 2) := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring
          _ = (∑ i : I, ∑ _j : I, (g i) ^ 2) - 2 * (∑ i : I, ∑ j : I, g i * g j) +
                (∑ _i : I, ∑ j : I, (g j) ^ 2) := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
          _ = (Fintype.card I : ℝ) * ∑ i : I, (g i) ^ 2 - 2 * (∑ i : I, g i) ^ 2 +
                (Fintype.card I : ℝ) * ∑ j : I, (g j) ^ 2 := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                  ← Finset.mul_sum, ← Finset.sum_mul, sq]
          _ = _ := by ring
      linarith
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_pow, one_mul, div_pow]
    rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hIpos)]
    nlinarith
  exact opBound_liftScalar (K := fun g _ => (∑ j : I, g j) / (Fintype.card I : ℝ)) (by norm_num) hsc

/-- If `lbl : I → G` has bias `≤ b`, then `‖avgOp ∘ diagAct lbl ∘ avgOp‖ ≤ b`. -/
lemma opBound_avg_diag_avg [Nonempty I] [Group G] {lbl : I → G} {b : ℝ}
    (hb : 0 ≤ b)
    (hbias : ∀ f : G → ℝ, IsZeroMean f →
      normSq (fun x => (∑ i : I, regAction (lbl i) f x) / (Fintype.card I : ℝ)) ≤ b ^ 2 * normSq f) :
    OpBound (fun F => avgOp (diagAct lbl (avgOp F))) b := by
  refine ⟨hb, fun F hF => ?_⟩
  let fbar : G → ℝ := fun x => (∑ j : I, F j x) / (Fintype.card I : ℝ)
  have hfbar_zm : IsZeroMean fbar := avgOp_preservesZM F hF (Classical.arbitrary I)
  have hrew : ∀ i : I, avgOp (diagAct lbl (avgOp F)) i =
      fun x => (∑ j : I, regAction (lbl j) fbar x) / (Fintype.card I : ℝ) := fun _ => rfl
  have hnorm_in : (Fintype.card I : ℝ) * normSq fbar ≤ vecNormSq F := by
    have h1 := (opBound_avgOp (I := I) (G := G)).2 F hF
    have havg : vecNormSq (avgOp F) = (Fintype.card I : ℝ) * normSq fbar := by
      change ∑ _i : I, normSq fbar = _
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [havg, one_pow, one_mul] at h1
    exact h1
  calc
    vecNormSq (avgOp (diagAct lbl (avgOp F)))
        = (Fintype.card I : ℝ) *
            normSq (fun x => (∑ j : I, regAction (lbl j) fbar x) / (Fintype.card I : ℝ)) := by
          simp [vecNormSq_eq_sum, hrew, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card I : ℝ) * (b ^ 2 * normSq fbar) :=
          mul_le_mul_of_nonneg_left (hbias fbar hfbar_zm) (Nat.cast_nonneg _)
    _ = b ^ 2 * ((Fintype.card I : ℝ) * normSq fbar) := by ring
    _ ≤ b ^ 2 * vecNormSq F := mul_le_mul_of_nonneg_left hnorm_in (sq_nonneg b)

end VecL2Ops

/-! ## 2. Labels for Matrices: `P D P` Contraction and Block-Multiplier Robustness (`accuracy.md` §1.1) -/

section LabelsForMatrices

variable {I G : Type*} [Fintype I] [Fintype G]

/-- Regular permutation-walk operator `walkOp step F i = (1/deg) ∑ α, F ((step α)⁻¹ i)`. -/
noncomputable def walkOp {deg : ℕ} (step : Fin deg → Equiv.Perm I) (F : I → G → ℝ) : I → G → ℝ :=
  fun i x => (∑ α : Fin deg, F ((step α)⁻¹ i) x) / (deg : ℝ)

omit [Fintype I] in
lemma walkOp_preservesZM {deg : ℕ} (step : Fin deg → Equiv.Perm I) :
    PreservesZM (walkOp step : (I → G → ℝ) → (I → G → ℝ)) := by
  intro F hF i
  unfold IsZeroMean walkOp
  rw [← Finset.sum_div, Finset.sum_comm]
  have h0 : ∀ j : I, ∑ x : G, F j x = 0 := hF
  simp [h0]

lemma opBound_walkOp {deg : ℕ} (hdeg : 0 < deg) (step : Fin deg → Equiv.Perm I) :
    OpBound (walkOp step : (I → G → ℝ) → (I → G → ℝ)) 1 := by
  have hdeg_pos : (0 : ℝ) < (deg : ℝ) := Nat.cast_pos.mpr hdeg
  have hsc : ∀ g : I → ℝ,
      ∑ i : I, ((∑ α : Fin deg, g ((step α)⁻¹ i)) / (deg : ℝ)) ^ 2 ≤
        (1 : ℝ) ^ 2 * ∑ i : I, (g i) ^ 2 := by
    intro g
    have hpt : ∀ i : I,
        (∑ α : Fin deg, g ((step α)⁻¹ i)) ^ 2 ≤ (deg : ℝ) * ∑ α : Fin deg, (g ((step α)⁻¹ i)) ^ 2 := by
      intro i
      have hnn : 0 ≤ ∑ α : Fin deg, ∑ β : Fin deg, (g ((step α)⁻¹ i) - g ((step β)⁻¹ i)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ α : Fin deg, ∑ β : Fin deg, (g ((step α)⁻¹ i) - g ((step β)⁻¹ i)) ^ 2 =
          2 * ((deg : ℝ) * ∑ α : Fin deg, (g ((step α)⁻¹ i)) ^ 2 -
            (∑ α : Fin deg, g ((step α)⁻¹ i)) ^ 2) := by
        calc
          ∑ α : Fin deg, ∑ β : Fin deg, (g ((step α)⁻¹ i) - g ((step β)⁻¹ i)) ^ 2
              = ∑ α : Fin deg, ∑ β : Fin deg,
                  ((g ((step α)⁻¹ i)) ^ 2 - 2 * (g ((step α)⁻¹ i) * g ((step β)⁻¹ i)) +
                    (g ((step β)⁻¹ i)) ^ 2) := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring
          _ = (∑ α : Fin deg, ∑ _β : Fin deg, (g ((step α)⁻¹ i)) ^ 2) -
                2 * (∑ α : Fin deg, ∑ β : Fin deg, g ((step α)⁻¹ i) * g ((step β)⁻¹ i)) +
                (∑ _α : Fin deg, ∑ β : Fin deg, (g ((step β)⁻¹ i)) ^ 2) := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
          _ = (deg : ℝ) * ∑ α : Fin deg, (g ((step α)⁻¹ i)) ^ 2 -
                2 * (∑ α : Fin deg, g ((step α)⁻¹ i)) ^ 2 +
                (deg : ℝ) * ∑ β : Fin deg, (g ((step β)⁻¹ i)) ^ 2 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← Finset.mul_sum, ← Finset.sum_mul, sq]
          _ = _ := by ring
      linarith
    calc
      ∑ i : I, ((∑ α : Fin deg, g ((step α)⁻¹ i)) / (deg : ℝ)) ^ 2
          = (∑ i : I, (∑ α : Fin deg, g ((step α)⁻¹ i)) ^ 2) / (deg : ℝ) ^ 2 := by
            simp_rw [div_pow, ← Finset.sum_div]
      _ ≤ (∑ i : I, (deg : ℝ) * ∑ α : Fin deg, (g ((step α)⁻¹ i)) ^ 2) / (deg : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hpt i) (sq_nonneg _)
      _ = (∑ α : Fin deg, ∑ i : I, (g ((step α)⁻¹ i)) ^ 2) / (deg : ℝ) := by
            rw [← Finset.mul_sum, Finset.sum_comm]; field_simp
      _ = (∑ _α : Fin deg, ∑ i : I, (g i) ^ 2) / (deg : ℝ) := by
            congr 1; refine Finset.sum_congr rfl fun α _ => ?_
            exact Fintype.sum_equiv (step α)⁻¹ (fun i => (g ((step α)⁻¹ i)) ^ 2)
              (fun i => (g i) ^ 2) (fun _ => rfl)
      _ = (1 : ℝ) ^ 2 * ∑ i : I, (g i) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              one_pow, one_mul]
            field_simp
  exact opBound_liftScalar (K := fun g i => (∑ α : Fin deg, g ((step α)⁻¹ i)) / (deg : ℝ))
    (by norm_num) hsc

/-- **Three-term `P D P` contraction (`accuracy.md` §1.1 & §1.2):**
Given `P₁, P₂` with `‖P₁ - J‖ ≤ θ₁`, `‖P₂ - J‖ ≤ θ₂`, `‖P₁‖ ≤ 1`, and `‖J D J‖ ≤ b` with
`‖D‖ ≤ 1`, we have `‖P₂ ∘ D ∘ P₁‖ ≤ b + θ₁ + θ₂`.
Used TWICE in `accuracy.md`:
1. `‖P D P‖ ≤ 7/8 + 1/64 + 1/64 = 29/32` (`θ₁ = θ₂ = 1/64, b = 7/8`).
2. `‖A_b D_j A_a‖ ≤ 3θ + θ + θ = 5θ` (`θ₁ = θ₂ = θ, b = 3θ`). -/
theorem opBound_sandwich_contraction
    {P₁ P₂ D J : (I → G → ℝ) → (I → G → ℝ)} {b θ₁ θ₂ : ℝ}
    (hJ : OpBound J 1) (hJ_zm : PreservesZM J)
    (hP₁ : OpBound P₁ 1) (hP₁_zm : PreservesZM P₁)
    (hD : OpBound D 1) (hD_zm : PreservesZM D)
    (hD_sub : ∀ F H i x, D (fun j y => F j y - H j y) i x = D F i x - D H i x)
    (hJ_sub : ∀ F H i x, J (fun j y => F j y - H j y) i x = J F i x - J H i x)
    (hJDJ : OpBound (fun F => J (D (J F))) b)
    (hdiff₁ : OpBound (fun F i x => P₁ F i x - J F i x) θ₁)
    (hdiff₂ : OpBound (fun F i x => P₂ F i x - J F i x) θ₂) :
    OpBound (fun F => P₂ (D (P₁ F))) (b + θ₁ + θ₂) := by
  have hzm_diff₁ : PreservesZM (fun F i x => P₁ F i x - J F i x) := fun F hF i => by
    unfold IsZeroMean; rw [Finset.sum_sub_distrib, hP₁_zm F hF i, hJ_zm F hF i, sub_self]
  -- Algebraic identity: `P₂ D P₁ = J D J + J D (P₁ - J) + (P₂ - J) D P₁`!
  have hid : ∀ F i x,
      P₂ (D (P₁ F)) i x =
        (J (D (J F)) i x + J (D (fun j y => P₁ F j y - J F j y)) i x) +
        (P₂ (D (P₁ F)) i x - J (D (P₁ F)) i x) := by
    intro F i x
    have h1 : J (D (fun j y => P₁ F j y - J F j y)) i x =
        J (D (P₁ F)) i x - J (D (J F)) i x := by
      have hD' : D (fun j y => P₁ F j y - J F j y) = fun j y => D (P₁ F) j y - D (J F) j y := by
        ext j y; exact hD_sub (P₁ F) (J F) j y
      rw [hD', hJ_sub]
    linarith
  have hterm2 : OpBound (fun F => J (D (fun j y => P₁ F j y - J F j y))) θ₁ := by
    have h1 := opBound_comp hJ (opBound_comp hD hdiff₁ hzm_diff₁) (fun F hF => hD_zm _ (hzm_diff₁ F hF))
    simpa using h1
  have hterm3 : OpBound (fun F i x => P₂ (D (P₁ F)) i x - J (D (P₁ F)) i x) θ₂ := by
    have h1 := opBound_comp hdiff₂ (opBound_comp hD hP₁ hP₁_zm) (fun F hF => hD_zm _ (hP₁_zm F hF))
    simpa using h1
  have hcomb := opBound_add (opBound_add hJDJ hterm2) hterm3
  refine ⟨hcomb.1, fun F hF => ?_⟩
  have hfun : P₂ (D (P₁ F)) = fun i x =>
      (J (D (J F)) i x + J (D (fun j y => P₁ F j y - J F j y)) i x) +
      (P₂ (D (P₁ F)) i x - J (D (P₁ F)) i x) := by
    ext i x; exact hid F i x
  dsimp only
  rw [hfun]
  exact hcomb.2 F hF

/-- Iterated `2r`-step operator contraction (`accuracy.md` §1.1):
if `‖P D P‖ ≤ ρ` and `‖D‖ ≤ 1`, then `‖D (P D)^{2r}‖ ≤ ρ^r`! -/
theorem opBound_alternating_pow {P D : (I → G → ℝ) → (I → G → ℝ)} {ρ : ℝ}
    (hD : OpBound D 1) (hD_zm : PreservesZM D) (hP_zm : PreservesZM P)
    (hPDP : OpBound (fun F => P (D (P F))) ρ) :
    ∀ r : ℕ, OpBound (fun F => D (((fun H => P (D H))^[2 * r]) F)) (ρ ^ r) := by
  intro r
  induction r with
  | zero =>
    simpa using hD
  | succ r ih =>
    have hstep : ∀ F,
        D (((fun H => P (D H))^[2 * (r + 1)]) F) =
          D (P (D (P (D (((fun H => P (D H))^[2 * r]) F))))) := by
      intro F
      rw [show 2 * (r + 1) = 2 + 2 * r by omega, Function.iterate_add_apply]
      rfl
    have hzm_prev : PreservesZM (fun F => D (((fun H => P (D H))^[2 * r]) F)) := by
      intro F hF
      have hit : ∀ k, PreservesZM ((fun H => P (D H))^[k]) := by
        intro k; induction k with
        | zero => exact fun _ h => h
        | succ k ihk => intro H hH; rw [Function.iterate_succ_apply']; exact hP_zm _ (hD_zm _ (ihk H hH))
      exact hD_zm _ (hit (2 * r) F hF)
    have hcomp := opBound_comp hD (opBound_comp hPDP ih hzm_prev)
      (fun F hF => hP_zm _ (hD_zm _ (hP_zm _ (hzm_prev F hF))))
    have hmul : 1 * (ρ * ρ ^ r) = ρ ^ (r + 1) := by rw [one_mul, pow_succ']
    rw [hmul] at hcomp
    refine ⟨hcomp.1, fun F hF => ?_⟩
    dsimp only
    rw [hstep F]
    exact hcomp.2 F hF

/-- **Block-Multiplier Layer Bias (`accuracy.md` §1.1):**
Given a labeling `lbl : I → G` with bias `≤ 2 * θ`, a regular walk `P₀` of degree `h ≥ 1`
with `‖P₀ - J‖ ≤ θ / 2`, and ARBITRARY left multipliers `u : I → G` on each block
`B_i = {(step α)⁻¹ i | α : Fin h}`, the multiplied block labeling `(i, α) ↦ u i * lbl ((step α)⁻¹ i)`
has spectral bias at most `3 * θ` on `L²₀(G)`! -/
theorem block_multiplier_layer_bias [Nonempty I] [Group G] {h : ℕ} (_hh : 0 < h)
    (step : Fin h → Equiv.Perm I) (lbl : I → G) {θ : ℝ} (hθ : 0 ≤ θ)
    (hlbl : ∀ f : G → ℝ, IsZeroMean f →
      normSq (fun x => (∑ i : I, regAction (lbl i) f x) / (Fintype.card I : ℝ)) ≤
        (2 * θ) ^ 2 * normSq f)
    (hP₀ : OpBound (fun (F : I → G → ℝ) i x => walkOp step F i x - avgOp F i x) (θ / 2))
    (u : I → G) :
    ∀ f : G → ℝ, IsZeroMean f →
      normSq (fun x =>
        (∑ i : I, ∑ α : Fin h, regAction (u i * lbl ((step α)⁻¹ i)) f x) /
          ((Fintype.card I : ℝ) * (h : ℝ))) ≤
      (3 * θ) ^ 2 * normSq f := by
  intro f hf
  let F : I → G → ℝ := fun i => regAction (lbl i) f
  have hF_zm : IsVecZeroMean F := fun i => regAction_zeroMean (lbl i) hf
  have hF_norm : vecNormSq F = (Fintype.card I : ℝ) * normSq f := by
    simp [vecNormSq_eq_sum, F, regAction_normSq, Finset.sum_const, nsmul_eq_mul]
  -- Bound `vecNormSq (walkOp step F) ≤ (5/2 * θ)^2 * |I| * normSq f ≤ (3 * θ)^2 * |I| * normSq f`!
  have hJF : vecNormSq (avgOp F) ≤ (2 * θ) ^ 2 * ((Fintype.card I : ℝ) * normSq f) := by
    have h1 : vecNormSq (avgOp F) = (Fintype.card I : ℝ) *
        normSq (fun x => (∑ i : I, regAction (lbl i) f x) / (Fintype.card I : ℝ)) := by
      change ∑ _i : I, normSq (fun x => (∑ i : I, regAction (lbl i) f x) / (Fintype.card I : ℝ)) = _
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left (hlbl f hf) (Nat.cast_nonneg (Fintype.card I))
    linarith
  have hdiffF : vecNormSq (fun i x => walkOp step F i x - avgOp F i x) ≤
      (θ / 2) ^ 2 * ((Fintype.card I : ℝ) * normSq f) := by
    rw [← hF_norm]; exact hP₀.2 F hF_zm
  have hPF_eq : walkOp step F = fun i x => avgOp F i x + (walkOp step F i x - avgOp F i x) := by
    ext i x; ring
  have hPF_bound : vecNormSq (walkOp step F) ≤ (3 * θ) ^ 2 * ((Fintype.card I : ℝ) * normSq f) := by
    rw [hPF_eq]
    have h1 := vecNormSq_add_le (by linarith) (by linarith)
      (mul_nonneg (Nat.cast_nonneg _) (normSq_nonneg f)) hJF hdiffF
    have h2 : (2 * θ + θ / 2) ^ 2 ≤ (3 * θ) ^ 2 := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg (Nat.cast_nonneg _) (normSq_nonneg f)))
  -- Apply arbitrary left multipliers `u i` (each preserves `normSq`!) and average over `i : I`!
  let H : I → G → ℝ := fun i => regAction (u i) (walkOp step F i)
  have hH_norm : vecNormSq H = vecNormSq (walkOp step F) :=
    Finset.sum_congr rfl fun i _ => regAction_normSq (u i) (walkOp step F i)
  have havg_eq : (fun x =>
      (∑ i : I, ∑ α : Fin h, regAction (u i * lbl ((step α)⁻¹ i)) f x) /
        ((Fintype.card I : ℝ) * (h : ℝ))) = avgOp H (Classical.arbitrary I) := by
    ext x
    unfold avgOp H walkOp
    have hinner : ∀ i : I,
        regAction (u i) (fun y => (∑ α : Fin h, F ((step α)⁻¹ i) y) / (h : ℝ)) x =
          (∑ α : Fin h, regAction (u i * lbl ((step α)⁻¹ i)) f x) / (h : ℝ) := by
      intro i
      simp only [regAction, F, mul_inv_rev, mul_assoc]
    simp_rw [hinner, ← Finset.sum_div, div_div, mul_comm (h : ℝ)]
  have havg_le := (opBound_avgOp (I := I) (G := G)).2 H (fun i =>
    regAction_zeroMean (u i) (walkOp_preservesZM step F hF_zm i))
  have hIpos : (0 : ℝ) < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hLHS : vecNormSq (avgOp H) = (Fintype.card I : ℝ) * normSq (avgOp H (Classical.arbitrary I)) := by
    change ∑ _i : I, normSq (avgOp H (Classical.arbitrary I)) = _
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hLHS, hH_norm, one_pow, one_mul] at havg_le
  rw [havg_eq]
  nlinarith

end LabelsForMatrices

/-! ## 3. Double Conflict-Free Schedule and `2^t` Operator Expansion (`accuracy.md` §1.2) -/

section ScheduleAndExpansion

/-- Recursive double conflict-free schedule (`amplification.md` / `accuracy.md`):
`regSchedule 0 = []`, `regSchedule (j+1) = regSchedule j ++ [2*j, 2*j+1] ++ regSchedule j`.
Uses `2 * j` registers `0, ..., 2*j - 1` and has length `2 * (2^j - 1)`. -/
def regSchedule : ℕ → List ℕ
  | 0 => []
  | j + 1 => regSchedule j ++ [2 * j, 2 * j + 1] ++ regSchedule j

lemma regSchedule_length (j : ℕ) : (regSchedule j).length = 2 * (2 ^ j - 1) := by
  induction j with
  | zero => simp [regSchedule]
  | succ j ih =>
    simp only [regSchedule, List.length_append, List.length_cons, List.length_nil, ih]
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    omega

lemma regSchedule_mem_lt (j x : ℕ) (hx : x ∈ regSchedule j) : x < 2 * j := by
  induction j with
  | zero => simp [regSchedule] at hx
  | succ j ih =>
    simp only [regSchedule, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (h | (rfl | rfl)) | h
    · have := ih h; omega
    · omega
    · omega
    · have := ih h; omega

/-- A schedule `c : Fin t → Fin k` is double conflict-free if every contiguous interval
`[a, b)` of length `b - a ≥ 2` contains adjacent indices `m, m+1` whose values each occur
ONLY ONCE in `[a, b)` (`accuracy.md` §1). -/
def IsDoubleConflictFree {t k : ℕ} (c : Fin t → Fin k) : Prop :=
  ∀ (a b : ℕ), a + 2 ≤ b → (_hb : b ≤ t) →
    ∃ (m : ℕ) (_hma : a ≤ m) (_hmb : m + 1 < b),
      (∀ i : Fin t, a ≤ i.1 → i.1 < b → c i = c ⟨m, by omega⟩ → i.1 = m) ∧
      (∀ i : Fin t, a ≤ i.1 → i.1 < b → c i = c ⟨m + 1, by omega⟩ → i.1 = m + 1)

/-- `regSchedule j` is double conflict-free for EVERY `j : ℕ`! -/
theorem regSchedule_isDoubleConflictFree (j : ℕ) :
    IsDoubleConflictFree
      (fun i : Fin (regSchedule j).length =>
        (⟨(regSchedule j)[i.1]'i.isLt, regSchedule_mem_lt j _ (List.getElem_mem i.isLt)⟩ : Fin (2 * j))) := by
  induction j with
  | zero =>
    intro a b h2 hle; simp [regSchedule] at hle; omega
  | succ j ih =>
    intro a b h2 hle
    let L := regSchedule j
    let n := L.length
    have hn_eq : n = (regSchedule j).length := rfl
    have hsched : regSchedule (j + 1) = L ++ [2 * j, 2 * j + 1] ++ L := rfl
    have hlen : (regSchedule (j + 1)).length = n + 2 + n := by
      simp [hsched, n]; omega
    have hget_left : ∀ idx : ℕ, (h : idx < n) →
        (regSchedule (j + 1))[idx]'(by omega) = L[idx]'h := fun idx h => by
      simp only [hsched, List.append_assoc]
      rw [List.getElem_append_left h]
    have hget_mid0 : (regSchedule (j + 1))[n]'(by omega) = 2 * j := by
      simp only [hsched, List.append_assoc]
      rw [List.getElem_append_right le_rfl]
      simp
    have hget_mid1 : (regSchedule (j + 1))[n + 1]'(by omega) = 2 * j + 1 := by
      simp only [hsched, List.append_assoc]
      rw [List.getElem_append_right (by omega : n ≤ n + 1)]
      simp [n]
    have hget_right : ∀ idx : ℕ, (h : n + 2 ≤ idx) → (h2 : idx < n + 2 + n) →
        (regSchedule (j + 1))[idx]'(by omega) = L[idx - (n + 2)]'(by omega) := fun idx h h2 => by
      simp only [hsched]
      rw [List.getElem_append_right (by simp; omega)]
      congr 1; simp [n]
    have hget_congr : ∀ (p q : ℕ) (hp : p < (regSchedule (j + 1)).length)
        (hq : q < (regSchedule (j + 1)).length), p = q →
        (regSchedule (j + 1))[p]'hp = (regSchedule (j + 1))[q]'hq := by
      rintro _ _ _ _ rfl; rfl
    by_cases hble : b ≤ n
    · obtain ⟨m, hm1, hm2, hu1, hu2⟩ := ih a b h2 hble
      refine ⟨m, hm1, hm2, fun i hi1 hi2 heq => ?_, fun i hi1 hi2 heq => ?_⟩
      · have hval := congrArg Fin.val heq
        simp only at hval
        rw [hget_left i.1 (by omega), hget_left m (by omega)] at hval
        exact hu1 ⟨i.1, by omega⟩ hi1 hi2 (Fin.ext hval)
      · have hval := congrArg Fin.val heq
        simp only at hval
        rw [hget_left i.1 (by omega), hget_left (m + 1) (by omega)] at hval
        exact hu2 ⟨i.1, by omega⟩ hi1 hi2 (Fin.ext hval)
    · by_cases hage : n + 2 ≤ a
      · obtain ⟨m, hm1, hm2, hu1, hu2⟩ := ih (a - (n + 2)) (b - (n + 2)) (by omega) (by omega)
        refine ⟨m + (n + 2), by omega, by omega, fun i hi1 hi2 heq => ?_, fun i hi1 hi2 heq => ?_⟩
        · have hval := congrArg Fin.val heq
          simp only at hval
          rw [hget_right i.1 (by omega) (by omega), hget_right (m + (n + 2)) (by omega) (by omega)] at hval
          have hsub : m + (n + 2) - (n + 2) = m := by omega
          simp only [hsub] at hval
          have h := hu1 ⟨i.1 - (n + 2), by omega⟩ (by dsimp; omega) (by dsimp; omega) (Fin.ext hval)
          dsimp at h; omega
        · have hval := congrArg Fin.val heq
          simp only at hval
          rw [hget_right i.1 (by omega) (by omega), hget_right (m + (n + 2) + 1) (by omega) (by omega)] at hval
          have hsub : m + (n + 2) + 1 - (n + 2) = m + 1 := by omega
          simp only [hsub] at hval
          have h := hu2 ⟨i.1 - (n + 2), by omega⟩ (by dsimp; omega) (by dsimp; omega) (Fin.ext hval)
          dsimp at h; omega
      · by_cases hmid : a ≤ n ∧ n + 2 ≤ b
        · -- Interval contains BOTH central elements `n` (`2*j`) and `n+1` (`2*j+1`), each unique in the whole list!
          have huniq_n : ∀ i : Fin (regSchedule (j + 1)).length,
              (regSchedule (j + 1))[i.1]'i.isLt = 2 * j → i.1 = n := by
            intro i hi
            by_cases hlt : i.1 < n
            · rw [hget_left i.1 hlt] at hi
              have := regSchedule_mem_lt j _ (List.getElem_mem hlt); omega
            · by_cases heq : i.1 = n
              · exact heq
              · by_cases heq1 : i.1 = n + 1
                · have h1 := hget_congr i.1 (n + 1) i.isLt (by omega) heq1
                  rw [h1, hget_mid1] at hi; omega
                · rw [hget_right i.1 (by omega) (by omega)] at hi
                  have := regSchedule_mem_lt j _ (List.getElem_mem (by omega : i.1 - (n + 2) < L.length)); omega
          have huniq_n1 : ∀ i : Fin (regSchedule (j + 1)).length,
              (regSchedule (j + 1))[i.1]'i.isLt = 2 * j + 1 → i.1 = n + 1 := by
            intro i hi
            by_cases hlt : i.1 < n
            · rw [hget_left i.1 hlt] at hi
              have := regSchedule_mem_lt j _ (List.getElem_mem hlt); omega
            · by_cases heq : i.1 = n
              · have h1 := hget_congr i.1 n i.isLt (by omega) heq
                rw [h1, hget_mid0] at hi; omega
              · by_cases heq1 : i.1 = n + 1
                · exact heq1
                · rw [hget_right i.1 (by omega) (by omega)] at hi
                  have := regSchedule_mem_lt j _ (List.getElem_mem (by omega : i.1 - (n + 2) < L.length)); omega
          refine ⟨n, hmid.1, by omega, fun i _ _ heq => ?_, fun i _ _ heq => ?_⟩
          · have hval := congrArg Fin.val heq
            simp only [hget_mid0] at hval
            exact huniq_n i hval
          · have hval := congrArg Fin.val heq
            simp only [hget_mid1] at hval
            exact huniq_n1 i hval
        · by_cases hb1 : b = n + 1
          · -- `a ≤ n - 1` and `b = n + 1`, so `a < n`: take `m = n - 1` if `n - a = 1`, else recurse on `[a, n)`!
            by_cases ha1 : a + 1 = n
            · refine ⟨n - 1, by omega, by omega, fun i hi1 hi2 heq => ?_, fun i hi1 hi2 heq => ?_⟩
              · have hval := congrArg Fin.val heq; simp only at hval
                by_cases hin : i.1 = n
                · have h1 := hget_congr i.1 n i.isLt (by omega) hin
                  rw [h1, hget_mid0, hget_left (n - 1) (by omega)] at hval
                  have := regSchedule_mem_lt j _ (List.getElem_mem (by omega : n - 1 < L.length)); omega
                · omega
              · have hval := congrArg Fin.val heq; simp only at hval
                have hmn : n - 1 + 1 = n := by omega
                have h2 : (regSchedule (j + 1))[n - 1 + 1]'(by omega) = 2 * j := by
                  rw [hget_congr (n - 1 + 1) n (by omega) (by omega) hmn, hget_mid0]
                rw [h2] at hval
                by_cases hlt : i.1 < n
                · rw [hget_left i.1 hlt] at hval
                  have := regSchedule_mem_lt j _ (List.getElem_mem hlt); omega
                · omega
            · obtain ⟨m, hm1, hm2, hu1, hu2⟩ := ih a n (by omega) le_rfl
              refine ⟨m, hm1, by omega, fun i hi1 hi2 heq => ?_, fun i hi1 hi2 heq => ?_⟩
              · have hval := congrArg Fin.val heq; simp only at hval
                by_cases hin : i.1 = n
                · have h1 := hget_congr i.1 n i.isLt (by omega) hin
                  rw [h1, hget_mid0, hget_left m (by omega)] at hval
                  have := regSchedule_mem_lt j _ (List.getElem_mem (by omega : m < L.length)); omega
                · rw [hget_left i.1 (by omega), hget_left m (by omega)] at hval
                  exact hu1 ⟨i.1, by omega⟩ hi1 (by omega) (Fin.ext hval)
              · have hval := congrArg Fin.val heq; simp only at hval
                by_cases hin : i.1 = n
                · have h1 := hget_congr i.1 n i.isLt (by omega) hin
                  rw [h1, hget_mid0, hget_left (m + 1) (by omega)] at hval
                  have := regSchedule_mem_lt j _ (List.getElem_mem (by omega : m + 1 < L.length)); omega
                · rw [hget_left i.1 (by omega), hget_left (m + 1) (by omega)] at hval
                  exact hu2 ⟨i.1, by omega⟩ hi1 (by omega) (Fin.ext hval)
          · -- Remaining case: `a = n + 1`, `b ≥ n + 3`!
            have ha_eq : a = n + 1 := by omega
            by_cases hb3 : b = n + 3
            · refine ⟨n + 1, by omega, by omega, fun i hi1 hi2 heq => ?_, fun i hi1 hi2 heq => ?_⟩
              · have hval := congrArg Fin.val heq; simp only [hget_mid1] at hval
                by_cases hi1' : i.1 = n + 1
                · exact hi1'
                · rw [hget_right i.1 (by omega) (by omega)] at hval
                  have := regSchedule_mem_lt j _ (List.getElem_mem (by omega : i.1 - (n + 2) < L.length)); omega
              · have hval := congrArg Fin.val heq; simp only at hval
                by_cases hi1' : i.1 = n + 1
                · have h1 := hget_congr i.1 (n + 1) i.isLt (by omega) hi1'
                  rw [h1, hget_mid1, hget_right (n + 1 + 1) (by omega) (by omega)] at hval
                  have := regSchedule_mem_lt j _ (List.getElem_mem (by omega : n + 1 + 1 - (n + 2) < L.length)); omega
                · omega
            · obtain ⟨m, hm1, hm2, hu1, hu2⟩ := ih 0 (b - (n + 2)) (by omega) (by omega)
              refine ⟨m + (n + 2), by omega, by omega, fun i hi1 hi2 heq => ?_, fun i hi1 hi2 heq => ?_⟩
              · have hval := congrArg Fin.val heq; simp only at hval
                by_cases hi1' : i.1 = n + 1
                · have h1 := hget_congr i.1 (n + 1) i.isLt (by omega) hi1'
                  rw [h1, hget_mid1, hget_right (m + (n + 2)) (by omega) (by omega)] at hval
                  have := regSchedule_mem_lt j _ (List.getElem_mem (by omega : m + (n + 2) - (n + 2) < L.length)); omega
                · rw [hget_right i.1 (by omega) (by omega), hget_right (m + (n + 2)) (by omega) (by omega)] at hval
                  have hsub : m + (n + 2) - (n + 2) = m := by omega
                  simp only [hsub] at hval
                  have h := hu1 ⟨i.1 - (n + 2), by omega⟩ (by dsimp; omega) (by dsimp; omega) (Fin.ext hval)
                  dsimp at h; omega
              · have hval := congrArg Fin.val heq; simp only at hval
                by_cases hi1' : i.1 = n + 1
                · have h1 := hget_congr i.1 (n + 1) i.isLt (by omega) hi1'
                  rw [h1, hget_mid1, hget_right (m + (n + 2) + 1) (by omega) (by omega)] at hval
                  have := regSchedule_mem_lt j _ (List.getElem_mem (by omega : m + (n + 2) + 1 - (n + 2) < L.length)); omega
                · rw [hget_right i.1 (by omega) (by omega), hget_right (m + (n + 2) + 1) (by omega) (by omega)] at hval
                  have hsub : m + (n + 2) + 1 - (n + 2) = m + 1 := by omega
                  simp only [hsub] at hval
                  have h := hu2 ⟨i.1 - (n + 2), by omega⟩ (by dsimp; omega) (by dsimp; omega) (Fin.ext hval)
                  dsimp at h; omega

/-- Register-walk operator system (`accuracy.md` §1.2) on `X × Y` where `Y = ∀ i : Fin k, Yr i`. -/
structure RegisterWalkSystem (G : Type*) [Group G] [Fintype G] (t k d : ℕ) where
  ht : 1 ≤ t
  hd : 1 ≤ d
  X : Type
  Yr : Fin k → Type
  instFX : Fintype X
  instNX : Nonempty X
  instFYr : ∀ i, Fintype (Yr i)
  instNYr : ∀ i, Nonempty (Yr i)
  c : Fin t → Fin k
  hc_dcf : IsDoubleConflictFree c
  ρ : Fin d → ∀ i : Fin k, Equiv.Perm (Yr i)
  π : ∀ i : Fin k, Yr i → Equiv.Perm X
  lbl : Fin (t + 1) → X → G
  lam : ℝ
  θ : ℝ
  hlam0 : 0 ≤ lam
  hlam1 : lam ≤ 1
  hθ0 : 0 ≤ θ
  h5θ : 5 * θ ≤ lam ^ 4
  /-- Register update average `K` has norm `≤ lam` off constants on `Y`. -/
  hK_gap : ∀ g : (∀ i : Fin k, Yr i) → ℝ,
    ∑ y : (∀ i : Fin k, Yr i),
      (((∑ α : Fin d, g (fun i => (ρ α i)⁻¹ (y i))) / (d : ℝ)) -
        (∑ y' : (∀ i : Fin k, Yr i), g y') / (Fintype.card (∀ i : Fin k, Yr i) : ℝ)) ^ 2 ≤
    lam ^ 2 * ∑ y : (∀ i : Fin k, Yr i), (g y) ^ 2
  /-- Controlled outer permutation average `A_i` satisfies `‖A_i - J_X‖ ≤ θ`. -/
  hA_gap : ∀ (i : Fin k) (g : X → ℝ),
    ∑ x : X,
      (((∑ r : Yr i, g ((π i r)⁻¹ x)) / (Fintype.card (Yr i) : ℝ)) -
        (∑ x' : X, g x') / (Fintype.card X : ℝ)) ^ 2 ≤
    θ ^ 2 * ∑ x : X, (g x) ^ 2
  /-- Layer labels `lbl j` (already incorporating arbitrary per-block multipliers `u_{j, B}`!)
  have bias `≤ 3 * θ` on `L²₀(G)`. -/
  hlbl_bias : ∀ (j : Fin (t + 1)) (f : G → ℝ), IsZeroMean f →
    normSq (fun x => (∑ v : X, regAction (lbl j v) f x) / (Fintype.card X : ℝ)) ≤
      (3 * θ) ^ 2 * normSq f

attribute [instance] RegisterWalkSystem.instFX RegisterWalkSystem.instNX
  RegisterWalkSystem.instFYr RegisterWalkSystem.instNYr

namespace RegisterWalkSystem

variable {G : Type*} [Group G] [Fintype G] {t k d : ℕ} (W : RegisterWalkSystem G t k d)

/-- State space `X × Y` where `Y = ∀ i : Fin k, W.Yr i`. -/
abbrev YSpace := ∀ i : Fin k, W.Yr i
abbrev State := W.X × W.YSpace

/-- Word index type: starting state `(x₀, y₀)` plus `t` update choices `α : Fin t → Fin d`. -/
abbrev Word := W.X × W.YSpace × (Fin t → Fin d)

/-- Trajectory states `(x_m, y_m)` at step `m` (`0 ≤ m ≤ t`). -/
def trajState (w : W.Word) : ∀ m : ℕ, m ≤ t → W.State
  | 0, _ => (w.1, w.2.1)
  | m + 1, hm =>
      let prev := trajState w m (by omega)
      let yNext : W.YSpace := fun i => W.ρ (w.2.2 ⟨m, by omega⟩) i (prev.2 i)
      let xNext : W.X := W.π (W.c ⟨m, by omega⟩) (yNext (W.c ⟨m, by omega⟩)) prev.1
      (xNext, yNext)

/-- Ordered word product `z_w = lbl_t(x_t) ⋯ lbl_0(x_0) b(y_0)` (`accuracy.md` §1). -/
def wordProd (b : W.YSpace → G) (w : W.Word) : ∀ m : ℕ, m ≤ t → G
  | 0, _ => W.lbl ⟨0, by omega⟩ w.1 * b w.2.1
  | m + 1, hm =>
      let st := W.trajState w (m + 1) hm
      W.lbl ⟨m + 1, by omega⟩ st.1 * wordProd b w m (by omega)

/-- Final word value `z_w`. -/
def wordOut (b : W.YSpace → G) (w : W.Word) : G :=
  W.wordProd b w t le_rfl

/-- Layer diagonal operator `D_j` on `State → G → ℝ`. -/
def opD (j : Fin (t + 1)) (F : W.State → G → ℝ) : W.State → G → ℝ :=
  fun s => regAction (W.lbl j s.1) (F s)

/-- Controlled outer permutation operator `U_s` (`s : Fin t`). -/
def opU (s : Fin t) (F : W.State → G → ℝ) : W.State → G → ℝ :=
  fun st => F ((W.π (W.c s) (st.2 (W.c s)))⁻¹ st.1, st.2)

/-- Combined step operator `V_s = U_s ∘ D_s`. -/
def opV (s : Fin t) (F : W.State → G → ℝ) : W.State → G → ℝ :=
  W.opU s (W.opD ⟨s.1, by omega⟩ F)

/-- Register update average `K`. -/
noncomputable def opK (F : W.State → G → ℝ) : W.State → G → ℝ :=
  fun st g => (∑ α : Fin d, F (st.1, fun i => (W.ρ α i)⁻¹ (st.2 i)) g) / (d : ℝ)

/-- Full register average `P`. -/
noncomputable def opP (F : W.State → G → ℝ) : W.State → G → ℝ :=
  fun st g => (∑ y : W.YSpace, F (st.1, y) g) / (Fintype.card W.YSpace : ℝ)

/-- Centered register update `Z = K - P`. -/
noncomputable def opZ (F : W.State → G → ℝ) : W.State → G → ℝ :=
  fun st g => W.opK F st g - W.opP F st g

/-- Single-register coordinate average `P_i`. -/
noncomputable def opPi (i : Fin k) (F : W.State → G → ℝ) : W.State → G → ℝ :=
  fun st g =>
    (∑ r : W.Yr i, F (st.1, Function.update st.2 i r) g) / (Fintype.card (W.Yr i) : ℝ)

/-- Averaged outer operator `A_i` (acts ONLY on `X`!). -/
noncomputable def opA (i : Fin k) (F : W.State → G → ℝ) : W.State → G → ℝ :=
  fun st g =>
    (∑ r : W.Yr i, F ((W.π i r)⁻¹ st.1, st.2) g) / (Fintype.card (W.Yr i) : ℝ)

/-- Outer uniform average `J_X` (acts ONLY on `X`!). -/
noncomputable def opJX (F : W.State → G → ℝ) : W.State → G → ℝ :=
  fun st g => (∑ x : W.X, F (x, st.2) g) / (Fintype.card W.X : ℝ)

/-- Choice operator `opChoice true = P`, `opChoice false = Z`. -/
noncomputable def opChoice : Bool → (W.State → G → ℝ) → (W.State → G → ℝ)
  | true => W.opP
  | false => W.opZ

lemma opD_preservesZM (j : Fin (t + 1)) : PreservesZM (W.opD j) :=
  fun _ hF st => regAction_zeroMean (W.lbl j st.1) (hF st)

lemma opU_preservesZM (s : Fin t) : PreservesZM (W.opU s) :=
  fun _ hF _ => hF _

lemma opV_preservesZM (s : Fin t) : PreservesZM (W.opV s) :=
  fun F hF => W.opU_preservesZM s _ (W.opD_preservesZM ⟨s.1, by omega⟩ F hF)

lemma opK_preservesZM : PreservesZM W.opK := fun F hF st => by
  unfold IsZeroMean opK; rw [← Finset.sum_div, Finset.sum_comm]
  have h0 : ∀ s : W.State, ∑ g : G, F s g = 0 := hF
  simp [h0]

lemma opP_preservesZM : PreservesZM W.opP := fun F hF st => by
  unfold IsZeroMean opP; rw [← Finset.sum_div, Finset.sum_comm]
  have h0 : ∀ s : W.State, ∑ g : G, F s g = 0 := hF
  simp [h0]

lemma opZ_preservesZM : PreservesZM W.opZ := fun F hF st => by
  unfold IsZeroMean opZ; rw [Finset.sum_sub_distrib, W.opK_preservesZM F hF st,
    W.opP_preservesZM F hF st, sub_self]

lemma opPi_preservesZM (i : Fin k) : PreservesZM (W.opPi i) := fun F hF st => by
  unfold IsZeroMean opPi; rw [← Finset.sum_div, Finset.sum_comm]
  have h0 : ∀ s : W.State, ∑ g : G, F s g = 0 := hF
  simp [h0]

lemma opA_preservesZM (i : Fin k) : PreservesZM (W.opA i) := fun F hF st => by
  unfold IsZeroMean opA; rw [← Finset.sum_div, Finset.sum_comm]
  have h0 : ∀ s : W.State, ∑ g : G, F s g = 0 := hF
  simp [h0]

lemma opJX_preservesZM : PreservesZM W.opJX := fun F hF st => by
  unfold IsZeroMean opJX; rw [← Finset.sum_div, Finset.sum_comm]
  have h0 : ∀ s : W.State, ∑ g : G, F s g = 0 := hF
  simp [h0]

lemma opChoice_preservesZM (b : Bool) : PreservesZM (W.opChoice b) := by
  cases b
  · exact W.opZ_preservesZM
  · exact W.opP_preservesZM

lemma opBound_opD (j : Fin (t + 1)) : OpBound (W.opD j) 1 :=
  opBound_diagAct (fun st : W.State => W.lbl j st.1)

lemma opBound_opU (s : Fin t) : OpBound (W.opU s) 1 := by
  refine ⟨by norm_num, fun F _ => ?_⟩
  let e : W.State ≃ W.State :=
    { toFun := fun st => ((W.π (W.c s) (st.2 (W.c s)))⁻¹ st.1, st.2)
      invFun := fun st => (W.π (W.c s) (st.2 (W.c s)) st.1, st.2)
      left_inv := fun ⟨x, y⟩ => by simp
      right_inv := fun ⟨x, y⟩ => by simp }
  have heq : vecNormSq (W.opU s F) = vecNormSq F :=
    Fintype.sum_equiv e (fun st => normSq (W.opU s F st)) (fun st => normSq (F st)) (fun _ => rfl)
  rw [heq]; simp

lemma opBound_opV (s : Fin t) : OpBound (W.opV s) 1 := by
  have h := opBound_comp (W.opBound_opU s) (W.opBound_opD ⟨s.1, by omega⟩)
    (W.opD_preservesZM ⟨s.1, by omega⟩)
  rw [one_mul] at h
  exact h

lemma opBound_opP : OpBound W.opP 1 := by
  refine ⟨by norm_num, fun F _ => ?_⟩
  simp only [vecNormSq_eq_sum, normSq_eq_sum_sq, opP, Fintype.sum_prod_type, one_pow, one_mul]
  -- Apply Cauchy–Schwarz on `Y` for each `(x, g)`.
  have hinner : ∀ x : W.X,
      ∑ y : W.YSpace, ∑ g : G, ((∑ y' : W.YSpace, F (x, y') g) / (Fintype.card W.YSpace : ℝ)) ^ 2 ≤
      ∑ y : W.YSpace, ∑ g : G, (F (x, y) g) ^ 2 := by
    intro x
    rw [Finset.sum_comm, Finset.sum_comm (f := fun y g => (F (x, y) g) ^ 2)]
    refine Finset.sum_le_sum fun g _ => ?_
    have hYpos : (0 : ℝ) < (Fintype.card W.YSpace : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcs : (∑ y : W.YSpace, F (x, y) g) ^ 2 ≤
        (Fintype.card W.YSpace : ℝ) * ∑ y : W.YSpace, (F (x, y) g) ^ 2 := by
      have hnn : 0 ≤ ∑ y₁ : W.YSpace, ∑ y₂ : W.YSpace, (F (x, y₁) g - F (x, y₂) g) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ y₁ : W.YSpace, ∑ y₂ : W.YSpace, (F (x, y₁) g - F (x, y₂) g) ^ 2 =
          2 * ((Fintype.card W.YSpace : ℝ) * ∑ y : W.YSpace, (F (x, y) g) ^ 2 -
            (∑ y : W.YSpace, F (x, y) g) ^ 2) := by
        calc
          ∑ y₁ : W.YSpace, ∑ y₂ : W.YSpace, (F (x, y₁) g - F (x, y₂) g) ^ 2
              = ∑ y₁ : W.YSpace, ∑ y₂ : W.YSpace,
                  ((F (x, y₁) g) ^ 2 - 2 * (F (x, y₁) g * F (x, y₂) g) + (F (x, y₂) g) ^ 2) := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring
          _ = (Fintype.card W.YSpace : ℝ) * ∑ y : W.YSpace, (F (x, y) g) ^ 2 -
                2 * (∑ y : W.YSpace, F (x, y) g) ^ 2 +
                (Fintype.card W.YSpace : ℝ) * ∑ y : W.YSpace, (F (x, y) g) ^ 2 := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
                  ← Finset.sum_mul, sq]
          _ = _ := by ring
      linarith
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow]
    rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hYpos)]
    nlinarith
  exact Finset.sum_le_sum fun x _ => hinner x

lemma opBound_opZ : OpBound W.opZ W.lam := by
  refine ⟨W.hlam0, fun F _ => ?_⟩
  simp only [vecNormSq_eq_sum, normSq_eq_sum_sq, opZ, opK, opP, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (f := fun y g => (F (x, y) g) ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ => W.hK_gap (fun y => F (x, y) g)

lemma opBound_opPi (i : Fin k) : OpBound (W.opPi i) 1 := by
  refine ⟨by norm_num, fun F _ => ?_⟩
  have hYipos : (0 : ℝ) < (Fintype.card (W.Yr i) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Average over single coordinate `i` is an average of `|Yr i|` permutations (shifting `y i`),
  -- or directly by fiberwise Cauchy–Schwarz on `y i`!
  simp only [vecNormSq_eq_sum, normSq_eq_sum_sq, opPi, one_pow, one_mul]
  have hpt : ∀ (st : W.State) (g : G),
      ((∑ r : W.Yr i, F (st.1, Function.update st.2 i r) g) / (Fintype.card (W.Yr i) : ℝ)) ^ 2 ≤
        (∑ r : W.Yr i, (F (st.1, Function.update st.2 i r) g) ^ 2) / (Fintype.card (W.Yr i) : ℝ) := by
    intro st g
    have hcs : (∑ r : W.Yr i, F (st.1, Function.update st.2 i r) g) ^ 2 ≤
        (Fintype.card (W.Yr i) : ℝ) * ∑ r : W.Yr i, (F (st.1, Function.update st.2 i r) g) ^ 2 := by
      have hnn : 0 ≤ ∑ r₁ : W.Yr i, ∑ r₂ : W.Yr i,
          (F (st.1, Function.update st.2 i r₁) g - F (st.1, Function.update st.2 i r₂) g) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ r₁ : W.Yr i, ∑ r₂ : W.Yr i,
          (F (st.1, Function.update st.2 i r₁) g - F (st.1, Function.update st.2 i r₂) g) ^ 2 =
          2 * ((Fintype.card (W.Yr i) : ℝ) * ∑ r : W.Yr i, (F (st.1, Function.update st.2 i r) g) ^ 2 -
            (∑ r : W.Yr i, F (st.1, Function.update st.2 i r) g) ^ 2) := by
        calc
          _ = ∑ r₁ : W.Yr i, ∑ r₂ : W.Yr i,
                ((F (st.1, Function.update st.2 i r₁) g) ^ 2 -
                 2 * (F (st.1, Function.update st.2 i r₁) g * F (st.1, Function.update st.2 i r₂) g) +
                 (F (st.1, Function.update st.2 i r₂) g) ^ 2) := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring
          _ = _ := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
                  ← Finset.sum_mul, sq]
                ring
      linarith
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hYipos) hYipos]
    nlinarith
  calc
    ∑ st : W.State, ∑ g : G,
        ((∑ r : W.Yr i, F (st.1, Function.update st.2 i r) g) / (Fintype.card (W.Yr i) : ℝ)) ^ 2
        ≤ ∑ st : W.State, ∑ g : G,
            (∑ r : W.Yr i, (F (st.1, Function.update st.2 i r) g) ^ 2) / (Fintype.card (W.Yr i) : ℝ) :=
          Finset.sum_le_sum fun st _ => Finset.sum_le_sum fun g _ => hpt st g
    _ = (∑ r : W.Yr i, ∑ x : W.X, ∑ y : W.YSpace, ∑ g : G,
          (F (x, Function.update y i r) g) ^ 2) / (Fintype.card (W.Yr i) : ℝ) := by
          simp_rw [← Finset.sum_div, Fintype.sum_prod_type]
          congr 1
          rw [Finset.sum_comm]
          -- Swap `r` to outermost!
          calc
            ∑ y : W.YSpace, ∑ x : W.X, ∑ g : G, ∑ r : W.Yr i, (F (x, Function.update y i r) g) ^ 2
                = ∑ y : W.YSpace, ∑ x : W.X, ∑ r : W.Yr i, ∑ g : G, (F (x, Function.update y i r) g) ^ 2 :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ y : W.YSpace, ∑ r : W.Yr i, ∑ x : W.X, ∑ g : G, (F (x, Function.update y i r) g) ^ 2 :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ r : W.Yr i, ∑ y : W.YSpace, ∑ x : W.X, ∑ g : G, (F (x, Function.update y i r) g) ^ 2 :=
                  Finset.sum_comm
            _ = ∑ r : W.Yr i, ∑ x : W.X, ∑ y : W.YSpace, ∑ g : G, (F (x, Function.update y i r) g) ^ 2 :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ st : W.State, ∑ g : G, (F st g) ^ 2 := by
          -- Sum over `(r, y)` of `φ (Function.update y i r)` equals `|Yr i| * ∑ y, φ y`!
          have hupd : ∀ (φ : W.YSpace → ℝ),
              ∑ r : W.Yr i, ∑ y : W.YSpace, φ (Function.update y i r) =
                (Fintype.card (W.Yr i) : ℝ) * ∑ y : W.YSpace, φ y := by
            intro φ
            let e : W.Yr i × W.YSpace ≃ W.Yr i × W.YSpace :=
              { toFun := fun p => (p.2 i, Function.update p.2 i p.1)
                invFun := fun p => (p.2 i, Function.update p.2 i p.1)
                left_inv := fun ⟨r, y⟩ => Prod.ext (by simp) (funext fun j => by by_cases h : j = i <;> simp [h])
                right_inv := fun ⟨r, y⟩ => Prod.ext (by simp) (funext fun j => by by_cases h : j = i <;> simp [h]) }
            have h1 := Fintype.sum_equiv e
              (fun p : W.Yr i × W.YSpace => φ (Function.update p.2 i p.1))
              (fun p : W.Yr i × W.YSpace => φ p.2)
              (fun ⟨r, y⟩ => rfl)
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
            simpa [Finset.sum_const, nsmul_eq_mul] using h1
          have hswap :
              ∑ r : W.Yr i, ∑ x : W.X, ∑ y : W.YSpace, ∑ g : G, (F (x, Function.update y i r) g) ^ 2 =
              ∑ x : W.X, ∑ r : W.Yr i, ∑ y : W.YSpace, ∑ g : G, (F (x, Function.update y i r) g) ^ 2 :=
            Finset.sum_comm
          have hmid :
              ∑ x : W.X, ∑ r : W.Yr i, ∑ y : W.YSpace, ∑ g : G, (F (x, Function.update y i r) g) ^ 2 =
              (Fintype.card (W.Yr i) : ℝ) * ∑ x : W.X, ∑ y : W.YSpace, ∑ g : G, (F (x, y) g) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => hupd (fun y' => ∑ g : G, (F (x, y') g) ^ 2)
          rw [hswap, hmid, mul_div_cancel_left₀ _ (ne_of_gt hYipos), Fintype.sum_prod_type]

lemma opBound_opA (i : Fin k) : OpBound (W.opA i) 1 := by
  let e : Fin (Fintype.card (W.Yr i)) ≃ W.Yr i := (Fintype.equivFin (W.Yr i)).symm
  have hpos : 0 < Fintype.card (W.Yr i) := Fintype.card_pos
  have heq : W.opA i = walkOp (fun α : Fin (Fintype.card (W.Yr i)) =>
      { toFun := fun st : W.State => (W.π i (e α) st.1, st.2)
        invFun := fun st : W.State => ((W.π i (e α))⁻¹ st.1, st.2)
        left_inv := fun ⟨x, y⟩ => by simp
        right_inv := fun ⟨x, y⟩ => by simp }) := by
    ext F st g
    unfold opA walkOp
    congr 1
    exact (Fintype.sum_equiv e (fun α => F ((W.π i (e α))⁻¹ st.1, st.2) g)
      (fun r => F ((W.π i r)⁻¹ st.1, st.2) g) (fun _ => rfl)).symm
  rw [heq]
  exact opBound_walkOp hpos _

lemma opBound_opJX : OpBound W.opJX 1 := by
  refine ⟨by norm_num, fun F _ => ?_⟩
  simp only [vecNormSq_eq_sum, normSq_eq_sum_sq, opJX, Fintype.sum_prod_type, one_pow, one_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x y => ∑ g : G, (F (x, y) g) ^ 2)]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x g => (F (x, y) g) ^ 2)]
  refine Finset.sum_le_sum fun g _ => ?_
  have hXpos : (0 : ℝ) < (Fintype.card W.X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs : (∑ x : W.X, F (x, y) g) ^ 2 ≤ (Fintype.card W.X : ℝ) * ∑ x : W.X, (F (x, y) g) ^ 2 := by
    have hnn : 0 ≤ ∑ x₁ : W.X, ∑ x₂ : W.X, (F (x₁, y) g - F (x₂, y) g) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ x₁ : W.X, ∑ x₂ : W.X, (F (x₁, y) g - F (x₂, y) g) ^ 2 =
        2 * ((Fintype.card W.X : ℝ) * ∑ x : W.X, (F (x, y) g) ^ 2 - (∑ x : W.X, F (x, y) g) ^ 2) := by
      calc
        _ = ∑ x₁ : W.X, ∑ x₂ : W.X,
              ((F (x₁, y) g) ^ 2 - 2 * (F (x₁, y) g * F (x₂, y) g) + (F (x₂, y) g) ^ 2) := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring
        _ = _ := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
                ← Finset.sum_mul, sq]
              ring
    linarith
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow]
  rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hXpos)]
  nlinarith

/-- Key `A_b D_j A_a` contraction (`accuracy.md` §1.2):
`‖A_b ∘ D_j ∘ A_a‖ ≤ 5 * θ ≤ lam^4`! -/
lemma opBound_ADA (a b : Fin k) (j : Fin (t + 1)) :
    OpBound (fun F => W.opA b (W.opD j (W.opA a F))) (W.lam ^ 4) := by
  have hdiff : ∀ i : Fin k, OpBound (fun F st g => W.opA i F st g - W.opJX F st g) W.θ := by
    intro i
    refine ⟨W.hθ0, fun F _ => ?_⟩
    simp only [vecNormSq_eq_sum, normSq_eq_sum_sq, opA, opJX, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x y => ∑ g : G, (F (x, y) g) ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x g => (F (x, y) g) ^ 2), Finset.mul_sum]
    exact Finset.sum_le_sum fun g _ => W.hA_gap i (fun x => F (x, y) g)
  have hJDJ : OpBound (fun F => W.opJX (W.opD j (W.opJX F))) (3 * W.θ) := by
    refine ⟨by linarith [W.hθ0], fun F hF => ?_⟩
    simp only [vecNormSq_eq_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x y => normSq (F (x, y))), Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    let Fy : W.X → G → ℝ := fun x => F (x, y)
    have hFy_zm : IsVecZeroMean Fy := fun x => hF (x, y)
    have h1 := (opBound_avg_diag_avg (lbl := W.lbl j) (b := 3 * W.θ) (by linarith [W.hθ0])
      (W.hlbl_bias j)).2 Fy hFy_zm
    have hEq : ∀ x : W.X, W.opJX (W.opD j (W.opJX F)) (x, y) =
        avgOp (diagAct (W.lbl j) (avgOp Fy)) x := fun _ => rfl
    simpa only [vecNormSq_eq_sum, hEq, Fy] using h1
  have h5 := opBound_sandwich_contraction
    W.opBound_opJX W.opJX_preservesZM
    (W.opBound_opA a) (W.opA_preservesZM a)
    (W.opBound_opD j) (W.opD_preservesZM j)
    (fun _ _ _ _ => rfl)
    (fun F H st g => by simp [opJX, Finset.sum_sub_distrib, sub_div])
    hJDJ (hdiff a) (hdiff b)
  exact opBound_mono h5 (by linarith [W.h5θ])

/-! ### Commutation identities (`accuracy.md` §1.2) -/

lemma opP_opP (F : W.State → G → ℝ) : W.opP (W.opP F) = W.opP F := by
  ext ⟨x, y⟩ g
  have hne : (Fintype.card W.YSpace : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold opP
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]

lemma opP_opPi (i : Fin k) (F : W.State → G → ℝ) : W.opP (W.opPi i F) = W.opP F := by
  ext ⟨x, y⟩ g
  have hne : (Fintype.card (W.Yr i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold opP opPi
  have hupd : ∑ r : W.Yr i, ∑ y' : W.YSpace, F (x, Function.update y' i r) g =
      (Fintype.card (W.Yr i) : ℝ) * ∑ y' : W.YSpace, F (x, y') g := by
    let e : W.Yr i × W.YSpace ≃ W.Yr i × W.YSpace :=
      { toFun := fun p => (p.2 i, Function.update p.2 i p.1)
        invFun := fun p => (p.2 i, Function.update p.2 i p.1)
        left_inv := fun ⟨r, y'⟩ => Prod.ext (by simp) (funext fun j => by by_cases h : j = i <;> simp [h])
        right_inv := fun ⟨r, y'⟩ => Prod.ext (by simp) (funext fun j => by by_cases h : j = i <;> simp [h]) }
    have h1 := Fintype.sum_equiv e
      (fun p : W.Yr i × W.YSpace => F (x, Function.update p.2 i p.1) g)
      (fun p : W.Yr i × W.YSpace => F (x, p.2) g) (fun _ => rfl)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  rw [← Finset.sum_div, Finset.sum_comm, hupd, mul_div_cancel_left₀ _ hne]

lemma opPi_opP (i : Fin k) (F : W.State → G → ℝ) : W.opPi i (W.opP F) = W.opP F := by
  ext ⟨x, y⟩ g
  have hne : (Fintype.card (W.Yr i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [opPi, opP, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]

lemma opPi_opPi (i : Fin k) (F : W.State → G → ℝ) : W.opPi i (W.opPi i F) = W.opPi i F := by
  ext ⟨x, y⟩ g
  have hne : (Fintype.card (W.Yr i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [opPi, Function.update_idem, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]

lemma opPi_comm_opPi (i j : Fin k) (F : W.State → G → ℝ) :
    W.opPi i (W.opPi j F) = W.opPi j (W.opPi i F) := by
  by_cases hij : i = j
  · subst hij; rfl
  · ext ⟨x, y⟩ g
    unfold opPi
    simp_rw [← Finset.sum_div, div_div, mul_comm (Fintype.card (W.Yr j) : ℝ)]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Function.update_comm hij]

lemma opPi_comm_opD (i : Fin k) (j : Fin (t + 1)) (F : W.State → G → ℝ) :
    W.opPi i (W.opD j F) = W.opD j (W.opPi i F) := by
  ext ⟨x, y⟩ g; rfl

lemma opP_comm_opD (j : Fin (t + 1)) (F : W.State → G → ℝ) :
    W.opP (W.opD j F) = W.opD j (W.opP F) := by
  ext ⟨x, y⟩ g; rfl

lemma opK_comm_opD (j : Fin (t + 1)) (F : W.State → G → ℝ) :
    W.opK (W.opD j F) = W.opD j (W.opK F) := by
  ext ⟨x, y⟩ g; rfl

lemma opZ_comm_opD (j : Fin (t + 1)) (F : W.State → G → ℝ) :
    W.opZ (W.opD j F) = W.opD j (W.opZ F) := by
  ext ⟨x, y⟩ g; rfl

lemma opZ_comm_opA (i : Fin k) (F : W.State → G → ℝ) :
    W.opZ (W.opA i F) = W.opA i (W.opZ F) := by
  ext ⟨x, y⟩ g
  unfold opZ opK opP opA
  simp_rw [Finset.sum_sub_distrib, sub_div, ← Finset.sum_div, div_div]
  congr 1
  · rw [Finset.sum_comm, mul_comm (Fintype.card (W.Yr i) : ℝ)]
  · rw [Finset.sum_comm, mul_comm (Fintype.card (W.Yr i) : ℝ)]

lemma opPi_comm_opA (i j : Fin k) (F : W.State → G → ℝ) :
    W.opPi i (W.opA j F) = W.opA j (W.opPi i F) := by
  ext ⟨x, y⟩ g
  unfold opPi opA
  simp_rw [← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm (Fintype.card (W.Yr j) : ℝ)]

lemma opP_comm_opA (i : Fin k) (F : W.State → G → ℝ) :
    W.opP (W.opA i F) = W.opA i (W.opP F) := by
  ext ⟨x, y⟩ g
  unfold opP opA
  simp_rw [← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm (Fintype.card (W.Yr i) : ℝ)]

lemma opPi_comm_opK (i : Fin k) (F : W.State → G → ℝ) :
    W.opPi i (W.opK F) = W.opK (W.opPi i F) := by
  ext ⟨x, y⟩ g
  unfold opPi opK
  simp_rw [← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm (d : ℝ)]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  refine Fintype.sum_equiv (W.ρ α i)⁻¹
    (fun r => F (x, fun j => (W.ρ α j)⁻¹ (Function.update y i r j)) g)
    (fun r => F (x, Function.update (fun j => (W.ρ α j)⁻¹ (y j)) i r) g) fun r => ?_
  congr 2
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

lemma opPi_comm_opZ (i : Fin k) (F : W.State → G → ℝ) :
    W.opPi i (W.opZ F) = W.opZ (W.opPi i F) := by
  ext ⟨x, y⟩ g
  have h1 : W.opPi i (W.opZ F) (x, y) g = W.opPi i (W.opK F) (x, y) g - W.opPi i (W.opP F) (x, y) g := by
    simp [opPi, opZ, Finset.sum_sub_distrib, sub_div]
  rw [h1, W.opPi_comm_opK i F, W.opPi_opP i F, ← W.opP_opPi i F]
  rfl

lemma opPi_comm_opU {i : Fin k} {s : Fin t} (hne : i ≠ W.c s) (F : W.State → G → ℝ) :
    W.opPi i (W.opU s F) = W.opU s (W.opPi i F) := by
  ext ⟨x, y⟩ g
  unfold opPi opU
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [Function.update_of_ne hne.symm]

lemma opPi_comm_opV {i : Fin k} {s : Fin t} (hne : i ≠ W.c s) (F : W.State → G → ℝ) :
    W.opPi i (W.opV s F) = W.opV s (W.opPi i F) := by
  rw [opV, opV, W.opPi_comm_opU hne, W.opPi_comm_opD]

/-- Compression of `U_s` sandwiched between `P_{c s}`: `P_{c s} U_s P_{c s} = A_{c s} P_{c s}`! -/
lemma opPi_opU_opPi (s : Fin t) (F : W.State → G → ℝ) :
    W.opPi (W.c s) (W.opU s (W.opPi (W.c s) F)) = W.opA (W.c s) (W.opPi (W.c s) F) := by
  ext ⟨x, y⟩ g
  unfold opPi opU opA
  simp only [Function.update_self, Function.update_idem]

/-- Compression of `V_s` sandwiched between `P`: `P V_s P = A_{c s} D_s P`! -/
lemma opP_opV_opP (s : Fin t) (F : W.State → G → ℝ) :
    W.opP (W.opV s (W.opP F)) = W.opA (W.c s) (W.opD ⟨s.1, by omega⟩ (W.opP F)) := by
  calc
    W.opP (W.opV s (W.opP F))
        = W.opP (W.opPi (W.c s) (W.opU s (W.opPi (W.c s) (W.opD ⟨s.1, by omega⟩ (W.opP F))))) := by
          rw [W.opP_opPi (W.c s), W.opPi_comm_opD, W.opPi_opP]
          rfl
    _ = W.opP (W.opA (W.c s) (W.opPi (W.c s) (W.opD ⟨s.1, by omega⟩ (W.opP F)))) := by
          rw [W.opPi_opU_opPi]
    _ = W.opA (W.c s) (W.opD ⟨s.1, by omega⟩ (W.opP F)) := by
          rw [W.opP_comm_opA, W.opP_opPi, W.opP_comm_opD, W.opP_opP]

/-! ### Exact interval compression & `2^t` expansion (`accuracy.md` §1.2) -/

/-- Segment operator `segOp s a b` applies `V_{b-1} (choice (b-1)) ⋯ V_a (choice a)` for `a ≤ b ≤ t`. -/
noncomputable def segOp (s : Fin t → Bool) (a : ℕ) :
    ∀ (b : ℕ), b ≤ t → (W.State → G → ℝ) → (W.State → G → ℝ)
  | 0, _, F => F
  | b + 1, hb, F =>
      if h : a < b + 1 then
        W.opV ⟨b, by omega⟩ (W.opChoice (s ⟨b, by omega⟩) (segOp s a b (by omega) F))
      else F

lemma segOp_preservesZM (s : Fin t → Bool) (a b : ℕ) (hb : b ≤ t) :
    PreservesZM (W.segOp s a b hb) := by
  induction b with
  | zero =>
    intro F hF; exact hF
  | succ b ih =>
    intro F hF
    unfold segOp
    by_cases h : a < b + 1
    · simp only [h, ↓reduceDIte]
      exact W.opV_preservesZM _ _ (W.opChoice_preservesZM _ _ (ih (by omega) F hF))
    · simp only [h, ↓reduceDIte]; exact hF

lemma segOp_comm_opPi_of_ne (s : Fin t → Bool) (i : Fin k) (a b : ℕ) (hb : b ≤ t)
    (hne : ∀ j : Fin t, a ≤ j.1 → j.1 < b → i ≠ W.c j) (F : W.State → G → ℝ) :
    W.opPi i (W.segOp s a b hb F) = W.segOp s a b hb (W.opPi i F) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    unfold segOp
    by_cases h : a < b + 1
    · simp only [h, ↓reduceDIte]
      have hne_b : i ≠ W.c ⟨b, by omega⟩ := hne ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      rw [W.opPi_comm_opV hne_b]
      have hch : W.opPi i (W.opChoice (s ⟨b, by omega⟩) (W.segOp s a b (by omega) F)) =
          W.opChoice (s ⟨b, by omega⟩) (W.opPi i (W.segOp s a b (by omega) F)) := by
        cases s ⟨b, by omega⟩
        · dsimp only [opChoice]; exact W.opPi_comm_opZ i _
        · dsimp only [opChoice]; rw [W.opPi_opP, W.opP_opPi]
      rw [hch, ih (by omega) (fun j hj1 hj2 => hne j hj1 (by omega))]
    · simp only [h, ↓reduceDIte]

/-- Pure-`Z` segment operator (no trailing choice at `a`):
`zSeg a b` applies `V_{b-1} ∘ Z ∘ V_{b-2} ∘ Z ⋯ Z ∘ V_a` for `a < b ≤ t` (`b - a - 1` copies of `Z`). -/
noncomputable def zSeg (a : ℕ) :
    ∀ (b : ℕ), b ≤ t → (W.State → G → ℝ) → (W.State → G → ℝ)
  | 0, _, F => F
  | b + 1, hb, F =>
      if h : a + 1 < b + 1 then
        W.opV ⟨b, by omega⟩ (W.opZ (zSeg a b (by omega) F))
      else if h1 : a < b + 1 then
        W.opV ⟨a, by omega⟩ F
      else F

lemma zSeg_preservesZM (a b : ℕ) (hb : b ≤ t) : PreservesZM (W.zSeg a b hb) := by
  induction b with
  | zero => intro F hF; exact hF
  | succ b ih =>
    intro F hF; unfold zSeg
    split_ifs
    · exact W.opV_preservesZM _ _ (W.opZ_preservesZM _ (ih (by omega) F hF))
    · exact W.opV_preservesZM _ _ hF
    · exact hF

lemma opBound_zSeg_trivial (a b : ℕ) (hb : b ≤ t) (hab : a < b) :
    OpBound (W.zSeg a b hb) (W.lam ^ (b - a - 1)) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a + 1 < b + 1
    · have h1 := ih (by omega) (by omega)
      have h2 := opBound_comp (W.opBound_opV ⟨b, by omega⟩)
        (opBound_comp W.opBound_opZ h1 (W.zSeg_preservesZM a b (by omega)))
        (fun F hF => W.opZ_preservesZM _ (W.zSeg_preservesZM a b (by omega) F hF))
      have hexp : 1 * (W.lam * W.lam ^ (b - a - 1)) = W.lam ^ (b + 1 - a - 1) := by
        rw [one_mul, ← pow_succ', show b - a - 1 + 1 = b + 1 - a - 1 by omega]
      rw [hexp] at h2
      have hfun : W.zSeg a (b + 1) hb = fun F => W.opV ⟨b, by omega⟩ (W.opZ (W.zSeg a b (by omega) F)) := by
        ext F st g; simp [zSeg, h]
      rw [hfun]; exact h2
    · have h1 : a < b + 1 := hab
      have h0 : b + 1 - a - 1 = 0 := by omega
      rw [h0, pow_zero]
      have hfun : W.zSeg a (b + 1) hb = W.opV ⟨a, by omega⟩ := by
        ext F st g; simp [zSeg, h, h1]
      rw [hfun]; exact W.opBound_opV ⟨a, by omega⟩

lemma zSeg_comm_opPi_of_ne (i : Fin k) (a b : ℕ) (hb : b ≤ t)
    (hne : ∀ j : Fin t, a ≤ j.1 → j.1 < b → i ≠ W.c j) (F : W.State → G → ℝ) :
    W.opPi i (W.zSeg a b hb F) = W.zSeg a b hb (W.opPi i F) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    unfold zSeg
    split_ifs with h1 h2
    · have hneb : i ≠ W.c ⟨b, by omega⟩ := hne ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      rw [W.opPi_comm_opV hneb, W.opPi_comm_opZ, ih (by omega) (fun j hj1 hj2 => hne j hj1 (by omega))]
    · exact W.opPi_comm_opV (hne ⟨a, by omega⟩ le_rfl (by dsimp; omega)) F
    · rfl

lemma zSeg_split {a m b : ℕ} (ham : a < m) (hmb : m < b) (hb : b ≤ t) (F : W.State → G → ℝ) :
    W.zSeg a b hb F = W.zSeg m b hb (W.opZ (W.zSeg a m (by omega) F)) := by
  induction b with
  | zero => omega
  | succ b ih =>
    unfold zSeg
    by_cases hmb1 : m + 1 < b + 1
    · have hab1 : a + 1 < b + 1 := by omega
      simp only [hab1, hmb1, ↓reduceDIte]
      rw [ih (by omega) (by omega)]
    · have hmeq : m = b := by omega
      subst hmeq
      have hab1 : a + 1 < m + 1 := by omega
      have hm_lt : m < m + 1 := Nat.lt_succ_self m
      simp only [hab1, hmb1, hm_lt, ↓reduceDIte]

/-- **Key gap-`g ≥ 2` contraction (`accuracy.md` §1.2):**
Between two bounding `P` projections with gap `g = b - a ≥ 2`, the double conflict-free
property produces norm bound `lam ^ (b - a + 3)`! -/
theorem opBound_P_zSeg_P {a b : ℕ} (h2 : a + 2 ≤ b) (hb : b ≤ t) :
    OpBound (fun F => W.opP (W.zSeg a b hb (W.opP F))) (W.lam ^ (b - a + 3)) := by
  obtain ⟨m, hma, hmb, hu1, hu2⟩ := W.hc_dcf a b h2 hb
  let i₁ := W.c ⟨m, by omega⟩
  let i₂ := W.c ⟨m + 1, by omega⟩
  have hi_ne : i₁ ≠ i₂ := by
    intro heq
    have h := hu1 ⟨m + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) heq.symm
    dsimp at h; omega
  -- Top suffix `[m+2, b)` (with trailing `Z` if nonempty) and bottom prefix `[a, m)` (with leading `Z` if nonempty).
  let topOp : (W.State → G → ℝ) → (W.State → G → ℝ) := fun F =>
    if h : m + 2 < b then W.zSeg (m + 2) b hb (W.opZ F) else F
  let botOp : (W.State → G → ℝ) → (W.State → G → ℝ) := fun F =>
    if h : a < m then W.opZ (W.zSeg a m (by omega) F) else F
  have htop_zm : PreservesZM topOp := by
    intro F hF; dsimp only [topOp]; split_ifs
    · exact W.zSeg_preservesZM _ _ _ _ (W.opZ_preservesZM F hF)
    · exact hF
  have hbot_zm : PreservesZM botOp := by
    intro F hF; dsimp only [botOp]; split_ifs
    · exact W.opZ_preservesZM _ (W.zSeg_preservesZM _ _ _ F hF)
    · exact hF
  have htop_bound : OpBound topOp (W.lam ^ (b - (m + 2))) := by
    by_cases h : m + 2 < b
    · have h1 := opBound_comp (W.opBound_zSeg_trivial (m + 2) b hb h) W.opBound_opZ W.opZ_preservesZM
      have hexp : W.lam ^ (b - (m + 2) - 1) * W.lam = W.lam ^ (b - (m + 2)) := by
        rw [← pow_succ, show b - (m + 2) - 1 + 1 = b - (m + 2) by omega]
      rw [hexp] at h1
      simpa [topOp, h] using h1
    · have h0 : b - (m + 2) = 0 := by omega
      rw [h0, pow_zero]
      exact ⟨by norm_num, fun F _ => by simp [topOp, h]⟩
  have hbot_bound : OpBound botOp (W.lam ^ (m - a)) := by
    by_cases h : a < m
    · have h1 := opBound_comp W.opBound_opZ (W.opBound_zSeg_trivial a m (by omega) h)
        (W.zSeg_preservesZM a m (by omega))
      have hexp : W.lam * W.lam ^ (m - a - 1) = W.lam ^ (m - a) := by
        rw [← pow_succ', show m - a - 1 + 1 = m - a by omega]
      rw [hexp] at h1
      simpa [botOp, h] using h1
    · have h0 : m - a = 0 := by omega
      rw [h0, pow_zero]
      exact ⟨by norm_num, fun F _ => by simp [botOp, h]⟩
  have htop_comm : ∀ i : Fin k, (∀ j : Fin t, m + 2 ≤ j.1 → j.1 < b → i ≠ W.c j) →
      ∀ F, W.opPi i (topOp F) = topOp (W.opPi i F) := by
    intro i hne F; dsimp only [topOp]; split_ifs
    · rw [W.zSeg_comm_opPi_of_ne i (m + 2) b hb hne, W.opPi_comm_opZ]
    · rfl
  have hbot_comm : ∀ i : Fin k, (∀ j : Fin t, a ≤ j.1 → j.1 < m → i ≠ W.c j) →
      ∀ F, W.opPi i (botOp F) = botOp (W.opPi i F) := by
    intro i hne F; dsimp only [botOp]; split_ifs
    · rw [W.opPi_comm_opZ, W.zSeg_comm_opPi_of_ne i a m (by omega) hne]
    · rfl
  have htop_ne1 : ∀ j : Fin t, m + 2 ≤ j.1 → j.1 < b → i₁ ≠ W.c j := fun j hj1 hj2 heq => by
    have := hu1 j (by omega) hj2 heq.symm; omega
  have htop_ne2 : ∀ j : Fin t, m + 2 ≤ j.1 → j.1 < b → i₂ ≠ W.c j := fun j hj1 hj2 heq => by
    have := hu2 j (by omega) hj2 heq.symm; omega
  have hbot_ne1 : ∀ j : Fin t, a ≤ j.1 → j.1 < m → i₁ ≠ W.c j := fun j hj1 hj2 heq => by
    have := hu1 j hj1 (by omega) heq.symm; omega
  have hbot_ne2 : ∀ j : Fin t, a ≤ j.1 → j.1 < m → i₂ ≠ W.c j := fun j hj1 hj2 heq => by
    have := hu2 j hj1 (by omega) heq.symm; omega
  -- Exact decomposition of `zSeg a b` around `(m, m+1)`:
  have hdecomp : ∀ F, W.zSeg a b hb F =
      topOp (W.opV ⟨m + 1, by omega⟩ (W.opZ (W.opV ⟨m, by omega⟩ (botOp F)))) := by
    intro F
    have hmid2 : ∀ H, W.zSeg m (m + 2) (by omega) H =
        W.opV ⟨m + 1, by omega⟩ (W.opZ (W.opV ⟨m, by omega⟩ H)) := by
      intro H
      have h1 : m + 1 < m + 2 := by omega
      have h2 : ¬ m + 1 < m + 1 := by omega
      have h3 : m < m + 1 := by omega
      simp only [zSeg, h1, h2, h3, ↓reduceDIte]
    by_cases htop : m + 2 < b <;> by_cases hbot : a < m
    · rw [W.zSeg_split (m := m + 2) (by omega) htop hb,
        W.zSeg_split (m := m) hbot (by omega) (by omega), hmid2]
      simp [topOp, botOp, htop, hbot]
    · have ham : a = m := by omega
      subst ham
      rw [W.zSeg_split (m := a + 2) (by omega) htop hb, hmid2]
      simp [topOp, botOp, htop]
    · have hbm : b = m + 2 := by omega
      subst hbm
      rw [W.zSeg_split (m := m) hbot (by omega) hb, hmid2]
      simp [topOp, botOp, hbot]
    · have ham : a = m := by omega
      have hbm : b = m + 2 := by omega
      subst ham; subst hbm
      rw [hmid2]
      simp [topOp, botOp]
  -- Middle compression identity: pushing `P_{i₁}` and `P_{i₂}` from the outer `P` projections
  -- converts `U_{m+1}` to `A_{i₂}` and `U_m` to `A_{i₁}`, exposing `A_{i₂} D_{m+1} A_{i₁}`!
  have hcompress : ∀ F, W.opP (W.zSeg a b hb (W.opP F)) =
      W.opP (topOp (W.opPi i₂ (W.opZ
        (W.opA i₂ (W.opD ⟨m + 1, by omega⟩ (W.opA i₁
          (W.opPi i₁ (W.opD ⟨m, by omega⟩ (botOp (W.opP F)))))))))) := by
    intro F
    rw [hdecomp]
    let H := botOp (W.opP F)
    have hH_pi1 : W.opPi i₁ H = H := by
      dsimp only [H]; rw [hbot_comm i₁ hbot_ne1, W.opPi_opP]
    have hH_pi2 : W.opPi i₂ H = H := by
      dsimp only [H]; rw [hbot_comm i₂ hbot_ne2, W.opPi_opP]
    calc
      W.opP (topOp (W.opV ⟨m + 1, by omega⟩ (W.opZ (W.opV ⟨m, by omega⟩ H))))
          = W.opP (W.opPi i₁ (W.opPi i₂ (topOp
              (W.opV ⟨m + 1, by omega⟩ (W.opZ (W.opV ⟨m, by omega⟩ H)))))) := by
            rw [W.opP_opPi i₁, W.opP_opPi i₂]
      _ = W.opP (topOp (W.opPi i₁ (W.opPi i₂
              (W.opV ⟨m + 1, by omega⟩ (W.opZ (W.opV ⟨m, by omega⟩ (W.opPi i₂ (W.opPi i₁ H)))))))) := by
            rw [htop_comm i₂ htop_ne2, htop_comm i₁ htop_ne1, hH_pi1, hH_pi2]
      _ = W.opP (topOp (W.opPi i₁ (W.opPi i₂
              (W.opU ⟨m + 1, by omega⟩ (W.opPi i₂ (W.opD ⟨m + 1, by omega⟩
                (W.opZ (W.opV ⟨m, by omega⟩ (W.opPi i₁ H))))))))) := by
            rw [opV, ← W.opPi_comm_opV hi_ne.symm, ← W.opPi_comm_opZ, ← W.opPi_comm_opD]
      _ = W.opP (topOp (W.opPi i₁ (W.opA i₂ (W.opPi i₂
              (W.opD ⟨m + 1, by omega⟩ (W.opZ (W.opV ⟨m, by omega⟩ (W.opPi i₁ H)))))))) := by
            rw [W.opPi_opU_opPi ⟨m + 1, by omega⟩]
      _ = W.opP (topOp (W.opA i₂ (W.opPi i₂ (W.opD ⟨m + 1, by omega⟩ (W.opZ
              (W.opPi i₁ (W.opU ⟨m, by omega⟩ (W.opPi i₁ (W.opD ⟨m, by omega⟩ H))))))))) := by
            rw [W.opPi_comm_opA, W.opPi_comm_opPi i₁ i₂, W.opPi_comm_opD, W.opPi_comm_opZ,
              opV, ← W.opPi_comm_opD]
      _ = W.opP (topOp (W.opA i₂ (W.opPi i₂ (W.opD ⟨m + 1, by omega⟩ (W.opZ
              (W.opA i₁ (W.opPi i₁ (W.opD ⟨m, by omega⟩ H)))))))) := by
            rw [W.opPi_opU_opPi ⟨m, by omega⟩]
      _ = W.opP (topOp (W.opPi i₂ (W.opZ
              (W.opA i₂ (W.opD ⟨m + 1, by omega⟩ (W.opA i₁ (W.opPi i₁ (W.opD ⟨m, by omega⟩ H)))))))) := by
            rw [← W.opZ_comm_opD, ← W.opPi_comm_opA i₂ i₂, ← W.opZ_comm_opA i₂]
  -- Combine operator bounds along `hcompress`:
  let midOp : (W.State → G → ℝ) → (W.State → G → ℝ) := fun F =>
    W.opPi i₂ (W.opZ (W.opA i₂ (W.opD ⟨m + 1, by omega⟩ (W.opA i₁
      (W.opPi i₁ (W.opD ⟨m, by omega⟩ F))))))
  have hmid_zm : PreservesZM midOp := fun F hF =>
    W.opPi_preservesZM _ _ (W.opZ_preservesZM _ (W.opA_preservesZM _ _
      (W.opD_preservesZM _ _ (W.opA_preservesZM _ _
        (W.opPi_preservesZM _ _ (W.opD_preservesZM _ F hF))))))
  have hmid_bound : OpBound midOp (W.lam ^ 5) := by
    have h1 := opBound_comp (W.opBound_ADA i₁ i₂ ⟨m + 1, by omega⟩)
      (opBound_comp (W.opBound_opPi i₁) (W.opBound_opD ⟨m, by omega⟩) (W.opD_preservesZM _))
      (fun F hF => W.opPi_preservesZM _ _ (W.opD_preservesZM _ F hF))
    have h2 := opBound_comp (W.opBound_opPi i₂)
      (opBound_comp W.opBound_opZ h1 (fun F hF =>
        W.opA_preservesZM _ _ (W.opD_preservesZM _ _ (W.opA_preservesZM _ _
          (W.opPi_preservesZM _ _ (W.opD_preservesZM _ F hF))))))
      (fun F hF => W.opZ_preservesZM _ (W.opA_preservesZM _ _ (W.opD_preservesZM _ _
        (W.opA_preservesZM _ _ (W.opPi_preservesZM _ _ (W.opD_preservesZM _ F hF))))))
    have hexp : 1 * (W.lam * (W.lam ^ 4 * (1 * 1))) = W.lam ^ 5 := by ring
    rw [hexp] at h2
    exact h2
  have hfull := opBound_comp W.opBound_opP
    (opBound_comp htop_bound
      (opBound_comp hmid_bound
        (opBound_comp hbot_bound W.opBound_opP W.opP_preservesZM)
        (fun F hF => hbot_zm _ (W.opP_preservesZM F hF)))
      (fun F hF => hmid_zm _ (hbot_zm _ (W.opP_preservesZM F hF))))
    (fun F hF => htop_zm _ (hmid_zm _ (hbot_zm _ (W.opP_preservesZM F hF))))
  have hexp_tot : 1 * (W.lam ^ (b - (m + 2)) * (W.lam ^ 5 * (W.lam ^ (m - a) * 1))) =
      W.lam ^ (b - a + 3) := by
    rw [one_mul, mul_one, ← pow_add, ← pow_add]
    congr 1; omega
  rw [hexp_tot] at hfull
  refine ⟨hfull.1, fun F hF => ?_⟩
  dsimp only
  rw [hcompress F]
  exact hfull.2 F hF

/-- Two consecutive `1`-step `P`-sandwiches give `‖P V_{b-1} P V_{b-2} P‖ ≤ lam^4`! -/
lemma opBound_two_single_steps {b : ℕ} (hb2 : 2 ≤ b) (hb : b ≤ t) :
    OpBound (fun F => W.opP (W.opV ⟨b - 1, by omega⟩ (W.opP (W.opV ⟨b - 2, by omega⟩ (W.opP F)))))
      (W.lam ^ 4) := by
  have heq : ∀ F,
      W.opP (W.opV ⟨b - 1, by omega⟩ (W.opP (W.opV ⟨b - 2, by omega⟩ (W.opP F)))) =
        W.opA (W.c ⟨b - 1, by omega⟩)
          (W.opD ⟨b - 1, by omega⟩
            (W.opA (W.c ⟨b - 2, by omega⟩)
              (W.opD ⟨b - 2, by omega⟩ (W.opP F)))) := by
    intro F
    rw [W.opP_opV_opP ⟨b - 2, by omega⟩, ← W.opP_comm_opD, ← W.opP_comm_opA,
      W.opP_opV_opP ⟨b - 1, by omega⟩, W.opP_comm_opA, W.opP_comm_opD]
  have h1 := opBound_comp (W.opBound_ADA (W.c ⟨b - 2, by omega⟩) (W.c ⟨b - 1, by omega⟩) ⟨b - 1, by omega⟩)
    (opBound_comp (W.opBound_opD ⟨b - 2, by omega⟩) W.opBound_opP W.opP_preservesZM)
    (fun F hF => W.opD_preservesZM _ _ (W.opP_preservesZM F hF))
  have hmul : W.lam ^ 4 * (1 * 1) = W.lam ^ 4 := by ring
  rw [hmul] at h1
  refine ⟨h1.1, fun F hF => ?_⟩
  dsimp only
  rw [heq F]
  exact h1.2 F hF

/-- Helper: when `s` is `false` throughout `[a, b)`, `segOp s a b = zSeg a b ∘ Z` (if `a < b`). -/
lemma segOp_eq_zSeg_of_all_false (s : Fin t → Bool) {a b : ℕ} (hab : a < b) (hb : b ≤ t)
    (hfalse : ∀ j : Fin t, a ≤ j.1 → j.1 < b → s j = false) (F : W.State → G → ℝ) :
    W.segOp s a b hb F = W.zSeg a b hb (W.opZ F) := by
  induction b with
  | zero => omega
  | succ b ih =>
    unfold segOp zSeg
    by_cases h1 : a + 1 < b + 1
    · have ha' : a < b + 1 := by omega
      simp only [ha', h1, ↓reduceDIte]
      rw [hfalse ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      exact congrArg (fun H => W.opV ⟨b, by omega⟩ (W.opZ H))
        (ih (by omega) (by omega) (fun j hj1 hj2 => hfalse j hj1 (by omega)))
    · have hab_eq : a = b := by omega
      subst hab_eq
      have ha' : a < a + 1 := Nat.lt_succ_self a
      simp only [ha', h1, ↓reduceDIte]
      rw [hfalse ⟨a, by omega⟩ le_rfl (by dsimp; omega)]
      have hbase : W.segOp s a a (by omega) F = F := by
        cases a with
        | zero => rfl
        | succ a' => simp [segOp]
      rw [hbase]; rfl

/-- Splitting `segOp s 0 b` at `a < b` when `s a = true` and `s` is `false` on `(a, b)`. -/
lemma segOp_split_at_P (s : Fin t → Bool) {a b : ℕ} (hab : a < b) (hb : b ≤ t)
    (haP : s ⟨a, by omega⟩ = true)
    (hfalse : ∀ j : Fin t, a < j.1 → j.1 < b → s j = false) (F : W.State → G → ℝ) :
    W.segOp s 0 b hb F = W.zSeg a b hb (W.opP (W.segOp s 0 a (by omega) F)) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h1 : a + 1 < b + 1
    · have hbpos : 0 < b + 1 := Nat.succ_pos b
      conv_lhs => unfold segOp
      conv_rhs => unfold zSeg
      simp only [hbpos, h1, ↓reduceDIte]
      rw [hfalse ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      exact congrArg (fun H => W.opV ⟨b, by omega⟩ (W.opZ H))
        (ih (by omega) (by omega) haP (fun j hj1 hj2 => hfalse j hj1 (by omega)))
    · have hab_eq : a = b := by omega
      subst hab_eq
      have hbpos : 0 < a + 1 := Nat.succ_pos a
      have ha' : a < a + 1 := Nat.lt_succ_self a
      conv_lhs => unfold segOp
      conv_rhs => unfold zSeg
      simp only [hbpos, h1, ha', ↓reduceDIte, haP]
      rfl

/-- **Single-term `lam^(t - 1)` bound (`accuracy.md` §1.2):**
Every one of the `2^t` terms `P ∘ segOp s 0 t` satisfies `OpBound _ (lam ^ (t - 1))`! -/
theorem opBound_P_segOp_term (s : Fin t → Bool) :
    OpBound (fun F => W.opP (W.segOp s 0 t le_rfl F)) (W.lam ^ (t - 1)) := by
  -- Strengthened invariant: `expOf b = if 1 ≤ b then (if s (b-1) = false then b else b - 1) else 0`.
  let expOf : ℕ → ℕ := fun b =>
    if h : 1 ≤ b then
      if hbt : b ≤ t then (if s ⟨b - 1, by omega⟩ = false then b else b - 1) else 0
    else 0
  have hmain : ∀ (b : ℕ) (hb : b ≤ t),
      OpBound (fun F => W.opP (W.segOp s 0 b hb F)) (W.lam ^ expOf b) := by
    intro b
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro hb
      by_cases hb0 : b = 0
      · subst hb0
        have hseg0 : ∀ F, W.opP (W.segOp s 0 0 hb F) = W.opP F := fun F => by unfold segOp; simp
        have h0 : expOf 0 = 0 := by simp [expOf]
        rw [h0, pow_zero]
        refine ⟨by norm_num, fun F hF => ?_⟩
        dsimp only; rw [hseg0 F]; exact W.opBound_opP.2 F hF
      · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
        by_cases htop : s ⟨b - 1, by omega⟩ = false
        · -- Top choice is `Z`: target is `lam ^ b`.
          have hexp : expOf b = b := by simp [expOf, hb1, hb, htop]
          rw [hexp]
          by_cases hexP : ∃ a : Fin t, a.1 < b ∧ s a = true
          · -- Take the LARGEST `a < b` with `s a = true` (so `a + 2 ≤ b`).
            classical
            let pSet : Finset (Fin t) := Finset.univ.filter fun a => a.1 < b ∧ s a = true
            have hpne : pSet.Nonempty := by
              rcases hexP with ⟨a, ha1, ha2⟩
              exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha1, ha2⟩⟩
            obtain ⟨amax, hamax_mem, hamax_max⟩ := Finset.exists_max_image pSet Fin.val hpne
            have hamax_spec := (Finset.mem_filter.mp hamax_mem).2
            have ha_le : amax.1 + 2 ≤ b := by
              by_contra hlt
              have heq : amax.1 = b - 1 := by omega
              have : s ⟨b - 1, by omega⟩ = true := by
                have hfin : amax = ⟨b - 1, by omega⟩ := Fin.ext heq
                rw [← hfin]; exact hamax_spec.2
              rw [htop] at this; exact Bool.false_ne_true this
            have hfalse_above : ∀ j : Fin t, amax.1 < j.1 → j.1 < b → s j = false := by
              intro j hj1 hj2
              cases h : s j with
              | false => rfl
              | true =>
                have hle := hamax_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj2, h⟩)
                omega
            have hsplit : ∀ F, W.opP (W.segOp s 0 b hb F) =
                W.opP (W.zSeg amax.1 b hb (W.opP (W.opP (W.segOp s 0 amax.1 (by omega) F)))) := by
              intro F
              rw [W.segOp_split_at_P s (by omega) hb hamax_spec.2 hfalse_above, W.opP_opP]
            have h1 := W.opBound_P_zSeg_P ha_le hb
            have h2 := ih amax.1 (by omega) (by omega)
            have hcomp := opBound_comp h1 h2 (fun F hF => W.opP_preservesZM _ (W.segOp_preservesZM s 0 amax.1 (by omega) F hF))
            rw [← pow_add] at hcomp
            have hexp_ge : b ≤ (b - amax.1 + 3) + expOf amax.1 := by
              dsimp only [expOf]
              split_ifs <;> omega
            have hmono := opBound_mono hcomp (pow_le_pow_of_le_one W.hlam0 W.hlam1 hexp_ge)
            refine ⟨hmono.1, fun F hF => ?_⟩
            dsimp only; rw [hsplit F]; exact hmono.2 F hF
          · -- No `P` below `b`: ALL steps in `[0, b)` choose `Z`!
            push Not at hexP
            have hall_false : ∀ j : Fin t, 0 ≤ j.1 → j.1 < b → s j = false := fun j _ hj => by
              cases h : s j with
              | false => rfl
              | true => exact absurd h (hexP j hj)
            have h1 := opBound_comp W.opBound_opP
              (opBound_comp (W.opBound_zSeg_trivial 0 b hb (by omega)) W.opBound_opZ W.opZ_preservesZM)
              (fun F hF => W.zSeg_preservesZM 0 b hb _ (W.opZ_preservesZM F hF))
            have hpow : 1 * (W.lam ^ (b - 0 - 1) * W.lam) = W.lam ^ b := by
              rw [one_mul, ← pow_succ, show b - 0 - 1 + 1 = b by omega]
            rw [hpow] at h1
            refine ⟨h1.1, fun F hF => ?_⟩
            dsimp only
            rw [W.segOp_eq_zSeg_of_all_false s (by omega) hb hall_false]
            exact h1.2 F hF
        · -- Top choice is `P`: target is `lam ^ (b - 1)`.
          have htopT : s ⟨b - 1, by omega⟩ = true := by
            cases h : s ⟨b - 1, by omega⟩ <;> simp_all
          have hexp : expOf b = b - 1 := by simp [expOf, hb1, hb, htopT]
          rw [hexp]
          by_cases hb2 : b = 1
          · subst hb2
            simp only [Nat.sub_self, pow_zero]
            have h1 := opBound_comp W.opBound_opP
              (opBound_comp (W.opBound_opV ⟨0, by omega⟩) W.opBound_opP W.opP_preservesZM)
              (fun F hF => W.opV_preservesZM _ _ (W.opP_preservesZM F hF))
            have heq : ∀ F, W.opP (W.segOp s 0 1 hb F) =
                W.opP (W.opV ⟨0, by omega⟩ (W.opP F)) := fun F => by
              simp [segOp, htopT, opChoice]
            refine ⟨by norm_num, fun F hF => ?_⟩
            dsimp only; rw [heq F]; simpa using h1.2 F hF
          · have hb_ge2 : 2 ≤ b := by omega
            have hseg_congr : ∀ {m₁ m₂ : ℕ} (h1 : m₁ ≤ t) (h2 : m₂ ≤ t) (F : W.State → G → ℝ),
                m₁ = m₂ → W.segOp s 0 m₁ h1 F = W.segOp s 0 m₂ h2 F := by
              rintro _ _ _ _ _ rfl; rfl
            by_cases hprev : s ⟨b - 2, by omega⟩ = false
            · -- Step `b - 2` chose `Z`: IH on `b - 1` ALREADY gives `lam ^ (b - 1)`!
              have h1 := ih (b - 1) (by omega) (by omega)
              have hexp_prev : expOf (b - 1) = b - 1 := by
                have hsub : b - 1 - 1 = b - 2 := by omega
                simp [expOf, show 1 ≤ b - 1 by omega, show b - 1 ≤ t by omega, hsub, hprev]
              rw [hexp_prev] at h1
              have hstep : ∀ F, W.opP (W.segOp s 0 b hb F) =
                  W.opP (W.opV ⟨b - 1, by omega⟩ (W.opP (W.segOp s 0 (b - 1) (by omega) F))) := fun F => by
                rw [hseg_congr hb (by omega : (b - 1) + 1 ≤ t) F (by omega)]
                simp [segOp, htopT, opChoice]
              have hcomp := opBound_comp W.opBound_opP
                (opBound_comp (W.opBound_opV ⟨b - 1, by omega⟩) h1
                  (fun F hF => W.opP_preservesZM _ (W.segOp_preservesZM s 0 (b - 1) (by omega) F hF)))
                (fun F hF => W.opV_preservesZM _ _ (W.opP_preservesZM _ (W.segOp_preservesZM s 0 (b - 1) (by omega) F hF)))
              refine ⟨by have := W.hlam0; positivity, fun F hF => ?_⟩
              dsimp only; rw [hstep F]; simpa using hcomp.2 F hF
            · -- Step `b - 2` ALSO chose `P`: pair the top two `1`-step intervals via `opBound_two_single_steps`!
              have hprevT : s ⟨b - 2, by omega⟩ = true := by
                cases h : s ⟨b - 2, by omega⟩ <;> simp_all
              have hstep2 : ∀ F, W.opP (W.segOp s 0 b hb F) =
                  W.opP (W.opV ⟨b - 1, by omega⟩ (W.opP (W.opV ⟨b - 2, by omega⟩
                    (W.opP (W.opP (W.segOp s 0 (b - 2) (by omega) F)))))) := fun F => by
                rw [hseg_congr hb (by omega : ((b - 2) + 1) + 1 ≤ t) F (by omega)]
                have hfin1 : (⟨(b - 2) + 1, by omega⟩ : Fin t) = ⟨b - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                simp only [segOp, Nat.zero_lt_succ, ↓reduceDIte, hfin1, htopT, hprevT, opChoice, W.opP_opP]
              have hpair := W.opBound_two_single_steps hb_ge2 hb
              have h2 := ih (b - 2) (by omega) (by omega)
              have hcomp := opBound_comp hpair h2
                (fun F hF => W.opP_preservesZM _ (W.segOp_preservesZM s 0 (b - 2) (by omega) F hF))
              rw [← pow_add] at hcomp
              have hexp_ge : b - 1 ≤ 4 + expOf (b - 2) := by
                dsimp only [expOf]
                split_ifs <;> omega
              have hmono := opBound_mono hcomp (pow_le_pow_of_le_one W.hlam0 W.hlam1 hexp_ge)
              refine ⟨hmono.1, fun F hF => ?_⟩
              dsimp only; rw [hstep2 F]; exact hmono.2 F hF
  have ht_bound := hmain t le_rfl
  have hge : t - 1 ≤ expOf t := by
    dsimp only [expOf]
    split_ifs <;> omega
  exact opBound_mono ht_bound (pow_le_pow_of_le_one W.hlam0 W.hlam1 hge)

/-- Full walk operator `fullOp b = V_{b-1} K ⋯ V_0 K` (`0 ≤ b ≤ t`). -/
noncomputable def fullOp : ∀ (b : ℕ), b ≤ t → (W.State → G → ℝ) → (W.State → G → ℝ)
  | 0, _, F => F
  | b + 1, hb, F => W.opV ⟨b, by omega⟩ (W.opK (fullOp b (by omega) F))

/-- Linearity of `opV`, `opK`, `opP` in `F`. -/
lemma opV_sum {α : Type*} (u : Finset α) (s : Fin t) (H : α → W.State → G → ℝ) (st : W.State) (g : G) :
    W.opV s (fun st' g' => ∑ a ∈ u, H a st' g') st g = ∑ a ∈ u, W.opV s (H a) st g := rfl

lemma opP_sum {α : Type*} (u : Finset α) (H : α → W.State → G → ℝ) (st : W.State) (g : G) :
    W.opP (fun st' g' => ∑ a ∈ u, H a st' g') st g = ∑ a ∈ u, W.opP (H a) st g := by
  unfold opP; rw [Finset.sum_comm, Finset.sum_div]

lemma opK_add (F₁ F₂ : W.State → G → ℝ) (st : W.State) (g : G) :
    W.opK (fun st' g' => F₁ st' g' + F₂ st' g') st g = W.opK F₁ st g + W.opK F₂ st g := by
  simp [opK, Finset.sum_add_distrib, add_div]

lemma opK_eq_opP_add_opZ (F : W.State → G → ℝ) (st : W.State) (g : G) :
    W.opK F st g = W.opP F st g + W.opZ F st g := by
  unfold opZ; ring

/-- Exact `2^t` expansion: `fullOp t F = ∑ s : Fin t → Bool, segOp s 0 t F`! -/
lemma fullOp_eq_sum_segOp (F : W.State → G → ℝ) (st : W.State) (g : G) :
    W.fullOp t le_rfl F st g = ∑ s : Fin t → Bool, W.segOp s 0 t le_rfl F st g := by
  suffices h : ∀ (b : ℕ) (hb : b ≤ t) (st : W.State) (g : G),
      W.fullOp b hb F st g =
        ∑ s : Fin b → Bool,
          W.segOp (fun i : Fin t => if hi : i.1 < b then s ⟨i.1, hi⟩ else false) 0 b hb F st g by
    have h1 := h t le_rfl st g
    rw [h1]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hfun : (fun i : Fin t => if hi : i.1 < t then s ⟨i.1, hi⟩ else false) = s := by
      ext i; simp [i.isLt]
    rw [hfun]
  intro b
  induction b with
  | zero =>
    intro _ st g
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {fun i => Fin.elim0 i} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext i; exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton]
    unfold fullOp segOp; simp
  | succ b ih =>
    intro hb st g
    unfold fullOp
    have hK_eq : W.opK (W.fullOp b (by omega) F) = fun st' g' =>
        W.opP (W.fullOp b (by omega) F) st' g' + W.opZ (W.fullOp b (by omega) F) st' g' := by
      ext st' g'; exact W.opK_eq_opP_add_opZ _ st' g'
    rw [hK_eq]
    have hVadd : W.opV ⟨b, by omega⟩ (fun st' g' =>
        W.opP (W.fullOp b (by omega) F) st' g' + W.opZ (W.fullOp b (by omega) F) st' g') st g =
        W.opV ⟨b, by omega⟩ (W.opP (W.fullOp b (by omega) F)) st g +
        W.opV ⟨b, by omega⟩ (W.opZ (W.fullOp b (by omega) F)) st g := rfl
    have hfull_eq : W.fullOp b (by omega) F = fun st' g' =>
        ∑ s : Fin b → Bool,
          W.segOp (fun i : Fin t => if hi : i.1 < b then s ⟨i.1, hi⟩ else false) 0 b (by omega) F st' g' := by
      ext st' g'; exact ih (by omega) st' g'
    have hZ_sum : ∀ (u : Finset (Fin b → Bool)) (H : (Fin b → Bool) → W.State → G → ℝ) st' g',
        W.opZ (fun st'' g'' => ∑ s ∈ u, H s st'' g'') st' g' = ∑ s ∈ u, W.opZ (H s) st' g' := by
      intro u H st' g'
      unfold opZ opK opP
      simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      rw [Finset.sum_comm, Finset.sum_comm (f := fun y s => H s (st'.1, y) g')]
    -- Partition `Fin (b + 1) → Bool` into `s b = true` and `s b = false`!
    let e : (Bool × (Fin b → Bool)) ≃ (Fin (b + 1) → Bool) :=
      { toFun := fun p i => if hi : i.1 < b then p.2 ⟨i.1, hi⟩ else p.1
        invFun := fun s => (s ⟨b, Nat.lt_succ_self b⟩, fun i => s ⟨i.1, by omega⟩)
        left_inv := fun ⟨c, s⟩ => by
          ext
          · simp
          · rename_i i; simp [i.isLt]
        right_inv := fun s => by
          ext i; by_cases hi : i.1 < b
          · simp [hi]
          · have : i = ⟨b, Nat.lt_succ_self b⟩ := Fin.ext (by dsimp; omega)
            subst this; simp }
    have hseg_indep : ∀ (s₁ s₂ : Fin t → Bool) (m : ℕ) (hm : m ≤ t),
        (∀ i : Fin t, i.1 < m → s₁ i = s₂ i) →
        ∀ st' g', W.segOp s₁ 0 m hm F st' g' = W.segOp s₂ 0 m hm F st' g' := by
      intro s₁ s₂ m
      induction m with
      | zero => intro _ _ _ _; rfl
      | succ m ihm =>
        intro hm heq st' g'
        unfold segOp
        simp only [Nat.zero_lt_succ, ↓reduceDIte]
        rw [heq ⟨m, by omega⟩ (by dsimp; omega)]
        have hsub : W.segOp s₁ 0 m (by omega) F = W.segOp s₂ 0 m (by omega) F := by
          ext st'' g''; exact ihm (by omega) (fun i hi => heq i (by omega)) st'' g''
        rw [hsub]
    symm
    rw [← Fintype.sum_equiv e
      (fun p => W.segOp (fun i : Fin t => if hi : i.1 < b + 1 then e p ⟨i.1, hi⟩ else false) 0 (b + 1) hb F st g)
      (fun s => W.segOp (fun i : Fin t => if hi : i.1 < b + 1 then s ⟨i.1, hi⟩ else false) 0 (b + 1) hb F st g)
      (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]
    have hterm_eq : ∀ (c : Bool) (s : Fin b → Bool),
        W.segOp (fun i : Fin t => if hi : i.1 < b + 1 then e (c, s) ⟨i.1, hi⟩ else false) 0 (b + 1) hb F st g =
        W.opV ⟨b, by omega⟩ (W.opChoice c
          (W.segOp (fun i : Fin t => if hi : i.1 < b then s ⟨i.1, hi⟩ else false) 0 b (by omega) F)) st g := by
      intro c s
      conv_lhs => unfold segOp
      simp only [Nat.zero_lt_succ, ↓reduceDIte]
      have hb_val : (if hi : b < b + 1 then e (c, s) ⟨b, hi⟩ else false) = c := by simp [e]
      rw [hb_val]
      have hsub : W.segOp (fun i : Fin t => if hi : i.1 < b + 1 then e (c, s) ⟨i.1, hi⟩ else false)
          0 b (by omega) F =
          W.segOp (fun i : Fin t => if hi : i.1 < b then s ⟨i.1, hi⟩ else false) 0 b (by omega) F := by
        ext st' g'
        refine hseg_indep _ _ b (by omega) (fun i hi => ?_) st' g'
        simp [e, hi, show i.1 < b + 1 by omega]
      rw [hsub]
    simp_rw [hterm_eq, opChoice]
    rw [hVadd, hfull_eq]
    congr 1
    · rw [← W.opV_sum]; congr 1; ext st' g'; exact (W.opP_sum _ _ _ _).symm
    · rw [← W.opV_sum]; congr 1; ext st' g'; exact (hZ_sum _ _ _ _).symm

/-- Single-step state bijection `(x, y) ↦ (π (c s) (y'(c s)) x, y')` where `y' = ρ α y`. -/
def stepEquiv (s : Fin t) (α : Fin d) : W.State ≃ W.State where
  toFun st :=
    let y1 : W.YSpace := fun i => W.ρ α i (st.2 i)
    (W.π (W.c s) (y1 (W.c s)) st.1, y1)
  invFun st :=
    ((W.π (W.c s) (st.2 (W.c s)))⁻¹ st.1, fun i => (W.ρ α i)⁻¹ (st.2 i))
  left_inv := fun ⟨x, y⟩ => by
    ext
    · simp
    · rename_i i; simp
  right_inv := fun ⟨x, y⟩ => by
    ext
    · simp
    · rename_i i; simp

/-- `m`-step trajectory bijection mapping initial state `(x₀, y₀)` to `trajState (x₀, y₀, α) m`. -/
def trajEquiv : ∀ (m : ℕ), m ≤ t → (Fin m → Fin d) → W.State ≃ W.State
  | 0, _, _ => Equiv.refl W.State
  | m + 1, hm, α =>
      (trajEquiv m (by omega) (fun i => α ⟨i.1, by omega⟩)).trans
        (W.stepEquiv ⟨m, by omega⟩ (α ⟨m, Nat.lt_succ_self m⟩))

lemma trajEquiv_eq_trajState (m : ℕ) (hm : m ≤ t) (α : Fin t → Fin d) (st : W.State) :
    W.trajEquiv m hm (fun i => α ⟨i.1, by omega⟩) st = W.trajState (st.1, st.2, α) m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [trajEquiv, Equiv.trans_apply, trajState, ih (by omega)]
    rfl

lemma trajState_indep {m : ℕ} (hm : m ≤ t) (x₀ : W.X) (y₀ : W.YSpace) (α₁ α₂ : Fin t → Fin d)
    (heq : ∀ i : Fin t, i.1 < m → α₁ i = α₂ i) :
    W.trajState (x₀, y₀, α₁) m hm = W.trajState (x₀, y₀, α₂) m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [trajState, ih (by omega) (fun i hi => heq i (by omega)),
      heq ⟨m, by omega⟩ (Nat.lt_succ_self m)]

lemma wordProd_indep (b : W.YSpace → G) {m : ℕ} (hm : m ≤ t) (x₀ : W.X) (y₀ : W.YSpace)
    (α₁ α₂ : Fin t → Fin d) (heq : ∀ i : Fin t, i.1 < m → α₁ i = α₂ i) :
    W.wordProd b (x₀, y₀, α₁) m hm = W.wordProd b (x₀, y₀, α₂) m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [wordProd, W.trajState_indep hm x₀ y₀ α₁ α₂ heq,
      ih (by omega) (fun i hi => heq i (by omega))]

/-- Pointwise backward-trajectory formula for `D_m (fullOp m F₀)`. -/
lemma opD_fullOp_pointwise (b : W.YSpace → G) (v : G → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ t) (st : W.State) (g : G),
      W.opD ⟨m, by omega⟩ (W.fullOp m hm (fun st' => regAction (b st'.2) v)) st g =
        (∑ α : Fin m → Fin d,
          let st0 := (W.trajEquiv m hm α).symm st
          let αext : Fin t → Fin d := fun i => if hi : i.1 < m then α ⟨i.1, hi⟩ else ⟨0, W.hd⟩
          regAction (W.wordProd b (st0.1, st0.2, αext) m hm) v g) / (d : ℝ) ^ m := by
  let F₀ : W.State → G → ℝ := fun st' => regAction (b st'.2) v
  intro m
  induction m with
  | zero =>
    intro hm st g
    have huniq : (Finset.univ : Finset (Fin 0 → Fin d)) = {fun i => Fin.elim0 i} := by
      ext α; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext i; exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton]
    simp [fullOp, opD, trajEquiv, wordProd, regAction_mul]
  | succ m ih =>
    intro hm st g
    have hstep1 : W.opD ⟨m + 1, by omega⟩ (W.fullOp (m + 1) hm F₀) st g =
        (∑ αlast : Fin d,
          W.opD ⟨m, by omega⟩ (W.fullOp m (by omega) F₀)
            ((W.stepEquiv ⟨m, by omega⟩ αlast).symm st)
            ((W.lbl ⟨m + 1, by omega⟩ st.1)⁻¹ * g)) / (d : ℝ) := by
      have hcomm : W.opD ⟨m, by omega⟩ (W.opK (W.fullOp m (by omega) F₀)) =
          W.opK (W.opD ⟨m, by omega⟩ (W.fullOp m (by omega) F₀)) := (W.opK_comm_opD _ _).symm
      change W.opU ⟨m, by omega⟩ (W.opD ⟨m, by omega⟩ (W.opK (W.fullOp m (by omega) F₀))) st
        ((W.lbl ⟨m + 1, by omega⟩ st.1)⁻¹ * g) = _
      rw [hcomm]
      rfl
    rw [hstep1]
    dsimp only [F₀]
    simp_rw [ih (by omega)]
    rw [← Finset.sum_div, div_div, mul_comm ((d : ℝ) ^ m), ← pow_succ']
    congr 1
    let e : (Fin d × (Fin m → Fin d)) ≃ (Fin (m + 1) → Fin d) :=
      { toFun := fun p i => if hi : i.1 < m then p.2 ⟨i.1, hi⟩ else p.1
        invFun := fun α => (α ⟨m, Nat.lt_succ_self m⟩, fun i => α ⟨i.1, by omega⟩)
        left_inv := fun ⟨a, α⟩ => by
          ext
          · simp
          · rename_i i; simp [i.isLt]
        right_inv := fun α => by
          ext i
          by_cases hi : i.1 < m
          · simp [hi]
          · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
            subst this; simp }
    let gProd : Fin d × (Fin m → Fin d) → ℝ := fun p =>
      regAction (W.wordProd b
        (((W.trajEquiv m (by omega) p.2).symm ((W.stepEquiv ⟨m, by omega⟩ p.1).symm st)).1,
         ((W.trajEquiv m (by omega) p.2).symm ((W.stepEquiv ⟨m, by omega⟩ p.1).symm st)).2,
         fun i => if hi : i.1 < m then p.2 ⟨i.1, hi⟩ else ⟨0, W.hd⟩) m (by omega))
        v ((W.lbl ⟨m + 1, by omega⟩ st.1)⁻¹ * g)
    change ∑ αlast : Fin d, ∑ αprev : Fin m → Fin d, gProd (αlast, αprev) = _
    rw [← Fintype.sum_prod_type gProd]
    refine Fintype.sum_equiv e gProd _ fun ⟨αlast, αprev⟩ => ?_
    dsimp only [gProd]
    let αnew : Fin (m + 1) → Fin d := e (αlast, αprev)
    have hαlast : αnew ⟨m, Nat.lt_succ_self m⟩ = αlast := by simp [αnew, e]
    have hαprev : (fun i : Fin m => αnew ⟨i.1, by omega⟩) = αprev := by
      ext i; simp [αnew, e, i.isLt]
    have hst0_eq : (W.trajEquiv (m + 1) hm αnew).symm st =
        (W.trajEquiv m (by omega) αprev).symm ((W.stepEquiv ⟨m, by omega⟩ αlast).symm st) := by
      simp [trajEquiv, hαlast, hαprev]
    let st0 := (W.trajEquiv (m + 1) hm αnew).symm st
    let αext_new : Fin t → Fin d := fun i => if hi : i.1 < m + 1 then αnew ⟨i.1, hi⟩ else ⟨0, W.hd⟩
    let αext_prev : Fin t → Fin d := fun i => if hi : i.1 < m then αprev ⟨i.1, hi⟩ else ⟨0, W.hd⟩
    have htraj_end : W.trajState (st0.1, st0.2, αext_new) (m + 1) hm = st := by
      have h1 : (fun i : Fin (m + 1) => αext_new ⟨i.1, by omega⟩) = αnew := by
        ext i; simp only [αext_new, i.isLt, ↓reduceDIte]
      rw [← W.trajEquiv_eq_trajState (m + 1) hm αext_new st0, h1]
      exact (W.trajEquiv (m + 1) hm αnew).apply_symm_apply st
    have hprod_prev : W.wordProd b (st0.1, st0.2, αext_new) m (by omega) =
        W.wordProd b (st0.1, st0.2, αext_prev) m (by omega) :=
      W.wordProd_indep b (by omega) st0.1 st0.2 αext_new αext_prev fun i hi => by
        have hi1 : i.1 < m + 1 := by omega
        simp only [αext_new, αext_prev, hi, hi1, ↓reduceDIte, αnew, e, Equiv.coe_fn_mk]
    have hprod_step : W.wordProd b (st0.1, st0.2, αext_new) (m + 1) hm =
        W.lbl ⟨m + 1, by omega⟩ st.1 * W.wordProd b (st0.1, st0.2, αext_prev) m (by omega) := by
      simp only [wordProd, htraj_end, hprod_prev]
    rw [← hst0_eq, hprod_step]
    change regAction (W.lbl ⟨m + 1, by omega⟩ st.1)
      (regAction (W.wordProd b (st0.1, st0.2, αext_prev) m (by omega)) v) g =
      regAction (W.lbl ⟨m + 1, by omega⟩ st.1 * W.wordProd b (st0.1, st0.2, αext_prev) m (by omega)) v g
    rw [regAction_mul]

/-- Exact trajectory-operator correspondence (`accuracy.md` §1.2):
averaging `D_t (fullOp t F₀)` over `(x, y) : State` for `F₀ (x, y) = regAction (b y) v`
equals the uniform Cayley average of `wordOut b` over ALL words `w : Word`! -/
lemma avg_opD_fullOp_eq_wordOut (b : W.YSpace → G) (v : G → ℝ) (g : G) :
    (∑ st : W.State, W.opD ⟨t, Nat.lt_succ_self t⟩
        (W.fullOp t le_rfl (fun st' => regAction (b st'.2) v)) st g) /
      ((Fintype.card W.X : ℝ) * (Fintype.card W.YSpace : ℝ)) =
    (∑ w : W.Word, regAction (W.wordOut b w) v g) / (Fintype.card W.Word : ℝ) := by
  simp_rw [W.opD_fullOp_pointwise b v t le_rfl]
  rw [← Finset.sum_div, div_div, Finset.sum_comm]
  have hinner : ∀ α : Fin t → Fin d,
      ∑ st : W.State,
        regAction (W.wordProd b
          (((W.trajEquiv t le_rfl α).symm st).1, ((W.trajEquiv t le_rfl α).symm st).2,
            fun i : Fin t => if hi : i.1 < t then α ⟨i.1, hi⟩ else ⟨0, W.hd⟩) t le_rfl) v g =
      ∑ st0 : W.State, regAction (W.wordOut b (st0.1, st0.2, α)) v g := by
    intro α
    have hα : (fun i : Fin t => if hi : i.1 < t then α ⟨i.1, hi⟩ else ⟨0, W.hd⟩) = α := by
      ext i; simp [i.isLt]
    simp_rw [hα]
    exact Fintype.sum_equiv (W.trajEquiv t le_rfl α).symm
      (fun st => regAction (W.wordProd b (((W.trajEquiv t le_rfl α).symm st).1,
        ((W.trajEquiv t le_rfl α).symm st).2, α) t le_rfl) v g)
      (fun st0 => regAction (W.wordOut b (st0.1, st0.2, α)) v g)
      (fun _ => rfl)
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hsumW : ∑ st0 : W.State, ∑ α : Fin t → Fin d, regAction (W.wordOut b (st0.1, st0.2, α)) v g =
      ∑ w : W.Word, regAction (W.wordOut b w) v g := by
    let eW : (W.State × (Fin t → Fin d)) ≃ W.Word :=
      { toFun := fun p => (p.1.1, p.1.2, p.2)
        invFun := fun w => ((w.1, w.2.1), w.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    change ∑ st0 : W.State, ∑ α : Fin t → Fin d, regAction (W.wordOut b (eW (st0, α))) v g = _
    rw [← Fintype.sum_prod_type (fun p : W.State × (Fin t → Fin d) => regAction (W.wordOut b (eW p)) v g)]
    exact Fintype.sum_equiv eW (fun p => regAction (W.wordOut b (eW p)) v g)
      (fun w => regAction (W.wordOut b w) v g) (fun _ => rfl)
  rw [hsumW]
  congr 1
  have hcard : Fintype.card W.Word = Fintype.card W.X * Fintype.card W.YSpace * d ^ t := by
    simp [Word, Fintype.card_prod, Fintype.card_pi, mul_assoc]
  rw [hcard]
  push_cast
  ring

/-- **Matrix Walk Decay Theorem (`accuracy.md` §"Why the same decay holds"):**
For ANY `RegisterWalkSystem G t k d` (already incorporating arbitrary per-block multipliers
`u_{j, B}` inside `W.lbl`) and ANY initial register multipliers `b : YSpace → G`, the uniform
walk output `wordOut b : Word → G` has spectral bias at most `2 ^ t * lam ^ (t - 1)` on `L²₀(G)`! -/
theorem matrix_walk_bias_bound (b : W.YSpace → G) :
    ∀ v : G → ℝ, IsZeroMean v →
      normSq (fun g => (∑ w : W.Word, regAction (W.wordOut b w) v g) / (Fintype.card W.Word : ℝ)) ≤
        ((2 : ℝ) ^ t * W.lam ^ (t - 1)) ^ 2 * normSq v := by
  intro v hv
  let F₀ : W.State → G → ℝ := fun st => regAction (b st.2) v
  have hF₀_zm : IsVecZeroMean F₀ := fun st => regAction_zeroMean (b st.2) hv
  have hF₀_norm : vecNormSq F₀ = ((Fintype.card W.X : ℝ) * (Fintype.card W.YSpace : ℝ)) * normSq v := by
    simp only [vecNormSq_eq_sum, F₀, regAction_normSq, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
  have hPfull_sum : ∀ F st g,
      W.opP (W.fullOp t le_rfl F) st g =
        ∑ s : Fin t → Bool, W.opP (W.segOp s 0 t le_rfl F) st g := by
    intro F st g
    have hfun : W.fullOp t le_rfl F = fun st' g' => ∑ s : Fin t → Bool, W.segOp s 0 t le_rfl F st' g' := by
      ext st' g'; exact W.fullOp_eq_sum_segOp F st' g'
    rw [hfun, W.opP_sum]
  have hsum_op := opBound_sum (Finset.univ : Finset (Fin t → Bool))
    (fun s F => W.opP (W.segOp s 0 t le_rfl F))
    (fun _ => W.lam ^ (t - 1))
    (fun s _ => W.opBound_P_segOp_term s)
  have hconst_sum : ∑ _s : Fin t → Bool, W.lam ^ (t - 1) = (2 : ℝ) ^ t * W.lam ^ (t - 1) := by
    simp [Finset.sum_const, Fintype.card_pi, nsmul_eq_mul]
  rw [hconst_sum] at hsum_op
  have hPfull_norm : vecNormSq (W.opP (W.fullOp t le_rfl F₀)) ≤
      ((2 : ℝ) ^ t * W.lam ^ (t - 1)) ^ 2 * vecNormSq F₀ := by
    have hfun : W.opP (W.fullOp t le_rfl F₀) = fun st g =>
        ∑ s : Fin t → Bool, W.opP (W.segOp s 0 t le_rfl F₀) st g := by
      ext st g; exact hPfull_sum F₀ st g
    rw [hfun]
    exact hsum_op.2 F₀ hF₀_zm
  have havg_P : ∀ g : G,
      ∑ st : W.State, W.opD ⟨t, Nat.lt_succ_self t⟩ (W.fullOp t le_rfl F₀) st g =
      ∑ st : W.State, W.opD ⟨t, Nat.lt_succ_self t⟩ (W.opP (W.fullOp t le_rfl F₀)) st g := by
    intro g
    simp only [Fintype.sum_prod_type, opD, opP, regAction]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card W.YSpace : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hne]
  let H : W.State → G → ℝ := W.opD ⟨t, Nat.lt_succ_self t⟩ (W.opP (W.fullOp t le_rfl F₀))
  have hH_norm : vecNormSq H = vecNormSq (W.opP (W.fullOp t le_rfl F₀)) :=
    diagAct_vecNormSq _ _
  have havg_eq : (fun g => (∑ w : W.Word, regAction (W.wordOut b w) v g) / (Fintype.card W.Word : ℝ)) =
      avgOp H (Classical.arbitrary W.State) := by
    ext g
    rw [← W.avg_opD_fullOp_eq_wordOut b v g, havg_P g]
    simp [avgOp, H, Fintype.card_prod, Nat.cast_mul]
  have havg_le := (opBound_avgOp (I := W.State) (G := G)).2 H
    (W.opD_preservesZM _ _ (W.opP_preservesZM _ (by
      have hfull_zm : ∀ (m : ℕ) (hm : m ≤ t), PreservesZM (W.fullOp m hm) := by
        intro m; induction m with
        | zero => intro _ _ h; exact h
        | succ m ihm => intro hm F hF; exact W.opV_preservesZM _ _ (W.opK_preservesZM _ (ihm (by omega) F hF))
      exact hfull_zm t le_rfl F₀ hF₀_zm)))
  have hcard_pos : (0 : ℝ) < (Fintype.card W.X : ℝ) * (Fintype.card W.YSpace : ℝ) := by
    positivity
  have hLHS : vecNormSq (avgOp H) =
      ((Fintype.card W.X : ℝ) * (Fintype.card W.YSpace : ℝ)) *
        normSq (avgOp H (Classical.arbitrary W.State)) := by
    change ∑ _st : W.State, normSq (avgOp H (Classical.arbitrary W.State)) = _
    simp [Finset.sum_const, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
  rw [hLHS, hH_norm, one_pow, one_mul] at havg_le
  rw [havg_eq]
  rw [hF₀_norm] at hPfull_norm
  have hcomb : ((Fintype.card W.X : ℝ) * (Fintype.card W.YSpace : ℝ)) *
      normSq (avgOp H (Classical.arbitrary W.State)) ≤
      ((Fintype.card W.X : ℝ) * (Fintype.card W.YSpace : ℝ)) *
        (((2 : ℝ) ^ t * W.lam ^ (t - 1)) ^ 2 * normSq v) := by
    linarith
  exact le_of_mul_le_mul_left hcomb hcard_pos

/-- Indexed `Fin (Fintype.card W.Word)` version returning `HasBias` directly. -/
theorem matrix_walk_hasBias (b : W.YSpace → G) :
    let eW : Fin (Fintype.card W.Word) ≃ W.Word := (Fintype.equivFin W.Word).symm
    HasBias (fun i => W.wordOut b (eW i)) ((2 : ℝ) ^ t * W.lam ^ (t - 1)) := by
  intro eW
  have hpos : 0 < Fintype.card W.Word := by
    have : Nonempty W.Word := ⟨(Classical.arbitrary W.X, Classical.arbitrary W.YSpace, fun _ => ⟨0, W.hd⟩)⟩
    exact Fintype.card_pos
  refine ⟨hpos, by have := W.hlam0; positivity, fun v hv => ?_⟩
  have havg : cayleyAvg (fun i => W.wordOut b (eW i)) v =
      fun g => (∑ w : W.Word, regAction (W.wordOut b w) v g) / (Fintype.card W.Word : ℝ) := by
    ext g
    unfold cayleyAvg
    congr 1
    exact Fintype.sum_equiv eW (fun i => regAction (W.wordOut b (eW i)) v g)
      (fun w => regAction (W.wordOut b w) v g) (fun _ => rfl)
  rw [havg]
  exact W.matrix_walk_bias_bound b v hv

end RegisterWalkSystem

end ScheduleAndExpansion

end PermExpanders

