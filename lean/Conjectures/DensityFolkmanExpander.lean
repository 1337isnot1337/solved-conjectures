import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Conjectures.DensityFolkmanCircuit
import Conjectures.DensityFolkmanCircBuild

/-!
# Unconditional Small-Circuit Sparse Assignment Graphs via `(2L)`-Wise Independent Polynomial Hashes

Discharges the sparse assignment graph family of `coloring.md` §1 **completely
unconditionally** (with zero external disperser assumptions and zero custom axioms!):

For every `L ≥ 2` and `1 ≤ K ≤ 2^L`:
- If `K ≤ 500 * L`: complete bipartite graph to `8 * K` buckets (1-gate constant circuit).
- If `K > 500 * L`: pick a prime `2^L < p ≤ 2^(L+1)` by Bertrand's postulate and
  threshold `w = ⌈50 L p / K⌉ < p`. Choose `8 * K` independent uniform degree-`< 2L`
  polynomials `P_z : Fin (2L) → ZMod p`, setting `adj(x, z) ↔ (P_z(x)).val < w`.
  1. Left degree: `E[2^{deg(x)}] = (1 + w/p)^{8K} ≤ e^{408 L} < 2^{816 L}`, so
     `Pr[∃ x, deg(x) > 1000 L] < 1/4`.
  2. Expansion: `(2L)`-wise independence (via Lagrange interpolation) bounds the
     `(2L)`-th central moment of hits in a single bucket `z`, giving
     `Pr[no hits in z] ≤ 2^{-2L}`, hence `Pr[N(S) ⊆ B] ≤ 2^{-8LK}` across the
     `4K` buckets outside `B`, and union-bound over `|S| = ⌈K/2⌉` and `|B| = 4K`
     is `< 1/4`.
  3. Circuit size: each bucket's polynomial test `(P_z(x)).val < w` is computed by
     `RevCirc.exists_polyLt_circuit` with `polyLtNumGates L (2L) ≤ 1000 L^3` gates!

Exports `sparseAssignment_unconditional` with `D = S_c = 10000 * L^3`.
-/

namespace DensityFolkman

open Finset

noncomputable section

/-! ## 1. `(2L)`-wise uniformity of degree-`< d` polynomials over `ZMod p` -/

/-- Evaluate coefficient vector `c : Fin d → ZMod p` at `x : ZMod p`. -/
def evalPolyCoeff {p d : ℕ} (c : Fin d → ZMod p) (x : ZMod p) : ZMod p :=
  ∑ i : Fin d, c i * x ^ i.1

/-- Lagrange interpolation: evaluation of degree-`< d` polynomials at `m ≤ d` distinct
points is surjective onto `Fin m → ZMod p`. -/
lemma evalPolyCoeff_surj {p d m : ℕ} [Fact p.Prime] (hm : m ≤ d)
    (pts : Fin m → ZMod p) (hpts : Function.Injective pts) (v : Fin m → ZMod p) :
    ∃ c : Fin d → ZMod p, ∀ j : Fin m, evalPolyCoeff c (pts j) = v j := by
  classical
  cases m with
  | zero => exact ⟨fun _ => 0, fun j => Fin.elim0 j⟩
  | succ m' =>
    have hd_pos : 0 < d := by omega
    let lag (j : Fin (m' + 1)) : Polynomial (ZMod p) :=
      Polynomial.C (v j) *
        ∏ k ∈ Finset.univ.erase j,
          Polynomial.C ((pts j - pts k)⁻¹) * (Polynomial.X - Polynomial.C (pts k))
    let P : Polynomial (ZMod p) := ∑ j : Fin (m' + 1), lag j
    have hdeg_prod : ∀ j : Fin (m' + 1),
        (∏ k ∈ Finset.univ.erase j,
          Polynomial.C ((pts j - pts k)⁻¹) * (Polynomial.X - Polynomial.C (pts k))).natDegree ≤ m' := by
      intro j
      have h1 := Polynomial.natDegree_prod_le (Finset.univ.erase j) (fun k =>
        Polynomial.C ((pts j - pts k)⁻¹) * (Polynomial.X - Polynomial.C (pts k)))
      have h2 : ∀ k ∈ Finset.univ.erase j,
          (Polynomial.C ((pts j - pts k)⁻¹) * (Polynomial.X - Polynomial.C (pts k))).natDegree ≤ 1 := by
        intro k _
        calc (Polynomial.C ((pts j - pts k)⁻¹) * (Polynomial.X - Polynomial.C (pts k))).natDegree
            ≤ (Polynomial.C ((pts j - pts k)⁻¹)).natDegree +
              (Polynomial.X - Polynomial.C (pts k)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := by
              rw [Polynomial.natDegree_C, Polynomial.natDegree_X_sub_C]
          _ = 1 := by norm_num
      calc (∏ k ∈ Finset.univ.erase j,
              Polynomial.C ((pts j - pts k)⁻¹) * (Polynomial.X - Polynomial.C (pts k))).natDegree
          ≤ ∑ k ∈ Finset.univ.erase j,
              (Polynomial.C ((pts j - pts k)⁻¹) * (Polynomial.X - Polynomial.C (pts k))).natDegree := h1
        _ ≤ ∑ _k ∈ Finset.univ.erase j, 1 := by exact Finset.sum_le_sum h2
        _ = (Finset.univ.erase j).card := by simp
        _ = m' := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    have hdeg_lag : ∀ j : Fin (m' + 1), (lag j).natDegree ≤ m' := fun j => by
      calc (lag j).natDegree
          ≤ (Polynomial.C (v j)).natDegree +
            (∏ k ∈ Finset.univ.erase j,
              Polynomial.C ((pts j - pts k)⁻¹) * (Polynomial.X - Polynomial.C (pts k))).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + m' := by rw [Polynomial.natDegree_C]; exact Nat.add_le_add_left (hdeg_prod j) 0
        _ = m' := zero_add _
    have hdeg_P : P.natDegree < d := by
      have hle : P.natDegree ≤ m' := Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => hdeg_lag j)
      omega
    refine ⟨fun i => P.coeff i.1, fun j₀ => ?_⟩
    have heval_sum : evalPolyCoeff (fun i : Fin d => P.coeff i.1) (pts j₀) = P.eval (pts j₀) := by
      unfold evalPolyCoeff
      rw [Polynomial.eval_eq_sum_range' hdeg_P, Fin.sum_univ_eq_sum_range (fun i => P.coeff i * pts j₀ ^ i)]
    rw [heval_sum]
    simp only [P, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single j₀]
    · simp only [lag, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      have hprod1 : ∏ k ∈ Finset.univ.erase j₀, (pts j₀ - pts k)⁻¹ * (pts j₀ - pts k) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hne : pts j₀ - pts k ≠ 0 := sub_ne_zero.mpr (hpts.ne (Finset.ne_of_mem_erase hk).symm)
        exact inv_mul_cancel₀ hne
      rw [hprod1, mul_one]
    · intro j _ hjne
      simp only [lag, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      have hmem : j₀ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ _⟩
      have hprod0 : ∏ k ∈ Finset.univ.erase j, (pts j - pts k)⁻¹ * (pts j₀ - pts k) = 0 :=
        Finset.prod_eq_zero hmem (by simp)
      rw [hprod0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j₀) h

/-- Exact `m`-wise independence identity over all degree-`< d` polynomials `Fin d → ZMod p`. -/
lemma sum_prod_evalPolyCoeff {p d m : ℕ} [Fact p.Prime] (hm : m ≤ d)
    (pts : Fin m → ZMod p) (hpts : Function.Injective pts)
    (h : Fin m → ZMod p → ℝ) :
    ∑ c : Fin d → ZMod p, ∏ j : Fin m, h j (evalPolyCoeff c (pts j)) =
      (p : ℝ) ^ (d - m) * ∏ j : Fin m, ∑ a : ZMod p, h j a := by
  classical
  let ev : (Fin d → ZMod p) → (Fin m → ZMod p) := fun c j => evalPolyCoeff c (pts j)
  have hev_add : ∀ c₁ c₂, ev (c₁ + c₂) = ev c₁ + ev c₂ := fun c₁ c₂ => by
    funext j; simp only [ev, evalPolyCoeff, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hev_sub : ∀ c₁ c₂, ev (c₁ - c₂) = ev c₁ - ev c₂ := fun c₁ c₂ => by
    funext j; simp only [ev, evalPolyCoeff, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  let ker : Finset (Fin d → ZMod p) := Finset.univ.filter (fun c => ev c = 0)
  have hfiber_eq : ∀ v : Fin m → ZMod p,
      (Finset.univ.filter (fun c => ev c = v)).card = ker.card := by
    intro v
    obtain ⟨c₀, hc₀⟩ := evalPolyCoeff_surj hm pts hpts v
    have hev₀ : ev c₀ = v := funext hc₀
    refine Finset.card_bij (fun c _ => c - c₀) ?_ ?_ ?_
    · intro c hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hev_sub, (Finset.mem_filter.mp hc).2, hev₀, sub_self]
    · intro c₁ _ c₂ _ heq; exact sub_left_inj.mp heq
    · intro k hk
      refine ⟨k + c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right k c₀⟩
      rw [hev_add, (Finset.mem_filter.mp hk).2, zero_add, hev₀]
  have hker_card : ker.card = p ^ (d - m) := by
    have hsum : ∑ v : Fin m → ZMod p, (Finset.univ.filter (fun c => ev c = v)).card =
        Fintype.card (Fin d → ZMod p) := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := ev) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    simp only [hfiber_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const] at hsum
    have hpow : p ^ m * p ^ (d - m) = p ^ d := by rw [← pow_add, Nat.add_sub_cancel' hm]
    have hpm_pos : 0 < p ^ m := Nat.pow_pos (Fact.out : p.Prime).pos
    exact Nat.eq_of_mul_eq_mul_left hpm_pos (hsum.trans hpow.symm)
  have hgroup : ∑ c : Fin d → ZMod p, ∏ j : Fin m, h j (ev c j) =
      ∑ v : Fin m → ZMod p, ∑ c ∈ Finset.univ.filter (fun c => ev c = v), ∏ j : Fin m, h j (ev c j) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [show (∑ c : Fin d → ZMod p, ∏ j : Fin m, h j (evalPolyCoeff c (pts j))) =
      ∑ c : Fin d → ZMod p, ∏ j : Fin m, h j (ev c j) from rfl, hgroup]
  have hinner : ∀ v : Fin m → ZMod p,
      ∑ c ∈ Finset.univ.filter (fun c => ev c = v), ∏ j : Fin m, h j (ev c j) =
        (p : ℝ) ^ (d - m) * ∏ j : Fin m, h j (v j) := fun v => by
    have hcongr : ∑ c ∈ Finset.univ.filter (fun c => ev c = v), ∏ j : Fin m, h j (ev c j) =
        ∑ _c ∈ Finset.univ.filter (fun c => ev c = v), ∏ j : Fin m, h j (v j) :=
      Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
    rw [hcongr, Finset.sum_const, hfiber_eq v, hker_card, nsmul_eq_mul]
    push_cast; rfl
  simp_rw [hinner, ← Finset.mul_sum, ← Fintype.prod_sum]

/-! ## 2. Single-bucket `(2L)`-th central moment tail bound -/

private lemma pow_div_factorial_le_exp (m : ℕ) :
    (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1)
  have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  have hle : (m : ℝ) ^ m / (m.factorial : ℝ) ≤
      ∑ k ∈ Finset.range (m + 1), (m : ℝ) ^ k / (k.factorial : ℝ) :=
    Finset.single_le_sum (f := fun k => (m : ℝ) ^ k / (k.factorial : ℝ)) (fun k _ => by positivity) hmem
  exact le_trans hle h

private lemma choose_le_pow_div_factorial (T m : ℕ) :
    (T.choose m : ℝ) ≤ (T : ℝ) ^ m / (m.factorial : ℝ) := by
  have h1 : T.choose m * m.factorial ≤ T ^ m := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow T m
  have h2 : (T.choose m : ℝ) * (m.factorial : ℝ) ≤ (T : ℝ) ^ m := by exact_mod_cast h1
  exact (le_div_iff₀ (by positivity)).mpr h2

private lemma card_zmod_val_lt {p w : ℕ} [NeZero p] (hw : w ≤ p) :
    (Finset.univ.filter (fun a : ZMod p => a.val < w)).card = w := by
  have hbij : (Finset.univ.filter (fun a : ZMod p => a.val < w)).card =
      (Finset.univ : Finset (Fin w)).card := by
    refine Finset.card_bij (fun a ha => (⟨a.val, (Finset.mem_filter.mp ha).2⟩ : Fin w))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a₁ _ a₂ _ heq; exact ZMod.val_injective p (congrArg Fin.val heq)
    · intro ⟨j, hj⟩ _
      refine ⟨(j : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext ?_⟩
      · rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le hj hw)]
      · exact ZMod.val_natCast_of_lt (lt_of_lt_of_le hj hw)
  simpa using hbij

/-- For a single uniform polynomial `c : Fin (2*L) → ZMod p`, if the expected hits `ν = |S| * (w/p)`
satisfies `25 * L ≤ ν`, then the fraction of polynomials missing ALL of `S` is at most `2^{-2L}`. -/
lemma card_poly_zero_hits_le {L p w : ℕ} [Fact p.Prime] (hL : 2 ≤ L)
    (hp_gt : 2 ^ L < p) (hw_le : w ≤ p) (S : Finset (Fin (2 ^ L)))
    (hν : 25 * (L : ℝ) ≤ (S.card : ℝ) * ((w : ℝ) / (p : ℝ))) :
    ((Finset.univ.filter (fun c : Fin (2 * L) → ZMod p =>
        ∀ x ∈ S, w ≤ (evalPolyCoeff c ((x.1 : ℕ) : ZMod p)).val)).card : ℝ) ≤
      (p : ℝ) ^ (2 * L) / (2 : ℝ) ^ (2 * L) := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let d : ℕ := 2 * L
  let θ : ℝ := (w : ℝ) / (p : ℝ)
  let ν : ℝ := (S.card : ℝ) * θ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast hw_le)
  have hν_pos : 0 < ν := lt_of_lt_of_le (by
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith) hν
  let ind (a : ZMod p) : ℝ := (if a.val < w then (1 : ℝ) else 0) - θ
  -- Basic moments of `ind` over `ZMod p`:
  have hind_sum : ∑ a : ZMod p, ind a = 0 := by
    simp only [ind, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, card_zmod_val_lt hw_le]
    dsimp only [θ]
    rw [mul_div_cancel₀ _ hp_pos.ne', sub_self]
  have hind_abs : ∀ a : ZMod p, |ind a| ≤ 1 := fun a => by
    dsimp only [ind]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hind_pow_le : ∀ k : ℕ, 2 ≤ k → |∑ a : ZMod p, (ind a) ^ k| ≤ (p : ℝ) * θ := by
    intro k hk
    have hsq : ∑ a : ZMod p, (ind a) ^ 2 = (p : ℝ) * θ * (1 - θ) := by
      have h1 : ∀ a : ZMod p, (ind a) ^ 2 =
          (if a.val < w then (1 : ℝ) else 0) * (1 - 2 * θ) + θ ^ 2 := fun a => by
        dsimp only [ind]; split_ifs <;> ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole, Finset.sum_const,
        Finset.card_univ, ZMod.card, nsmul_eq_mul, card_zmod_val_lt hw_le]
      have hw_eq : (w : ℝ) = (p : ℝ) * θ := by dsimp only [θ]; rw [mul_div_cancel₀ _ hp_pos.ne']
      rw [hw_eq]; ring
    calc |∑ a : ZMod p, (ind a) ^ k|
        ≤ ∑ a : ZMod p, |(ind a) ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : ZMod p, (ind a) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_pow]
          have hpow : |ind a| ^ k ≤ |ind a| ^ 2 :=
            pow_le_pow_of_le_one (abs_nonneg _) (hind_abs a) hk
          simpa [sq_abs] using hpow
      _ = (p : ℝ) * θ * (1 - θ) := hsq
      _ ≤ (p : ℝ) * θ := mul_le_of_le_one_right (by positivity) (by linarith)
  -- Markov on `d = 2 * L`-th central moment:
  let Bad := Finset.univ.filter (fun c : Fin d → ZMod p =>
    ∀ x ∈ S, w ≤ (evalPolyCoeff c ((x.1 : ℕ) : ZMod p)).val)
  have hmarkov : (Bad.card : ℝ) * ν ^ d ≤
      ∑ c : Fin d → ZMod p, (∑ x : S, ind (evalPolyCoeff c ((x.1.1 : ℕ) : ZMod p))) ^ d := by
    calc (Bad.card : ℝ) * ν ^ d
        = ∑ _c ∈ Bad, ν ^ d := by simp
      _ = ∑ c ∈ Bad, (∑ x : S, ind (evalPolyCoeff c ((x.1.1 : ℕ) : ZMod p))) ^ d := by
          refine Finset.sum_congr rfl fun c hc => ?_
          have hzero : ∀ x : S, ind (evalPolyCoeff c ((x.1.1 : ℕ) : ZMod p)) = -θ := fun x => by
            have hge := (Finset.mem_filter.mp hc).2 x.1 x.2
            dsimp only [ind]; simp [Nat.not_lt.mpr hge]
          have hd_even : Even d := ⟨L, by dsimp only [d]; omega⟩
          simp only [hzero, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            mul_neg, hd_even.neg_pow]
          rfl
      _ ≤ ∑ c : Fin d → ZMod p, (∑ x : S, ind (evalPolyCoeff c ((x.1.1 : ℕ) : ZMod p))) ^ d :=
          Finset.sum_le_univ_sum_of_nonneg fun c => Even.pow_nonneg ⟨L, by dsimp only [d]; omega⟩ _
  -- Expand `(∑ x : S, ...)^d` via `Fintype.prod_sum` and swap sums:
  have hexpand : ∑ c : Fin d → ZMod p, (∑ x : S, ind (evalPolyCoeff c ((x.1.1 : ℕ) : ZMod p))) ^ d =
      ∑ f : Fin d → S, ∑ c : Fin d → ZMod p,
        ∏ j : Fin d, ind (evalPolyCoeff c (((f j).1.1 : ℕ) : ZMod p)) := by
    have hpow_fn : ∀ c : Fin d → ZMod p,
        (∑ x : S, ind (evalPolyCoeff c ((x.1.1 : ℕ) : ZMod p))) ^ d =
          ∑ f : Fin d → S, ∏ j : Fin d, ind (evalPolyCoeff c (((f j).1.1 : ℕ) : ZMod p)) := fun c => by
      calc (∑ x : S, ind (evalPolyCoeff c ((x.1.1 : ℕ) : ZMod p))) ^ d
          = ∏ _j : Fin d, ∑ x : S, ind (evalPolyCoeff c ((x.1.1 : ℕ) : ZMod p)) := by simp
        _ = ∑ f : Fin d → S, ∏ j : Fin d, ind (evalPolyCoeff c (((f j).1.1 : ℕ) : ZMod p)) :=
            Fintype.prod_sum (fun (_ : Fin d) (x : S) => ind (evalPolyCoeff c ((x.1.1 : ℕ) : ZMod p)))
    simp_rw [hpow_fn]
    exact Finset.sum_comm
  -- Evaluate each `f`-term using `sum_prod_evalPolyCoeff`:
  have hterm : ∀ f : Fin d → S,
      ∑ c : Fin d → ZMod p, ∏ j : Fin d, ind (evalPolyCoeff c (((f j).1.1 : ℕ) : ZMod p)) ≤
        if (Finset.univ.image f).card ≤ L then
          (p : ℝ) ^ d * θ ^ (Finset.univ.image f).card
        else 0 := by
    intro f
    let U : Finset S := Finset.univ.image f
    let m : ℕ := U.card
    have hm_le_d : m ≤ d := by
      calc U.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
        _ = d := by simp
    let eU : Fin m ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
    let pts : Fin m → ZMod p := fun u => (((eU u).1.1.1 : ℕ) : ZMod p)
    have hpts_inj : Function.Injective pts := fun u₁ u₂ heq => by
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (lt_trans (eU u₁).1.1.2 hp_gt),
          ZMod.val_natCast_of_lt (lt_trans (eU u₂).1.1.2 hp_gt)] at hv
      exact eU.injective (Subtype.ext (Subtype.ext (Fin.ext hv)))
    let mult (u : Fin m) : ℕ := (Finset.univ.filter (fun j : Fin d => f j = (eU u).1)).card
    have hmult_pos : ∀ u : Fin m, 1 ≤ mult u := fun u => by
      rcases Finset.mem_image.mp (eU u).2 with ⟨j, _, hj⟩
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hmult_sum : ∑ u : Fin m, mult u = d := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin d)))
        (t := U) (f := f) (fun j _ => Finset.mem_image_of_mem f (Finset.mem_univ j))
      rw [Finset.card_univ, Fintype.card_fin] at h1
      rw [h1, ← Finset.sum_attach U]
      exact Fintype.sum_equiv eU _ _ (fun _ => rfl)
    have hprod_eq : ∀ c : Fin d → ZMod p,
        ∏ j : Fin d, ind (evalPolyCoeff c (((f j).1.1 : ℕ) : ZMod p)) =
          ∏ u : Fin m, (ind (evalPolyCoeff c (pts u))) ^ (mult u) := fun c => by
      have h1 := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin d)))
        (t := U) (g := f) (fun j _ => Finset.mem_image_of_mem f (Finset.mem_univ j))
        (fun j => ind (evalPolyCoeff c (((f j).1.1 : ℕ) : ZMod p)))
      rw [← h1, ← Finset.prod_attach U]
      refine (Fintype.prod_equiv eU _ _ fun u => ?_).symm
      dsimp only [mult, pts]
      have hcongr : ∏ j ∈ Finset.univ.filter (fun j => f j = (eU u).1),
          ind (evalPolyCoeff c (((f j).1.1 : ℕ) : ZMod p)) =
          ∏ _j ∈ Finset.univ.filter (fun j => f j = (eU u).1),
            ind (evalPolyCoeff c (((eU u).1.1.1 : ℕ) : ZMod p)) :=
        Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      rw [hcongr, Finset.prod_const]
    simp_rw [hprod_eq]
    rw [sum_prod_evalPolyCoeff hm_le_d pts hpts_inj (fun u a => (ind a) ^ (mult u))]
    by_cases hall2 : ∀ u : Fin m, 2 ≤ mult u
    · have hm_le_L : m ≤ L := by
        have h2m : 2 * m ≤ d := by
          calc 2 * m = ∑ _u : Fin m, 2 := by simp [mul_comm]
            _ ≤ ∑ u : Fin m, mult u := Finset.sum_le_sum fun u _ => hall2 u
            _ = d := hmult_sum
        dsimp only [d] at h2m; omega
      have hcard_le_L : (Finset.univ.image f).card ≤ L := hm_le_L
      simp only [hcard_le_L, ↓reduceIte]
      calc (p : ℝ) ^ (d - m) * ∏ u : Fin m, ∑ a : ZMod p, (ind a) ^ mult u
          ≤ |(p : ℝ) ^ (d - m) * ∏ u : Fin m, ∑ a : ZMod p, (ind a) ^ mult u| := le_abs_self _
        _ = (p : ℝ) ^ (d - m) * ∏ u : Fin m, |∑ a : ZMod p, (ind a) ^ mult u| := by
            rw [abs_mul, abs_of_nonneg (by positivity), Finset.abs_prod]
        _ ≤ (p : ℝ) ^ (d - m) * ∏ _u : Fin m, ((p : ℝ) * θ) :=
            mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
              (fun u _ => hind_pow_le (mult u) (hall2 u))) (by positivity)
        _ = (p : ℝ) ^ (d - m) * ((p : ℝ) * θ) ^ m := by simp
        _ = ((p : ℝ) ^ (d - m) * (p : ℝ) ^ m) * θ ^ m := by rw [mul_pow]; ring
        _ = (p : ℝ) ^ d * θ ^ m := by rw [← pow_add, Nat.sub_add_cancel hm_le_d]
    · push Not at hall2
      obtain ⟨u₀, hu₀⟩ := hall2
      have hmult1 : mult u₀ = 1 := by have := hmult_pos u₀; omega
      have hzero : ∏ u : Fin m, ∑ a : ZMod p, (ind a) ^ mult u = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ u₀) (by simp [hmult1, hind_sum])
      rw [hzero, mul_zero]
      split_ifs <;> positivity
  -- Sum the upper bound over all `f : Fin d → S`, grouped by `U = image f`:
  have hsum_le : ∑ f : Fin d → S, ∑ c : Fin d → ZMod p,
      ∏ j : Fin d, ind (evalPolyCoeff c (((f j).1.1 : ℕ) : ZMod p)) ≤
      (p : ℝ) ^ d * ∑ m ∈ Finset.Icc 1 L, (S.card.choose m : ℝ) * (m : ℝ) ^ d * θ ^ m := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d → S))) fun f _ => hterm f
    refine le_trans h1 ?_
    have hgroup : ∑ f : Fin d → S,
        (if (Finset.univ.image f).card ≤ L then (p : ℝ) ^ d * θ ^ (Finset.univ.image f).card else 0) =
        ∑ U ∈ (Finset.univ : Finset S).powerset,
          ∑ f ∈ Finset.univ.filter (fun f : Fin d → S => Finset.univ.image f = U),
            (if U.card ≤ L then (p : ℝ) ^ d * θ ^ U.card else 0) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin d → S)))
        (t := (Finset.univ : Finset S).powerset)
        (g := fun f => Finset.univ.image f)
        (fun f _ => Finset.mem_powerset.mpr (Finset.subset_univ _))]
      refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun f hf => ?_
      rw [(Finset.mem_filter.mp hf).2]
    rw [hgroup]
    have hfiber_card : ∀ U : Finset S,
        (Finset.univ.filter (fun f : Fin d → S => Finset.univ.image f = U)).card ≤ U.card ^ d := fun U => by
      have hsub : Finset.univ.filter (fun f : Fin d → S => Finset.univ.image f = U) ⊆
          Finset.univ.filter (fun f : Fin d → S => ∀ j : Fin d, f j ∈ U) := by
        intro f hf
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
        rw [← (Finset.mem_filter.mp hf).2]
        exact Finset.mem_image_of_mem f (Finset.mem_univ j)
      have hcard_all : (Finset.univ.filter (fun f : Fin d → S => ∀ j : Fin d, f j ∈ U)).card =
          U.card ^ d := by
        have hbij : (Finset.univ.filter (fun f : Fin d → S => ∀ j : Fin d, f j ∈ U)).card =
            Fintype.card (Fin d → U) := by
          refine Finset.card_bij (fun f hf j => ⟨f j, (Finset.mem_filter.mp hf).2 j⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro f₁ _ f₂ _ heq; funext j; exact congrArg Subtype.val (congrFun heq j)
          · intro g _
            exact ⟨fun j => (g j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (g j).2⟩, rfl⟩
        rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      exact hcard_all ▸ Finset.card_le_card hsub
    have hU_empty : ∀ f : Fin d → S, Finset.univ.image f ≠ ∅ := fun f hemp => by
      have h0 : f ⟨0, by dsimp only [d]; omega⟩ ∈ Finset.univ.image f :=
        Finset.mem_image_of_mem f (Finset.mem_univ _)
      rw [hemp] at h0; exact Finset.notMem_empty _ h0
    have hU_le : ∑ U ∈ (Finset.univ : Finset S).powerset,
        ∑ _f ∈ Finset.univ.filter (fun f : Fin d → S => Finset.univ.image f = U),
          (if U.card ≤ L then (p : ℝ) ^ d * θ ^ U.card else 0) ≤
        ∑ U ∈ (Finset.univ : Finset S).powerset.filter (fun U => 1 ≤ U.card ∧ U.card ≤ L),
          (p : ℝ) ^ d * (U.card : ℝ) ^ d * θ ^ U.card := by
      have hsplit : ∑ U ∈ (Finset.univ : Finset S).powerset,
          ∑ _f ∈ Finset.univ.filter (fun f : Fin d → S => Finset.univ.image f = U),
            (if U.card ≤ L then (p : ℝ) ^ d * θ ^ U.card else 0) =
          ∑ U ∈ (Finset.univ : Finset S).powerset.filter (fun U => 1 ≤ U.card ∧ U.card ≤ L),
            ((Finset.univ.filter (fun f : Fin d → S => Finset.univ.image f = U)).card : ℝ) *
              ((p : ℝ) ^ d * θ ^ U.card) := by
        rw [← Finset.sum_subset (Finset.filter_subset
            (fun U : Finset S => 1 ≤ U.card ∧ U.card ≤ L) (Finset.univ : Finset S).powerset)]
        · refine Finset.sum_congr rfl fun U hU => ?_
          have hleL := (Finset.mem_filter.mp hU).2.2
          simp [hleL]
        · intro U _ hnot
          by_cases hleL : U.card ≤ L
          · have h0 : U.card = 0 := by
              simp only [Finset.mem_filter, not_and] at hnot
              have := hnot (Finset.mem_powerset.mpr (Finset.subset_univ _))
              omega
            have hemp : U = ∅ := Finset.card_eq_zero.mp h0
            subst hemp
            have hfilt : Finset.univ.filter (fun f : Fin d → S => Finset.univ.image f = ∅) = ∅ := by
              ext f
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              exact hU_empty f
            rw [hfilt, Finset.sum_empty]
          · simp [hleL]
      rw [hsplit]
      refine Finset.sum_le_sum fun U _ => ?_
      have hc : ((Finset.univ.filter (fun f : Fin d → S => Finset.univ.image f = U)).card : ℝ) ≤
          (U.card : ℝ) ^ d := by exact_mod_cast hfiber_card U
      calc _ ≤ (U.card : ℝ) ^ d * ((p : ℝ) ^ d * θ ^ U.card) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (p : ℝ) ^ d * (U.card : ℝ) ^ d * θ ^ U.card := by ring
    refine le_trans hU_le ?_
    rw [Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset S).powerset.filter (fun U => 1 ≤ U.card ∧ U.card ≤ L))
      (t := Finset.Icc 1 L) (g := Finset.card)
      (fun U hU => Finset.mem_Icc.mpr (Finset.mem_filter.mp hU).2)]
    refine le_of_eq (Finset.sum_congr rfl fun m hm => ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmL : m ≤ L := (Finset.mem_Icc.mp hm).2
    have hpow_card : (((Finset.univ : Finset S).powerset.filter
        (fun U => 1 ≤ U.card ∧ U.card ≤ L)).filter (fun U => U.card = m)).card =
        S.card.choose m := by
      have heq : ((Finset.univ : Finset S).powerset.filter
          (fun U => 1 ≤ U.card ∧ U.card ≤ L)).filter (fun U => U.card = m) =
          (Finset.univ : Finset S).powersetCard m := by
        ext U; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨⟨hm1, hmL⟩, rfl⟩
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
    have hcongr : ∑ U ∈ ((Finset.univ : Finset S).powerset.filter
          (fun U => 1 ≤ U.card ∧ U.card ≤ L)).filter (fun U => U.card = m),
        (p : ℝ) ^ d * (U.card : ℝ) ^ d * θ ^ U.card =
        ∑ _U ∈ ((Finset.univ : Finset S).powerset.filter
          (fun U => 1 ≤ U.card ∧ U.card ≤ L)).filter (fun U => U.card = m),
        (p : ℝ) ^ d * (m : ℝ) ^ d * θ ^ m :=
      Finset.sum_congr rfl fun U hU => by rw [(Finset.mem_filter.mp hU).2]
    rw [hcongr, Finset.sum_const, hpow_card, nsmul_eq_mul]
    ring
  -- Bound each `m ∈ [1, L]` term divided by `ν ^ d`:
  have hterm_div : ∀ m ∈ Finset.Icc 1 L,
      (S.card.choose m : ℝ) * (m : ℝ) ^ d * θ ^ m ≤ ν ^ d * (1 / 8 : ℝ) ^ L := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmL : m ≤ L := (Finset.mem_Icc.mp hm).2
    have hm_le_dm : m ≤ d - m := by dsimp only [d]; omega
    have hL_le_dm : L ≤ d - m := by dsimp only [d]; omega
    have hchoose := choose_le_pow_div_factorial S.card m
    have hexp_m := pow_div_factorial_le_exp m
    have hexp1_gt1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp_pow : Real.exp (m : ℝ) ≤ (Real.exp 1) ^ (d - m) := by
      have h1 : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
      rw [h1]
      exact pow_le_pow_right₀ hexp1_gt1 hm_le_dm
    have hratio : Real.exp 1 * (m : ℝ) / ν ≤ 1 / 8 := by
      have hm_le_L' : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast hmL
      have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [div_le_iff₀ hν_pos]
      nlinarith
    have hpow_le : (Real.exp 1 * (m : ℝ) / ν) ^ (d - m) ≤ (1 / 8 : ℝ) ^ L := by
      calc (Real.exp 1 * (m : ℝ) / ν) ^ (d - m)
          ≤ (1 / 8 : ℝ) ^ (d - m) := pow_le_pow_left₀ (by positivity) hratio (d - m)
        _ ≤ (1 / 8 : ℝ) ^ L := pow_le_pow_of_le_one (by norm_num) (by norm_num) hL_le_dm
    have hdiv_le : ((S.card.choose m : ℝ) * (m : ℝ) ^ d * θ ^ m) / ν ^ d ≤ (1 / 8 : ℝ) ^ L := by
      have hmd : (m : ℝ) ^ d = (m : ℝ) ^ m * (m : ℝ) ^ (d - m) := by
        rw [← pow_add, Nat.add_sub_cancel' (by dsimp only [d]; omega)]
      have hνd : ν ^ d = ν ^ m * ν ^ (d - m) := by
        rw [← pow_add, Nat.add_sub_cancel' (by dsimp only [d]; omega)]
      have hνm : (S.card : ℝ) ^ m * θ ^ m = ν ^ m := (mul_pow (S.card : ℝ) θ m).symm
      calc ((S.card.choose m : ℝ) * (m : ℝ) ^ d * θ ^ m) / ν ^ d
          ≤ (((S.card : ℝ) ^ m / (m.factorial : ℝ)) * (m : ℝ) ^ d * θ ^ m) / ν ^ d := by
            gcongr
        _ = (((S.card : ℝ) ^ m * θ ^ m) * ((m : ℝ) ^ m / (m.factorial : ℝ)) * (m : ℝ) ^ (d - m)) /
              (ν ^ m * ν ^ (d - m)) := by rw [hmd, hνd]; ring
        _ = ((m : ℝ) ^ m / (m.factorial : ℝ)) * ((m : ℝ) ^ (d - m) / ν ^ (d - m)) := by
            rw [hνm]
            have hνm_ne : ν ^ m ≠ 0 := by positivity
            rw [mul_assoc, mul_div_mul_left _ _ hνm_ne]; ring
        _ = ((m : ℝ) ^ m / (m.factorial : ℝ)) * ((m : ℝ) / ν) ^ (d - m) := by rw [div_pow]
        _ ≤ (Real.exp 1) ^ (d - m) * ((m : ℝ) / ν) ^ (d - m) :=
            mul_le_mul_of_nonneg_right (le_trans hexp_m hexp_pow) (by positivity)
        _ = (Real.exp 1 * (m : ℝ) / ν) ^ (d - m) := by rw [← mul_pow]; congr 1; ring
        _ ≤ (1 / 8 : ℝ) ^ L := hpow_le
    linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < ν ^ d)).mp hdiv_le]
  -- Combine Markov + sum bound + `L * (1/8)^L ≤ (1/4)^L = 1 / 2^(2L)`:
  have hsum_all : ∑ m ∈ Finset.Icc 1 L, (S.card.choose m : ℝ) * (m : ℝ) ^ d * θ ^ m ≤
      ν ^ d / (2 : ℝ) ^ (2 * L) := by
    have hL_le_2L : (L : ℝ) ≤ (2 : ℝ) ^ L := by
      exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := L))
    calc ∑ m ∈ Finset.Icc 1 L, (S.card.choose m : ℝ) * (m : ℝ) ^ d * θ ^ m
        ≤ ∑ _m ∈ Finset.Icc 1 L, ν ^ d * (1 / 8 : ℝ) ^ L := Finset.sum_le_sum hterm_div
      _ = (L : ℝ) * (ν ^ d * (1 / 8 : ℝ) ^ L) := by simp
      _ ≤ (2 : ℝ) ^ L * (ν ^ d * (1 / 8 : ℝ) ^ L) := by gcongr
      _ = ν ^ d * ((2 : ℝ) * (1 / 8 : ℝ)) ^ L := by rw [mul_pow (2 : ℝ) (1 / 8 : ℝ) L]; ring
      _ = ν ^ d / (2 : ℝ) ^ (2 * L) := by
          have h4 : ((2 : ℝ) * (1 / 8 : ℝ)) ^ L = 1 / (2 : ℝ) ^ (2 * L) := by
            rw [show (2 : ℝ) * (1 / 8 : ℝ) = 1 / (2 : ℝ) ^ 2 by norm_num, div_pow, one_pow, ← pow_mul]
          rw [h4]; ring
  have hfinal : (Bad.card : ℝ) * ν ^ d ≤ ((p : ℝ) ^ d / (2 : ℝ) ^ (2 * L)) * ν ^ d := by
    calc (Bad.card : ℝ) * ν ^ d
        ≤ ∑ c : Fin d → ZMod p, (∑ x : S, ind (evalPolyCoeff c ((x.1.1 : ℕ) : ZMod p))) ^ d := hmarkov
      _ = ∑ f : Fin d → S, ∑ c : Fin d → ZMod p,
            ∏ j : Fin d, ind (evalPolyCoeff c (((f j).1.1 : ℕ) : ZMod p)) := hexpand
      _ ≤ (p : ℝ) ^ d * ∑ m ∈ Finset.Icc 1 L, (S.card.choose m : ℝ) * (m : ℝ) ^ d * θ ^ m := hsum_le
      _ ≤ (p : ℝ) ^ d * (ν ^ d / (2 : ℝ) ^ (2 * L)) :=
            mul_le_mul_of_nonneg_left hsum_all (by positivity)
      _ = ((p : ℝ) ^ d / (2 : ℝ) ^ (2 * L)) * ν ^ d := by ring
  exact le_of_mul_le_mul_right hfinal (by positivity)

/-! ## 3. Probabilistic existence of a good polynomial family `{P_z}_{z < 8K}` -/

/-- For `L ≥ 2` and `500 * L < K ≤ 2^L`, there exist `8 * K` polynomials of degree `< 2 * L`
over a prime `2^L < p ≤ 2^(L+1)` and a threshold `w ≤ p` defining a sparse assignment graph
with left degree `≤ 1000 * L` and `(⌈K/2⌉ → 4K)` expansion. -/
lemma exists_good_poly_family {L K p w : ℕ} [Fact p.Prime] (hL : 2 ≤ L)
    (hK_big : 500 * L < K) (hK_le : K ≤ 2 ^ L) (hp_gt : 2 ^ L < p)
    (hw_eq : w = (50 * L * p + K - 1) / K) :
    w ≤ p ∧
    ∃ G : Fin (8 * K) → (Fin (2 * L) → ZMod p),
      (∀ x : Fin (2 ^ L),
        (Finset.univ.filter (fun z : Fin (8 * K) =>
          (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val < w)).card ≤ 1000 * L) ∧
      (∀ S : Finset (Fin (2 ^ L)), 2 * S.card ≥ K →
        (Finset.univ.filter (fun z : Fin (8 * K) =>
          ∃ x ∈ S, (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val < w)).card ≥ 4 * K) := by
  classical
  have hp_pos_nat : 0 < p := (Fact.out : p.Prime).pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos_nat
  have hK_pos : 0 < K := by omega
  have hw_le : w ≤ p := by
    rw [hw_eq]
    refine Nat.div_le_of_le_mul ?_
    have hKp : K < p := lt_of_le_of_lt hK_le hp_gt
    have h1 : (50 * L + 1) * p ≤ K * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (50 * L + 1) * p = 50 * L * p + p := by ring
    omega
  refine ⟨hw_le, ?_⟩
  let d : ℕ := 2 * L
  let M : ℕ := 8 * K
  let T : ℕ := (K + 1) / 2
  let θ : ℝ := (w : ℝ) / (p : ℝ)
  have hθ_lo : (50 : ℝ) * (L : ℝ) / (K : ℝ) ≤ θ := by
    have h1 : 50 * L * p ≤ w * K := by
      have hdiv := Nat.div_add_mod (50 * L * p + K - 1) K
      have hmod := Nat.mod_lt (50 * L * p + K - 1) hK_pos
      rw [← hw_eq, Nat.mul_comm K w] at hdiv; omega
    have h1r : (50 : ℝ) * (L : ℝ) * (p : ℝ) ≤ (w : ℝ) * (K : ℝ) := by exact_mod_cast h1
    dsimp only [θ]
    rw [div_le_div_iff₀ (by positivity) hp_pos]; linarith
  have hθ_hi : θ ≤ (51 : ℝ) * (L : ℝ) / (K : ℝ) := by
    have h1 : w * K ≤ 50 * L * p + K := by
      have hmul := Nat.mul_div_le (50 * L * p + K - 1) K
      rw [← hw_eq, Nat.mul_comm] at hmul; omega
    have hKp : K < p := lt_of_le_of_lt hK_le hp_gt
    have h2 : w * K ≤ 51 * L * p := by nlinarith
    have h2r : (w : ℝ) * (K : ℝ) ≤ (51 : ℝ) * (L : ℝ) * (p : ℝ) := by exact_mod_cast h2
    dsimp only [θ]
    rw [div_le_div_iff₀ hp_pos (by positivity)]; linarith
  let Ω := Fin M → (Fin d → ZMod p)
  have hcard_Ω : (Fintype.card Ω : ℝ) = ((p : ℝ) ^ d) ^ M := by
    simp [Ω, ZMod.card]
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by rw [hcard_Ω]; positivity
  -- Bad set 1: left degree > 1000 * L for some `x : Fin (2 ^ L)`.
  let BadDeg : Finset Ω := Finset.univ.filter (fun G : Ω =>
    ∃ x : Fin (2 ^ L),
      1000 * L < (Finset.univ.filter (fun z : Fin M =>
        (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val < w)).card)
  have hBadDeg_le : (BadDeg.card : ℝ) < (Fintype.card Ω : ℝ) / 4 := by
    have hsub : BadDeg ⊆ (Finset.univ : Finset (Fin (2 ^ L))).biUnion (fun x =>
        Finset.univ.filter (fun G : Ω =>
          1000 * L < (Finset.univ.filter (fun z : Fin M =>
            (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val < w)).card)) := by
      intro G hG
      rcases (Finset.mem_filter.mp hG).2 with ⟨x, hx⟩
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    have heach_x : ∀ x : Fin (2 ^ L),
        ((Finset.univ.filter (fun G : Ω =>
          1000 * L < (Finset.univ.filter (fun z : Fin M =>
            (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val < w)).card)).card : ℝ) ≤
          (Fintype.card Ω : ℝ) / (2 : ℝ) ^ (184 * L) := fun x => by
      let Bx := Finset.univ.filter (fun G : Ω =>
        1000 * L < (Finset.univ.filter (fun z : Fin M =>
          (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val < w)).card)
      have hmgf : (Bx.card : ℝ) * (2 : ℝ) ^ (1000 * L) ≤
          ∑ G : Ω, ∏ z : Fin M,
            (if (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val < w then (2 : ℝ) else 1) := by
        calc (Bx.card : ℝ) * (2 : ℝ) ^ (1000 * L)
            = ∑ _G ∈ Bx, (2 : ℝ) ^ (1000 * L) := by simp
          _ ≤ ∑ G ∈ Bx, ∏ z : Fin M,
                (if (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val < w then (2 : ℝ) else 1) := by
              refine Finset.sum_le_sum fun G hG => ?_
              have hdeg := (Finset.mem_filter.mp hG).2
              rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
              exact pow_le_pow_right₀ (by norm_num) (le_of_lt hdeg)
          _ ≤ ∑ G : Ω, ∏ z : Fin M,
                (if (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val < w then (2 : ℝ) else 1) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num
      have hprod_eq : ∑ G : Ω, ∏ z : Fin M,
            (if (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val < w then (2 : ℝ) else 1) =
          ((p : ℝ) ^ d * (1 + θ)) ^ M := by
        rw [← Fintype.prod_sum (fun (_ : Fin M) (c : Fin d → ZMod p) =>
          if (evalPolyCoeff c ((x.1 : ℕ) : ZMod p)).val < w then (2 : ℝ) else 1)]
        have h1 : ∑ c : Fin d → ZMod p,
            (if (evalPolyCoeff c ((x.1 : ℕ) : ZMod p)).val < w then (2 : ℝ) else 1) =
            (p : ℝ) ^ d * (1 + θ) := by
          have hsp := sum_prod_evalPolyCoeff (d := d) (m := 1) (by dsimp only [d]; omega)
            (fun _ => ((x.1 : ℕ) : ZMod p)) (fun a b _ => Subsingleton.elim a b)
            (fun _ a => if a.val < w then (2 : ℝ) else 1)
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at hsp
          rw [hsp]
          have hsum_a : ∑ a : ZMod p, (if a.val < w then (2 : ℝ) else 1) = (p : ℝ) * (1 + θ) := by
            have hsplit : ∀ a : ZMod p, (if a.val < w then (2 : ℝ) else 1) =
                1 + (if a.val < w then (1 : ℝ) else 0) := fun a => by split_ifs <;> ring
            simp_rw [hsplit]
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_boole, Finset.card_univ,
              ZMod.card, nsmul_eq_mul, mul_one, card_zmod_val_lt hw_le]
            dsimp only [θ]
            rw [mul_add, mul_one, mul_div_cancel₀ _ hp_pos.ne']
          rw [hsum_a]
          have hd1 : (p : ℝ) ^ (d - 1) * (p : ℝ) = (p : ℝ) ^ d := by
            rw [← pow_succ, Nat.sub_add_cancel (by dsimp only [d]; omega)]
          calc (p : ℝ) ^ (d - 1) * ((p : ℝ) * (1 + θ)) = ((p : ℝ) ^ (d - 1) * (p : ℝ)) * (1 + θ) := by ring
            _ = (p : ℝ) ^ d * (1 + θ) := by rw [hd1]
        simp [h1]
      have h1θ_le : (1 + θ) ^ M ≤ (2 : ℝ) ^ (816 * L) := by
        have hMθ : (M : ℝ) * θ ≤ 408 * (L : ℝ) := by
          have h1 : (M : ℝ) = 8 * (K : ℝ) := by dsimp only [M]; push_cast; ring
          rw [h1]
          have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
          calc 8 * (K : ℝ) * θ ≤ 8 * (K : ℝ) * ((51 : ℝ) * (L : ℝ) / (K : ℝ)) :=
                mul_le_mul_of_nonneg_left hθ_hi (by positivity)
            _ = 408 * (L : ℝ) := by field_simp; ring
        have hexp_le : Real.exp (408 * (L : ℝ)) ≤ (2 : ℝ) ^ (816 * L) := by
          have he4 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
          calc Real.exp (408 * (L : ℝ)) = Real.exp ((408 * L : ℕ) * (1 : ℝ)) := by push_cast; ring_nf
            _ = (Real.exp 1) ^ (408 * L) := Real.exp_nat_mul 1 (408 * L)
            _ ≤ ((2 : ℝ) ^ 2) ^ (408 * L) := pow_le_pow_left₀ (by positivity) he4 _
            _ = (2 : ℝ) ^ (816 * L) := by rw [← pow_mul]; congr 1; ring
        calc (1 + θ) ^ M ≤ (Real.exp θ) ^ M :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp θ]) M
          _ = Real.exp ((M : ℝ) * θ) := (Real.exp_nat_mul θ M).symm
          _ ≤ Real.exp (408 * (L : ℝ)) := Real.exp_le_exp.mpr hMθ
          _ ≤ (2 : ℝ) ^ (816 * L) := hexp_le
      have hdiv : (Bx.card : ℝ) * (2 : ℝ) ^ (1000 * L) ≤
          (Fintype.card Ω : ℝ) * (2 : ℝ) ^ (816 * L) := by
        calc (Bx.card : ℝ) * (2 : ℝ) ^ (1000 * L)
            ≤ ((p : ℝ) ^ d * (1 + θ)) ^ M := hprod_eq ▸ hmgf
          _ = ((p : ℝ) ^ d) ^ M * (1 + θ) ^ M := mul_pow _ _ _
          _ = (Fintype.card Ω : ℝ) * (1 + θ) ^ M := by rw [hcard_Ω]
          _ ≤ (Fintype.card Ω : ℝ) * (2 : ℝ) ^ (816 * L) :=
              mul_le_mul_of_nonneg_left h1θ_le (by positivity)
      rw [le_div_iff₀ (by positivity)]
      have hpow_split : (2 : ℝ) ^ (1000 * L) = (2 : ℝ) ^ (184 * L) * (2 : ℝ) ^ (816 * L) := by
        rw [← pow_add]; congr 1; omega
      have h2_816 : (0 : ℝ) < (2 : ℝ) ^ (816 * L) := by positivity
      nlinarith
    calc (BadDeg.card : ℝ)
        ≤ (((Finset.univ : Finset (Fin (2 ^ L))).biUnion _).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ x : Fin (2 ^ L), ((Finset.univ.filter (fun G : Ω =>
            1000 * L < (Finset.univ.filter (fun z : Fin M =>
              (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val < w)).card)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _x : Fin (2 ^ L), (Fintype.card Ω : ℝ) / (2 : ℝ) ^ (184 * L) :=
          Finset.sum_le_sum fun x _ => heach_x x
      _ = (2 : ℝ) ^ L * ((Fintype.card Ω : ℝ) / (2 : ℝ) ^ (184 * L)) := by simp
      _ < (Fintype.card Ω : ℝ) / 4 := by
          have hpow : (4 : ℝ) * (2 : ℝ) ^ L < (2 : ℝ) ^ (184 * L) := by
            have h1 : (4 : ℝ) * (2 : ℝ) ^ L = (2 : ℝ) ^ (L + 2) := by
              rw [pow_add]; norm_num; ring
            rw [h1]
            exact pow_lt_pow_right₀ (by norm_num) (by omega)
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  -- Bad set 2: some `T`-subset `S` has `< 4 * K` neighbors (so `N(S) ⊆ B` for some `4 * K`-set `B`).
  let PBadExp (G : Ω) : Prop :=
    ∃ S ∈ (Finset.univ : Finset (Fin (2 ^ L))).powersetCard T,
      ∃ B ∈ (Finset.univ : Finset (Fin M)).powersetCard (4 * K),
        ∀ z ∈ Bᶜ, ∀ x ∈ S, w ≤ (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val
  let BadExp : Finset Ω := Finset.univ.filter PBadExp
  have hBadExp_le : (BadExp.card : ℝ) < (Fintype.card Ω : ℝ) / 4 := by
    let Pairs := (Finset.univ : Finset (Fin (2 ^ L))).powersetCard T ×ˢ
      (Finset.univ : Finset (Fin M)).powersetCard (4 * K)
    have hsub : BadExp ⊆ Pairs.biUnion (fun SB =>
        Finset.univ.filter (fun G : Ω =>
          ∀ z ∈ SB.2ᶜ, ∀ x ∈ SB.1, w ≤ (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val)) := by
      intro G hG
      rcases (Finset.mem_filter.mp hG).2 with ⟨S, hS, B, hB, hall⟩
      exact Finset.mem_biUnion.mpr ⟨(S, B), Finset.mem_product.mpr ⟨hS, hB⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩
    have heach_SB : ∀ SB ∈ Pairs,
        ((Finset.univ.filter (fun G : Ω =>
          ∀ z ∈ SB.2ᶜ, ∀ x ∈ SB.1, w ≤ (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val)).card : ℝ) ≤
          (Fintype.card Ω : ℝ) / (2 : ℝ) ^ (8 * L * K) := by
      intro ⟨S, B⟩ hSB
      have hScard : S.card = T := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hSB).1).2
      have hBcard : B.card = 4 * K := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hSB).2).2
      have hBc_card : Bᶜ.card = 4 * K := by
        rw [Finset.card_compl, Fintype.card_fin, hBcard]; dsimp only [M]; omega
      have hν_ge : 25 * (L : ℝ) ≤ (S.card : ℝ) * θ := by
        rw [hScard]
        have h2T : (K : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast (show K ≤ 2 * T by dsimp only [T]; omega)
        have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
        calc 25 * (L : ℝ) = (K : ℝ) / 2 * ((50 : ℝ) * (L : ℝ) / (K : ℝ)) := by field_simp; ring
          _ ≤ (T : ℝ) * θ := mul_le_mul (by linarith) hθ_lo (by positivity) (by positivity)
      have hsingle := card_poly_zero_hits_le hL hp_gt hw_le S hν_ge
      let GoodC := Finset.univ.filter (fun c : Fin d → ZMod p =>
        ∀ x ∈ S, w ≤ (evalPolyCoeff c ((x.1 : ℕ) : ZMod p)).val)
      have hcount_eq : ((Finset.univ.filter (fun G : Ω =>
            ∀ z ∈ Bᶜ, ∀ x ∈ S, w ≤ (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val)).card : ℝ) =
          (GoodC.card : ℝ) ^ (4 * K) * ((p : ℝ) ^ d) ^ (4 * K) := by
        have hsum_ind : ((Finset.univ.filter (fun G : Ω =>
              ∀ z ∈ Bᶜ, ∀ x ∈ S, w ≤ (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val)).card : ℝ) =
            ∑ G : Ω, ∏ z : Fin M, (if z ∈ Bᶜ then (if G z ∈ GoodC then (1 : ℝ) else 0) else 1) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun G _ => ?_
          split_ifs with hG
          · rw [Nat.cast_one]
            symm
            refine Finset.prod_eq_one fun z _ => ?_
            by_cases hz : z ∈ Bᶜ
            · have hc : G z ∈ GoodC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG z hz⟩
              simp [hz, hc]
            · simp [hz]
          · rw [Nat.cast_zero]
            push Not at hG
            rcases hG with ⟨z₀, hz₀, x₀, hx₀, hlt⟩
            symm
            refine Finset.prod_eq_zero (Finset.mem_univ z₀) ?_
            have hnot : G z₀ ∉ GoodC := fun h =>
              not_lt_of_ge ((Finset.mem_filter.mp h).2 x₀ hx₀) hlt
            simp [hz₀, hnot]
        rw [hsum_ind, ← Fintype.prod_sum (fun (z : Fin M) (c : Fin d → ZMod p) =>
          if z ∈ Bᶜ then (if c ∈ GoodC then (1 : ℝ) else 0) else 1)]
        have hfactor : ∀ z : Fin M,
            ∑ c : Fin d → ZMod p, (if z ∈ Bᶜ then (if c ∈ GoodC then (1 : ℝ) else 0) else 1) =
              if z ∈ Bᶜ then (GoodC.card : ℝ) else (p : ℝ) ^ d := fun z => by
          by_cases hz : z ∈ Bᶜ
          · simp [hz]
          · simp [hz, ZMod.card]
        simp_rw [hfactor, Finset.prod_ite, Finset.prod_const]
        have hf1 : (Finset.univ.filter (fun z : Fin M => z ∈ Bᶜ)).card = 4 * K := by
          rw [show Finset.univ.filter (fun z : Fin M => z ∈ Bᶜ) = Bᶜ by ext z; simp, hBc_card]
        have hf2 : (Finset.univ.filter (fun z : Fin M => z ∉ Bᶜ)).card = 4 * K := by
          have : Finset.univ.filter (fun z : Fin M => z ∉ Bᶜ) = B := by ext z; simp
          rw [this, hBcard]
        rw [hf1, hf2]
      rw [hcount_eq]
      have hnum : ((p : ℝ) ^ d) ^ (4 * K) * ((p : ℝ) ^ d) ^ (4 * K) = (Fintype.card Ω : ℝ) := by
        rw [hcard_Ω, ← pow_add]; congr 1; dsimp only [M]; omega
      have hden : ((2 : ℝ) ^ (2 * L)) ^ (4 * K) = (2 : ℝ) ^ (8 * L * K) := by
        rw [← pow_mul]; congr 1; ring
      calc (GoodC.card : ℝ) ^ (4 * K) * ((p : ℝ) ^ d) ^ (4 * K)
          ≤ ((p : ℝ) ^ d / (2 : ℝ) ^ (2 * L)) ^ (4 * K) * ((p : ℝ) ^ d) ^ (4 * K) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsingle _) (by positivity)
        _ = (((p : ℝ) ^ d) ^ (4 * K) * ((p : ℝ) ^ d) ^ (4 * K)) / ((2 : ℝ) ^ (2 * L)) ^ (4 * K) := by
            rw [div_pow]; ring
        _ = (Fintype.card Ω : ℝ) / (2 : ℝ) ^ (8 * L * K) := by rw [hnum, hden]
    have hPairs_le : (Pairs.card : ℝ) ≤ (2 : ℝ) ^ ((L + 8) * K) := by
      have hS_cnt : ((Finset.univ : Finset (Fin (2 ^ L))).powersetCard T).card ≤ 2 ^ (L * K) := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        have hch : (2 ^ L).choose T ≤ (2 ^ L) ^ T := by
          have h1 : (2 ^ L).choose T ≤ (2 ^ L).choose T * T.factorial :=
            Nat.le_mul_of_pos_right _ (Nat.factorial_pos T)
          rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose] at h1
          exact le_trans h1 (Nat.descFactorial_le_pow (2 ^ L) T)
        calc (2 ^ L).choose T ≤ (2 ^ L) ^ T := hch
          _ = 2 ^ (L * T) := (pow_mul 2 L T).symm
          _ ≤ 2 ^ (L * K) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left L (by dsimp only [T]; omega))
      have hB_cnt : ((Finset.univ : Finset (Fin M)).powersetCard (4 * K)).card ≤ 2 ^ (8 * K) := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact le_trans (Nat.choose_le_two_pow M (4 * K)) le_rfl
      have hmul : Pairs.card ≤ 2 ^ ((L + 8) * K) := by
        rw [Finset.card_product]
        calc _ ≤ 2 ^ (L * K) * 2 ^ (8 * K) := Nat.mul_le_mul hS_cnt hB_cnt
          _ = 2 ^ (L * K + 8 * K) := (pow_add 2 _ _).symm
          _ = 2 ^ ((L + 8) * K) := by congr 1; ring
      exact_mod_cast hmul
    calc (BadExp.card : ℝ)
        ≤ ((Pairs.biUnion _).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ SB ∈ Pairs, ((Finset.univ.filter (fun G : Ω =>
            ∀ z ∈ SB.2ᶜ, ∀ x ∈ SB.1, w ≤ (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _SB ∈ Pairs, (Fintype.card Ω : ℝ) / (2 : ℝ) ^ (8 * L * K) :=
          Finset.sum_le_sum heach_SB
      _ = (Pairs.card : ℝ) * ((Fintype.card Ω : ℝ) / (2 : ℝ) ^ (8 * L * K)) := by simp
      _ ≤ (2 : ℝ) ^ ((L + 8) * K) * ((Fintype.card Ω : ℝ) / (2 : ℝ) ^ (8 * L * K)) :=
          mul_le_mul_of_nonneg_right hPairs_le (by positivity)
      _ < (Fintype.card Ω : ℝ) / 4 := by
          have hpow : (4 : ℝ) * (2 : ℝ) ^ ((L + 8) * K) < (2 : ℝ) ^ (8 * L * K) := by
            have h1 : (4 : ℝ) * (2 : ℝ) ^ ((L + 8) * K) = (2 : ℝ) ^ ((L + 8) * K + 2) := by
              rw [pow_add]; norm_num; ring
            rw [h1]
            have hexp : (L + 8) * K + 2 < 8 * L * K := by nlinarith
            exact pow_lt_pow_right₀ (by norm_num) hexp
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  -- Extract a good `G ∉ BadDeg ∪ BadExp`!
  have hlt_univ : (BadDeg ∪ BadExp).card < Fintype.card Ω := by
    have hu : ((BadDeg ∪ BadExp).card : ℝ) ≤ (BadDeg.card : ℝ) + (BadExp.card : ℝ) := by
      exact_mod_cast Finset.card_union_le BadDeg BadExp
    have hlt : ((BadDeg ∪ BadExp).card : ℝ) < (Fintype.card Ω : ℝ) := by linarith
    exact_mod_cast hlt
  have hne : ((Finset.univ : Finset Ω) \ (BadDeg ∪ BadExp)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_univ] at hle; omega
  obtain ⟨G, hG⟩ := hne
  have hnot := (Finset.mem_sdiff.mp hG).2
  rw [Finset.mem_union, not_or] at hnot
  refine ⟨G, ?_, ?_⟩
  · intro x
    by_contra hgt
    push Not at hgt
    exact hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hgt⟩)
  · intro S hS
    have hT_le : T ≤ S.card := by dsimp only [T]; omega
    obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq hT_le
    by_contra hlt4K
    push Not at hlt4K
    let Nbrs := Finset.univ.filter (fun z : Fin M =>
      ∃ x ∈ S', (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val < w)
    have hNbrs_lt : Nbrs.card < 4 * K := by
      refine lt_of_le_of_lt (Finset.card_le_card ?_) hlt4K
      intro z hz
      rcases (Finset.mem_filter.mp hz).2 with ⟨x, hx, hval⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hS'_sub hx, hval⟩
    -- Extend `Nbrs` to a `4 * K`-element superset `B ⊆ Fin M`.
    have hneed : 4 * K - Nbrs.card ≤ Nbrsᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]; dsimp only [M]; omega
    obtain ⟨Extra, hExtra_sub, hExtra_card⟩ := Finset.exists_subset_card_eq hneed
    let B := Nbrs ∪ Extra
    have hdisj : Disjoint Nbrs Extra :=
      Finset.disjoint_right.mpr fun z hz => Finset.mem_compl.mp (hExtra_sub hz)
    have hB_card : B.card = 4 * K := by
      rw [Finset.card_union_of_disjoint hdisj, hExtra_card]; omega
    apply hnot.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, S',
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS'_card⟩,
      B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB_card⟩, ?_⟩
    intro z hz x hx
    by_contra hlt_w
    push Not at hlt_w
    have hzN : z ∈ Nbrs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hlt_w⟩
    exact Finset.mem_compl.mp hz (Finset.mem_union_left _ hzN)

/-! ## 4. Main unconditional Sparse Assignment Graph theorem (`coloring.md` §1) -/

/-- Unconditional existence of the sparse assignment relation family of `coloring.md` §1
with degree and circuit-size bound `D = S_c = 10000 * L ^ 3` (NO external disperser hypothesis!). -/
theorem sparseAssignment_unconditional :
    ∃ (c_D d_D : ℕ), 1 ≤ c_D ∧ 1 ≤ d_D ∧
      ∀ (L K : ℕ), 2 ≤ L → 1 ≤ K → K ≤ 2 ^ L →
        Nonempty (SparseAssignmentGraph L K (c_D * L ^ d_D) (c_D * L ^ d_D)) := by
  refine ⟨10000, 3, by norm_num, by norm_num, ?_⟩
  intro L K hL hK hK_le
  have hL_pos : 0 < L := by omega
  have hL2_ge : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hL_pos
  have hL3_ge_L : L ≤ L ^ 3 := by
    calc L = L * 1 := (mul_one L).symm
      _ ≤ L * L ^ 2 := Nat.mul_le_mul_left L hL2_ge
      _ = L ^ 3 := by ring
  by_cases hsmall : K ≤ 500 * L
  · -- Small case `K ≤ 500 * L`: complete join to `8 * K` buckets (1-gate constant-true circuit).
    have h8K_le : 8 * K ≤ 10000 * L ^ 3 := by omega
    let Ctrue : BoolCircuit L 1 := {
      inL := fun _ => ⟨0, by omega⟩
      inR := fun _ => ⟨0, by omega⟩
      table := fun _ _ _ => true
    }
    have hCtrue : ∀ x : Fin L → Bool, Ctrue.eval (by omega) x = true := by
      intro x; unfold BoolCircuit.eval BoolCircuit.evalWire; simp [Ctrue]
    refine ⟨{
      numBuckets := 8 * K
      buckets_pos := by omega
      buckets_le := by
        have : 8 ≤ 10000 * L ^ 3 := by omega
        exact Nat.mul_comm K 8 ▸ Nat.mul_le_mul_left K this
      adjBool := fun _ _ => true
      left_deg_le := fun _ => by simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; exact h8K_le
      expand := fun S hS => by
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x₀, hx₀⟩ := hSne
        have hall : Finset.univ.filter (fun z : Fin (8 * K) => ∃ x ∈ S, true = true) = Finset.univ := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨x₀, hx₀, trivial⟩
        rw [hall, Finset.card_univ, Fintype.card_fin]; omega
      numGates := 1
      gates_pos := by omega
      gates_le := by omega
      circuit := fun _ => Ctrue
      circuit_spec := fun _ x => by simp [hCtrue]
    }⟩
  · -- Large case `500 * L < K ≤ 2 ^ L`: `(2L)`-wise independent polynomial hashes + Horner circuits!
    push Not at hsmall
    obtain ⟨p, hp_prime, hp_gt, hp_le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (2 ^ L) (by positivity)
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_le2 : p ≤ 2 ^ (L + 1) := by rw [pow_succ']; exact hp_le
    let w : ℕ := (50 * L * p + K - 1) / K
    obtain ⟨hw_le, G, hdeg, hexp⟩ := exists_good_poly_family hL hsmall hK_le hp_gt rfl
    have hcirc_ex : ∀ z : Fin (8 * K),
        ∃ C : BoolCircuit L (RevCirc.polyLtNumGates L (2 * L)),
          ∀ x : Fin (2 ^ L),
            C.eval (RevCirc.polyLtNumGates_pos L (2 * L)) (natBits L x.1) = true ↔
              (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val < w := fun z =>
      RevCirc.exists_polyLt_circuit hL hp_gt hp_le2 w hw_le (G z)
    obtain ⟨bAdj, hbAdj⟩ : ∃ bAdj : Fin (2 ^ L) → Fin (8 * K) → Bool,
        ∀ x z, bAdj x z = true ↔ (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val < w :=
      ⟨fun x z => decide ((evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val < w),
        fun _ _ => decide_eq_true_iff⟩
    have hgates_le : RevCirc.polyLtNumGates L (2 * L) ≤ 10000 * L ^ 3 := by
      have h1 := RevCirc.polyLtNumGates_le hL (2 * L)
      have h2 : (2 * L + 1) * (200 * L ^ 2) ≤ (3 * L) * (200 * L ^ 2) :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : (3 * L) * (200 * L ^ 2) = 600 * L ^ 3 := by ring
      omega
    refine ⟨{
      numBuckets := 8 * K
      buckets_pos := by omega
      buckets_le := by
        have : 8 ≤ 10000 * L ^ 3 := by omega
        exact Nat.mul_comm K 8 ▸ Nat.mul_le_mul_left K this
      adjBool := bAdj
      left_deg_le := fun x => by
        have heq : Finset.univ.filter (fun z : Fin (8 * K) => bAdj x z = true) =
            Finset.univ.filter (fun z : Fin (8 * K) =>
              (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val < w) := by
          ext z; simp [hbAdj]
        rw [heq]
        exact le_trans (hdeg x) (by omega)
      expand := fun S hS => by
        have heq : Finset.univ.filter (fun z : Fin (8 * K) => ∃ x ∈ S, bAdj x z = true) =
            Finset.univ.filter (fun z : Fin (8 * K) =>
              ∃ x ∈ S, (evalPolyCoeff (G z) ((x.1 : ℕ) : ZMod p)).val < w) := by
          ext z; simp [hbAdj]
        rw [heq]; exact hexp S (by omega)
      numGates := RevCirc.polyLtNumGates L (2 * L)
      gates_pos := RevCirc.polyLtNumGates_pos L (2 * L)
      gates_le := hgates_le
      circuit := fun z => Classical.choose (hcirc_ex z)
      circuit_spec := fun z x => by rw [Classical.choose_spec (hcirc_ex z) x, ← hbAdj x z]
    }⟩

end

end DensityFolkman
