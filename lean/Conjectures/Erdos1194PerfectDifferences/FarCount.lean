import Conjectures.Erdos1194PerfectDifferences.FarBasic

/-!
# Erdős #1194: coincidences between a level and a lower level

Fix levels `l < k` and the free choices `ωl` of level `l`.  A *quadruple* is a pair of
endpoints `(n₁, σ₁), (n₂, σ₂)` of level `k` and a pair `(n₃, σ₃), (n₄, σ₄)` of level `l`.

* `BadQ k l ωk ωl`: the quadruples with `n₁ ≠ n₂`, `n₃ ≠ n₄` and
  `pt n₁ σ₁ - pt n₂ σ₂ = pt n₃ σ₃ - pt n₄ σ₄`;
* `Sat k l ωl`: those for which some `ωk` gives the equality.
* `far_expect`: the sum over `ωk` of `|BadQ|`, times `q^{S_k}`, is at most `|Om|` times
  the number of satisfiable quadruples, weighted by `q^{r_L}` when the letter `L` fails to
  separate `n₁, n₂`.
* Low parts: an endpoint is its low part modulo `p^{b(k)}`; a low part determines the label
  up to its `2^{κ}` parity vectors (`card_LP_fiber`).
* `card_partners`: at most `q^{κ - r}` labels share a projection with a given one.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial
open scoped Classical

namespace Erdos1194PerfectDifferences

/-- The two signs. -/
def Sg : Finset ℤ := {1, -1}

theorem mem_Sg {σ : ℤ} : σ ∈ Sg ↔ σ = 1 ∨ σ = -1 := by simp [Sg]

theorem card_Sg : Sg.card = 2 := by decide

/-- Endpoint names `(n, σ)` of level `k`. -/
noncomputable def EL (q k : ℕ) : Finset (ℕ × ℤ) := Lab q k ×ˢ Sg

/-- Quadruples of endpoint names. -/
abbrev Quad := ((ℕ × ℤ) × (ℕ × ℤ)) × ((ℕ × ℤ) × (ℕ × ℤ))

noncomputable def base (q k l : ℕ) : Finset Quad := (EL q k ×ˢ EL q k) ×ˢ (EL q l ×ˢ EL q l)

/-- The two pairs consist of distinct labels. -/
def Dist (Q : Quad) : Prop := Q.1.1.1 ≠ Q.1.2.1 ∧ Q.2.1.1 ≠ Q.2.2.1

section Defs

variable (q : ℕ) [Fact q.Prime]

/-- The endpoint of an endpoint name. -/
noncomputable abbrev P {k : ℕ} (ω : Om q k) (e : ℕ × ℤ) : ℤ := pt q ω e.1 e.2

/-- The equality of the two differences. -/
abbrev Eqn {k l : ℕ} (ωk : Om q k) (ωl : Om q l) (Q : Quad) : Prop :=
  P q ωk Q.1.1 - P q ωk Q.1.2 = P q ωl Q.2.1 - P q ωl Q.2.2

noncomputable def BadQ (k l : ℕ) (ωk : Om q k) (ωl : Om q l) : Finset Quad :=
  (base q k l).filter (fun Q => Dist Q ∧ Eqn q ωk ωl Q)

noncomputable def Sat (k l : ℕ) (ωl : Om q l) : Finset Quad :=
  (base q k l).filter (fun Q => Dist Q ∧ ∃ ωk : Om q k, Eqn q ωk ωl Q)

/-- The low part of an endpoint name at level `k`. -/
noncomputable def LP (k : ℕ) (e : ℕ × ℤ) : ℤ := lowPart (q : ℤ) (kap k) e.2 (tdig q e.1)

/-- The letter `L` fails to separate the labels of the first pair (at level `k`). -/
def Exc (k L : ℕ) (Q : Quad) : Prop :=
  proj q (act k L) (lp q Q.1.1.1) = proj q (act k L) (lp q Q.1.2.1)

end Defs

theorem mem_base {q k l : ℕ} {Q : Quad} : Q ∈ base q k l ↔
    (Q.1.1.1 ∈ Lab q k ∧ (Q.1.1.2 = 1 ∨ Q.1.1.2 = -1)) ∧
    (Q.1.2.1 ∈ Lab q k ∧ (Q.1.2.2 = 1 ∨ Q.1.2.2 = -1)) ∧
    (Q.2.1.1 ∈ Lab q l ∧ (Q.2.1.2 = 1 ∨ Q.2.1.2 = -1)) ∧
    (Q.2.2.1 ∈ Lab q l ∧ (Q.2.2.2 = 1 ∨ Q.2.2.2 = -1)) := by
  simp [base, EL, mem_product, mem_Sg, and_assoc]

theorem card_EL (q k : ℕ) : (EL q k).card = 2 * (Lab q k).card := by
  rw [EL, card_product, card_Sg, mul_comm]

section Expect

variable {q : ℕ} [hqp : Fact q.Prime] (hq : 2 ^ Gq ≤ q)
include hq

/-- **Expected number of coincidences**, weighted by the failing letters. -/
theorem far_expect {k l : ℕ} (hk : k0s ≤ k) (ωl : Om q l) :
    (∑ ωk : Om q k, (BadQ q k l ωk ωl).card) * q ^ Sk k ≤
      Fintype.card (Om q k) * (((Sat q k l ωl).filter (fun Q => ∀ L < 3, ¬ Exc q k L Q)).card +
        ∑ L ∈ range 3, ((Sat q k l ωl).filter (Exc q k L)).card * q ^ tR (act k L)) := by
  set f : Quad → ℕ := fun Q => (univ.filter (fun ωk : Om q k => Eqn q ωk ωl Q)).card
  have h1 : ∑ ωk : Om q k, (BadQ q k l ωk ωl).card = ∑ Q ∈ Sat q k l ωl, f Q := by
    have : ∀ ωk : Om q k, BadQ q k l ωk ωl =
        ((base q k l).filter Dist).filter (fun Q => Eqn q ωk ωl Q) := by
      intro ωk; ext Q; simp [BadQ, and_assoc]
    simp only [this]
    rw [sum_card_filter_comm]
    have hsub : Sat q k l ωl ⊆ (base q k l).filter Dist := by
      intro Q hQ; simp only [Sat, mem_filter] at hQ ⊢; exact ⟨hQ.1, hQ.2.1⟩
    refine (sum_subset hsub fun Q hQ hQ' => ?_).symm
    simp only [Sat, mem_filter, not_and, not_exists] at hQ hQ'
    rw [card_eq_zero, filter_eq_empty_iff]
    intro ωk _ h
    exact hQ' hQ.1 hQ.2 ωk h
  rw [h1, sum_mul]
  have hw : ∀ Q ∈ Sat q k l ωl, f Q * q ^ Sk k ≤ Fintype.card (Om q k) *
      ((if ∀ L < 3, ¬ Exc q k L Q then 1 else 0) +
        ∑ L ∈ range 3, (if Exc q k L Q then q ^ tR (act k L) else 0)) := by
    intro Q hQ
    simp only [Sat, mem_filter] at hQ
    obtain ⟨hb, ⟨hd1, hd2⟩, -⟩ := hQ
    obtain ⟨⟨hn₁, -⟩, ⟨hn₂, -⟩, -, -⟩ := mem_base.mp hb
    by_cases hall : ∀ L < 3, ¬ Exc q k L Q
    · rw [ite_eq_left hall]
      have := far_single_none hq hk hn₁ hd1 Q.1.1.2 Q.1.2.2 (P q ωl Q.2.1 - P q ωl Q.2.2)
        (fun L hL => hall L hL)
      refine le_trans this ?_
      exact Nat.le_mul_of_pos_right _ (by omega)
    · push Not at hall
      obtain ⟨L₀, hL₀, hexc⟩ := hall
      have := far_single_exc hq hk hn₁ hn₂ hd1 Q.1.1.2 Q.1.2.2 (P q ωl Q.2.1 - P q ωl Q.2.2)
        hL₀ hexc
      refine le_trans this (Nat.mul_le_mul_left _ ?_)
      refine le_trans ?_ (Nat.le_add_left _ _)
      refine le_trans ?_ (single_le_sum (f := fun L => if Exc q k L Q then q ^ tR (act k L) else 0)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr hL₀))
      simp [hexc]
  refine le_trans (sum_le_sum hw) ?_
  rw [← mul_sum, sum_add_distrib, sum_comm]
  apply Nat.mul_le_mul_left
  apply add_le_add
  · apply le_of_eq; rw [card_filter]
  · refine sum_le_sum fun L _ => ?_
    rw [← sum_filter]; simp [sum_const]

end Expect

/-! ## Low parts -/

section Low

variable {q : ℕ} [hqp : Fact q.Prime] (hq : 2 ^ Gq ≤ q)
include hq

omit hq in
theorem pt_sub_dvd {k : ℕ} (hk : 100000 ≤ k) (ω : Om q k) (n : ℕ) (σ : ℤ) :
    ((9 * q : ℕ) : ℤ) ^ bnd k ∣ pt q ω n σ - lowPart (q : ℤ) (kap k) σ (tdig q n) := by
  unfold pt endpoint
  rw [add_sub_cancel_left]
  apply Finset.dvd_sum
  intro i _
  by_cases h : i < bnd k
  · rw [dig_eq_zero_of_lt hk ω n h]; simp
  · push Not at h; exact Dvd.dvd.mul_left (pow_dvd_pow _ h) _

omit hq in
theorem eq_of_dvd_small {p : ℤ} (hp : 9 ≤ p) {k b : ℕ} (hb : k + 1 ≤ b) {a c : ℤ}
    (ha : |a| < 2 * p ^ k) (hc : |c| < 2 * p ^ k) (h : p ^ b ∣ a - c) : a = c := by
  obtain ⟨m, hm⟩ := h
  by_contra hne
  have hm0 : m ≠ 0 := by rintro rfl; apply hne; linarith
  have h1 : 1 ≤ |m| := Int.one_le_abs hm0
  have hpk : (0 : ℤ) < p ^ k := pow_pos (by linarith) k
  have h2 : p ^ (k + 1) ≤ p ^ b := pow_le_pow_right₀ (by linarith) hb
  have h3 : p ^ (k + 1) = p ^ k * p := pow_succ _ _
  have h4 : |a - c| ≤ |a| + |c| := abs_sub _ _
  rw [hm, abs_mul, abs_of_pos (pow_pos (by linarith) b)] at h4
  have h5 : p ^ b ≤ p ^ b * |m| := le_mul_of_one_le_right (pow_pos (by linarith) b).le h1
  have h6 : 4 * p ^ k ≤ p ^ k * p := by nlinarith
  linarith

theorem card_LP_fiber {k : ℕ} {A : Finset ℕ} (hA : A ⊆ Lab q k) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (v : ℤ) :
    (A.filter (fun n : ℕ => lowPart (q : ℤ) (kap k) σ (tdig q (n : ℤ)) = v)).card ≤ 2 ^ kap k := by
  have hc : Fintype.card (Fin (kap k) → Bool) = 2 ^ kap k := by simp
  rw [← hc, ← card_univ]
  refine card_le_card_of_injOn (fun n : ℕ => fun j : Fin (kap k) => decide (par (tdig q (n : ℤ) j) = 1))
    (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
  intro n hn n' hn' he
  simp only [coe_filter, Set.mem_ofPred_eq] at hn hn'
  have hpar : ∀ j : ℕ, j < kap k → par (tdig q n j) = par (tdig q n' j) := by
    intro j hj
    have := congrFun he ⟨j, hj⟩
    simp only [decide_eq_decide] at this
    have a : par (tdig q n j) = 0 ∨ par (tdig q n j) = 1 := by unfold par; omega
    have b : par (tdig q n' j) = 0 ∨ par (tdig q n' j) = 1 := by unfold par; omega
    rcases a with a | a <;> rcases b with b | b <;> simp_all
  have hpv : parityValue (q : ℤ) (kap k) (tdig q n) = parityValue (q : ℤ) (kap k) (tdig q n') := by
    unfold parityValue
    exact sum_congr rfl fun j hj => by rw [hpar j (mem_range.mp hj)]
  have e1 := two_mul_lowPart (q : ℤ) (kap k) hσ (tdig q n)
  have e2 := two_mul_lowPart (q : ℤ) (kap k) hσ (tdig q n')
  rw [digitValue_lab hq (hA hn.1)] at e1
  rw [digitValue_lab hq (hA hn'.1)] at e2
  have : σ * (n : ℤ) = σ * n' := by rw [hn.2] at e1; rw [hn'.2] at e2; linarith
  rcases hσ with rfl | rfl
  · exact_mod_cast (by linarith : (n : ℤ) = n')
  · exact_mod_cast (by linarith : (n : ℤ) = n')

/-- At most `q^{κ - r}` labels of level `k` share the projection of test `i` with `n`. -/
theorem card_partners {k : ℕ} (i : ℕ) (P₀ : (ZMod q)[X]) :
    ((Lab q k).filter (fun n => proj q i (lp q n) = P₀)).card ≤ q ^ (kap k - tR i) := by
  have hc : Fintype.card (Fin (kap k - tR i) → ZMod q) = q ^ (kap k - tR i) := by simp
  rw [← hc, ← card_univ]
  refine card_le_card_of_injOn (fun n => fun j : Fin (kap k - tR i) => (lp q n).coeff (tR i + j))
    (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
  intro n hn n' hn' he
  simp only [coe_filter, Set.mem_ofPred_eq] at hn hn'
  set D := lp q n - lp q n'
  have hdeg : D.degree < (kap k : WithBot ℕ) :=
    lt_of_le_of_lt (degree_sub_le _ _) (max_lt (degree_lp_lt hq hn.1) (degree_lp_lt hq hn'.1))
  have hdvd : Gp q i ∣ D := by
    rw [← modByMonic_eq_zero_iff_dvd (Gp_monic i)]
    unfold D; rw [sub_modByMonic]
    have a := hn.2; have b := hn'.2; unfold proj at a b; rw [a, b, sub_self]
  have hcoef : ∀ j, tR i ≤ j → D.coeff j = 0 := by
    intro j hj
    by_cases hjk : j < kap k
    · have := congrFun he ⟨j - tR i, by omega⟩
      simp only at this
      rw [show tR i + (j - tR i) = j by omega] at this
      simp [D, this]
    · push Not at hjk
      exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg (by exact_mod_cast hjk))
  have hD : D = 0 := by
    by_contra hne
    have h1 := natDegree_le_of_dvd hdvd hne
    rw [Gp_natDegree] at h1
    have h2 := hcoef D.natDegree h1
    rw [coeff_natDegree, leadingCoeff_eq_zero] at h2
    exact hne h2
  have := poly_injective (three_le_q hq) (q_odd hq) (sub_eq_zero.mp hD)
  exact_mod_cast this

end Low

end Erdos1194PerfectDifferences
