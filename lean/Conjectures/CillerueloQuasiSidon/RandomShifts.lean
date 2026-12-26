import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The random shifts at a transition (joins.md, "Choosing shifts")

In joins.md the shifts `c_w` of the old words are chosen independently and uniformly from an
integer interval `[0, T)`. A word `v` is a *neighbour* of a word `w` (for a pair of labels) when
some index of `w` and some index of `v` can give the same observation modulo `Q`. The written
proof shows that, simultaneously for all words `w`, levels `m` and pairs of labels, one can make
the number of neighbours of `w` in `I_m` at most `100 (4^m / K + W)`, where `K = 2^W`. It uses
`𝔼[2^N] ≤ exp(10 · 4^m / K)`, Markov's inequality and a union bound.

This file proves that statement by counting assignments of shifts.

* `sum_two_pow_card_le`: the exponential moment. For a centre `i` and a set `G` of other indices,
  if for every value of the centre each `j ∈ G` has at most `β T` bad values, then the sum over
  all assignments `c : ι → [0, T)` of `2^{#{j ∈ G : bad j (c i) (c j)}}` is at most
  `T^{|ι|} (1 + β)^{|G|}`.
* `exists_good_assignment`: Markov's inequality and the union bound over finitely many events.
* `card_residue_le`: an interval `[0, T)` with `Q ≤ T` contains at most `2T/Q` integers of any
  given residue modulo `Q`.
* `exists_shifts`: the statement of joins.md. Its hypothesis `4 X |D| 2^W ≤ 10 Q` is the
  probability bound `(2/Q) |D| (2X) ≤ 10/K` of joins.md, with `X` the number of progression indices.
-/

open Finset

namespace CillerueloQuasiSidon

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma two_pow_card_filter (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (2 : ℝ) ^ (s.filter p).card = ∏ j ∈ s, if p j then (2 : ℝ) else 1 := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- **Exponential moment.** For a centre `i ∉ G`, if every `j ∈ G` has at most `β T` bad values
`y < T` for each value `x < T` of the centre, then the sum over all assignments `c : ι → [0, T)`
of `2^{#{j ∈ G : bad j (c i) (c j)}}` is at most `T^{|ι|} (1 + β)^{|G|}`. -/
theorem sum_two_pow_card_le (T : ℕ) (i : ι) (G : Finset ι) (hi : i ∉ G)
    (bad : ι → ℕ → ℕ → Prop) [∀ j x, DecidablePred (bad j x)] (β : ℝ)
    (hcount : ∀ j ∈ G, ∀ x < T, (((range T).filter (bad j x)).card : ℝ) ≤ β * T) :
    ∑ c ∈ Fintype.piFinset (fun _ : ι => range T),
        (2 : ℝ) ^ (G.filter fun j => bad j (c i) (c j)).card ≤
      (T : ℝ) ^ Fintype.card ι * (1 + β) ^ G.card := by
  classical
  set Ω := Fintype.piFinset (fun _ : ι => range T)
  -- the factor of index `j` once the centre has the value `x`
  let h : ι → ℕ → ℕ → ℝ := fun j x y => if j ∈ G ∧ bad j x y then 2 else 1
  -- the factor with the indicator of the centre
  let g : ℕ → ι → ℕ → ℝ := fun x j y => if j = i then (if y = x then 1 else 0) else h j x y
  have step1 : ∀ c ∈ Ω, (2 : ℝ) ^ (G.filter fun j => bad j (c i) (c j)).card =
      ∑ x ∈ range T, ∏ j, g x j (c j) := by
    intro c hc
    have hci : c i ∈ range T := Fintype.mem_piFinset.1 hc i
    rw [Finset.sum_eq_single (c i)]
    · rw [two_pow_card_filter, ← Finset.prod_subset (Finset.subset_univ G)]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := fun e => hi (e ▸ hj)
        simp [g, h, hji, hj]
      · intro j _ hj
        by_cases hji : j = i
        · subst hji; simp [g]
        · simp [g, h, hji, hj]
    · intro x _ hx
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [g, Ne.symm hx]
    · intro h'; exact absurd hci h'
  have step2 : ∀ x ∈ range T, ∑ c ∈ Ω, ∏ j, g x j (c j) =
      ∏ j, ∑ y ∈ range T, g x j y := fun x _ => by
    rw [Finset.prod_univ_sum]
  have hsum_g : ∀ x ∈ range T, ∀ j, ∑ y ∈ range T, g x j y ≤
      if j = i then 1 else (T : ℝ) * (if j ∈ G then 1 + β else 1) := by
    intro x hx j
    by_cases hji : j = i
    · subst hji
      simp only [g, ite_true]
      rw [Finset.sum_ite_eq' (range T) x (fun _ => (1 : ℝ))]
      simp [hx]
    · simp only [g, hji, ite_false, h]
      by_cases hjG : j ∈ G
      · simp only [hjG, true_and, ite_true]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          mul_one]
        have e := Finset.card_filter_add_card_filter_not (s := range T) (bad j x)
        have hc := hcount j hjG x (Finset.mem_range.1 hx)
        have e' : ((((range T).filter (bad j x)).card : ℕ) : ℝ) +
            (((range T).filter fun (y : ℕ) => ¬ bad j x y).card : ℝ) = T := by
          rw [← Nat.cast_add, e, card_range]
        nlinarith
      · simp [hjG]
  have hnn : ∀ x, ∀ j, ∀ y, 0 ≤ g x j y := by
    intro x j y; simp only [g, h]; split_ifs <;> norm_num
  calc ∑ c ∈ Ω, (2 : ℝ) ^ (G.filter fun j => bad j (c i) (c j)).card
      = ∑ c ∈ Ω, ∑ x ∈ range T, ∏ j, g x j (c j) := Finset.sum_congr rfl step1
    _ = ∑ x ∈ range T, ∑ c ∈ Ω, ∏ j, g x j (c j) := Finset.sum_comm
    _ = ∑ x ∈ range T, ∏ j, ∑ y ∈ range T, g x j y := Finset.sum_congr rfl step2
    _ ≤ ∑ x ∈ range T, ∏ j : ι, (if j = i then 1 else (T : ℝ) * (if j ∈ G then 1 + β else 1)) := by
        refine Finset.sum_le_sum fun x hx => Finset.prod_le_prod₀
          (fun j _ => Finset.sum_nonneg fun y _ => hnn x j y) fun j _ => hsum_g x hx j
    _ = (T : ℝ) ^ Fintype.card ι * (1 + β) ^ G.card := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul]
        have e1 : ∏ j : ι, (if j = i then 1 else (T : ℝ) * (if j ∈ G then 1 + β else 1)) =
            (∏ j : ι, if j = i then 1 else (T : ℝ)) * ∏ j : ι, (if j ∈ G then 1 + β else 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hji : j = i
          · subst hji; simp [hi]
          · simp [hji]
        have e2 : (∏ j : ι, if j = i then 1 else (T : ℝ)) = (T : ℝ) ^ (Fintype.card ι - 1) := by
          rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
          congr 1
          rw [Finset.filter_ne' Finset.univ i, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ]
        have e3 : (∏ j : ι, if j ∈ G then 1 + β else 1) = (1 + β) ^ G.card := by
          rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
        rw [e1, e2, e3, ← mul_assoc, ← pow_succ']
        congr 2
        have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
        omega

/-- **Markov's inequality and the union bound.** Finitely many events `e`, each with a centre,
a set `G e` of other indices, a bad relation with at most `β e · T` bad values per value of the
centre, and a threshold `t e`. If `T > 0` and `∑_e (1 + β e)^{|G e|} / 2^{t e} < 1`, there is an assignment
`c : ι → [0, T)` such that for every event fewer than `t e` indices `j ∈ G e` are bad. -/
theorem exists_good_assignment {E : Type*} (T : ℕ) (hT : 0 < T) (ev : Finset E) (center : E → ι)
    (G : E → Finset ι) (hG : ∀ e ∈ ev, center e ∉ G e)
    (bad : E → ι → ℕ → ℕ → Prop) [∀ e j x, DecidablePred (bad e j x)] (β : E → ℝ)
    (hcount : ∀ e ∈ ev, ∀ j ∈ G e, ∀ x < T,
      (((range T).filter (bad e j x)).card : ℝ) ≤ β e * T)
    (t : E → ℕ) (hsum : ∑ e ∈ ev, (1 + β e) ^ (G e).card / 2 ^ t e < 1) :
    ∃ c : ι → ℕ, (∀ j, c j < T) ∧
      ∀ e ∈ ev, ((G e).filter fun j => bad e j (c (center e)) (c j)).card < t e := by
  classical
  set Ω := Fintype.piFinset (fun _ : ι => range T)
  have hΩ : (Ω.card : ℝ) = (T : ℝ) ^ Fintype.card ι := by
    simp [Ω, Fintype.card_piFinset]
  let F : E → Finset (ι → ℕ) := fun e =>
    Ω.filter fun c => t e ≤ ((G e).filter fun j => bad e j (c (center e)) (c j)).card
  have hF : ∀ e ∈ ev, ((F e).card : ℝ) ≤
      (T : ℝ) ^ Fintype.card ι * ((1 + β e) ^ (G e).card / 2 ^ t e) := by
    intro e he
    have hmom := sum_two_pow_card_le T (center e) (G e) (hG e he) (bad e) (β e) (hcount e he)
    have h1 : ((F e).card : ℝ) * 2 ^ t e ≤
        ∑ c ∈ Ω, (2 : ℝ) ^ ((G e).filter fun j => bad e j (c (center e)) (c j)).card := by
      calc ((F e).card : ℝ) * 2 ^ t e = ∑ c ∈ F e, (2 : ℝ) ^ t e := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ c ∈ F e,
            (2 : ℝ) ^ ((G e).filter fun j => bad e j (c (center e)) (c j)).card := by
            refine Finset.sum_le_sum fun c hc => ?_
            exact pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.1 hc).2
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun c _ _ => by positivity
    have h2 : (0 : ℝ) < 2 ^ t e := by positivity
    rw [mul_div_assoc', le_div_iff₀ h2]
    linarith
  have hunion : ((ev.biUnion F).card : ℝ) < Ω.card := by
    calc ((ev.biUnion F).card : ℝ) ≤ ∑ e ∈ ev, ((F e).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ e ∈ ev, (T : ℝ) ^ Fintype.card ι * ((1 + β e) ^ (G e).card / 2 ^ t e) :=
          Finset.sum_le_sum hF
      _ = (T : ℝ) ^ Fintype.card ι * ∑ e ∈ ev, (1 + β e) ^ (G e).card / 2 ^ t e := by
          rw [Finset.mul_sum]
      _ < Ω.card := by
          rw [hΩ]
          have hpos : (0 : ℝ) < (T : ℝ) ^ Fintype.card ι := by positivity
          calc (T : ℝ) ^ Fintype.card ι * ∑ e ∈ ev, (1 + β e) ^ (G e).card / 2 ^ t e
              < (T : ℝ) ^ Fintype.card ι * 1 := mul_lt_mul_of_pos_left hsum hpos
            _ = _ := mul_one _
  obtain ⟨c, hcΩ, hcF⟩ := Finset.exists_mem_notMem_of_card_lt_card (by exact_mod_cast hunion)
  refine ⟨c, fun j => Finset.mem_range.1 (Fintype.mem_piFinset.1 hcΩ j), fun e he => ?_⟩
  by_contra hle
  push Not at hle
  exact hcF (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨hcΩ, hle⟩⟩)

end Generic

/-- An interval `[0, T)` with `0 < Q ≤ T` contains at most `2T/Q` integers of a given residue
modulo `Q`. -/
theorem card_residue_le (T Q : ℕ) (hQ : 0 < Q) (hQT : Q ≤ T) (r : ZMod Q) :
    (((range T).filter fun (y : ℕ) => (y : ZMod Q) = r).card : ℝ) ≤ 2 * T / Q := by
  have hinj : Set.InjOn (fun y => y / Q) ↑((range T).filter fun (y : ℕ) => (y : ZMod Q) = r) := by
    intro y hy y' hy' e
    simp only [coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hy hy'
    have hm : y % Q = y' % Q := by
      rw [← ZMod.natCast_eq_natCast_iff', hy.2, hy'.2]
    simp only at e
    rw [← Nat.div_add_mod y Q, ← Nat.div_add_mod y' Q, e, hm]
  have hmaps : ∀ y ∈ (range T).filter fun (y : ℕ) => (y : ZMod Q) = r, y / Q ∈ range (T / Q + 1) := by
    intro y hy
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (Finset.mem_range.1 (Finset.mem_filter.1 hy).1).le
  have h1 := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [card_range] at h1
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h2 : ((T / Q : ℕ) : ℝ) ≤ (T : ℝ) / Q := Nat.cast_div_le
  have h3 : (1 : ℝ) ≤ (T : ℝ) / Q := by
    rw [le_div_iff₀ hQr, one_mul]; exact_mod_cast hQT
  have h4 : (T : ℝ) / Q + T / Q = 2 * T / Q := by ring
  calc (((range T).filter fun (y : ℕ) => (y : ZMod Q) = r).card : ℝ) ≤ ((T / Q + 1 : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ ≤ 2 * T / Q := by push_cast; linarith

/-- Neighbouring words (joins.md). For the old step `a`, the modulus `Q`, the set `D = S - S`
of differences of the new lower parameter, the fixed part `g` of the observation (the word
contribution `⌊A²⌋ w`) and the shifts `c`, the word `v` is a neighbour of `w` when
`g w + c w + a x₁ + r ≡ g v + c v + a x₂ + r'` modulo `Q` for some indices `x₁, x₂ < X` and some
`r, r' ∈ S`, that is, when the difference of `g w + c w + a x₁` and `g v + c v + a x₂` is congruent
to an element of `D`. -/
def Neighbor (Q a X : ℕ) (D : Finset ℤ) (g : ℕ → ℤ) (c : ℕ → ℕ) (w v : ℕ) : Prop :=
  ∃ x₁ < X, ∃ x₂ < X, ∃ d ∈ D,
    (((g w + c w + a * x₁) - (g v + c v + a * x₂) : ℤ) : ZMod Q) = (d : ZMod Q)

/-- For fixed shift `x` of `w`, the shifts `y < T` of `v` that make `v` a neighbour number at most
`4 X |D| T / Q`. -/
lemma card_bad_shift (Q a X T : ℕ) (hQ : 0 < Q) (hQT : Q ≤ T) (D : Finset ℤ) (g : ℕ → ℤ)
    (w v x : ℕ) :
    (((range T).filter fun (y : ℕ) => ∃ x₁ < X, ∃ x₂ < X, ∃ d ∈ D,
        (((g w + x + a * x₁) - (g v + y + a * x₂) : ℤ) : ZMod Q) = (d : ZMod Q)).card : ℝ) ≤
      4 * X * D.card * T / Q := by
  classical
  set K := Finset.Ioo (-(X : ℤ)) X ×ˢ D
  have hsub : ((range T).filter fun (y : ℕ) => ∃ x₁ < X, ∃ x₂ < X, ∃ d ∈ D,
        (((g w + x + a * x₁) - (g v + y + a * x₂) : ℤ) : ZMod Q) = (d : ZMod Q)) ⊆
      K.biUnion fun kd => (range T).filter fun (y : ℕ) =>
        (y : ZMod Q) = (((g w + x - g v + a * kd.1 - kd.2) : ℤ) : ZMod Q) := by
    intro y hy
    obtain ⟨hyT, x₁, hx₁, x₂, hx₂, d, hd, he⟩ := Finset.mem_filter.1 hy
    refine Finset.mem_biUnion.2 ⟨((x₁ : ℤ) - x₂, d), ?_, ?_⟩
    · refine Finset.mem_product.2 ⟨Finset.mem_Ioo.2 ⟨by omega, by omega⟩, hd⟩
    · refine Finset.mem_filter.2 ⟨hyT, ?_⟩
      have : ((y : ℤ) : ZMod Q) = (((g w + x - g v + a * ((x₁ : ℤ) - x₂) - d) : ℤ) : ZMod Q) := by
        push_cast at he ⊢
        linear_combination -he
      simpa using this
  have hK : (K.card : ℝ) ≤ 2 * X * D.card := by
    rw [Finset.card_product, Int.card_Ioo]
    have : (X - -(X : ℤ) - 1).toNat ≤ 2 * X := by omega
    have : ((X - -(X : ℤ) - 1).toNat : ℝ) ≤ 2 * X := by exact_mod_cast this
    push_cast
    exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  calc _ ≤ ((K.biUnion fun kd => (range T).filter fun (y : ℕ) =>
        (y : ZMod Q) = (((g w + x - g v + a * kd.1 - kd.2) : ℤ) : ZMod Q)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ kd ∈ K, (((range T).filter fun (y : ℕ) =>
        (y : ZMod Q) = (((g w + x - g v + a * kd.1 - kd.2) : ℤ) : ZMod Q)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _kd ∈ K, 2 * (T : ℝ) / Q := Finset.sum_le_sum fun kd _ => card_residue_le T Q hQ hQT _
    _ = K.card * (2 * T / Q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * X * D.card) * (2 * T / Q) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
    _ = 4 * X * D.card * T / Q := by ring

/-- The numerical budget of the union bound: for each event the term
`(1 + 10/2^W)^{4^m} / 2^t` with `t > 100 (4^m / 2^W + W)` is at most `exp(-69 W)`. -/
lemma term_le (W m n t : ℕ) (hn : n ≤ 4 ^ m)
    (ht : 100 * ((4 : ℝ) ^ m / 2 ^ W + W) ≤ t) :
    (1 + 10 / (2 : ℝ) ^ W) ^ n / 2 ^ t ≤ Real.exp (-(69 * W)) := by
  set y : ℝ := (4 : ℝ) ^ m / 2 ^ W
  have hy : 0 ≤ y := by positivity
  have h1 : (1 + 10 / (2 : ℝ) ^ W) ^ n ≤ Real.exp (10 * y) := by
    calc (1 + 10 / (2 : ℝ) ^ W) ^ n ≤ Real.exp (10 / (2 : ℝ) ^ W) ^ n := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Real.add_one_le_exp (10 / (2 : ℝ) ^ W)]
      _ = Real.exp (n * (10 / (2 : ℝ) ^ W)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (10 * y) := by
          apply Real.exp_le_exp.2
          have : (n : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast hn
          have h2 : (0 : ℝ) ≤ 10 / 2 ^ W := by positivity
          calc (n : ℝ) * (10 / 2 ^ W) ≤ (4 : ℝ) ^ m * (10 / 2 ^ W) :=
                mul_le_mul_of_nonneg_right this h2
            _ = 10 * y := by simp only [y]; ring
  have h2 : Real.exp (69 * (y + W)) ≤ (2 : ℝ) ^ t := by
    have hl := Real.log_two_gt_d9
    calc Real.exp (69 * (y + W)) ≤ Real.exp (t * Real.log 2) := by
          apply Real.exp_le_exp.2
          have hyW : 0 ≤ y + W := by positivity
          nlinarith
      _ = (2 : ℝ) ^ t := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hpos : 0 < Real.exp (69 * (y + W)) := Real.exp_pos _
  rw [div_le_iff₀ (by positivity)]
  calc (1 + 10 / (2 : ℝ) ^ W) ^ n ≤ Real.exp (10 * y) := h1
    _ ≤ Real.exp (-(69 * W)) * Real.exp (69 * (y + W)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
    _ ≤ Real.exp (-(69 * W)) * 2 ^ t :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

open scoped Classical in
/-- **The random shifts of joins.md.** Words are the natural numbers below `Nw ≤ 4^W`, grouped in
levels `I m` (`m < W`) of size at most `4^m`. For one old principal label with step `a`, let `Λ`
be the set of new principal labels (`|Λ| ≤ 4^W`), each with a modulus `0 < Q ℓ ≤ T` and a set
`D ℓ` of differences satisfying the probability bound `4 X |D ℓ| 2^W ≤ 10 Q ℓ`. Then there are
shifts `c w < T` such that for every new label `ℓ ∈ Λ`, every word `w < Nw` and every level
`m < W`, the words `v ∈ I m` other than `w` that are neighbours of `w` number at most
`100 (4^m / 2^W + W)`. -/
theorem exists_shifts (W T X a Nw : ℕ) (hT : 0 < T) (g : ℕ → ℤ) (I : ℕ → Finset ℕ)
    (hI : ∀ m < W, I m ⊆ range Nw) (hIcard : ∀ m < W, (I m).card ≤ 4 ^ m) (hNw : Nw ≤ 4 ^ W)
    (Λ : Finset ℕ) (hΛ : Λ.card ≤ 4 ^ W) (Q : ℕ → ℕ) (D : ℕ → Finset ℤ)
    (hQ : ∀ ℓ ∈ Λ, 0 < Q ℓ ∧ Q ℓ ≤ T)
    (hprob : ∀ ℓ ∈ Λ, 4 * X * (D ℓ).card * 2 ^ W ≤ 10 * Q ℓ) :
    ∃ c : ℕ → ℕ, (∀ w, c w < T) ∧ ∀ ℓ ∈ Λ, ∀ w < Nw, ∀ m < W,
      (((I m).filter fun v => v ≠ w ∧ Neighbor (Q ℓ) a X (D ℓ) g c w v).card : ℝ) ≤
        100 * ((4 : ℝ) ^ m / 2 ^ W + W) := by
  classical
  -- events: a new label, a word and a level
  let ev : Finset (ℕ × Fin Nw × ℕ) := Λ ×ˢ (Finset.univ ×ˢ range W)
  let G : ℕ × Fin Nw × ℕ → Finset (Fin Nw) := fun e =>
    Finset.univ.filter fun v => (v : ℕ) ∈ I e.2.2 ∧ v ≠ e.2.1
  let bad : ℕ × Fin Nw × ℕ → Fin Nw → ℕ → ℕ → Prop := fun e v x y =>
    ∃ x₁ < X, ∃ x₂ < X, ∃ d ∈ D e.1,
      (((g e.2.1 + x + a * x₁) - (g v + y + a * x₂) : ℤ) : ZMod (Q e.1)) = (d : ZMod (Q e.1))
  let β : ℕ × Fin Nw × ℕ → ℝ := fun _ => 10 / (2 : ℝ) ^ W
  let t : ℕ × Fin Nw × ℕ → ℕ := fun e => ⌊100 * ((4 : ℝ) ^ e.2.2 / 2 ^ W + W)⌋₊ + 1
  have hcount : ∀ e ∈ ev, ∀ j ∈ G e, ∀ x < T,
      (((range T).filter (bad e j x)).card : ℝ) ≤ β e * T := by
    intro e he j _ x _
    have hℓ : e.1 ∈ Λ := (Finset.mem_product.1 he).1
    obtain ⟨hQ0, hQT⟩ := hQ e.1 hℓ
    refine (card_bad_shift (Q e.1) a X T hQ0 hQT (D e.1) g e.2.1 j x).trans ?_
    have hp : (4 * X * (D e.1).card * 2 ^ W : ℝ) ≤ 10 * Q e.1 := by exact_mod_cast hprob e.1 hℓ
    have hQr : (0 : ℝ) < Q e.1 := by exact_mod_cast hQ0
    simp only [β]
    rw [div_le_iff₀ hQr, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    nlinarith
  have hsum : ∑ e ∈ ev, (1 + β e) ^ (G e).card / 2 ^ t e < 1 := by
    have hterm : ∀ e ∈ ev, (1 + β e) ^ (G e).card / 2 ^ t e ≤ Real.exp (-(69 * W)) := by
      intro e he
      have hm : e.2.2 < W := Finset.mem_range.1 (Finset.mem_product.1
        (Finset.mem_product.1 he).2).2
      apply term_le W e.2.2
      · calc (G e).card ≤ (I e.2.2).card := by
              apply Finset.card_le_card_of_injOn (fun v : Fin Nw => (v : ℕ))
              · intro v hv; exact (Finset.mem_filter.1 hv).2.1
              · intro v _ v' _ h; exact Fin.ext h
          _ ≤ 4 ^ e.2.2 := hIcard _ hm
      · simp only [t]; push_cast
        exact (Nat.lt_floor_add_one _).le
    calc ∑ e ∈ ev, (1 + β e) ^ (G e).card / 2 ^ t e ≤ ∑ _e ∈ ev, Real.exp (-(69 * W)) :=
          Finset.sum_le_sum hterm
      _ = ev.card * Real.exp (-(69 * W)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < 1 := by
          rcases Nat.eq_zero_or_pos W with hW | hW
          · subst hW; simp [ev]
          have hcard : (ev.card : ℝ) ≤ (4 : ℝ) ^ W * 4 ^ W * W := by
            simp only [ev, Finset.card_product, Finset.card_univ, Fintype.card_fin, card_range]
            push_cast
            have h1 : (Λ.card : ℝ) ≤ 4 ^ W := by exact_mod_cast hΛ
            have h2 : (Nw : ℝ) ≤ 4 ^ W := by exact_mod_cast hNw
            have := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
            nlinarith [this, (Nat.cast_nonneg W : (0 : ℝ) ≤ W)]
          have h16 : (4 : ℝ) ^ W * 4 ^ W ≤ Real.exp (3 * W) := by
            rw [← mul_pow, show (3 * (W : ℝ)) = W * 3 by ring, Real.exp_nat_mul]
            apply pow_le_pow_left₀ (by norm_num)
            have := Real.exp_one_gt_d9
            have h3 : Real.exp 1 ^ 3 ≤ Real.exp 3 := by
              rw [← Real.exp_nat_mul]; norm_num
            nlinarith [pow_le_pow_left₀ (by norm_num) this.le 3]
          have hWe : (W : ℝ) ≤ Real.exp W := by linarith [Real.add_one_le_exp (W : ℝ)]
          calc (ev.card : ℝ) * Real.exp (-(69 * W))
              ≤ (Real.exp (3 * W) * Real.exp W) * Real.exp (-(69 * W)) := by
                apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                exact hcard.trans (mul_le_mul h16 hWe (Nat.cast_nonneg _) (Real.exp_pos _).le)
            _ = Real.exp (-(65 * W)) := by
                rw [← Real.exp_add, ← Real.exp_add]; ring_nf
            _ < 1 := by
                rw [Real.exp_lt_one_iff]
                have : (1 : ℝ) ≤ W := by exact_mod_cast hW
                linarith
  obtain ⟨c, hcT, hc⟩ := exists_good_assignment T hT ev (fun e => e.2.1) G
    (fun e _ => by simp [G]) bad β hcount t hsum
  let c' : ℕ → ℕ := fun v => if h : v < Nw then c ⟨v, h⟩ else 0
  refine ⟨c', fun v => ?_, fun ℓ hℓ w hw m hm => ?_⟩
  · simp only [c']; split_ifs
    · exact hcT _
    · exact hT
  have he : (ℓ, (⟨w, hw⟩ : Fin Nw), m) ∈ ev :=
    Finset.mem_product.2 ⟨hℓ, Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hm⟩⟩
  have hlt := hc _ he
  have hmap : ((I m).filter fun v => v ≠ w ∧ Neighbor (Q ℓ) a X (D ℓ) g c' w v).card ≤
      ((G (ℓ, ⟨w, hw⟩, m)).filter fun j =>
        bad (ℓ, ⟨w, hw⟩, m) j (c ⟨w, hw⟩) (c j)).card := by
    refine Finset.card_le_card_of_injOn (fun v => if h : v < Nw then (⟨v, h⟩ : Fin Nw)
      else ⟨w, hw⟩) ?_ ?_
    · intro v hv
      obtain ⟨hvI, hvw, x₁, hx₁, x₂, hx₂, d, hd, hed⟩ := Finset.mem_filter.1 hv
      have hvN : v < Nw := Finset.mem_range.1 (hI m hm hvI)
      simp only [hvN, dite_true]
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hvI, ?_⟩, ?_⟩
      · intro h; exact hvw (congrArg Fin.val h)
      · refine ⟨x₁, hx₁, x₂, hx₂, d, hd, ?_⟩
        simpa [c', hvN, hw] using hed
    · intro v hv v' hv' h
      have hvN : v < Nw := Finset.mem_range.1 (hI m hm (Finset.mem_filter.1 hv).1)
      have hvN' : v' < Nw := Finset.mem_range.1 (hI m hm (Finset.mem_filter.1 hv').1)
      simp only [hvN, hvN', dite_true] at h
      exact congrArg Fin.val h
  have h1 : (((I m).filter fun v => v ≠ w ∧ Neighbor (Q ℓ) a X (D ℓ) g c' w v).card : ℝ) <
      t (ℓ, ⟨w, hw⟩, m) := by exact_mod_cast hmap.trans_lt hlt
  simp only [t] at h1
  push_cast at h1
  have h2 := Nat.floor_le (show (0 : ℝ) ≤ 100 * ((4 : ℝ) ^ m / 2 ^ W + W) by positivity)
  have h3 : (((I m).filter fun v => v ≠ w ∧ Neighbor (Q ℓ) a X (D ℓ) g c' w v).card : ℝ) ≤
      (⌊100 * ((4 : ℝ) ^ m / 2 ^ W + W)⌋₊ : ℝ) := by
    have : ((I m).filter fun v => v ≠ w ∧ Neighbor (Q ℓ) a X (D ℓ) g c' w v).card ≤
        ⌊100 * ((4 : ℝ) ^ m / 2 ^ W + W)⌋₊ := by
      have := hmap.trans_lt hlt
      simp only [t] at this
      omega
    exact_mod_cast this
  linarith

end CillerueloQuasiSidon
