import Conjectures.LetacUnfairDice.CaseA
import Conjectures.LetacUnfairDice.CaseBSecond

/-!
# Letac's unfair dice problem with at most two representations

Let `X` and `Y` be independent random variables with finite supports `S, T ⊆ ℤ`. Suppose
that `X + Y` is uniform on its support and that every integer has at most two
representations `i + j` with `(i, j) ∈ S × T`. Then `X` and `Y` are uniform on their supports
and every attainable sum has exactly one representation.

The laws of `X` and `Y` are finitely supported functions `p q : ℤ →₀ ℝ` with nonnegative
values summing to one. The law of `X + Y` at `n` is `sumLaw p q n`, the sum of
`p i * q j` over the pairs `(i, j)` in the supports with `i + j = n`.

The written proof is in `results/letac-unfair-dice/`. The submodules formalize its steps:
`Basic` (partners, integrality), `Partners` (equal differences, collisions), `Rect` (the
rectangle lemma), `Common` (the common fractional maximum), `Mahler` and `CaseA` (the case
`a + b = 1`), `CaseB`, `CaseBExact` and `CaseBSecond` (the case `a + b < 1`).
-/

namespace LetacUnfairDice

open Finset

namespace Setup

variable (W : Setup)

/-- Every normalized configuration has only unit weights. -/
theorem not_hasFrac : ¬ W.HasFrac := by
  intro hF
  rcases le_total W.amin W.bmin with hle | hle
  · obtain ⟨hab, -⟩ := W.basic_ineq hF hle
    rcases lt_or_eq_of_le hab with hlt | heq
    · exact W.caseB_false hF hle hlt
    · exact W.caseA_false hF hle heq
  · have hF' := W.swap_hasFrac hF
    have hle' : W.swap.amin ≤ W.swap.bmin := by rw [swap_amin, swap_bmin]; exact hle
    obtain ⟨hab, -⟩ := W.swap.basic_ineq hF' hle'
    rcases lt_or_eq_of_le hab with hlt | heq
    · exact W.swap.caseB_false hF' hle' hlt
    · exact W.swap.caseA_false hF' hle' heq

theorem a_eq_one {i : ℤ} (hi : i ∈ W.S) : W.a i = 1 := by
  by_contra h
  exact W.not_hasFrac (Or.inl ⟨i, hi, lt_of_le_of_ne (W.ha1 i hi) h⟩)

theorem b_eq_one {j : ℤ} (hj : j ∈ W.T) : W.b j = 1 := by
  by_contra h
  exact W.not_hasFrac (Or.inr ⟨j, hj, lt_of_le_of_ne (W.hb1 j hj) h⟩)

theorem reps_card_le_one (n : ℤ) : (reps W.S W.T n).card ≤ 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hc
  rw [mem_reps] at hx hy
  have := W.exhaust hx.1 hx.2.1 hy.1 hy.2.1 hxy (by rw [hx.2.2, hy.2.2])
  rw [W.a_eq_one hx.1, W.b_eq_one hx.2.1, W.a_eq_one hy.1, W.b_eq_one hy.2.1] at this
  norm_num at this

end Setup

/-- The law of `X + Y` at `n`. -/
noncomputable def sumLaw (p q : ℤ →₀ ℝ) (n : ℤ) : ℝ :=
  ∑ x ∈ reps p.support q.support n, p x.1 * q x.2

/-- **Letac's unfair dice problem, two-representation case.** If `X` and `Y` have finitely
supported laws `p` and `q` on `ℤ`, the law of `X + Y` is constant on its support, and every
integer has at most two representations from the supports, then `p` and `q` are uniform on
their supports and every attainable sum has exactly one representation. -/
theorem letac_unfair_dice_two_representations (p q : ℤ →₀ ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ j, 0 ≤ q j)
    (hp1 : ∑ i ∈ p.support, p i = 1) (hq1 : ∑ j ∈ q.support, q j = 1)
    (hunif : ∀ m n, sumLaw p q m ≠ 0 → sumLaw p q n ≠ 0 → sumLaw p q m = sumLaw p q n)
    (htwo : ∀ n, (reps p.support q.support n).card ≤ 2) :
    (∀ i ∈ p.support, p i = 1 / p.support.card) ∧
    (∀ j ∈ q.support, q j = 1 / q.support.card) ∧
    (∀ n, sumLaw p q n ≠ 0 → (reps p.support q.support n).card = 1) := by
  classical
  set S := p.support with hSdef
  set T := q.support with hTdef
  have hS : S.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h, sum_empty] at hp1; norm_num at hp1
  have hT : T.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h, sum_empty] at hq1; norm_num at hq1
  have hppos : ∀ i ∈ S, 0 < p i := fun i hi =>
    lt_of_le_of_ne (hp0 i) (Ne.symm (Finsupp.mem_support_iff.mp hi))
  have hqpos : ∀ j ∈ T, 0 < q j := fun j hj =>
    lt_of_le_of_ne (hq0 j) (Ne.symm (Finsupp.mem_support_iff.mp hj))
  set P := S.sup' hS p with hP
  set Q := T.sup' hT q with hQ
  obtain ⟨is, his, hisP⟩ := exists_mem_eq_sup' hS p
  obtain ⟨jt, hjt, hjtQ⟩ := exists_mem_eq_sup' hT q
  replace hisP : P = p is := hisP
  replace hjtQ : Q = q jt := hjtQ
  have hPpos : 0 < P := by rw [hisP]; exact hppos is his
  have hQpos : 0 < Q := by rw [hjtQ]; exact hqpos jt hjt
  have hpP : ∀ i ∈ S, p i ≤ P := fun i hi => le_sup' p hi
  have hqQ : ∀ j ∈ T, q j ≤ Q := fun j hj => le_sup' q hj
  -- attainable sums
  have hlaw_pos : ∀ x ∈ S ×ˢ T, 0 < sumLaw p q (x.1 + x.2) := by
    intro x hx
    rw [mem_product] at hx
    apply sum_pos
    · intro y hy; rw [mem_reps] at hy; exact mul_pos (hppos _ hy.1) (hqpos _ hy.2.1)
    · exact ⟨x, mem_reps.mpr ⟨hx.1, hx.2, rfl⟩⟩
  -- the common value is `P * Q`
  set i0 := S.min' hS
  set j0 := T.min' hT
  have hmin : sumLaw p q (i0 + j0) = p i0 * q j0 := by
    unfold sumLaw
    have : reps S T (i0 + j0) = {(i0, j0)} := by
      ext ⟨i, j⟩
      rw [mem_reps, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hi, hj, hs⟩
        have h1 := S.min'_le i hi; have h2 := T.min'_le j hj
        constructor <;> omega
      · rintro ⟨rfl, rfl⟩; exact ⟨S.min'_mem hS, T.min'_mem hT, rfl⟩
    rw [this, sum_singleton]
  have hmax : P * Q ≤ sumLaw p q (is + jt) := by
    unfold sumLaw
    rw [hisP, hjtQ]
    exact single_le_sum (f := fun x => p x.1 * q x.2)
      (fun y _ => mul_nonneg (hp0 _) (hq0 _)) ((mem_reps (x := (is, jt))).mpr ⟨his, hjt, rfl⟩)
  have hval : ∀ x ∈ S ×ˢ T, sumLaw p q (x.1 + x.2) = P * Q := by
    have hi0 : (i0, j0) ∈ S ×ˢ T := mem_product.mpr ⟨S.min'_mem hS, T.min'_mem hT⟩
    have hit : (is, jt) ∈ S ×ˢ T := mem_product.mpr ⟨his, hjt⟩
    have e1 := hunif _ _ (hlaw_pos _ hi0).ne' (hlaw_pos _ hit).ne'
    have hle : sumLaw p q (i0 + j0) ≤ P * Q := by
      rw [hmin]
      exact mul_le_mul (hpP _ (S.min'_mem hS)) (hqQ _ (T.min'_mem hT)) (hq0 _) hPpos.le
    intro x hx
    rw [hunif _ _ (hlaw_pos _ hx).ne' (hlaw_pos _ hi0).ne']
    simp only at e1 hle
    linarith
  -- the normalized configuration
  let W : Setup :=
    { S := S, T := T, a := fun i => p i / P, b := fun j => q j / Q, hS := hS, hT := hT
      ha0 := fun i hi => div_pos (hppos i hi) hPpos
      ha1 := fun i hi => (div_le_one hPpos).mpr (hpP i hi)
      hb0 := fun j hj => div_pos (hqpos j hj) hQpos
      hb1 := fun j hj => (div_le_one hQpos).mpr (hqQ j hj)
      hsum := by
        intro x hx
        have := hval x hx
        unfold sumLaw at this
        have e : ∀ y ∈ reps S T (x.1 + x.2), p y.1 / P * (q y.2 / Q) = p y.1 * q y.2 / (P * Q) :=
          fun y _ => by field_simp
        rw [sum_congr rfl e, ← sum_div, this, div_self (mul_pos hPpos hQpos).ne']
      htwo := htwo }
  have hpc : ∀ i ∈ S, p i = P := by
    intro i hi
    have := W.a_eq_one hi
    change p i / P = 1 at this
    rwa [div_eq_one_iff_eq hPpos.ne'] at this
  have hqc : ∀ j ∈ T, q j = Q := by
    intro j hj
    have := W.b_eq_one hj
    change q j / Q = 1 at this
    rwa [div_eq_one_iff_eq hQpos.ne'] at this
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [sum_congr rfl hpc, sum_const, nsmul_eq_mul] at hp1
    have hc : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
    rw [hpc i hi]; field_simp; linarith
  · intro j hj
    rw [sum_congr rfl hqc, sum_const, nsmul_eq_mul] at hq1
    have hc : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr hT
    rw [hqc j hj]; field_simp; linarith
  · intro n hn
    have h1 := W.reps_card_le_one n
    have h0 : (reps S T n).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      apply hn
      unfold sumLaw
      rw [← hSdef, ← hTdef, h, sum_empty]
    have := card_pos.mpr h0
    change (reps S T n).card ≤ 1 at h1
    omega

end LetacUnfairDice

#print axioms LetacUnfairDice.letac_unfair_dice_two_representations
