import Conjectures.CillerueloQuasiSidon.Transition
import Conjectures.CillerueloQuasiSidon.ManyPrimes

/-!
# Separated steps at an insertion, by counting prime divisors

joins.md chooses the steps at an insertion so that the separation condition
`‖a⁻¹ d‖_Q > 2A` holds for `Q = F^2 b` and every nonzero `d ∈ D - D`. It takes the new steps `b`
first and old steps `a_i = 1 + L(z+i)`, and proves the equidistribution of the inverses
`a_i⁻¹ mod Q` along the interval of `z` from the Kloosterman bound.

This file gives a simpler route. The old steps `a` are fixed first, and the new steps `b` are
primes chosen afterwards. A violation for `b` means that `F^2 b` divides a nonzero integer
`a k - d` with `|k| ≤ 2A` and `d ∈ E`. Such an integer has absolute value below `B^3` and
so has at most two prime divisors `b ≥ B`. Hence the number of bad primes is at most twice the
number of pairs `(k, d)` with `F^2 ∣ a k - d`, that is at most `2 |E| (4A/F^2 + 1)` per old step
(`card_not_separated_le`). There are at least `B / log (4B)` primes in `(B, 4B]`
(`primes_mul_log_ge`), so good primes exist as soon as
`n · 2 |E| (4A/F^2 + 1) + (m + excluded) ≤ B / log (4B)` for `n` old steps and `m` new ones
(`exists_separated_primes`).

With `F = 2p`, `|E| ≤ 16 p`, `B = AK/F` and `K = 2^W` the condition reads roughly
`128 n log (4B) ≤ K` (together with `A ≥ p^2` and `B^3 > 8 A^2 + F^2`), that is `log A` small
compared with `2^W / W`. Since an insertion divides `A` by `F / K` and each ordinary stage
multiplies it by `K`, the schedule can stop `A` in a window `[A₀, A₀ K)` above the required
threshold `A₀`. At the insertion of a label position, `F` is of the order of the number of labels
and `A₀` is polynomial in `F` and `K`, so the condition holds for all large widths. At the
insertion of a plane position `F = 2P` is very large and `A₀ ≥ P^2`, so the condition needs
`2^W` large compared with `W log P`; this requires explicit upper bounds for the plane prime in
terms of the width, which the present statements of `simultaneous_projection` and
`roles_coding_lemma` do not give (see FORMALIZATION.md).
-/

open Finset
open scoped Classical

namespace CillerueloQuasiSidon

/-- A nonzero integer of absolute value below `B^3` has at most two prime divisors `≥ B`
in any finite set. -/
lemma card_prime_dvd_le_two (z : ℤ) (hz : z ≠ 0) (B : ℕ) (T : Finset ℕ)
    (hT : ∀ b ∈ T, b.Prime ∧ B ≤ b) (hB : z.natAbs < B ^ 3) :
    (T.filter fun b : ℕ => (b : ℤ) ∣ z).card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨x, hx, y, hy, w, hw, hxy, hxw, hyw⟩ := two_lt_card.1 h
  simp only [mem_filter] at hx hy hw
  have px := (hT x hx.1).1
  have py := (hT y hy.1).1
  have pw := (hT w hw.1).1
  have dx : x ∣ z.natAbs := Int.natCast_dvd.1 hx.2
  have dy : y ∣ z.natAbs := Int.natCast_dvd.1 hy.2
  have dw : w ∣ z.natAbs := Int.natCast_dvd.1 hw.2
  have hxy' : Nat.Coprime x y := (Nat.coprime_primes px py).2 hxy
  have hxyw : Nat.Coprime (x * y) w :=
    Nat.Coprime.mul_left ((Nat.coprime_primes px pw).2 hxw) ((Nat.coprime_primes py pw).2 hyw)
  have hdvd : x * y * w ∣ z.natAbs := hxyw.mul_dvd_of_dvd_of_dvd (hxy'.mul_dvd_of_dvd_of_dvd dx dy) dw
  have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hz) hdvd
  have h1 : B ^ 3 ≤ x * y * w := by
    have := (hT x hx.1).2; have := (hT y hy.1).2; have := (hT w hw.1).2
    calc B ^ 3 = B * B * B := by ring
      _ ≤ x * y * w := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  omega

/-- Integers in an interval of length `L` that are pairwise congruent modulo `Q₀ > 0` number at
most `L / Q₀ + 1`. -/
lemma card_congr_le (S : Finset ℤ) (lo : ℤ) (L Q₀ : ℕ) (hQ₀ : 0 < Q₀)
    (hS : ∀ x ∈ S, lo ≤ x ∧ x ≤ lo + L) (hcong : ∀ x ∈ S, ∀ y ∈ S, (Q₀ : ℤ) ∣ x - y) :
    S.card ≤ L / Q₀ + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  set x₀ := S.min' hne
  have hx₀ : x₀ ∈ S := min'_mem S hne
  have hmap : ∀ x ∈ S, ((x - x₀) / Q₀).toNat ∈ range (L / Q₀ + 1) := by
    intro x hx
    rw [mem_range]
    have h1 := (hS x hx).2
    have h2 := (hS x₀ hx₀).1
    have h3 : (x - x₀) / Q₀ ≤ (L : ℤ) / Q₀ := Int.ediv_le_ediv (by omega) (by omega)
    have h4 : ((L : ℤ) / Q₀) = ((L / Q₀ : ℕ) : ℤ) := (Int.natCast_div L Q₀).symm
    have h5 : ((x - x₀) / Q₀).toNat ≤ L / Q₀ := Int.toNat_le.2 (h4 ▸ h3)
    omega
  have hinj : Set.InjOn (fun x => ((x - x₀) / Q₀).toNat) ↑S := by
    intro x hx y hy hxy
    simp only at hxy
    have hx0 : x₀ ≤ x := min'_le S x hx
    have hy0 : x₀ ≤ y := min'_le S y hy
    obtain ⟨u, hu⟩ := hcong x hx x₀ hx₀
    obtain ⟨v, hv⟩ := hcong y hy x₀ hx₀
    have hQ : (0 : ℤ) < Q₀ := by exact_mod_cast hQ₀
    have hu' : (x - x₀) / Q₀ = u := by rw [hu]; exact Int.mul_ediv_cancel_left _ hQ.ne'
    have hv' : (y - x₀) / Q₀ = v := by rw [hv]; exact Int.mul_ediv_cancel_left _ hQ.ne'
    rw [hu', hv'] at hxy
    have hu0 : 0 ≤ u := by
      by_contra hneg; push Not at hneg
      have : (Q₀ : ℤ) * u < 0 := mul_neg_of_pos_of_neg hQ hneg
      omega
    have hv0 : 0 ≤ v := by
      by_contra hneg; push Not at hneg
      have : (Q₀ : ℤ) * v < 0 := mul_neg_of_pos_of_neg hQ hneg
      omega
    have : u = v := by omega
    subst this
    omega
  calc S.card ≤ (range (L / Q₀ + 1)).card := card_le_card_of_injOn _ hmap hinj
    _ = L / Q₀ + 1 := card_range _

/-- A violation of the separation condition for `Q₀ b`: a nonzero integer `a k - d`, `|k| ≤ 2A`,
`d ∈ E`, divisible by `Q₀ b`. -/
lemma not_separated_iff_dvd {Q a A : ℕ} {E : Finset ℤ} (hsmall : ∀ d ∈ E, |d| < a) :
    ¬ Separated Q a A E → ∃ d ∈ E, ∃ k : ℤ, |k| ≤ 2 * A ∧ (a : ℤ) * k - d ≠ 0 ∧
      (Q : ℤ) ∣ (a : ℤ) * k - d := by
  intro h
  unfold Separated at h
  push Not at h
  obtain ⟨d, hd, hd0, k, hk, hak⟩ := h
  refine ⟨d, hd, k, hk, ?_, ?_⟩
  · intro h0
    have hdk : d = a * k := by linarith
    have h1 := hsmall d hd
    rw [hdk] at h1 hd0
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at hd0
    · have : (a : ℤ) ≤ |(a : ℤ) * k| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ a)]
        exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hk0)
      linarith
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hak, sub_self]

/-- **Few bad primes.** Let `a` be coprime to `Q₀ > 0`, let every `d ∈ E` satisfy `|d| < a` and
`2 A a + |d| < B^3`, and let `T` consist of primes `≥ B`. Then at most `2 |E| (4A/Q₀ + 1)`
elements `b ∈ T` violate the separation condition for the modulus `Q₀ b`. -/
theorem card_not_separated_le (Q₀ a A B : ℕ) (E : Finset ℤ) (T : Finset ℕ)
    (hT : ∀ b ∈ T, b.Prime ∧ B ≤ b) (hQ₀ : 0 < Q₀) (hcop : Nat.Coprime a Q₀)
    (hsmall : ∀ d ∈ E, |d| < a) (hbig : ∀ d ∈ E, 2 * A * a + |d| < (B : ℤ) ^ 3) :
    (T.filter fun b => ¬ Separated (Q₀ * b) a A E).card ≤ 2 * (E.card * (4 * A / Q₀ + 1)) := by
  set P := ((Icc (-(2 * A : ℤ)) (2 * A)) ×ˢ E).filter fun q : ℤ × ℤ =>
    (Q₀ : ℤ) ∣ (a : ℤ) * q.1 - q.2 ∧ (a : ℤ) * q.1 - q.2 ≠ 0
  -- each bad prime divides some `a k - d` with `(k, d) ∈ P`
  have hsub : T.filter (fun b => ¬ Separated (Q₀ * b) a A E) ⊆
      P.biUnion fun q => T.filter fun b : ℕ => (b : ℤ) ∣ (a : ℤ) * q.1 - q.2 := by
    intro b hb
    rw [mem_filter] at hb
    obtain ⟨d, hd, k, hk, hne, hdvd⟩ := not_separated_iff_dvd hsmall hb.2
    push_cast at hdvd
    refine mem_biUnion.2 ⟨(k, d), ?_, ?_⟩
    · simp only [P, mem_filter, mem_product, mem_Icc]
      refine ⟨⟨⟨by rw [abs_le] at hk; linarith, by rw [abs_le] at hk; linarith⟩, hd⟩,
        dvd_trans (dvd_mul_right _ _) hdvd, hne⟩
    · rw [mem_filter]; exact ⟨hb.1, dvd_trans (dvd_mul_left _ _) hdvd⟩
  have hfib : ∀ q ∈ P, (T.filter fun b : ℕ => (b : ℤ) ∣ (a : ℤ) * q.1 - q.2).card ≤ 2 := by
    intro q hq
    simp only [P, mem_filter, mem_product, mem_Icc] at hq
    obtain ⟨⟨⟨hk1, hk2⟩, hd⟩, _, hne⟩ := hq
    refine card_prime_dvd_le_two _ hne B T hT ?_
    have h1 := hbig q.2 hd
    have hk : |q.1| ≤ 2 * A := abs_le.2 ⟨hk1, hk2⟩
    have : |(a : ℤ) * q.1 - q.2| ≤ 2 * A * a + |q.2| := by
      calc |(a : ℤ) * q.1 - q.2| ≤ |(a : ℤ) * q.1| + |q.2| := abs_sub _ _
        _ = a * |q.1| + |q.2| := by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ a)]
        _ ≤ a * (2 * A) + |q.2| := by gcongr
        _ = 2 * A * a + |q.2| := by ring
    have h2 : (((a : ℤ) * q.1 - q.2).natAbs : ℤ) < (B : ℤ) ^ 3 := by
      rw [Int.natCast_natAbs]; linarith
    exact_mod_cast h2
  -- the pairs `(k, d)`: for each `d` the `k` are congruent modulo `Q₀`
  have hP : P.card ≤ E.card * (4 * A / Q₀ + 1) := by
    have hPsub : P ⊆ E.biUnion fun d => ((Icc (-(2 * A : ℤ)) (2 * A)).filter fun k =>
        (Q₀ : ℤ) ∣ (a : ℤ) * k - d).image fun k => (k, d) := by
      intro q hq
      simp only [P, mem_filter, mem_product] at hq
      refine mem_biUnion.2 ⟨q.2, hq.1.2, mem_image.2 ⟨q.1, ?_, rfl⟩⟩
      rw [mem_filter]; exact ⟨hq.1.1, hq.2.1⟩
    refine (card_le_card hPsub).trans (card_biUnion_le.trans ?_)
    have hcopZ : IsCoprime (Q₀ : ℤ) (a : ℤ) := Nat.isCoprime_iff_coprime.2 hcop.symm
    calc ∑ d ∈ E, (((Icc (-(2 * A : ℤ)) (2 * A)).filter fun k =>
          (Q₀ : ℤ) ∣ (a : ℤ) * k - d).image fun k => (k, d)).card
        ≤ ∑ _d ∈ E, (4 * A / Q₀ + 1) := by
          refine sum_le_sum fun d _ => card_image_le.trans ?_
          refine card_congr_le _ (-(2 * A : ℤ)) (4 * A) Q₀ hQ₀ ?_ ?_
          · intro k hk
            simp only [mem_filter, mem_Icc] at hk
            constructor <;> push_cast <;> linarith [hk.1.1, hk.1.2]
          · intro x hx y hy
            simp only [mem_filter] at hx hy
            have : (Q₀ : ℤ) ∣ (a : ℤ) * (x - y) := by
              have := dvd_sub hx.2 hy.2
              rwa [show (a : ℤ) * x - d - ((a : ℤ) * y - d) = a * (x - y) by ring] at this
            exact hcopZ.dvd_of_dvd_mul_left this
      _ = E.card * (4 * A / Q₀ + 1) := by rw [sum_const, smul_eq_mul]
  calc (T.filter fun b => ¬ Separated (Q₀ * b) a A E).card
      ≤ ∑ q ∈ P, (T.filter fun b : ℕ => (b : ℤ) ∣ (a : ℤ) * q.1 - q.2).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _q ∈ P, 2 := sum_le_sum hfib
    _ = 2 * P.card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * (E.card * (4 * A / Q₀ + 1)) := Nat.mul_le_mul_left _ hP

/-- **Choosing the new prime steps.** Let the old steps `steps` be coprime to `Q₀ > 0`, with
`|d| < a` and `2 A a + |d| < B^3` for every old step `a` and every `d ∈ E`. If
`m + |excl| + |steps| · 2 |E| (4A/Q₀ + 1)` is at most the number of primes in `(B, 4B]`, then
there are `m` primes in `(B, 4B]`, none in `excl`, such that every old step satisfies the
separation condition for the modulus `Q₀ b` of each of them. -/
theorem exists_separated_primes (Q₀ A B m : ℕ) (E : Finset ℤ) (steps excl : Finset ℕ)
    (hQ₀ : 0 < Q₀) (hcop : ∀ a ∈ steps, Nat.Coprime a Q₀)
    (hsmall : ∀ a ∈ steps, ∀ d ∈ E, |d| < a)
    (hbig : ∀ a ∈ steps, ∀ d ∈ E, 2 * A * a + |d| < (B : ℤ) ^ 3)
    (hcount : m + excl.card + steps.card * (2 * (E.card * (4 * A / Q₀ + 1))) ≤
      ((Ioc B (4 * B)).filter Nat.Prime).card) :
    ∃ T ⊆ (Ioc B (4 * B)).filter Nat.Prime, T.card = m ∧ Disjoint T excl ∧
      ∀ b ∈ T, ∀ a ∈ steps, Separated (Q₀ * b) a A E := by
  set Pr := (Ioc B (4 * B)).filter Nat.Prime
  have hPr : ∀ b ∈ Pr, b.Prime ∧ B ≤ b := by
    intro b hb
    simp only [Pr, mem_filter, mem_Ioc] at hb
    exact ⟨hb.2, hb.1.1.le⟩
  set G := (Pr \ excl).filter fun b => ∀ a ∈ steps, Separated (Q₀ * b) a A E
  have hbad : Pr \ G ⊆ excl ∪ steps.biUnion fun a =>
      Pr.filter fun b => ¬ Separated (Q₀ * b) a A E := by
    intro b hb
    simp only [G, mem_sdiff, mem_filter, not_and, not_forall] at hb
    obtain ⟨hbP, hb⟩ := hb
    by_cases hx : b ∈ excl
    · exact mem_union_left _ hx
    · obtain ⟨a, ha, hns⟩ := hb ⟨hbP, hx⟩
      exact mem_union_right _ (mem_biUnion.2 ⟨a, ha, mem_filter.2 ⟨hbP, hns⟩⟩)
  have hbadcard : (Pr \ G).card ≤ excl.card + steps.card *
      (2 * (E.card * (4 * A / Q₀ + 1))) := by
    refine (card_le_card hbad).trans ((card_union_le _ _).trans ?_)
    refine Nat.add_le_add_left (card_biUnion_le.trans ?_) _
    calc ∑ a ∈ steps, (Pr.filter fun b => ¬ Separated (Q₀ * b) a A E).card
        ≤ ∑ _a ∈ steps, 2 * (E.card * (4 * A / Q₀ + 1)) := by
          refine sum_le_sum fun a ha => ?_
          exact card_not_separated_le Q₀ a A B E Pr hPr hQ₀ (hcop a ha) (hsmall a ha) (hbig a ha)
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hGsub : G ⊆ Pr := fun b hb => (mem_sdiff.1 (mem_filter.1 hb).1).1
  have hG : m ≤ G.card := by
    have h1 := card_sdiff_add_card_eq_card hGsub
    omega
  obtain ⟨T, hTG, hTcard⟩ := exists_subset_card_eq hG
  refine ⟨T, hTG.trans hGsub, hTcard, ?_, ?_⟩
  · rw [disjoint_left]
    intro b hb hbx
    exact (mem_sdiff.1 (mem_filter.1 (hTG hb)).1).2 hbx
  · intro b hb
    exact (mem_filter.1 (hTG hb)).2

/-- The same with the count of primes replaced by `B / log (4B)` (`primes_mul_log_ge`), for
`B ≥ 10^8`. -/
theorem exists_separated_primes_of_log (Q₀ A B m : ℕ) (E : Finset ℤ) (steps excl : Finset ℕ)
    (hQ₀ : 0 < Q₀) (hcop : ∀ a ∈ steps, Nat.Coprime a Q₀)
    (hsmall : ∀ a ∈ steps, ∀ d ∈ E, |d| < a)
    (hbig : ∀ a ∈ steps, ∀ d ∈ E, 2 * A * a + |d| < (B : ℤ) ^ 3) (hB : 10 ^ 8 ≤ B)
    (hcount : ((m + excl.card + steps.card * (2 * (E.card * (4 * A / Q₀ + 1))) : ℕ) : ℝ) *
      Real.log ((4 * B : ℕ) : ℝ) ≤ B) :
    ∃ T ⊆ (Ioc B (4 * B)).filter Nat.Prime, T.card = m ∧ Disjoint T excl ∧
      ∀ b ∈ T, ∀ a ∈ steps, Separated (Q₀ * b) a A E := by
  refine exists_separated_primes Q₀ A B m E steps excl hQ₀ hcop hsmall hbig ?_
  have h1 := primes_mul_log_ge B hB
  have hlog : 0 < Real.log ((4 * B : ℕ) : ℝ) := by
    apply Real.log_pos
    have : (1 : ℝ) < ((4 * B : ℕ) : ℝ) := by
      have : 1 < 4 * B := by omega
      exact_mod_cast this
    exact this
  have := le_trans hcount h1
  have := le_of_mul_le_mul_right this hlog
  exact_mod_cast this

end CillerueloQuasiSidon
