import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Odd-order squaring, centralizers, subgroup sizes and sign correction
-/

namespace PermExpanders

open Subgroup
open scoped Classical

section OddOrderSquaring

/-- In a finite group of odd order, `x ↦ x^2` is bijective (inverse `x ↦ x^((|G|+1)/2)`). -/
theorem sq_bijective_of_odd_card {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Fintype.card G)) : Function.Bijective (fun x : G => x * x) := by
  have hinv : Function.LeftInverse (fun x : G => x ^ ((Fintype.card G + 1) / 2))
      (fun x : G => x * x) := by
    intro x
    have h2 : 2 * ((Fintype.card G + 1) / 2) = Fintype.card G + 1 := by
      rcases hodd with ⟨k, hk⟩
      omega
    calc
      (x * x) ^ ((Fintype.card G + 1) / 2)
          = (x ^ 2) ^ ((Fintype.card G + 1) / 2) := by rw [sq]
      _ = x ^ (2 * ((Fintype.card G + 1) / 2)) := by rw [← pow_mul]
      _ = x ^ (Fintype.card G + 1) := by rw [h2]
      _ = x ^ Fintype.card G * x := by rw [pow_succ]
      _ = 1 * x := by rw [pow_card_eq_one]
      _ = x := one_mul x
  exact (Finite.injective_iff_bijective).mp hinv.injective

/-- In an odd-order finite group, `x * u * x = v` has at most one solution `x`
(`accuracy.md`, odd-order collision rule). -/
theorem odd_card_eq_of_mul_mul_eq {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (u v x y : G)
    (hx : x * u * x = v) (hy : y * u * y = v) : x = y := by
  have hsq : (x * u) * (x * u) = (y * u) * (y * u) := by
    calc
      (x * u) * (x * u) = (x * u * x) * u := by group
      _ = v * u := by rw [hx]
      _ = (y * u * y) * u := by rw [hy]
      _ = (y * u) * (y * u) := by group
  have hxu : x * u = y * u := (sq_bijective_of_odd_card hodd).1 hsq
  exact mul_right_cancel hxu

end OddOrderSquaring

section BrauerFowler

/-- Involution-pair fiber bound (`rounding.md`): if `x₁, y₁, x₂, y₂` are involutions
with `x₁ * y₁ = g = x₂ * y₂`, then `x₁⁻¹ * x₂ ∈ centralizer {g}` and `y₂ = x₂⁻¹ * g`. -/
theorem involution_pair_centralizer {Q : Type*} [Group Q]
    {x₁ y₁ x₂ y₂ g : Q}
    (hx₁ : x₁ * x₁ = 1) (hy₁ : y₁ * y₁ = 1)
    (hx₂ : x₂ * x₂ = 1) (hy₂ : y₂ * y₂ = 1)
    (h1 : x₁ * y₁ = g) (h2 : x₂ * y₂ = g) :
    x₁⁻¹ * x₂ ∈ Subgroup.centralizer ({g} : Set Q) := by
  rw [Subgroup.mem_centralizer_iff]
  intro z hz
  simp only [Set.mem_singleton_iff] at hz
  subst z
  have hx1_inv : x₁⁻¹ = x₁ := inv_eq_of_mul_eq_one_right hx₁
  have hy1_inv : y₁⁻¹ = y₁ := inv_eq_of_mul_eq_one_right hy₁
  have hx2_inv : x₂⁻¹ = x₂ := inv_eq_of_mul_eq_one_right hx₂
  have hy2_inv : y₂⁻¹ = y₂ := inv_eq_of_mul_eq_one_right hy₂
  have hconj1 : x₁ * g * x₁ = g⁻¹ := by
    rw [← h1, mul_inv_rev, hx1_inv, hy1_inv]
    calc
      x₁ * (x₁ * y₁) * x₁ = (x₁ * x₁) * y₁ * x₁ := by group
      _ = y₁ * x₁ := by rw [hx₁, one_mul]
  have hconj2 : x₂ * g * x₂ = g⁻¹ := by
    rw [← h2, mul_inv_rev, hx2_inv, hy2_inv]
    calc
      x₂ * (x₂ * y₂) * x₂ = (x₂ * x₂) * y₂ * x₂ := by group
      _ = y₂ * x₂ := by rw [hx₂, one_mul]
  rw [hx1_inv]
  calc
    g * (x₁ * x₂) = (x₁ * x₁) * g * (x₁ * x₂) := by rw [hx₁, one_mul]
    _ = x₁ * (x₁ * g * x₁) * x₂ := by group
    _ = x₁ * g⁻¹ * x₂ := by rw [hconj1]
    _ = x₁ * (x₂ * g * x₂) * x₂ := by rw [hconj2]
    _ = x₁ * x₂ * g * (x₂ * x₂) := by group
    _ = (x₁ * x₂) * g := by rw [hx₂, mul_one]

/-- Brauer–Fowler counting lemma (`rounding.md`): if `C` is a set of involutions in
a finite group `Q` of order `s` with `|C| = f` and `f * (f - 1) > (s - 1) * (L - 1)`,
then some nonidentity `g ∈ Q` has `|centralizer {g}| ≥ L`. -/
theorem brauer_fowler_centralizer {Q : Type*} [Group Q] [Fintype Q] [DecidableEq Q]
    (C : Finset Q) (hC : ∀ x ∈ C, x * x = 1)
    (L : ℕ) (hL : 1 ≤ L)
    (hf : (Fintype.card Q - 1) * (L - 1) < C.card * (C.card - 1)) :
    ∃ g : Q, g ≠ 1 ∧ L ≤ Fintype.card (Subgroup.centralizer ({g} : Set Q)) := by
  classical
  by_contra hall
  push Not at hall
  let pairs : Finset (Q × Q) := (C ×ˢ C).filter (fun p => p.1 ≠ p.2)
  have hpairs_card : pairs.card = C.card * (C.card - 1) := by
    have hdiag : ((C ×ˢ C).filter (fun p => p.1 = p.2)).card = C.card := by
      have : (C ×ˢ C).filter (fun p => p.1 = p.2) = C.image (fun x => (x, x)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
        · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
      rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have hsplit := Finset.card_filter_add_card_filter_not (s := C ×ˢ C) (fun p => p.1 = p.2)
    simp only [Finset.card_product] at hsplit
    have hle : C.card ≤ C.card * C.card := Nat.le_mul_self C.card
    have hsub : C.card * C.card - C.card = C.card * (C.card - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    change ((C ×ˢ C).filter (fun p => ¬p.1 = p.2)).card = C.card * (C.card - 1)
    omega
  let nonid : Finset Q := Finset.univ.erase 1
  have hnonid_card : nonid.card = Fintype.card Q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ]
  have hmaps : ∀ p ∈ pairs, p.1 * p.2 ∈ nonid := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_product] at hp
    simp only [nonid, Finset.mem_erase, Finset.mem_univ, and_true]
    intro hmul
    have h1 := hC p.1 hp.1.1
    have h2 : p.1 = p.2 := by
      calc
        p.1 = p.1 * (p.1 * p.2) := by rw [hmul, mul_one]
        _ = (p.1 * p.1) * p.2 := by group
        _ = p.2 := by rw [h1, one_mul]
    exact hp.2 h2
  have hfiber : ∀ g ∈ nonid, (pairs.filter (fun p => p.1 * p.2 = g)).card ≤ L - 1 := by
    intro g hg
    have hg1 : g ≠ 1 := (Finset.mem_erase.mp hg).1
    have hcg : Fintype.card (Subgroup.centralizer ({g} : Set Q)) ≤ L - 1 := by
      have := hall g hg1
      omega
    set fib := pairs.filter (fun p => p.1 * p.2 = g)
    rcases fib.eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
    · simp [hemp]
    · have hp₀_mem := Finset.mem_filter.mp hp₀
      have hp₀_p := Finset.mem_filter.mp hp₀_mem.1
      have hp₀_prod := Finset.mem_product.mp hp₀_p.1
      have hcard_le : fib.card ≤ Fintype.card (Subgroup.centralizer ({g} : Set Q)) := by
        refine Finset.card_le_card_of_injOn
          (fun p => if hp : p ∈ fib then
            ⟨p₀.1⁻¹ * p.1, involution_pair_centralizer
              (hC _ hp₀_prod.1) (hC _ hp₀_prod.2)
              (hC _ (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)
              (hC _ (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2)
              hp₀_mem.2 (Finset.mem_filter.mp hp).2⟩
            else 1)
          (fun _ _ => Finset.mem_univ _) ?_
        intro p₁ hp₁ p₂ hp₂ heq
        change p₁ ∈ fib at hp₁
        change p₂ ∈ fib at hp₂
        simp only [dite_eq_left hp₁, dite_eq_left hp₂] at heq
        have hfst : p₁.1 = p₂.1 := mul_left_cancel (Subtype.mk.inj heq)
        have hmul1 : p₁.1 * p₁.2 = g := (Finset.mem_filter.mp hp₁).2
        have hmul2 : p₂.1 * p₂.2 = g := (Finset.mem_filter.mp hp₂).2
        have hsnd : p₁.2 = p₂.2 :=
          mul_left_cancel (a := p₁.1) (by rw [hmul1, hfst, hmul2])
        exact Prod.ext hfst hsnd
      exact hcard_le.trans hcg
  have hsum : pairs.card = ∑ g ∈ nonid, (pairs.filter (fun p => p.1 * p.2 = g)).card := by
    exact Finset.card_eq_sum_card_fiberwise (f := fun p : Q × Q => p.1 * p.2) hmaps
  have hbound : pairs.card ≤ nonid.card * (L - 1) := by
    rw [hsum]
    calc
      ∑ g ∈ nonid, (pairs.filter (fun p => p.1 * p.2 = g)).card
          ≤ ∑ _g ∈ nonid, (L - 1) := Finset.sum_le_sum hfiber
      _ = nonid.card * (L - 1) := by simp
  rw [hpairs_card, hnonid_card] at hbound
  omega

end BrauerFowler

section FixedAccuracyNoFeitThompson

/-- Subgroup or element with large order (`rounding.md` for fixed `L`):
If `|G| ≥ L^L` with `L ≥ 2`, then either `G` contains an element of order `≥ L`
or `G` contains a subgroup of order in `[L, L^2]`. The size assumption depends on L. -/
theorem exists_large_order_or_medium_subgroup {G : Type*} [Group G] [Fintype G]
    (L : ℕ) (hL : 2 ≤ L) (hcard : L ^ L ≤ Fintype.card G) :
    (∃ g : G, L ≤ orderOf g) ∨
    (∃ H : Subgroup G, L ≤ Fintype.card H ∧ Fintype.card H ≤ L ^ 2) := by
  classical
  by_cases hbigp : ∃ p : ℕ, p.Prime ∧ p ∣ Fintype.card G ∧ L ≤ p
  · rcases hbigp with ⟨p, hp, hdvd, hLp⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hdvd
    exact Or.inl ⟨g, hg ▸ hLp⟩
  · push Not at hbigp
    -- Every prime factor of |G| is < L. Since there are at most L primes < L,
    -- some prime power p^(factorization p) dividing |G| must be ≥ L.
    have hcard_pos : 0 < Fintype.card G := lt_of_lt_of_le (pow_pos (by omega) L) hcard
    have hex_pp : ∃ p : ℕ, p.Prime ∧ p < L ∧ L ≤ p ^ ((Fintype.card G).factorization p) := by
      by_contra hno
      push Not at hno
      have hprod : Fintype.card G =
          ∏ p ∈ (Fintype.card G).primeFactors, p ^ ((Fintype.card G).factorization p) :=
        (Nat.prod_primeFactors_pow_factorization hcard_pos.ne')
      have hsub : (Fintype.card G).primeFactors ⊆ Finset.range L := by
        intro p hp
        rw [Finset.mem_range]
        exact hbigp p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
      have hpf_card : (Fintype.card G).primeFactors.card ≤ L := by
        calc
          (Fintype.card G).primeFactors.card ≤ (Finset.range L).card :=
            Finset.card_le_card hsub
          _ = L := Finset.card_range L
      have hlt : Fintype.card G < L ^ L := by
        rw [hprod]
        calc
          ∏ p ∈ (Fintype.card G).primeFactors, p ^ ((Fintype.card G).factorization p)
              ≤ ∏ _p ∈ (Fintype.card G).primeFactors, (L - 1) := by
                refine Finset.prod_le_prod fun p hp => ?_
                have hp_prime := Nat.prime_of_mem_primeFactors hp
                have hp_lt := hbigp p hp_prime (Nat.dvd_of_mem_primeFactors hp)
                have := hno p hp_prime hp_lt
                omega
          _ = (L - 1) ^ (Fintype.card G).primeFactors.card := by simp
          _ ≤ (L - 1) ^ L := Nat.pow_le_pow_right (by omega) hpf_card
          _ < L ^ L := Nat.pow_lt_pow_left (by omega) (by omega)
      omega
    rcases hex_pp with ⟨p, hp, hpL, hpp⟩
    have : Fact p.Prime := ⟨hp⟩

    -- Find minimal b such that L ≤ p^b ≤ p^a; then p^b < p * L < L^2.
    have hex_b : ∃ b : ℕ, b ≤ (Fintype.card G).factorization p ∧ L ≤ p ^ b ∧ p ^ b ≤ L ^ 2 := by
      let S : Set ℕ := {b | L ≤ p ^ b}
      have hne : S.Nonempty := ⟨(Fintype.card G).factorization p, hpp⟩
      let b := Nat.find hne
      have hb_ge : L ≤ p ^ b := Nat.find_spec hne
      have hb_le : b ≤ (Fintype.card G).factorization p := Nat.find_min' hne hpp
      have hb_pos : 0 < b := by
        by_contra h0
        have hb0 : b = 0 := by omega
        rw [hb0, pow_zero] at hb_ge
        omega
      have hprev : p ^ (b - 1) < L := by
        have hlt := Nat.find_min hne (show b - 1 < b by omega)
        exact not_le.mp hlt
      have hb_ub : p ^ b ≤ L ^ 2 := by
        calc
          p ^ b = p ^ (b - 1) * p := by
            rw [← pow_succ, Nat.sub_add_cancel hb_pos]
          _ ≤ L * L := Nat.mul_le_mul hprev.le hpL.le
          _ = L ^ 2 := (sq L).symm
      exact ⟨b, hb_le, hb_ge, hb_ub⟩
    rcases hex_b with ⟨b, hba, hpb_ge, hpb_le⟩
    have hdvdG : p ^ b ∣ Nat.card G := by
      rw [Nat.card_eq_fintype_card]
      exact (pow_dvd_pow p hba).trans (Nat.ordProj_dvd (Fintype.card G) p)
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime p hdvdG
    rw [Nat.card_eq_fintype_card] at hH
    exact Or.inr ⟨H, by omega, by omega⟩

end FixedAccuracyNoFeitThompson

section SignCorrectionIdentity

/-- Exact group-algebra sign-correction identity (`rounding.md`):
starting with `T ∩ T⁻¹`, and for each `a ∈ T \ T⁻¹` including both `a` and `a⁻¹`
when `σ a = 1` and neither when `σ a = -1`, the resulting set `S` is inverse-closed
and satisfies `2·1_{x∈S} - 1_{x∈T} - 1_{x⁻¹∈T} = ∑_{a ∈ T\T⁻¹} σ(a)·(1_{x=a} + 1_{x=a⁻¹})`. -/
theorem sign_correction_identity {G : Type*} [Group G] [DecidableEq G]
    (T : Finset G) (σ : G → ℤ) (hσ : ∀ a, σ a = 1 ∨ σ a = -1) :
    let U := T.filter (fun a => a⁻¹ ∉ T)
    let S := (T.filter (fun a => a⁻¹ ∈ T)) ∪
      (U.filter (fun a => σ a = 1)) ∪
      ((U.filter (fun a => σ a = 1)).image Inv.inv)
    (∀ x : G, x ∈ S ↔ x⁻¹ ∈ S) ∧
    ∀ x : G,
      (2 : ℤ) * (if x ∈ S then 1 else 0) -
        (if x ∈ T then 1 else 0) - (if x⁻¹ ∈ T then 1 else 0) =
      ∑ a ∈ U, σ a * ((if x = a then 1 else 0) + (if x = a⁻¹ then 1 else 0)) := by
  intro U S
  have hset (x : G) : x ∈ S ↔ (x ∈ T ∧ x⁻¹ ∈ T) ∨
      (x ∈ U ∧ σ x = 1) ∨ (x⁻¹ ∈ U ∧ σ x⁻¹ = 1) := by
    have hi : x ∈ (U.filter fun a => σ a = 1).image Inv.inv ↔ x⁻¹ ∈ U ∧ σ x⁻¹ = 1 := by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [inv_inv]
        exact Finset.mem_filter.mp hy
      · exact fun h => ⟨x⁻¹, Finset.mem_filter.mpr h, inv_inv x⟩
    simp only [S, Finset.mem_union, hi, Finset.mem_filter, or_assoc]
  refine ⟨?_, ?_⟩
  · intro x
    rw [hset, hset, inv_inv]
    tauto
  · intro x
    have hi (a : G) : (x = a⁻¹) ↔ (x⁻¹ = a) :=
      ⟨fun h => by simp [h], fun h => by simp [← h]⟩
    simp_rw [mul_add, hi, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    by_cases hx : x ∈ T <;> by_cases hi : x⁻¹ ∈ T <;>
      rcases hσ x with h | h <;> rcases hσ x⁻¹ with h' | h' <;>
      simp [hset, U, hx, hi, h, h']


end SignCorrectionIdentity

end PermExpanders
