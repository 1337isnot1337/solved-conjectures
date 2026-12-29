import Conjectures.HallTenenbaumMinimum.Sieve
import Conjectures.HallTenenbaumMinimum.Draws

/-!
# Hall–Tenenbaum minimum: counting the integers with a given record

A record gives, at each prime `p` of a finite set `Q`, either nothing or a pair `(i, e)`. The
pair requires `p ^ e ∣ n + h i`. At the primes of a sieving set `𝒮` the empty entry requires
instead that `p` divides no shift. `count_record` is the upper half of the sieve estimate (3) of
`SIEVE.md` for these integers, and `exists_sub_exponents` is the greedy choice of a divisor in
Section 3 of `SIEVE.md`.
-/

namespace HallTenenbaumMinimum

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- The modulus prescribed by one entry of a record. -/
def modOf (p : ℕ) (t : Option (ι × ℕ)) : ℕ := t.elim 1 (fun ie => p ^ ie.2)

/-- The integers of `(u, v]` with the record `r`. -/
noncomputable def recordSet (h : ι → ℕ) (Q 𝒮 : Finset ℕ) (r : ℕ → Option (ι × ℕ)) (u v : ℕ) :
    Finset ℕ :=
  (Ioc u v).filter (fun n => (∀ p ∈ Q, ∀ ie ∈ r p, p ^ ie.2 ∣ n + h ie.1) ∧
    ∀ p ∈ 𝒮.filter (fun p => r p = none), ¬ ∃ i, p ∣ n + h i)

omit [Fintype ι] in
theorem modOf_pos {p : ℕ} (hp : 0 < p) (t : Option (ι × ℕ)) : 0 < modOf p t := by
  rcases t with _ | ⟨i, e⟩
  · exact one_pos
  · exact pow_pos hp e

/-- **Counting a record.** -/
theorem count_record {E : ℕ} (hE : SieveBound (Fintype.card ι) E) {h : ι → ℕ}
    (hh : Function.Injective h) {P : ℕ} (hPk : 2 * Fintype.card ι ≤ P) (hPh : ∀ i, h i < P)
    {Q 𝒮 : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (h𝒮Q : 𝒮 ⊆ Q) (h𝒮 : ∀ p ∈ 𝒮, P < p) {z : ℕ}
    (hz : 2 ≤ z) (h𝒮z : 𝒮 ⊆ Nat.primesLE z) (r : ℕ → Option (ι × ℕ)) {u v : ℕ} (huv : u ≤ v) :
    ((recordSet h Q 𝒮 r u v).card : ℝ) ≤
      2 * ((((v : ℝ) - u) / ∏ p ∈ Q, (modOf p (r p) : ℝ)) *
        ∏ p ∈ 𝒮.filter (fun p => r p = none), (1 - (Fintype.card ι : ℝ) / p)) + (z : ℝ) ^ E := by
  have hB : Classes (fun n => ∀ p ∈ Q, ∀ ie ∈ r p, p ^ ie.2 ∣ n + h ie.1)
      (∏ p ∈ Q, modOf p (r p)) (∏ p ∈ Q, 1) := by
    apply classes_forall Q (H := fun p n => ∀ ie ∈ r p, p ^ ie.2 ∣ n + h ie.1)
    · intro p hp
      rcases hrp : r p with _ | ⟨i, e⟩
      · exact classes_true.congr fun n => by simp
      · exact (classes_dvd (p ^ e) (h i) (pow_pos (hQ p hp).pos e)).congr fun n => by simp
    · intro p hp p' hp' hne
      rcases r p with _ | ⟨i, e⟩ <;> rcases r p' with _ | ⟨i', e'⟩ <;>
        simp only [modOf, Option.elim, Nat.coprime_one_left_eq_true, Nat.coprime_one_right_eq_true]
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hQ p hp) (hQ p' hp')).2 hne)
  rw [prod_const_one] at hB
  have h2 := (hE z hz (𝒮.filter (fun p => r p = none))
    (fun p hp => h𝒮z (mem_filter.1 hp).1)
    (fun p hp => lt_of_le_of_lt hPk (h𝒮 p (mem_filter.1 hp).1))
    (fun p n => ∃ i, p ∣ n + h i) (fun _ => Fintype.card ι)
    (fun p hp => ⟨classes_exists hh (hQ p (h𝒮Q (mem_filter.1 hp).1)).pos
      (fun i => (hPh i).trans (h𝒮 p (mem_filter.1 hp).1)), le_rfl⟩) _ _ _ hB
    (fun p hp => by
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      apply Nat.Coprime.prod_left
      intro p' hp'
      rcases hr : r p' with _ | ⟨i, e⟩
      · exact Nat.coprime_one_left _
      · apply Nat.Coprime.pow_left
        refine (Nat.coprime_primes (hQ p' hp') (hQ p (h𝒮Q hp1))).2 ?_
        rintro rfl
        rw [hp2] at hr
        exact absurd hr (by simp)) u v huv).2
  have e1 : recordSet h Q 𝒮 r u v = (Ioc u v).filter (fun n =>
      (∀ p ∈ Q, ∀ ie ∈ r p, p ^ ie.2 ∣ n + h ie.1) ∧
      ∀ p ∈ 𝒮.filter (fun p => r p = none), ¬ ∃ i, p ∣ n + h i) := rfl
  rw [e1]
  convert h2 using 1
  · congr 2
    ext n
    simp only [mem_filter]
  · simp only [Nat.cast_prod, Nat.cast_one, one_mul]

/-- **Greedy choice of sub-exponents.** If a product of powers of primes at most `M` exceeds `X`,
lowering the exponents gives a product in `(X, X M]`. -/
theorem exists_sub_exponents {X M : ℝ} (hX : 1 ≤ X) (W : Finset ℕ) (hW : ∀ p ∈ W, 1 ≤ p ∧ (p : ℝ) ≤ M)
    (e : ℕ → ℕ) (he : X < ∏ p ∈ W, (p : ℝ) ^ e p) :
    ∃ a : ℕ → ℕ, (∀ p, a p ≤ e p) ∧ (∀ p ∉ W, a p = 0) ∧ X < ∏ p ∈ W, (p : ℝ) ^ a p ∧
      ∏ p ∈ W, (p : ℝ) ^ a p ≤ X * M := by
  induction W using Finset.induction_on with
  | empty => simp at he; linarith
  | insert w W hw ih =>
    have hW' : ∀ p ∈ W, 1 ≤ p ∧ (p : ℝ) ≤ M := fun p hp => hW p (mem_insert_of_mem hp)
    obtain ⟨hw1, hwM⟩ := hW w (mem_insert_self _ _)
    have hw1' : (1 : ℝ) ≤ w := by exact_mod_cast hw1
    by_cases h1 : X < ∏ p ∈ W, (p : ℝ) ^ e p
    · obtain ⟨a, ha1, ha2, ha3, ha4⟩ := ih hW' h1
      refine ⟨a, ha1, fun p hp => ha2 p (fun h => hp (mem_insert_of_mem h)), ?_, ?_⟩
      · rw [prod_insert hw, ha2 w hw, pow_zero, one_mul]; exact ha3
      · rw [prod_insert hw, ha2 w hw, pow_zero, one_mul]; exact ha4
    · push Not at h1
      rw [prod_insert hw] at he
      set R := ∏ p ∈ W, (p : ℝ) ^ e p with hR
      have hR0 : 0 < R := prod_pos fun p hp => by have := (hW' p hp).1; positivity
      have hex : ∃ c, X < (w : ℝ) ^ c * R := ⟨e w, he⟩
      set c := Nat.find hex with hc
      have hc1 : X < (w : ℝ) ^ c * R := Nat.find_spec hex
      have hce : c ≤ e w := Nat.find_min' hex he
      have hc0 : c ≠ 0 := by
        intro h0
        rw [h0, pow_zero, one_mul] at hc1
        linarith
      have hc2 : (w : ℝ) ^ (c - 1) * R ≤ X := by
        have := Nat.find_min hex (show c - 1 < c by omega)
        push Not at this; exact this
      refine ⟨Function.update (fun p => if p ∈ W then e p else 0) w c, fun p => ?_, fun p hp => ?_,
        ?_, ?_⟩
      · by_cases hpw : p = w
        · subst hpw; rw [Function.update_self]; exact hce
        · rw [Function.update_of_ne hpw]; split_ifs <;> omega
      · rw [Function.update_of_ne (by rintro rfl; exact hp (mem_insert_self _ _))]
        rw [ite_eq_right (fun h => hp (mem_insert_of_mem h))]
      · have e2 : ∏ p ∈ insert w W, (p : ℝ) ^ (Function.update (fun p => if p ∈ W then e p else 0)
            w c p) = (w : ℝ) ^ c * R := by
          rw [prod_insert hw, Function.update_self]
          congr 1
          apply prod_congr rfl
          intro p hp
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hp hw), ite_eq_left hp]
        rw [e2]; exact hc1
      · have e2 : ∏ p ∈ insert w W, (p : ℝ) ^ (Function.update (fun p => if p ∈ W then e p else 0)
            w c p) = (w : ℝ) * ((w : ℝ) ^ (c - 1) * R) := by
          rw [prod_insert hw, Function.update_self, ← mul_assoc, ← pow_succ',
            Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hc0)]
          congr 1
          apply prod_congr rfl
          intro p hp
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hp hw), ite_eq_left hp]
        rw [e2, mul_comm X]
        exact mul_le_mul hwM hc2 (by positivity) (by linarith)

end HallTenenbaumMinimum
