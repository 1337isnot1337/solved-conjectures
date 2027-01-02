import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Admissible sets (`balanced-partitions.md`)

A finite set of integers is *admissible* if it omits a residue class modulo every prime.

* `Dmax h`: the largest size of an admissible subset of `[1,h]`.
* `Adiam k`: the least diameter of an admissible set of `k` integers.
* `DC C h`: the largest size of a subset of `[1,h]` omitting a class at every prime of `C`.

Proved here: `Adiam k ≤ h - 1 ↔ k ≤ Dmax h` (`adiam_le_iff`), and the intersection bound of the
written proof, `ℓ · D_R(h) D_B(h) ≤ D(ℓ) (h + ℓ - 1)²` whenever every prime up to `X ≥ ℓ` is red
or blue (`intersection_bound`).
-/

namespace Erdos467TwoPrimeCovers

open Finset

/-- `S` omits a residue class modulo every prime satisfying `C`. -/
def AdmissibleFor (C : ℕ → Prop) (S : Finset ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → C p → ∃ a : ℤ, ∀ s ∈ S, ¬ s ≡ a [ZMOD p]

/-- `S` omits a residue class modulo every prime. -/
def Admissible (S : Finset ℤ) : Prop := AdmissibleFor (fun _ => True) S

/-- `D_C(h)`: the largest size of a subset of `[1,h]` omitting a class at every prime of `C`. -/
noncomputable def DC (C : ℕ → Prop) (h : ℕ) : ℕ := by
  classical exact (((Icc (1 : ℤ) h).powerset).filter (AdmissibleFor C)).sup card

/-- `D(h)`: the largest size of an admissible subset of `[1,h]`. -/
noncomputable def Dmax (h : ℕ) : ℕ := DC (fun _ => True) h

/-- `A(k)`: the least diameter of an admissible set of `k` integers. -/
noncomputable def Adiam (k : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ S : Finset ℤ, Admissible S ∧ S.card = k ∧ ∃ m : ℤ, S ⊆ Icc m (m + d)}

theorem AdmissibleFor.mono {C : ℕ → Prop} {S T : Finset ℤ} (h : AdmissibleFor C T)
    (hST : S ⊆ T) : AdmissibleFor C S := by
  intro p hp hC
  obtain ⟨a, ha⟩ := h p hp hC
  exact ⟨a, fun s hs => ha s (hST hs)⟩

/-- Pigeonhole: fewer than `p` integers omit a class modulo `p`. -/
theorem exists_class_avoid {S : Finset ℤ} {p : ℕ} (hS : S.card < p) :
    ∃ a : ℤ, ∀ s ∈ S, ¬ s ≡ a [ZMOD p] := by
  classical
  have h1 : (S.image (fun s => s % (p : ℤ))).card < (Ico (0 : ℤ) p).card := by
    simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]
    exact lt_of_le_of_lt card_image_le hS
  obtain ⟨a, ha, hna⟩ := exists_mem_notMem_of_card_lt_card h1
  refine ⟨a, fun s hs hsa => hna ?_⟩
  rw [mem_image]
  refine ⟨s, hs, ?_⟩
  rw [mem_Ico] at ha
  have : s % p = a % p := hsa
  rw [this, Int.emod_eq_of_lt ha.1 ha.2]

theorem AdmissibleFor.translate {C : ℕ → Prop} {S : Finset ℤ} (h : AdmissibleFor C S) (t : ℤ) :
    AdmissibleFor C (S.map (addRightEmbedding t)) := by
  intro p hp hC
  obtain ⟨a, ha⟩ := h p hp hC
  refine ⟨a + t, fun s hs hst => ?_⟩
  rw [mem_map] at hs
  obtain ⟨s', hs', rfl⟩ := hs
  simp only [addRightEmbedding_apply] at hst
  exact ha s' hs' (Int.ModEq.add_right_cancel' t hst)

theorem le_DC {C : ℕ → Prop} {h : ℕ} {S : Finset ℤ} (hS : S ⊆ Icc 1 h)
    (hadm : AdmissibleFor C S) : S.card ≤ DC C h := by
  classical
  unfold DC
  exact le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hS, hadm⟩)

theorem exists_DC (C : ℕ → Prop) (h : ℕ) :
    ∃ S : Finset ℤ, S ⊆ Icc 1 h ∧ AdmissibleFor C S ∧ S.card = DC C h := by
  classical
  have hne : (((Icc (1 : ℤ) h).powerset).filter (AdmissibleFor C)).Nonempty :=
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, fun p _ _ => ⟨0, by simp⟩⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_mem_eq_sup _ hne card
  rw [mem_filter, mem_powerset] at hS
  refine ⟨S, hS.1, hS.2, ?_⟩
  unfold DC; rw [hmax]

/-- There are admissible sets of every size (`1 + j · k!`, `0 ≤ j < k`). -/
theorem exists_admissible (k : ℕ) : ∃ S : Finset ℤ, Admissible S ∧ S.card = k ∧
    S ⊆ Icc 1 (1 + k * k.factorial) := by
  classical
  let f : ℕ → ℤ := fun j => 1 + j * k.factorial
  have hinj : Function.Injective f := by
    intro i j hij
    simp only [f, add_right_inj] at hij
    have hk : (k.factorial : ℤ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    exact_mod_cast mul_right_cancel₀ hk hij
  refine ⟨(range k).map ⟨f, hinj⟩, ?_, by simp, ?_⟩
  · intro p hp _
    by_cases hpk : p ≤ k
    · refine ⟨0, fun s hs hs0 => ?_⟩
      rw [mem_map] at hs
      obtain ⟨j, -, rfl⟩ := hs
      have hdvd : (p : ℤ) ∣ (k.factorial : ℤ) := by
        exact_mod_cast Nat.dvd_factorial hp.pos hpk
      have h1 : (p : ℤ) ∣ 1 + j * k.factorial := by
        have := Int.ModEq.dvd hs0.symm
        simpa [f] using this
      have h2 : (p : ℤ) ∣ 1 := by
        have := dvd_sub h1 (dvd_mul_of_dvd_right hdvd (j : ℤ))
        simpa using this
      have : p ∣ 1 := by exact_mod_cast h2
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
    · exact exists_class_avoid (by simp; omega)
  · intro s hs
    rw [mem_map] at hs
    obtain ⟨j, hj, rfl⟩ := hs
    rw [mem_range] at hj
    simp only [f, mem_Icc, Function.Embedding.coeFn_mk]
    constructor
    · have : (0 : ℤ) ≤ j * k.factorial := by positivity
      linarith
    · have : (j : ℤ) * k.factorial ≤ k * k.factorial := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (by positivity)
      linarith

/-- `A(k) ≤ h - 1` exactly when `D(h) ≥ k`. -/
theorem adiam_le_iff {k h : ℕ} (hh : 1 ≤ h) : Adiam k ≤ h - 1 ↔ k ≤ Dmax h := by
  classical
  have hne : {d : ℕ | ∃ S : Finset ℤ, Admissible S ∧ S.card = k ∧
      ∃ m : ℤ, S ⊆ Icc m (m + d)}.Nonempty := by
    obtain ⟨S, h1, h2, h3⟩ := exists_admissible k
    exact ⟨k * k.factorial, S, h1, h2, 1, by simpa [add_comm] using h3⟩
  constructor
  · intro hA
    have hmem : Adiam k ∈ {d : ℕ | ∃ S : Finset ℤ, Admissible S ∧ S.card = k ∧
        ∃ m : ℤ, S ⊆ Icc m (m + d)} := Nat.sInf_mem hne
    obtain ⟨S, hadm, hcard, m, hsub⟩ := hmem
    set d := Adiam k
    have hT : S.map (addRightEmbedding (1 - m)) ⊆ Icc 1 h := by
      intro s hs
      rw [mem_map] at hs
      obtain ⟨s', hs', rfl⟩ := hs
      have := hsub hs'
      rw [mem_Icc] at this ⊢
      simp only [addRightEmbedding_apply]
      have : (d : ℤ) ≤ h - 1 := by omega
      constructor <;> omega
    have := le_DC hT (hadm.translate (1 - m))
    rw [card_map, hcard] at this
    exact this
  · intro hk
    obtain ⟨S, hS, hadm, hcard⟩ := exists_DC (fun _ => True) h
    obtain ⟨S', hS', hcard'⟩ := exists_subset_card_eq (show k ≤ S.card by
      rw [hcard]; exact hk)
    apply Nat.sInf_le
    refine ⟨S', hadm.mono hS', hcard', 1, fun s hs => ?_⟩
    have := hS (hS' hs)
    rw [mem_Icc] at this ⊢
    constructor <;> omega

/-- **Intersection bound.** If every prime up to `X` is red or blue and `1 ≤ ℓ ≤ X`, then
`ℓ D_R(h) D_B(h) ≤ D(ℓ) (h + ℓ - 1)²`. -/
theorem intersection_bound (R B : ℕ → Prop) {X h ℓ : ℕ}
    (hcov : ∀ p : ℕ, p.Prime → p ≤ X → R p ∨ B p) (hℓX : ℓ ≤ X) :
    ℓ * (DC R h * DC B h) ≤ Dmax ℓ * (h + ℓ - 1) ^ 2 := by
  classical
  obtain ⟨SR, hR1, hR2, hR3⟩ := exists_DC R h
  obtain ⟨SB, hB1, hB2, hB3⟩ := exists_DC B h
  set sh : Finset ℤ := Icc (1 - (h : ℤ)) (ℓ - 1)
  let I : ℤ × ℤ → Finset ℤ := fun st =>
    (Icc (1 : ℤ) ℓ).filter (fun n => n - st.1 ∈ SR ∧ n - st.2 ∈ SB)
  -- each `I` is admissible
  have hI : ∀ st, (I st).card ≤ Dmax ℓ := by
    intro st
    apply le_DC (filter_subset _ _)
    intro p hp _
    by_cases hpX : p ≤ X
    · rcases hcov p hp hpX with hr | hb
      · obtain ⟨a, ha⟩ := hR2 p hp hr
        refine ⟨a + st.1, fun n hn hna => ?_⟩
        rw [mem_filter] at hn
        exact ha _ hn.2.1 (by simpa using Int.ModEq.sub_right st.1 hna)
      · obtain ⟨a, ha⟩ := hB2 p hp hb
        refine ⟨a + st.2, fun n hn hna => ?_⟩
        rw [mem_filter] at hn
        exact ha _ hn.2.2 (by simpa using Int.ModEq.sub_right st.2 hna)
    · apply exists_class_avoid
      calc (I st).card ≤ (Icc (1 : ℤ) ℓ).card := card_le_card (filter_subset _ _)
        _ = ℓ := by simp
        _ < p := by omega
  -- double counting
  have hcount : ∀ (S : Finset ℤ), S ⊆ Icc 1 h → ∀ n ∈ Icc (1 : ℤ) ℓ,
      (sh.filter (fun s => n - s ∈ S)).card = S.card := by
    intro S hS n hn
    have e : sh.filter (fun s => n - s ∈ S) = S.image (fun m => n - m) := by
      ext s
      simp only [mem_filter, mem_image, sh, mem_Icc]
      constructor
      · rintro ⟨-, hs⟩; exact ⟨n - s, hs, by ring⟩
      · rintro ⟨m, hm, rfl⟩
        have := hS hm
        rw [mem_Icc] at this hn
        refine ⟨⟨by omega, by omega⟩, by simpa using hm⟩
    rw [e, card_image_of_injective _ (fun a b hab => by simpa using hab)]
  have hsum : ∑ st ∈ sh ×ˢ sh, (I st).card = ℓ * (SR.card * SB.card) := by
    simp only [I, card_filter]
    rw [sum_comm]
    have : ∀ n ∈ Icc (1 : ℤ) ℓ, ∑ st ∈ sh ×ˢ sh,
        (if n - st.1 ∈ SR ∧ n - st.2 ∈ SB then 1 else 0) = SR.card * SB.card := by
      intro n hn
      rw [sum_product]
      simp_rw [ite_and]
      rw [← hcount SR hR1 n hn, ← hcount SB hB1 n hn, card_filter, card_filter, sum_mul]
      refine sum_congr rfl fun s _ => ?_
      split_ifs <;> simp
    rw [sum_congr rfl this, sum_const]
    simp
  have hsh : sh.card = h + ℓ - 1 := by
    simp only [sh, Int.card_Icc]
    omega
  by_contra hlt
  push Not at hlt
  have hlt' : ∑ _st ∈ sh ×ˢ sh, Dmax ℓ < ∑ st ∈ sh ×ˢ sh, (I st).card := by
    rw [hsum, sum_const, card_product, hsh, nsmul_eq_mul, hR3, hB3]
    calc (h + ℓ - 1) * (h + ℓ - 1) * Dmax ℓ = Dmax ℓ * (h + ℓ - 1) ^ 2 := by ring
      _ < ℓ * (DC R h * DC B h) := hlt
  exact absurd (sum_le_sum fun st _ => hI st) (not_le.2 hlt')

end Erdos467TwoPrimeCovers
