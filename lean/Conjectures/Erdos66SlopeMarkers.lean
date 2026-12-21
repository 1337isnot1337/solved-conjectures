module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/SlopeMarkers.lean
-- Import paths adapted for the shared package.

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Assign one private prime to each slope, to exponent exactly one.
    All planes use the same family of moduli. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos66.Slope
variable {I : Type*} [Fintype I]

theorem positive_crt (x r : I → ℕ) (hr : ∀ i, 0 < r i)
    (hpair : ∀ i j, i ≠ j → (r i).Coprime (r j)) :
    ∃ t : ℕ, 0 < t ∧ ∀ i, t ≡ x i [MOD r i] := by
  obtain ⟨t,ht⟩ := Nat.chineseRemainderOfFinset x r univ
    (fun i _ ↦ (hr i).ne') (fun i _ j _ hij ↦ hpair i j hij)
  refine ⟨(∏ i, r i) + t, Nat.add_pos_left (prod_pos fun i _ ↦ hr i) _, ?_⟩
  intro i
  have he : r i ∣ ∏ j, r j := dvd_prod_of_mem _ (mem_univ i)
  simpa only [zero_add] using he.modEq_zero_nat.add (ht i (mem_univ _))

theorem large_primes (B : ℕ) :
    ∃ r : I → ℕ, Function.Injective r ∧ ∀ i, (r i).Prime ∧ B < r i := by
  let e := Fintype.equivFin I
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨fun i ↦ Nat.nth Nat.Prime (B + 1 + (e i).val), ?_, ?_⟩
  · intro i j hij
    exact e.injective (Fin.ext (Nat.add_left_cancel (hm.injective hij)))
  · intro i
    exact ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,
      (show B < B + 1 + (e i).val by omega).trans_le (hm.id_le _)⟩

abbrev Idx (m : I → ℕ) := Σ i, Fin (m i)

structure Markers (m : I → ℕ) where
  t : I → ℕ
  r : Idx m → ℕ
  u : Idx m → ℕ
  large : ∀ i, 8 < r i
  prime : ∀ i, (r i).Prime
  inj : Function.Injective r
  pos : ∀ i, 0 < t i
  factor : ∀ i : Idx m, t i.1 + i.2.val = r i * u i
  coprime : ∀ i j, (r i).Coprime (u j)

theorem marker_exists (m : I → ℕ) : Nonempty (Markers m) := by
  obtain ⟨r,hrinj,hr⟩ := large_primes (I := Idx m) (univ.sup m + 8)
  have hrp (i : Idx m) := (hr i).1
  have hrl (i : Idx m) (l : I) : m l < r i :=
    (le_sup (f := m) (mem_univ l)).trans_lt ((Nat.le_add_right _ _).trans_lt (hr i).2)
  let residues := fun l : I ↦ fun i : Idx m ↦ if i.1 = l then r i - i.2.val else 1
  have ht' (l : I) := positive_crt (residues l) (fun i ↦ r i ^ 2)
    (fun i ↦ pow_pos (hrp i).pos _) (fun i j hij ↦
      (((Nat.coprime_primes (hrp i) (hrp j)).mpr (hrinj.ne hij)).pow_left _).pow_right _)
  choose t ht0 ht using ht'
  let z := fun i : Idx m ↦ t i.1 + i.2.val
  have hz (i : Idx m) : z i ≡ r i [MOD r i ^ 2] := by
    have h := (ht i.1 i).add_right i.2.val
    simp only [residues, ↓reduceIte, Nat.sub_add_cancel
      (i.2.isLt.trans (hrl i i.1)).le] at h
    exact h
  have hd (i : Idx m) : r i ∣ z i :=
    Nat.modEq_zero_iff_dvd.mp (((hz i).of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))).trans
      (dvd_refl (r i)).modEq_zero_nat)
  choose u hu using hd
  have hother (i j : Idx m) (hne : i ≠ j) : ¬ r i ∣ z j := by
    intro h
    by_cases he : i.1 = j.1
    · have h₁ : r i ∣ t j.1 + i.2.val := by
        have : r i ∣ z i := ⟨u i,hu i⟩
        unfold z at this
        rwa [← he]
      have h₂ := Nat.ModEq.add_left_cancel' (t j.1)
        (h₁.modEq_zero_nat.trans h.modEq_zero_nat.symm)
      have hv := h₂.eq_of_lt_of_lt (i.2.isLt.trans (hrl i i.1))
        (j.2.isLt.trans (hrl i j.1))
      apply hne
      obtain ⟨i,a⟩ := i
      obtain ⟨j,b⟩ := j
      dsimp only at he hv
      subst j
      rw [Fin.ext hv]
    · have h₁ := (ht j.1 i).of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
      simp only [residues, he, ↓reduceIte] at h₁
      have hd' := Nat.modEq_zero_iff_dvd.mp
        ((h₁.add_right j.2.val).symm.trans h.modEq_zero_nat)
      have := Nat.le_of_dvd (by omega : 0 < 1 + j.2.val) hd'
      have := hrl i j.1
      omega
  refine ⟨⟨t,r,u,fun i ↦ (Nat.le_add_left _ _).trans_lt (hr i).2,hrp,hrinj,ht0,hu,?_⟩⟩
  intro i j
  apply (hrp i).coprime_iff_not_dvd.mpr
  intro h
  by_cases he : i = j
  · subst j
    have he := hz i
    rw [hu i, pow_two] at he
    have hdiv : r i * r i ∣ r i * u i := Nat.mul_dvd_mul_left _ h
    have he' := Nat.modEq_zero_iff_dvd.mp (he.symm.trans hdiv.modEq_zero_nat)
    have hle := Nat.le_of_dvd (hrp i).pos he'
    have := (hrp i).one_lt
    nlinarith
  · apply hother i j he
    rw [hu]
    exact dvd_mul_of_dvd_right h _

end Erdos66.Slope
