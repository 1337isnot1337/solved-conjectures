/-
Shapes of parts (single edges, paths with two edges, pairs of disjoint edges) and the
number `familyValue n` of the theorem.
-/
import Conjectures.UlamDecompositions.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace UlamDecompositions

open Finset

variable {n : ℕ}

/-- Two injective maps of a finite set of points differ by a permutation. -/
theorem exists_perm_comp {k : ℕ} {f g : Fin k → Fin n} (hf : f.Injective) (hg : g.Injective) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, σ (g i) = f i := by
  classical
  let e : Set.range g ≃ Set.range f :=
    (Equiv.ofInjective g hg).symm.trans (Equiv.ofInjective f hf)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [e.extendSubtype_apply_of_mem _ ⟨i, rfl⟩]
  simp [e]

theorem iso_of_template {k : ℕ} (T : Finset (Sym2 (Fin k))) {f g : Fin k → Fin n}
    (hf : f.Injective) (hg : g.Injective) :
    Iso (T.image (Sym2.map f)) (T.image (Sym2.map g)) := by
  obtain ⟨σ, hσ⟩ := exists_perm_comp hf hg
  refine ⟨σ, ?_⟩
  rw [image_image]
  refine image_congr fun e _ => ?_
  rw [Function.comp_apply, Sym2.map_map]
  exact congrArg (fun h => Sym2.map h e) (funext fun i => (hσ i).symm)

/-- One edge. -/
def IsSingle (P : Finset (Sym2 (Fin n))) : Prop :=
  ∃ a b : Fin n, a ≠ b ∧ P = {s(a, b)}

/-- A path with two edges. -/
def IsCherry (P : Finset (Sym2 (Fin n))) : Prop :=
  ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P = {s(a, b), s(a, c)}

/-- Two edges without a common vertex. -/
def IsTwo (P : Finset (Sym2 (Fin n))) : Prop :=
  ∃ a b c d : Fin n, [a, b, c, d].Nodup ∧ P = {s(a, b), s(c, d)}

theorem IsSingle.iso {P Q : Finset (Sym2 (Fin n))} (hP : IsSingle P) (hQ : IsSingle Q) :
    Iso P Q := by
  obtain ⟨a, b, hab, rfl⟩ := hP
  obtain ⟨c, d, hcd, rfl⟩ := hQ
  have inj : ∀ x y : Fin n, x ≠ y → Function.Injective ![x, y] := by
    intro x y h i j
    fin_cases i <;> fin_cases j <;> simp [h, h.symm]
  simpa [Sym2.map_mk] using
    iso_of_template ({s(0, 1)} : Finset (Sym2 (Fin 2))) (inj a b hab) (inj c d hcd)

theorem IsCherry.iso {P Q : Finset (Sym2 (Fin n))} (hP : IsCherry P) (hQ : IsCherry Q) :
    Iso P Q := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hP
  obtain ⟨a', b', c', hab', hac', hbc', rfl⟩ := hQ
  have inj : ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z → Function.Injective ![x, y, z] := by
    intro x y z h1 h2 h3 i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h1.symm, h2.symm, h3.symm]
  simpa [Sym2.map_mk, image_insert] using
    iso_of_template ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))) (inj a b c hab hac hbc)
      (inj a' b' c' hab' hac' hbc')

theorem IsTwo.iso {P Q : Finset (Sym2 (Fin n))} (hP : IsTwo P) (hQ : IsTwo Q) : Iso P Q := by
  obtain ⟨a, b, c, d, h, rfl⟩ := hP
  obtain ⟨a', b', c', d', h', rfl⟩ := hQ
  have inj : ∀ x y z w : Fin n, [x, y, z, w].Nodup → Function.Injective ![x, y, z, w] := by
    intro x y z w h i j
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at h
    obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := h
    fin_cases i <;> fin_cases j <;>
      simp [h1, h2, h3, h4, h5, h6, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4,
        Ne.symm h5, Ne.symm h6]
  simpa [Sym2.map_mk, image_insert] using
    iso_of_template ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) (inj a b c d h) (inj _ _ _ _ h')

/-- `⌊(3n − 1 − √(n − 1)) / 4⌋`. -/
noncomputable def familyValue (n : ℕ) : ℕ :=
  ⌊(3 * (n : ℝ) - 1 - Real.sqrt ((n : ℝ) - 1)) / 4⌋₊

/-- The least integer at least `1 + √(n − 1)` in the class of `3n` modulo four. -/
def lastGroup (n : ℕ) : ℕ :=
  (Nat.sqrt (n - 2) + 2) + (3 * n + 3 * (Nat.sqrt (n - 2) + 2)) % 4

/-- The largest number of odd components at `n − 1` edges. -/
def oddMax (n : ℕ) : ℕ := (n - lastGroup n) / 2 + 1

theorem sqrt_bounds (hn : 2 ≤ n) :
    n - 1 ≤ (Nat.sqrt (n - 2) + 1) ^ 2 ∧ (Nat.sqrt (n - 2)) ^ 2 ≤ n - 2 := by
  have h1 := Nat.lt_succ_sqrt' (n - 2)
  have h2 := Nat.sqrt_le' (n - 2)
  simp only [Nat.succ_eq_add_one] at h1
  omega

/-- The facts on `lastGroup` used later. -/
theorem lastGroup_spec (hn : 20 ≤ n) :
    n - 1 ≤ (lastGroup n - 1) ^ 2 ∧ lastGroup n % 4 = (3 * n) % 4 ∧ lastGroup n + 4 ≤ n ∧
      2 ≤ lastGroup n ∧ ∀ h, 1 ≤ h → n - 1 ≤ (h - 1) ^ 2 → h % 4 = (3 * n) % 4 →
        lastGroup n ≤ h := by
  obtain ⟨h1, h2⟩ := sqrt_bounds (n := n) (by omega)
  have h4 : 4 ≤ Nat.sqrt (n - 2) := Nat.le_sqrt'.2 (by omega)
  unfold lastGroup
  generalize Nat.sqrt (n - 2) = r at *
  have hmod : (3 * n + 3 * (r + 2)) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hr : r + 9 ≤ n := by
    have h5 : 4 * r ≤ r ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right r h4
    omega
  refine ⟨?_, by omega, by omega, by omega, fun h h0 hsq hm => ?_⟩
  · refine h1.trans (Nat.pow_le_pow_left (by omega) 2)
  · have hlt : r + 2 ≤ h := by
      by_contra hc
      have : (h - 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    omega

theorem oddMax_spec (hn : 20 ≤ n) :
    2 * oddMax n + lastGroup n = n + 2 ∧ 3 ≤ oddMax n ∧ (n - 1 - oddMax n) % 2 = 0 ∧
      oddMax n + 1 ≤ n := by
  obtain ⟨_, hm, hl, h2, _⟩ := lastGroup_spec hn
  unfold oddMax
  omega

/-- The value of the theorem in integers. -/
theorem familyValue_eq (hn : 20 ≤ n) : 2 * familyValue n = n - 1 + oddMax n := by
  obtain ⟨_, hm, hl, _, _⟩ := lastGroup_spec hn
  obtain ⟨ho, _, _, _⟩ := oddMax_spec hn
  obtain ⟨h1, h2⟩ := sqrt_bounds (n := n) (by omega)
  have h4 : 4 ≤ Nat.sqrt (n - 2) := Nat.le_sqrt'.2 (by omega)
  set q := (3 * n - lastGroup n) / 4 with hq
  have hq4 : 4 * q + lastGroup n = 3 * n := by omega
  have hb1 : Nat.sqrt (n - 2) + 2 ≤ lastGroup n := by unfold lastGroup; omega
  have hb2 : lastGroup n ≤ Nat.sqrt (n - 2) + 5 := by
    have := Nat.mod_lt (3 * n + 3 * (Nat.sqrt (n - 2) + 2)) (show 0 < 4 by norm_num)
    unfold lastGroup
    omega
  have hval : familyValue n = q := by
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (20 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hcast : (3 : ℝ) * n = 4 * q + lastGroup n := by exact_mod_cast hq4.symm
    have hsq := Real.sq_sqrt hn1
    have hsn := Real.sqrt_nonneg ((n : ℝ) - 1)
    have hlo : Real.sqrt ((n : ℝ) - 1) ≤ (lastGroup n : ℝ) - 1 := by
      have hA : (n : ℝ) - 1 ≤ ((Nat.sqrt (n - 2) : ℝ) + 1) ^ 2 := by
        have : ((n - 1 : ℕ) : ℝ) ≤ (((Nat.sqrt (n - 2) + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at this
        exact this
      have hB : (Nat.sqrt (n - 2) : ℝ) + 2 ≤ lastGroup n := by exact_mod_cast hb1
      have := (Real.sqrt_le_left (by positivity)).2 hA
      linarith
    have hhi : (lastGroup n : ℝ) - 5 < Real.sqrt ((n : ℝ) - 1) := by
      have hA : (Nat.sqrt (n - 2) : ℝ) ^ 2 < (n : ℝ) - 1 := by
        have : ((Nat.sqrt (n - 2) ^ 2 : ℕ) : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast h2
        push_cast [Nat.cast_sub (show 2 ≤ n by omega)] at this
        linarith
      have hB : (lastGroup n : ℝ) ≤ Nat.sqrt (n - 2) + 5 := by exact_mod_cast hb2
      have := (Real.lt_sqrt (by positivity)).2 hA
      linarith
    unfold familyValue
    rw [Nat.floor_eq_iff (by
      have : (lastGroup n : ℝ) + 4 ≤ n := by exact_mod_cast hl
      have : (20 : ℝ) ≤ n := by exact_mod_cast hn
      apply div_nonneg _ (by norm_num); linarith)]
    constructor
    · rw [le_div_iff₀ (by norm_num)]; linarith
    · rw [div_lt_iff₀ (by norm_num)]; linarith
  omega

end UlamDecompositions
