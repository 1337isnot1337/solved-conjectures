module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraMidpoint.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraLattice
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Max

/-!
Section 2. Choose a minimum-energy lift, resolving ties by the same
translation-invariant order in every coset. An integral midpoint is then
the chosen lift of its own residue.
-/

@[expose] public section

namespace Erdos66.Radicals.Model

open Finset

def energy (M : Model) (x : M.R) : ℤ := ∑ j, M.e x j ^ 2

noncomputable def key (M : Model) (x : M.R) : Lex (Fin M.D → ℤ) :=
  toLex (M.e x ∘ (Fintype.equivFin M.J).symm)

theorem key_add (M : Model) (x y : M.R) : M.key (x + y) = M.key x + M.key y := by
  unfold key
  rw [map_add]
  rfl

theorem key_inj (M : Model) : Function.Injective M.key := by
  intro x y he
  apply M.e.injective
  funext j
  have h := congrFun (congrArg ofLex he) (Fintype.equivFin M.J j)
  simpa [key] using h

variable {M : Model} {p N B : ℕ}

theorem energy_bound {x : M.R} (hx : Box M.e x B) :
    M.energy x ≤ (M.D : ℤ) * B ^ 2 := by
  have hh (j : M.J) (_ : j ∈ (univ : Finset M.J)) : M.e x j ^ 2 ≤ (B : ℤ) ^ 2 :=
    sq_le_sq.mpr ((hx j).trans (le_abs_self _))
  simpa only [energy, D, nsmul_eq_mul, card_univ] using univ.sum_le_card_nsmul _ _ hh

theorem energy_box {x : M.R} (hx : M.energy x ≤ (M.D : ℤ) * B ^ 2) :
    Box M.e x (M.D * B) := by
  intro j
  have h : M.e x j ^ 2 ≤ M.energy x :=
    single_le_sum (f := fun j ↦ M.e x j ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ j)
  apply abs_le_of_sq_le_sq _ (Int.natCast_nonneg _)
  rw [Nat.cast_mul, mul_pow]
  have hd : (1 : ℤ) ≤ M.D := Int.ofNat_le.mpr M.dim_pos
  exact (h.trans hx).trans (mul_le_mul_of_nonneg_right
    (by nlinarith : (M.D : ℤ) ≤ M.D ^ 2) (sq_nonneg _))

theorem min_lift (φ : M.R →+* ZMod p) (a : ZMod p)
    (hc : ∃ x : M.R, φ x = a ∧ Box M.e x B) :
    ∃ y : M.R, φ y = a ∧ Box M.e y (M.D * B) ∧
      ∀ x : M.R, φ x = a → M.energy y ≤ M.energy x ∧
        (M.energy y = M.energy x → M.key y ≤ M.key x) := by
  classical
  let S := (Fintype.piFinset (fun _ : M.J ↦
    Finset.Icc (-((M.D * B : ℕ) : ℤ)) ((M.D * B : ℕ) : ℤ))).image M.e.symm
  let T := S.filter (fun x ↦ φ x = a)
  have memT {x : M.R} (ha : φ x = a) (hb : M.energy x ≤ (M.D : ℤ) * B ^ 2) :
      x ∈ T := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨M.e x, ?_, M.e.symm_apply_apply _⟩, ha⟩
    exact Fintype.mem_piFinset.mpr (fun j ↦ mem_Icc.mpr (abs_le.mp (energy_box hb j)))
  obtain ⟨w, hw, hbw⟩ := hc
  have hh := energy_bound hbw
  have hw' := memT hw hh
  obtain ⟨z, hz, hmin⟩ := T.exists_min_image M.energy ⟨w, hw'⟩
  let U := T.filter (fun x ↦ M.energy x = M.energy z)
  have hn : U.Nonempty := ⟨z, mem_filter.mpr ⟨hz, rfl⟩⟩
  obtain ⟨y, hy, htie⟩ := U.exists_min_image M.key hn
  obtain ⟨hyT, hyz⟩ := mem_filter.mp hy
  have hyb := hyz.le.trans ((hmin _ hw').trans hh)
  refine ⟨y, (mem_filter.mp hyT).2, energy_box hyb, ?_⟩
  intro x hx
  by_cases he : M.energy x ≤ M.energy y
  · have hxT := memT hx (he.trans hyb)
    exact ⟨hyz.le.trans (hmin _ hxT), fun heq ↦
      htie x (mem_filter.mpr ⟨hxT, heq.symm.trans hyz⟩)⟩
  · exact ⟨le_of_not_ge he, fun heq ↦ (he heq.ge).elim⟩

theorem energy_midpoint {x y m z : M.R} (h : x + y = m + m) :
    M.energy (x + (z - m)) + M.energy (y + (z - m)) =
      M.energy x + M.energy y + 2 * (M.energy z - M.energy m) := by
  unfold energy
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have he := congrFun (congrArg M.e h) j
  simp only [map_add, Pi.add_apply] at he
  have hy : M.e y j = M.e m j + M.e m j - M.e x j := by omega
  simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply, hy]
  ring

theorem coherent_lifts (φ : M.R →+* ZMod p)
    (hc : ∀ a, ∃ x : M.R, φ x = a ∧ Box M.e x B) :
    ∃ v : ZMod p → M.R, (∀ a, φ (v a) = a ∧ Box M.e (v a) (M.D * B)) ∧
      ∀ a b m, v a + v b = m + m → v (φ m) = m := by
  choose v hv hb hmin using fun a ↦ min_lift φ a (hc a)
  refine ⟨v, fun a ↦ ⟨hv a, hb a⟩, ?_⟩
  intro a b m hm
  let z := v (φ m)
  have hz : φ z = φ m := hv _
  have htr (u : ZMod p) : φ (v u + (z - m)) = u := by
    rw [map_add, map_sub, hv, hz, sub_self, add_zero]
  obtain ⟨ha, hta⟩ := hmin a _ (htr a)
  have hb' := (hmin b _ (htr b)).1
  obtain ⟨hzm, htz⟩ := hmin (φ m) m rfl
  change M.energy z ≤ M.energy m at hzm
  have he := energy_midpoint (z := z) hm
  have hae : M.energy (v a) = M.energy (v a + (z - m)) := by omega
  have hze : M.energy z = M.energy m := by omega
  have hka := hta hae
  have hkz : M.key z ≤ M.key m := htz hze
  rw [key_add] at hka
  have hd : 0 ≤ M.key (z - m) := le_of_add_le_add_left (by simpa using hka :
    M.key (v a) + 0 ≤ M.key (v a) + M.key (z - m))
  have hmk : M.key m ≤ M.key z := by
    simpa only [add_zero, ← key_add, add_sub_cancel] using add_le_add_right hd (M.key m)
  exact M.key_inj (le_antisymm hkz hmk)

def radius (M : Model) : ℕ := M.D * M.coverC

theorem radius_pos (M : Model) : 0 < M.radius := Nat.mul_pos M.dim_pos M.coverC_pos

theorem lifting [Fact p.Prime] (φ : M.R →+* ZMod p)
    (hp : (M.C * N) ^ M.D < p) (hp' : p ≤ (2 * M.C * N) ^ M.D) (hN : 2 ≤ N) :
    ∃ v : ZMod p → M.R, (∀ a, φ (v a) = a ∧ Box M.e (v a) (M.radius * N)) ∧
      ∀ a b m, v a + v b = m + m → v (φ m) = m := by
  simpa only [radius, mul_assoc] using coherent_lifts φ (cover φ hp hp' hN)

end Erdos66.Radicals.Model
