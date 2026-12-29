import Conjectures.HindmanStraussDensityJ.DSets

/-!
# Translates of members of idempotent ultrafilters

For a property `L` of sets the file compares three ways to require a translate of an idempotent
ultrafilter with members in `L` to contain a set: positive shifts, negative shifts and arbitrary
integral shifts. Integral shifts agree with positive ones.
-/

open Finset Filter Matrix
open scoped Classical

namespace HindmanStraussDensityJ

open EssentialCrMatrixPreimages (im im_apply ImagePartitionRegular solPNat Essential star_mem
  multiples_mem solPNat_eq)
open EssentialCrMatrixPreimages.Scalar (toInt)

attribute [local instance] Ultrafilter.add

/-- **Positive shifts.** For some `a` and some idempotent `p` with members in `L`, the set `B`
belongs to `a + p`, that is, `B - a` belongs to `p`. -/
def PosShift {G : Type*} [AddCommSemigroup G] (L : Set G → Prop) (B : Set G) : Prop :=
  ∃ (a : G) (p : Ultrafilter G), p + p = p ∧ (∀ D ∈ p, L D) ∧ {y | a + y ∈ B} ∈ p

/-- **Negative shifts.** For some `a` and some idempotent `p` with members in `L`, the set `B`
belongs to `-a + p`, that is, `a + B` belongs to `p`. -/
def NegShift {G : Type*} [AddCommSemigroup G] (L : Set G → Prop) (B : Set G) : Prop :=
  ∃ (a : G) (p : Ultrafilter G), p + p = p ∧ (∀ D ∈ p, L D) ∧ {y | ∃ b ∈ B, a + b = y} ∈ p

/-- **Integral shifts.** For some integer vector `z` and some idempotent `p` with members in `L`,
the set `B` belongs to `z + p`. -/
def IntShift {κ : Type*} (L : Set (κ → ℕ+) → Prop) (B : Set (κ → ℕ+)) : Prop :=
  ∃ (z : κ → ℤ) (p : Ultrafilter (κ → ℕ+)), p + p = p ∧ (∀ D ∈ p, L D) ∧
    {y | ∃ b ∈ B, toZ b = z + toZ y} ∈ p

/-- Condition (h) of the theorem of Hindman and Strauss: `A` is image partition regular and
`A z = 1` for some integer vector `z`. -/
def Unital {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℚ) : Prop :=
  ImagePartitionRegular A ∧ ∃ z : κ → ℤ, (A *ᵥ fun j => (z j : ℚ)) = 1

variable {ι κ : Type} [Fintype κ]

/-- An idempotent ultrafilter contains the vectors with entries divisible by `N`. -/
theorem multiples_mem_pi {p : Ultrafilter (κ → ℕ+)} (hp : p + p = p) {N : ℕ} (hN : 0 < N) :
    {y | ∀ j, N ∣ (y j : ℕ)} ∈ p := by
  have h1 : ∀ j, {y : κ → ℕ+ | N ∣ (y j : ℕ)} ∈ p := fun j => by
    have h2 : p.map (fun y => y j) + p.map (fun y => y j) = p.map (fun y => y j) := by
      conv_rhs => rw [← hp]
      rfl
    have h3 := multiples_mem h2 N hN
    exact mem_of_superset h3 fun y hy => Int.natCast_dvd_natCast.1 hy
  have h2 := iInter_mem.2 h1
  exact mem_of_superset h2 fun y hy j => Set.mem_iInter.1 hy j

/-- An idempotent ultrafilter contains the vectors with large entries. -/
theorem tail_mem_pi {p : Ultrafilter (κ → ℕ+)} (hp : p + p = p) (K : κ → ℤ) :
    {y | ∀ j, K j < toZ y j} ∈ p := by
  refine mem_of_superset (multiples_mem_pi hp (N := ∑ j, (K j).toNat + 1) (Nat.succ_pos _))
    fun y hy j => ?_
  have h1 := Nat.le_of_dvd (y j).pos (hy j)
  have h2 := single_le_sum (f := fun j => (K j).toNat) (fun _ _ => Nat.zero_le _) (mem_univ j)
  change K j < ((y j : ℕ) : ℤ)
  omega

/-- Arbitrary integral shifts give exactly the positive convention. -/
theorem intShift_iff_posShift {L : Set (κ → ℕ+) → Prop} {B : Set (κ → ℕ+)} :
    IntShift L B ↔ PosShift L B := by
  constructor
  · rintro ⟨z, p, hp, hL, hB⟩
    obtain ⟨y, ⟨-, hy⟩, hy'⟩ := p.nonempty_of_mem
      (inter_mem (star_mem hp hB) (tail_mem_pi hp fun j => -z j))
    obtain ⟨a, ha⟩ := exists_toZ (x := z + toZ y) fun j => by
      have := hy' j
      rw [Pi.add_apply]
      omega
    refine ⟨a, p, hp, hL, mem_of_superset hy fun y' hy' => ?_⟩
    obtain ⟨b, hb, h1⟩ := hy'
    have h2 : a + y' = b := toZ_injective (by
      rw [h1, show toZ (a + y') = toZ a + toZ y' from funext fun j => by simp [toZ], ha,
        show toZ (y + y') = toZ y + toZ y' from funext fun j => by simp [toZ], add_assoc])
    rw [Set.mem_ofPred_eq, h2]
    exact hb
  · rintro ⟨a, p, hp, hL, hB⟩
    exact ⟨toZ a, p, hp, hL, mem_of_superset hB fun y hy =>
      ⟨a + y, hy, funext fun j => by simp [toZ]⟩⟩

theorem mem_solPNat_iff {A : Matrix ι κ ℚ} {C : Set ℕ+} {x : κ → ℕ+} :
    x ∈ solPNat A C ↔ ∀ i, ∃ c ∈ C, im A (toZ x) i = ((c : ℕ) : ℚ) := by
  rw [solPNat_eq]
  rfl

/-- If `S_A (C - n)` belongs to an idempotent ultrafilter and `A z = 1`, then `S_A C` belongs to its
translate by `n z`. -/
theorem shifted_solPNat {A : Matrix ι κ ℚ} {z : κ → ℤ} (hz : (A *ᵥ fun j => (z j : ℚ)) = 1)
    {q : Ultrafilter (κ → ℕ+)} (hq : q + q = q) {C : Set ℕ+} {n : ℕ+}
    (h : solPNat A {c | n + c ∈ C} ∈ q) :
    {y | ∃ b ∈ solPNat A C, toZ b = (n : ℤ) • z + toZ y} ∈ q := by
  filter_upwards [h, tail_mem_pi hq fun j => -(((n : ℤ) • z) j)] with y hy hy'
  obtain ⟨b, hb⟩ := exists_toZ (x := (n : ℤ) • z + toZ y) fun j => by
    have := hy' j
    rw [Pi.add_apply]
    omega
  refine ⟨b, mem_solPNat_iff.2 fun i => ?_, hb⟩
  obtain ⟨c, hc, h1⟩ := mem_solPNat_iff.1 hy i
  refine ⟨_, hc, ?_⟩
  have h2 : im A z i = 1 := congrFun hz i
  rw [hb, map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, h1, h2]
  push_cast
  simp

section Conventions

variable {L₁ : Set ℕ+ → Prop} {L : Set (κ → ℕ+) → Prop} {A : Matrix ι κ ℚ}

/-- The passage of the positive convention to the preimage. -/
theorem posShift_solPNat (hpre : ∀ C, Essential L₁ C → Essential L (solPNat A C)) {z : κ → ℤ}
    (hz : (A *ᵥ fun j => (z j : ℚ)) = 1) {C : Set ℕ+} (hC : PosShift L₁ C) :
    PosShift L (solPNat A C) := by
  obtain ⟨n, p, hp, hL, h⟩ := hC
  obtain ⟨q, hq, h1, h2⟩ := hpre _ ⟨p, hp, h, hL⟩
  exact intShift_iff_posShift.1 ⟨_, q, hq, h2, shifted_solPNat hz hq h1⟩

omit [Fintype κ] in
theorem nonempty_of_posShift {B : Set (κ → ℕ+)} (h : PosShift L B) : B.Nonempty := by
  obtain ⟨a, p, -, -, h⟩ := h
  obtain ⟨y, hy⟩ := p.nonempty_of_mem h
  exact ⟨_, hy⟩

omit [Fintype κ] in
theorem nonempty_of_negShift {B : Set (κ → ℕ+)} (h : NegShift L B) : B.Nonempty := by
  obtain ⟨a, p, -, -, h⟩ := h
  obtain ⟨y, b, hb, -⟩ := p.nonempty_of_mem h
  exact ⟨b, hb⟩

/-- If `A z = 1`, then the negative convention for `C` gives an image of `A` in `C`. -/
theorem nonempty_of_neg (hpre : ∀ C, Essential L₁ C → Essential L (solPNat A C)) {z : κ → ℤ}
    (hz : (A *ᵥ fun j => (z j : ℚ)) = 1) {C : Set ℕ+} (hC : NegShift L₁ C) :
    (solPNat A C).Nonempty := by
  obtain ⟨n, p, hp, hL, h⟩ := hC
  obtain ⟨q, hq, h1, -⟩ := hpre _ ⟨p, hp, h, hL⟩
  obtain ⟨y, hy, hy'⟩ := q.nonempty_of_mem
    (inter_mem h1 (tail_mem_pi hq fun j => ((n : ℤ) • z) j))
  obtain ⟨b, hb⟩ := exists_toZ (x := toZ y - (n : ℤ) • z) fun j => by
    have := hy' j
    rw [Pi.sub_apply]
    omega
  refine ⟨b, mem_solPNat_iff.2 fun i => ?_⟩
  obtain ⟨_, ⟨c, hc, rfl⟩, h3⟩ := mem_solPNat_iff.1 hy i
  refine ⟨c, hc, ?_⟩
  have h2 : im A z i = 1 := congrFun hz i
  rw [hb, map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, h3, h2]
  push_cast
  simp

/-- The classes of colourings and the residue classes of one satisfy both conventions, so existence
under either convention gives condition (h). -/
theorem unital_of_exists [Finite ι] {p : Ultrafilter ℕ+} (hp : p + p = p) (hL : ∀ D ∈ p, L₁ D)
    (h : (∀ C, PosShift L₁ C → (solPNat A C).Nonempty) ∨
      ∀ C, NegShift L₁ C → (solPNat A C).Nonempty) : Unital A := by
  have hp1 : ∀ n : ℕ+, {y | n < y} ∈ p := fun n => by
    refine mem_of_superset (multiples_mem hp (n + 1) (Nat.succ_pos _)) fun y hy => ?_
    have h1 : ((n : ℕ) + 1) ∣ (y : ℕ) := Int.natCast_dvd_natCast.1 hy
    have h2 := Nat.le_of_dvd y.pos h1
    exact PNat.coe_lt_coe _ _ |>.1 (by omega)
  refine ⟨fun r χ => ?_, ?_⟩
  · rcases h with h | h
    · obtain ⟨a, ha⟩ := Ultrafilter.eventually_exists_iff.1
        (Eventually.of_forall (f := (p : Filter ℕ+)) (p := fun n => ∃ a, χ (1 + n) = a)
          fun n => ⟨_, rfl⟩)
      exact ⟨a, h _ ⟨1, p, hp, hL, ha⟩⟩
    · obtain ⟨a, ha⟩ := Ultrafilter.eventually_exists_iff.1
        (Eventually.of_forall (f := (p : Filter ℕ+)) (p := fun n => ∃ a, χ (n - 1) = a)
          fun n => ⟨_, rfl⟩)
      refine ⟨a, h _ ⟨1, p, hp, hL, ?_⟩⟩
      filter_upwards [ha, hp1 1] with y hy hy'
      exact ⟨y - 1, hy, PNat.add_sub_of_lt hy'⟩
  · refine Exists.imp (fun z hz => funext hz) (exists_unit_solution (A := A) fun d hd => ?_)
    have hm := multiples_mem hp d hd
    let k : ℕ+ := ⟨d, hd⟩
    have hk : ((k : ℕ) : ℤ) = d := rfl
    rcases h with h | h
    · refine h _ ⟨1 + k, p, hp, hL, ?_⟩
      filter_upwards [hm] with y hy
      have h3 : toInt (1 + k + y) - 1 = d + toInt y := by
        simp only [toInt, PNat.add_coe, PNat.one_coe]
        push_cast
        rw [hk]
        ring
      change (d : ℤ) ∣ toInt (1 + k + y) - 1
      rw [h3]
      exact dvd_add dvd_rfl hy
    · let b : ℕ+ := ⟨2 * d - 1, by omega⟩
      have hb : ((b : ℕ) : ℤ) = 2 * d - 1 := by
        change ((2 * d - 1 : ℕ) : ℤ) = _
        omega
      refine h _ ⟨b, p, hp, hL, ?_⟩
      filter_upwards [hm, hp1 b] with y hy hy'
      refine ⟨y - b, ?_, PNat.add_sub_of_lt hy'⟩
      have h3 : toInt (y - b) - 1 = toInt y - d * 2 := by
        have h4 : ((y - b : ℕ+) : ℕ) = (y : ℕ) - b := by rw [PNat.sub_coe, ite_eq_left hy']
        have h5 : (b : ℕ) < y := hy'
        simp only [toInt, h4]
        rw [Nat.cast_sub h5.le, hb]
        ring
      change (d : ℤ) ∣ toInt (y - b) - 1
      rw [h3]
      exact dvd_sub hy (dvd_mul_right _ _)

end Conventions

end HindmanStraussDensityJ
