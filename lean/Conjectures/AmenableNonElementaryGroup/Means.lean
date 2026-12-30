import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Compact

/-!
# Invariant means on sets with a group action

`Mean X` is the type of finitely additive means on the bounded real functions on a set `X`, and
`HasInvMean G X` says that the `G`-set `X` has a `G`-invariant mean.  The file proves elementary
permanence properties and constructs limits of means along ultrafilters.
-/

namespace AmenableNonElementaryGroup

open Topology Filter Pointwise

/-- Bounded real functions. -/
def Bdd {X : Type*} (f : X → ℝ) : Prop := ∃ C, ∀ x, |f x| ≤ C

section Bdd

variable {X Y : Type*} {f g : X → ℝ}

theorem Bdd.add (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x + g x) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem Bdd.smul (c : ℝ) (hf : Bdd f) : Bdd (fun x => c * f x) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨|c| * C, fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)⟩

theorem Bdd.comp (hf : Bdd f) (φ : Y → X) : Bdd (fun y => f (φ y)) :=
  hf.imp fun _ h y => h (φ y)

theorem bdd_const (c : ℝ) : Bdd (fun _ : X => c) := ⟨|c|, fun _ => le_rfl⟩

theorem Bdd.sub (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

theorem bdd_sum {ι : Type*} (s : Finset ι) {F : ι → X → ℝ} (h : ∀ i ∈ s, Bdd (F i)) :
    Bdd (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bdd_const 0
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Bdd

/-- A mean on the bounded real functions on `X`.  Only the values on bounded functions matter. -/
structure Mean (X : Type*) where
  /-- the value of the mean -/
  val : (X → ℝ) → ℝ
  add : ∀ f g, Bdd f → Bdd g → val (fun x => f x + g x) = val f + val g
  smul : ∀ (c : ℝ) f, Bdd f → val (fun x => c * f x) = c * val f
  nonneg : ∀ f, Bdd f → (∀ x, 0 ≤ f x) → 0 ≤ val f
  one : val (fun _ => 1) = 1

namespace Mean

variable {X Y : Type*} (m : Mean X) {f g : X → ℝ}

theorem const (c : ℝ) : m.val (fun _ => c) = c := by
  simpa [m.one] using m.smul c (fun _ => 1) (bdd_const 1)

theorem sub (hf : Bdd f) (hg : Bdd g) : m.val (fun x => f x - g x) = m.val f - m.val g := by
  have := m.add f (fun x => -1 * g x) hf (hg.smul _)
  rw [m.smul _ _ hg] at this
  simpa [sub_eq_add_neg] using this

theorem mono (hf : Bdd f) (hg : Bdd g) (h : ∀ x, f x ≤ g x) : m.val f ≤ m.val g := by
  have := m.nonneg _ (hg.sub hf) fun x => sub_nonneg.2 (h x)
  rw [m.sub hg hf] at this
  linarith

theorem abs_le {C : ℝ} (h : ∀ x, |f x| ≤ C) : |m.val f| ≤ C := by
  have hf : Bdd f := ⟨C, h⟩
  rw [_root_.abs_le]
  constructor
  · simpa [m.const] using m.mono (bdd_const (-C)) hf fun x => (_root_.abs_le.1 (h x)).1
  · simpa [m.const] using m.mono hf (bdd_const C) fun x => (_root_.abs_le.1 (h x)).2

theorem sum {ι : Type*} (s : Finset ι) {F : ι → X → ℝ} (h : ∀ i ∈ s, Bdd (F i)) :
    m.val (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, m.val (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.const 0
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, Bdd (F j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [m.add _ _ (h i (Finset.mem_insert_self _ _)) (bdd_sum s h'), ih h']

/-- Evaluation at a point. -/
def dirac (x : X) : Mean X :=
  ⟨fun f => f x, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ h => h x, rfl⟩

/-- Composition of a mean on `Y` with a positive unital linear operator from functions on `X` to
functions on `Y`. -/
def comap (m : Mean Y) (P : (X → ℝ) → Y → ℝ)
    (hadd : ∀ f g, Bdd f → Bdd g → ∀ y, P (fun x => f x + g x) y = P f y + P g y)
    (hsmul : ∀ (c : ℝ) f, Bdd f → ∀ y, P (fun x => c * f x) y = c * P f y)
    (hP : ∀ f, Bdd f → Bdd (P f))
    (hnn : ∀ f, Bdd f → (∀ x, 0 ≤ f x) → ∀ y, 0 ≤ P f y) (hone : ∀ y, P (fun _ => 1) y = 1) : Mean X where
  val f := m.val (P f)
  add f g hf hg := by
    rw [← m.add _ _ (hP f hf) (hP g hg)]
    exact congrArg m.val (funext (hadd f g hf hg))
  smul c f hf := by
    rw [← m.smul c _ (hP f hf)]
    exact congrArg m.val (funext (hsmul c f hf))
  nonneg f hf h := m.nonneg _ (hP f hf) (hnn f hf h)
  one := by
    rw [show P (fun _ => 1) = fun _ => 1 from funext hone]
    exact m.one

/-- The push-forward of a mean. -/
def map (m : Mean Y) (φ : Y → X) : Mean X :=
  m.comap (fun f y => f (φ y)) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ h => h.comp φ) (fun _ _ h y => h (φ y)) fun _ => rfl

theorem exists_tendsto {ι : Type*} (u : Ultrafilter ι) (m : ι → Mean X) (hf : Bdd f) :
    ∃ a, Tendsto (fun i => (m i).val f) u (𝓝 a) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds
    (u.map fun i => (m i).val f) (by
      rw [le_principal_iff]
      exact mem_map.2 (univ_mem' fun i => _root_.abs_le.1 ((m i).abs_le hC)))
  exact ⟨a, ha⟩

/-- The limit of a family of means along an ultrafilter. -/
noncomputable def ultralimit {ι : Type*} (u : Ultrafilter ι) (m : ι → Mean X) : Mean X :=
  have key : ∀ f, Bdd f → Tendsto (fun i => (m i).val f) u (𝓝 (limUnder u fun i => (m i).val f)) :=
    fun _ hf => tendsto_nhds_limUnder (exists_tendsto u m hf)
  { val := fun f => limUnder u fun i => (m i).val f
    add := fun f g hf hg => tendsto_nhds_unique (key _ (hf.add hg)) (by
      simp_rw [(m _).add f g hf hg]
      exact (key f hf).add (key g hg))
    smul := fun c f hf => tendsto_nhds_unique (key _ (hf.smul c)) (by
      simp_rw [(m _).smul c f hf]
      exact (key f hf).const_mul c)
    nonneg := fun f hf h => ge_of_tendsto' (key f hf) fun i => (m i).nonneg f hf h
    one := tendsto_nhds_unique (key _ (bdd_const 1)) (by
      simp_rw [(m _).one]
      exact tendsto_const_nhds) }

theorem ultralimit_tendsto {ι : Type*} (u : Ultrafilter ι) (m : ι → Mean X) (hf : Bdd f) :
    Tendsto (fun i => (m i).val f) u (𝓝 ((ultralimit u m).val f)) :=
  tendsto_nhds_limUnder (exists_tendsto u m hf)

end Mean

/-- The mean `m` is invariant under `g`. -/
def InvUnder {G X : Type*} [SMul G X] (m : Mean X) (g : G) : Prop :=
  ∀ f, Bdd f → m.val (fun x => f (g • x)) = m.val f

/-- The `G`-set `X` has an invariant mean. -/
def HasInvMean (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∃ m : Mean X, ∀ g : G, InvUnder m g

section Actions

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

theorem hasInvMean_of_fixed (x : X) (h : ∀ g : G, g • x = x) : HasInvMean G X :=
  ⟨.dirac x, fun g f _ => congrArg f (h g)⟩

theorem HasInvMean.map (h : HasInvMean G Y) (φ : Y → X) (hφ : ∀ (g : G) y, φ (g • y) = g • φ y) :
    HasInvMean G X := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m.map φ, fun g f hf => ?_⟩
  have := hm g _ (hf.comp φ)
  simp only [hφ] at this
  exact this

/-- The average over a finite set. -/
noncomputable def favg {X : Type*} (s : Finset X) (f : X → ℝ) : ℝ := (∑ x ∈ s, f x) / s.card

theorem favg_add {X : Type*} (s : Finset X) (f g : X → ℝ) :
    favg s (fun x => f x + g x) = favg s f + favg s g := by
  simp [favg, Finset.sum_add_distrib, add_div]

theorem favg_smul {X : Type*} (s : Finset X) (c : ℝ) (f : X → ℝ) :
    favg s (fun x => c * f x) = c * favg s f := by
  simp [favg, ← Finset.mul_sum, mul_div_assoc]

theorem favg_nonneg {X : Type*} (s : Finset X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ favg s f :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

theorem favg_one {X : Type*} {s : Finset X} (hs : s.Nonempty) : favg s (fun _ => 1) = 1 := by
  have : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [favg, this]

theorem abs_favg_le {X : Type*} (s : Finset X) {f : X → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) (x : X) :
    |favg s f| ≤ C := by
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [favg] using h0
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [favg, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun x _ => hC x).trans ?_)
  rw [nsmul_eq_mul, mul_comm]

/-- An equivariant assignment of finite nonempty subsets of `X` to the points of `Y` transports
invariant means. -/
theorem HasInvMean.of_finsets (h : HasInvMean G Y) (T : Y → Finset X) (hne : ∀ y, (T y).Nonempty)
    (hT : ∀ (g : G) y x, x ∈ T y → g • x ∈ T (g • y)) : HasInvMean G X := by
  obtain ⟨m, hm⟩ := h
  have hb : ∀ f, Bdd f → Bdd fun y => favg (T y) f := fun f ⟨C, hC⟩ =>
    ⟨C, fun y => abs_favg_le _ hC (hne y).choose⟩
  refine ⟨m.comap (fun f y => favg (T y) f) (fun f g _ _ y => favg_add _ f g)
    (fun c f _ y => favg_smul _ c f) hb (fun f _ h y => favg_nonneg _ h)
    (fun y => favg_one (hne y)), fun g f hf => ?_⟩
  have hcard : ∀ y, (T (g • y)).card = (T y).card := fun y =>
    le_antisymm
      (Finset.card_le_card_of_injOn (fun x => g⁻¹ • x)
        (fun x hx => by simpa using hT g⁻¹ (g • y) x hx) (MulAction.injective _).injOn)
      (Finset.card_le_card_of_injOn (fun x => g • x) (fun x hx => hT g y x hx)
        (MulAction.injective _).injOn)
  have key : ∀ y, favg (T y) (fun x => f (g • x)) = favg (T (g • y)) f := by
    intro y
    rw [favg, favg, hcard]
    congr 1
    refine Finset.sum_bij' (fun x _ => g • x) (fun x _ => g⁻¹ • x) (fun x hx => hT g y x hx)
      (fun x hx => by simpa using hT g⁻¹ (g • y) x hx) ?_ ?_ ?_ <;> simp
  change m.val (fun y => favg (T y) fun x => f (g • x)) = m.val fun y => favg (T y) f
  simp_rw [key]
  exact hm g _ (hb f hf)

end Actions

end AmenableNonElementaryGroup
