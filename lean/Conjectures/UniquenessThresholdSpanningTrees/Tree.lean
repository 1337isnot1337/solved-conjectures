import Conjectures.UniquenessThresholdSpanningTrees.OneEnd
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The spanning tree

This file contains the deterministic part of Section 2. The input is a configuration `Cf` with four
functions on `Γ`.

* `s1` counts the position of a vertex in its coset of `⟨ω⟩`, and `s2` the position in its coset of
  `⟨η⟩`. From each of these cycles the edge that starts at the position `0` is deleted.
* `ty` is the type of a vertex in its coset of `C'`, an element of `ℤ/3`. The steps `ζ` and `ζ'`
  change it by `1` and by `-1`. So each coset of `⟨c⟩` has a type, and each triangle `x ⟨ζ⟩` contains
  one vertex of each type.
* `bt` gives a bit for each vertex `f` of type `0`. The edge `{f ζ, f ζ²}` or the edge `{f, f ζ²}`
  belongs to the tree, depending on the bit.

The condition `Ex'` says that a branching process of elements that depend on each other ends. Under
this condition the graph `TG` of all these edges is a tree (`isTree_TG`). The union of the trees is
connected by induction along the branching process. It has no cycle, because every function on its
edges is the coboundary of a function on `Γ` (`exists_pot`), which follows from the universal
properties of the groups.
-/

open Monoid
open MinimalSpanningForests (ltr)

namespace UniquenessThresholdSpanningTrees

noncomputable section

open scoped Classical

/-! ## Homomorphisms into permutations -/

/-- The homomorphism from a cyclic group that is given by an element. -/
def homZ {K : Type*} [Group K] (N : ℕ) [NeZero N] (a : K) (h : a ^ N = 1) :
    Multiplicative (ZMod N) →* K :=
  MonoidHom.mk' (fun u ↦ a ^ (Multiplicative.toAdd u).val) fun u v ↦ by
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ h).symm

/-- The permutation of `Γ × ℤ/2` that is given by a translation and its increments. -/
def ps (s : G) (I : G → ZMod 2) : Equiv.Perm (G × ZMod 2) where
  toFun q := (q.1 * s⁻¹, q.2 + I (q.1 * s⁻¹))
  invFun q := (q.1 * s, q.2 + I q.1)
  left_inv q := by
    refine Prod.ext (inv_mul_cancel_right _ _) ?_
    dsimp only
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  right_inv q := by
    refine Prod.ext (mul_inv_cancel_right _ _) ?_
    dsimp only
    rw [mul_inv_cancel_right, add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma ps_apply (s : G) (I : G → ZMod 2) (q : G × ZMod 2) :
    ps s I q = (q.1 * s⁻¹, q.2 + I (q.1 * s⁻¹)) := rfl

lemma ps_mul (s t : G) (I J : G → ZMod 2) :
    ps s I * ps t J = ps (s * t) fun y ↦ I y + J (y * s) := by
  refine Equiv.ext fun q ↦ ?_
  rw [Equiv.Perm.mul_apply, ps_apply, ps_apply, ps_apply, mul_inv_rev, ← mul_assoc]
  refine Prod.ext rfl ?_
  dsimp only
  rw [inv_mul_cancel_right, add_assoc, add_comm (J _)]

lemma ps_one : ps 1 (fun _ ↦ 0) = 1 := Equiv.ext fun q ↦ by rw [ps_apply]; simp

lemma ps_congr {s t : G} {I J : G → ZMod 2} (h : s = t) (hI : ∀ y, I y = J y) : ps s I = ps t J := by
  rw [h, funext hI]

/-- The permutations of this form are a subgroup. -/
lemma ps_closed {K : Type*} [Group K] (F : K →* Equiv.Perm (G × ZMod 2)) (j : K →* G) {x y : K}
    (hx : ∃ I, F x = ps (j x) I) (hy : ∃ I, F y = ps (j y) I) : ∃ I, F (x * y) = ps (j (x * y)) I := by
  obtain ⟨I, hI⟩ := hx; obtain ⟨J, hJ⟩ := hy
  exact ⟨_, by rw [map_mul, hI, hJ, ps_mul, map_mul]⟩

lemma ps_pow (s : G) (I : G → ZMod 2) (n : ℕ) :
    ps s I ^ n = ps (s ^ n) fun y ↦ ∑ i ∈ Finset.range n, I (y * s ^ i) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← ps_one]; exact ps_congr rfl fun y ↦ by simp
  | succ n ih =>
    rw [pow_succ', ih, ps_mul, pow_succ']
    refine ps_congr rfl fun y ↦ ?_
    rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, ← pow_succ']

/-- Along the cosets of a cyclic group there are functions with prescribed increments, except at the
position `0`. -/
lemma exists_cyc (N : ℕ) [NeZero N] (s : G) (hs : s ^ N = 1) (σ : G → ZMod N)
    (hσ : ∀ x, σ (x * s) = σ x + 1) (D : G → ZMod 2) :
    ∃ I : G → ZMod 2, ps s I ^ N = 1 ∧ ∀ x, σ x ≠ 0 → I x = D x := by
  let φ : G → ZMod 2 := fun x ↦ ∑ i ∈ Finset.range (σ x - 1).val, D (x * s⁻¹ ^ (i + 1))
  refine ⟨fun x ↦ φ (x * s) + φ x, ?_, fun x hx ↦ ?_⟩
  · have key : ∀ n x, ∑ i ∈ Finset.range n, (φ (x * s ^ i * s) + φ (x * s ^ i)) =
        φ (x * s ^ n) + φ x := by
      intro n x
      induction n with
      | zero => rw [pow_zero, mul_one, CharTwo.add_self_eq_zero]; rfl
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, mul_assoc x, ← pow_succ]
        generalize φ _ = a; generalize φ x = b; generalize φ _ = c
        revert a b c; decide
    rw [ps_pow, hs, ← ps_one]
    exact ps_congr rfl fun y ↦ by rw [key, hs, mul_one, CharTwo.add_self_eq_zero]
  · have h1 : (σ (x * s) - 1).val = (σ x - 1).val + 1 := by
      rw [hσ, add_sub_cancel_right]
      have h2 : (σ x - 1).val + 1 < N ∨ (σ x - 1).val + 1 = N := by
        have := ZMod.val_lt (σ x - 1); omega
      have h3 : (((σ x - 1).val + 1 : ℕ) : ZMod N) = σ x := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, sub_add_cancel]
      rcases h2 with h2 | h2
      · rw [← h3, ZMod.val_natCast_of_lt h2, h3]
      · rw [h2, ZMod.natCast_self] at h3; exact (hx h3.symm).elim
    have h2 : φ (x * s) = φ x + D x := by
      simp only [φ]
      rw [h1, Finset.sum_range_succ', zero_add, pow_one, mul_inv_cancel_right]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ' _ (i + 1), ← mul_assoc, mul_inv_cancel_right]
    change φ (x * s) + φ x = D x
    rw [h2, add_right_comm, CharTwo.add_self_eq_zero, zero_add]

/-- The universal property of `Λ`. -/
def lamLift {K : Type*} [Group K] (f : Zn →* K) (g : Z3 →* K) : L →* K :=
  (Coprod.lift f g).comp lamEquiv.symm.toMonoidHom

lemma lamLift_om {K : Type*} [Group K] (f : Zn →* K) (g : Z3 →* K) (j : ZMod nn) :
    lamLift f g (om j) = f (Multiplicative.ofAdd j) := by
  have h : lamEquiv (Coprod.inl (Multiplicative.ofAdd j)) = om j :=
    Coprod.lift_apply_inl SemidirectProduct.inr et _
  change Coprod.lift f g (lamEquiv.symm (om j)) = _
  rw [← h, MulEquiv.symm_apply_apply, Coprod.lift_apply_inl]

lemma lamLift_et {K : Type*} [Group K] (f : Zn →* K) (g : Z3 →* K) (u : Z3) :
    lamLift f g (et u) = g u := by
  have h : lamEquiv (Coprod.inr u) = et u :=
    Coprod.lift_apply_inr SemidirectProduct.inr et _
  change Coprod.lift f g (lamEquiv.symm (et u)) = _
  rw [← h, MulEquiv.symm_apply_apply, Coprod.lift_apply_inr]

/-! ## The configuration -/

/-- The element `η` of `Γ`. -/
def nG : G := gL (et gn)

/-- The element `ζ` of `Γ`. -/
def zG : G := gA (aZ (ltr true gn))

/-- The element `ζ'` of `Γ`. -/
def yG : G := gA (aZ (ltr false gn))

lemma zG_mul_yG : zG * yG = gL (jL cc) := by
  have := aZ_cc 1
  rw [zpow_one] at this
  rw [zG, yG, ← map_mul, ← map_mul, gL_jL, ← this]; rfl

lemma gn_pow : gn ^ 3 = 1 := by decide

lemma zG_pow : zG ^ 3 = 1 := by rw [zG, ← map_pow, ← map_pow, ← map_pow, gn_pow]; simp

lemma yG_pow : yG ^ 3 = 1 := by rw [yG, ← map_pow, ← map_pow, ← map_pow, gn_pow]; simp

lemma nG_pow : nG ^ 3 = 1 := by rw [nG, ← map_pow, ← map_pow, gn_pow]; simp

lemma wG_pow_eq (n : ℕ) : wG ^ n = gL (om n) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, om_zero, map_one]
  | succ n ih => rw [pow_succ, ih, wG, ← map_mul, ← om_add, Nat.cast_succ]

lemma wG_pow : wG ^ nn = 1 := by rw [wG_pow_eq, ZMod.natCast_self, om_zero, map_one]

/-- A configuration. -/
structure Cf where
  /-- The position in the coset of `⟨ω⟩`. -/
  s1 : G → ZMod nn
  /-- The position in the coset of `⟨η⟩`. -/
  s2 : G → ZMod 3
  /-- The type in the coset of `C'`. -/
  ty : G → ZMod 3
  /-- The bits. -/
  bt : G → Bool

/-- The positions and types change by `1` or `-1` along the generators. -/
structure Cf.Ok (q : Cf) : Prop where
  h1 : ∀ x, q.s1 (x * wG) = q.s1 x + 1
  h2 : ∀ x, q.s2 (x * nG) = q.s2 x + 1
  h3 : ∀ x, q.ty (x * zG) = q.ty x + 1
  h4 : ∀ x, q.ty (x * yG) = q.ty x - 1

/-- The first element on which `f` depends. -/
def d1 (f : G) : G := f * zG * yG * yG * zG

/-- The second element on which `f` depends. -/
def d2 (f : G) : G := f * zG * yG

/-- The dependence relation. -/
def Dep (b : G → Bool) (h f : G) : Prop := (h = d1 f ∧ b h = true) ∨ (h = d2 f ∧ b h = false)

/-- The branching process ends for every element. -/
def Ex' (b : G → Bool) : Prop := ∀ f, Acc (Dep b) f

/-- The edges of the tree, as a relation. -/
def Te (q : Cf) (a b : G) : Prop :=
  (b = a * wG ∧ q.s1 a ≠ 0) ∨ (b = a * nG ∧ q.s2 a ≠ 0) ∨
  ∃ f, q.ty f = 0 ∧ a = f * zG * zG ∧ b = if q.bt f then f else f * zG

/-! ## Functions with prescribed increments on the edges -/

lemma z3_pow_mul {s : G} (hs : s ^ 3 = 1) (x : G) : x * s * s * s = x := by
  rw [mul_assoc, mul_assoc, ← mul_assoc s, ← pow_three', hs, mul_one]

/-- The increments along `ζ` and `ζ'`. -/
lemma exists_inc (q : Cf) (hq : q.Ok) (hb : Ex' q.bt) (d D : G → ZMod 2) :
    ∃ I J : G → ZMod 2, ps zG I ^ 3 = 1 ∧ ps yG J ^ 3 = 1 ∧ (∀ y, I y + J (y * zG) = d y) ∧
      ∀ f, q.ty f = 0 → (q.bt f = true → I (f * zG * zG) = D f) ∧
        (q.bt f = false → I (f * zG) = D f) := by
  -- the recursion for the increments at the elements of type `0`
  obtain ⟨j, hj⟩ : ∃ j : G → ZMod 2, ∀ f, j f = (if q.bt (d1 f) = true then j (d1 f) else 0) +
      (if q.bt (d2 f) = false then j (d2 f) else 0) +
      (D (d1 f) + D (d2 f) + d f + d (d1 f * zG) + d (d2 f * zG * zG)) := by
    have hwf : WellFounded (Dep q.bt) := ⟨hb⟩
    refine ⟨hwf.fix fun f j ↦ (if h : q.bt (d1 f) = true then j (d1 f) (Or.inl ⟨rfl, h⟩) else 0) +
      (if h : q.bt (d2 f) = false then j (d2 f) (Or.inr ⟨rfl, h⟩) else 0) +
      (D (d1 f) + D (d2 f) + d f + d (d1 f * zG) + d (d2 f * zG * zG)), fun f ↦ ?_⟩
    rw [hwf.fix_eq]; rfl
  let I : G → ZMod 2 := fun x ↦ if q.ty x = 0 then j x else if q.ty x = 1 then
    (if q.bt (x * zG * zG) then j (x * zG * zG) + D (x * zG * zG) else D (x * zG * zG)) else
    (if q.bt (x * zG) then D (x * zG) else j (x * zG) + D (x * zG))
  have hz : ∀ x, x * zG * zG * zG = x := z3_pow_mul zG_pow
  have hy : ∀ x, x * yG * yG * yG = x := z3_pow_mul yG_pow
  have I0 : ∀ f, q.ty f = 0 → I f = j f := fun f h ↦ ite_eq_left h
  have I1 : ∀ f, q.ty f = 0 → I (f * zG) = if q.bt f then j f + D f else D f := fun f h ↦ by
    have h1 : q.ty (f * zG) = 1 := by rw [hq.h3, h]; rfl
    simp only [I, h1, hz]; rfl
  have I2 : ∀ f, q.ty f = 0 → I (f * zG * zG) = if q.bt f then D f else j f + D f := fun f h ↦ by
    have h1 : q.ty (f * zG * zG) = 2 := by rw [hq.h3, hq.h3, h]; rfl
    simp only [I, h1, hz]; rfl
  have hI : ∀ f, q.ty f = 0 → I f + I (f * zG) + I (f * zG * zG) = 0 := fun f h ↦ by
    rw [I0 f h, I1 f h, I2 f h]
    generalize j f = a; generalize D f = b
    split_ifs <;> revert a b <;> decide
  let J : G → ZMod 2 := fun y ↦ I (y * zG * zG) + d (y * zG * zG)
  have hJ : ∀ f, q.ty f = 0 → J (f * zG) + J (f * zG * yG) + J (f * zG * yG * yG) = 0 := fun f h ↦ by
    have t1 : q.ty (d1 f) = 0 := by rw [d1, hq.h3, hq.h4, hq.h4, hq.h3, h]; rfl
    have t2 : q.ty (d2 f) = 0 := by rw [d2, hq.h4, hq.h3, h]; rfl
    have e1 : J (f * zG) = j f + d f := by simp only [J]; rw [hz, I0 f h]
    have e2 : J (f * zG * yG) = (if q.bt (d2 f) then D (d2 f) else j (d2 f) + D (d2 f)) +
        d (d2 f * zG * zG) := by rw [← I2 _ t2]; rfl
    have e3 : J (f * zG * yG * yG) = (if q.bt (d1 f) then j (d1 f) + D (d1 f) else D (d1 f)) +
        d (d1 f * zG) := by rw [← I1 _ t1]; rfl
    rw [e1, e2, e3, hj f]
    generalize j (d1 f) = a; generalize j (d2 f) = b; generalize D (d1 f) = a'
    generalize D (d2 f) = b'; generalize d f = e; generalize d (d1 f * zG) = e'
    generalize d (d2 f * zG * zG) = e''
    cases q.bt (d1 f) <;> cases q.bt (d2 f) <;> revert a b a' b' e e' e'' <;> decide
  have hsum : ∀ (s : G) (K : G → ZMod 2), s ^ 3 = 1 →
      (∀ y, K y + K (y * s) + K (y * s * s) = 0) → ps s K ^ 3 = 1 := fun s K hs hK ↦ by
    rw [ps_pow, hs, ← ps_one]
    refine ps_congr rfl fun y ↦ ?_
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one,
      pow_one, sq, ← mul_assoc, hK]
  have hcase : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  refine ⟨I, J, hsum zG I zG_pow fun y ↦ ?_, hsum yG J yG_pow fun y ↦ ?_, fun y ↦ ?_, fun f h ↦ ?_⟩
  · rcases hcase (q.ty y) with h | h | h
    · exact hI y h
    · have := hI (y * zG * zG) (by rw [hq.h3, hq.h3, h]; rfl)
      rw [hz] at this
      rw [← this]; ring
    · have := hI (y * zG) (by rw [hq.h3, h]; rfl)
      rw [hz] at this
      rw [← this]; ring
  · have key : ∀ y, q.ty y = 1 → J y + J (y * yG) + J (y * yG * yG) = 0 := fun y h ↦ by
      have := hJ (y * zG * zG) (by rw [hq.h3, hq.h3, h]; rfl)
      rwa [hz] at this
    rcases hcase (q.ty y) with h | h | h
    · have := key (y * yG * yG) (by rw [hq.h4, hq.h4, h]; rfl)
      rw [hy] at this
      rw [← this]; ring
    · exact key y h
    · have := key (y * yG) (by rw [hq.h4, h]; rfl)
      rw [hy] at this
      rw [← this]; ring
  · simp only [J]
    rw [hz, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · rw [I1 f h, I2 f h]
    exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by rw [h]; rfl⟩

/-- **Every function on the edges of the tree is a coboundary.** -/
theorem exists_pot (q : Cf) (hq : q.Ok) (hb : Ex' q.bt) (D : G → G → ZMod 2) :
    ∃ φ : G → ZMod 2, ∀ a b, Te q a b → φ b = φ a + D a b := by
  obtain ⟨I₁, a1, a2⟩ := exists_cyc nn wG wG_pow q.s1 hq.h1 fun x ↦ D x (x * wG)
  obtain ⟨I₂, b1, b2⟩ := exists_cyc 3 nG nG_pow q.s2 hq.h2 fun x ↦ D x (x * nG)
  let FL : L →* Equiv.Perm (G × ZMod 2) := lamLift (homZ nn _ a1) (homZ 3 _ b1)
  have hw : FL (om 1) = ps wG I₁ := (lamLift_om _ _ 1).trans (pow_one _)
  have he : FL (et gn) = ps nG I₂ := (lamLift_et _ _ gn).trans (pow_one _)
  have hFL : ∀ x, ∃ I, FL x = ps (gL x) I := by
    intro x
    have h1 : ∀ n : ℕ, ∃ I, FL (om n) = ps (gL (om n)) I := fun n ↦ by
      induction n with
      | zero => exact ⟨_, by rw [Nat.cast_zero, om_zero, map_one, map_one, ps_one]⟩
      | succ n ih =>
        rw [Nat.cast_succ, om_add]
        exact ps_closed FL gL ih ⟨_, hw⟩
    have h2 : ∀ u, ∃ I, FL (et u) = ps (gL (et u)) I := fun u ↦ by
      have h3 : ∃ I, FL (et (gn * gn)) = ps (gL (et (gn * gn))) I := by
        rw [map_mul]; exact ps_closed FL gL ⟨_, he⟩ ⟨_, he⟩
      rcases z3_cases u with rfl | rfl | rfl
      · exact ⟨_, by rw [map_one, map_one, map_one, ps_one]⟩
      · exact ⟨_, he⟩
      · exact h3
    induction x using lam_induction with
    | h1 => exact ⟨_, by rw [map_one, map_one, ps_one]⟩
    | h2 x j ih => exact ps_closed FL gL ih (by rw [← ZMod.natCast_zmod_val j]; exact h1 _)
    | h3 x u ih => exact ps_closed FL gL ih (h2 u)
  obtain ⟨d, hd⟩ := hFL (jL cc)
  obtain ⟨I, J, c1, c2, c3, c4⟩ := exists_inc q hq hb d fun f ↦
    if q.bt f then D (f * zG * zG) f else D (f * zG * zG) (f * zG)
  let FZ : C →* Equiv.Perm (G × ZMod 2) := CoprodI.lift fun t : Bool ↦
    (if t then homZ 3 _ c1 else homZ 3 _ c2 : Z3 →* Equiv.Perm (G × ZMod 2))
  have hz : FZ (ltr true gn) = ps zG I := (CoprodI.lift_of _ _).trans (pow_one _)
  have hy : FZ (ltr false gn) = ps yG J := (CoprodI.lift_of _ _).trans (pow_one _)
  have hcc : FL (jL cc) = FZ cc := by
    rw [hd, cc, map_mul FZ, hz, hy, ps_mul]
    exact ps_congr zG_mul_yG.symm fun y ↦ (c3 y).symm
  let FA : A →* Equiv.Perm (G × ZMod 2) := aLift (FL.comp jL) FZ hcc
  let F : G →* Equiv.Perm (G × ZMod 2) := gLift FA FL fun c ↦ (aLift_aC (FL.comp jL) FZ hcc c).symm
  have hFgL : ∀ x, F (gL x) = FL x := fun x ↦ gLift_gL _ _ _ x
  have hFz : ∀ c, F (gA (aZ c)) = FZ c := fun c ↦
    (gLift_gA _ _ _ _).trans (aLift_aZ _ _ _ c)
  -- every element acts by a translation
  have hF : ∀ x, ∃ I, F x = ps x I := by
    have hZ : ∀ c, ∃ I, F (gA (aZ c)) = ps (gA (aZ c)) I := by
      have h3 : ∀ t u, ∃ I, F (gA (aZ (ltr t u))) = ps (gA (aZ (ltr t u))) I := fun t u ↦ by
        have h4 : ∃ I, F (gA (aZ (ltr t gn))) = ps (gA (aZ (ltr t gn))) I := by
          rw [hFz]; cases t; exacts [⟨_, hy⟩, ⟨_, hz⟩]
        rcases z3_cases u with rfl | rfl | rfl
        · exact ⟨_, by rw [map_one, map_one, map_one, map_one, ps_one]⟩
        · exact h4
        · have e : gA (aZ (ltr t gn⁻¹)) = gA (aZ (ltr t gn)) * gA (aZ (ltr t gn)) := by
            rw [← map_mul, ← map_mul, ← map_mul]; rfl
          rw [e]; exact ps_closed F (MonoidHom.id G) h4 h4
      intro c
      induction c using c_induction with
      | h1 => exact ⟨_, by rw [map_one, map_one, map_one, ps_one]⟩
      | h2 g t u ih =>
        rw [map_mul, map_mul]; exact ps_closed F (MonoidHom.id G) ih (h3 t u)
    have hL : ∀ y, ∃ I, F (gL y) = ps (gL y) I := fun y ↦ by rw [hFgL]; exact hFL y
    have hA : ∀ a, ∃ I, F (gA a) = ps (gA a) I := fun a ↦ by
      induction a using a_induction with
      | h1 => exact ⟨_, by rw [map_one, map_one, ps_one]⟩
      | h2 x c ih =>
        rw [map_mul, ← gL_jL]; exact ps_closed F (MonoidHom.id G) ih (hL _)
      | h3 x c ih => rw [map_mul]; exact ps_closed F (MonoidHom.id G) ih (hZ c)
    intro x
    induction x using g_induction with
    | h1 => exact ⟨_, by rw [map_one, ps_one]⟩
    | h2 x a ih => exact ps_closed F (MonoidHom.id G) ih (hA a)
    | h3 x y ih => exact ps_closed F (MonoidHom.id G) ih (hL y)
  let φ : G → ZMod 2 := fun x ↦ ((F x).symm (1, 0)).2
  have hφ : ∀ x, (F x).symm (1, 0) = (x, φ x) := fun x ↦ by
    obtain ⟨I, hI⟩ := hF x
    refine Prod.ext ?_ rfl
    rw [hI]; exact one_mul x
  have hstep : ∀ x s I, F s = ps s I → φ (x * s) = φ x + I x := fun x s I h ↦ by
    have : (F (x * s)).symm (1, 0) = (F s).symm ((F x).symm (1, 0)) := by
      rw [map_mul]; rfl
    change ((F (x * s)).symm (1, 0)).2 = _
    rw [this, hφ, h]; rfl
  have sw := fun x ↦ hstep x wG I₁ ((hFgL _).trans hw)
  have se := fun x ↦ hstep x nG I₂ ((hFgL _).trans he)
  have sz := fun x ↦ hstep x zG I ((hFz _).trans hz)
  refine ⟨φ, ?_⟩
  rintro a b (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨f, h, rfl, rfl⟩)
  · rw [sw, a2 a h]
  · rw [se, b2 a h]
  · obtain ⟨h5, h6⟩ := c4 f h
    cases hf : q.bt f
    · have h7 := h6 hf
      rw [hf] at h7
      have h8 := sz (f * zG)
      rw [h7] at h8
      simp only [Bool.false_eq_true, ite_false] at h8 ⊢
      rw [h8, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · have h7 := h5 hf
      rw [hf] at h7
      have h8 := sz (f * zG * zG)
      rw [h7, z3_pow_mul zG_pow] at h8
      simpa only [ite_true] using h8

/-! ## The tree -/

/-- The graph whose edges are the edges of the tree. -/
def TG (q : Cf) : SimpleGraph G := SimpleGraph.fromRel (Te q)

lemma wG_ne (a : G) : a ≠ a * wG := fun h ↦ fc_wG_ne a (congrArg fc h)

lemma nG_ne (a : G) : a ≠ a * nG := fun h ↦ by
  have h1 : gL (et gn) = gL 1 := (left_eq_mul.1 h).trans (map_one gL).symm
  exact gn_ne_one (et_inj.1 ((gL_injective h1).trans (map_one et).symm))

lemma zG_ne (a : G) : a ≠ a * zG := fun h ↦ by
  have h1 : gA (aZ (ltr true gn)) = gA (aZ 1) := (left_eq_mul.1 h).trans (by simp)
  exact gn_ne_one (MinimalSpanningForests.ltr_eq_one.1 (aZ_injective (gA_injective h1)))

lemma Te.ne {q : Cf} {a b : G} (h : Te q a b) : a ≠ b := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨f, -, rfl, rfl⟩
  · exact wG_ne a
  · exact nG_ne a
  · split_ifs
    · intro e
      have h1 := zG_ne (f * zG * zG)
      rw [z3_pow_mul zG_pow] at h1; exact h1 e
    · exact (zG_ne (f * zG)).symm

/-- If the values of a position function increase along `s` and the steps from nonzero positions are
connections, then all steps are connections. -/
lemma reach_cyc {H : SimpleGraph G} (N : ℕ) [NeZero N] {s : G} (hs : s ^ N = 1) {σ : G → ZMod N}
    (hσ : ∀ x, σ (x * s) = σ x + 1) (h : ∀ x, σ x ≠ 0 → H.Reachable x (x * s)) (x : G) :
    H.Reachable x (x * s) := by
  by_cases h0 : σ x = 0
  · have key : ∀ n < N, H.Reachable (x * s) (x * s * s ^ n) := by
      intro n
      induction n with
      | zero => intro _; rw [pow_zero, mul_one]
      | succ n ih =>
        intro hn
        rw [pow_succ, ← mul_assoc]
        refine (ih (by omega)).trans (h _ ?_)
        have h2 : ∀ m : ℕ, σ (x * s * s ^ m) = ((m + 1 : ℕ) : ZMod N) := fun m ↦ by
          induction m with
          | zero => rw [pow_zero, mul_one, hσ, h0]; simp
          | succ m ih => rw [pow_succ, ← mul_assoc, hσ, ih, ← Nat.cast_succ]
        rw [h2, Ne, ZMod.natCast_eq_zero_iff]
        exact fun h ↦ absurd (Nat.le_of_dvd (Nat.succ_pos n) h) (by omega)
    have hN := NeZero.pos N
    have := key (N - 1) (by omega)
    rw [mul_assoc x, ← pow_succ', Nat.sub_add_cancel hN, hs, mul_one] at this
    exact this.symm
  · exact h x h0

/-- **Section 2.** The graph is a tree. -/
theorem isTree_TG (q : Cf) (hq : q.Ok) (hb : Ex' q.bt) : (TG q).IsTree := by
  have hadj : ∀ {a b}, Te q a b → (TG q).Reachable a b := fun h ↦
    SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨h.ne, Or.inl h⟩)
  refine ⟨?_, ?_⟩
  · -- the cosets of `Λ` are connected
    have hw := reach_cyc (H := TG q) nn wG_pow hq.h1 fun x h ↦ hadj (Or.inl ⟨rfl, h⟩)
    have he := reach_cyc (H := TG q) 3 nG_pow hq.h2 fun x h ↦ hadj (Or.inr (Or.inl ⟨rfl, h⟩))
    have hL : ∀ y x, (TG q).Reachable x (x * gL y) := by
      have h1 : ∀ (n : ℕ) x, (TG q).Reachable x (x * gL (om n)) := fun n ↦ by
        induction n with
        | zero => intro x; rw [Nat.cast_zero, om_zero, map_one, mul_one]
        | succ n ih =>
          intro x
          rw [Nat.cast_succ, om_add, map_mul, ← mul_assoc]; exact (ih x).trans (hw _)
      have h2 : ∀ u x, (TG q).Reachable x (x * gL (et u)) := fun u x ↦ by
        rcases z3_cases u with rfl | rfl | rfl
        · rw [map_one, map_one, mul_one]
        · exact he x
        · have e : gL (et gn⁻¹) = nG * nG := by rw [nG, ← map_mul, ← map_mul]; rfl
          rw [e, ← mul_assoc]; exact (he x).trans (he _)
      intro y
      induction y using lam_induction with
      | h1 => intro x; rw [map_one, mul_one]
      | h2 y j ih =>
        intro x
        rw [map_mul, ← mul_assoc, ← ZMod.natCast_zmod_val j]; exact (ih x).trans (h1 _ _)
      | h3 y u ih => intro x; rw [map_mul, ← mul_assoc]; exact (ih x).trans (h2 _ _)
    have hc : ∀ x, (TG q).Reachable x (x * zG * yG) := fun x ↦ by
      rw [mul_assoc, zG_mul_yG]; exact hL _ x
    have hz : ∀ x, x * zG * zG * zG = x := z3_pow_mul zG_pow
    have hy : ∀ x, x * yG * yG * yG = x := z3_pow_mul yG_pow
    -- the first two regions at an element of type `0`, by induction along the branching process
    have h0 : ∀ f, q.ty f = 0 → (TG q).Reachable f (f * zG) := by
      intro f
      induction hb f with
      | intro f _ ih =>
        intro hf
        have t1 : q.ty (d1 f) = 0 := by rw [d1, hq.h3, hq.h4, hq.h4, hq.h3, hf]; rfl
        have t2 : q.ty (d2 f) = 0 := by rw [d2, hq.h4, hq.h3, hf]; rfl
        -- the region of `f ζ` contains `d1 f * ζ`
        have a1 : (TG q).Reachable (d1 f * zG) (f * zG) := by
          have := hc (d1 f * zG)
          rwa [d1, hz, hy] at this
        have a2 : (TG q).Reachable (d1 f * zG) (d1 f * zG * zG) := by
          cases h : q.bt (d1 f)
          · have := hadj (Or.inr (Or.inr ⟨d1 f, t1, rfl, rfl⟩))
            rw [h] at this
            exact SimpleGraph.Reachable.symm this
          · have := hadj (Or.inr (Or.inr ⟨d1 f, t1, rfl, rfl⟩))
            rw [h] at this
            exact (ih _ (Or.inl ⟨rfl, h⟩) t1).symm.trans (SimpleGraph.Reachable.symm this)
        have a3 : (TG q).Reachable (d2 f * zG * zG) (d1 f * zG * zG) := by
          have := hc (d2 f * zG * zG)
          rw [hz] at this
          have e : d1 f * zG * zG = d2 f * yG := by rw [d1, hz]; rfl
          rwa [e]
        have a4 : (TG q).Reachable (d2 f * zG * zG) (d2 f) := by
          have := hadj (Or.inr (Or.inr ⟨d2 f, t2, rfl, rfl⟩))
          cases h : q.bt (d2 f)
          · rw [h] at this
            exact SimpleGraph.Reachable.trans this (ih _ (Or.inr ⟨rfl, h⟩) t2).symm
          · rw [h] at this; exact this
        exact (hc f).trans (a4.symm.trans (a3.trans (a2.symm.trans a1)))
    have h1 : ∀ f, q.ty f = 0 → (TG q).Reachable f (f * zG * zG) := fun f hf ↦ by
      have := hadj (Or.inr (Or.inr ⟨f, hf, rfl, rfl⟩))
      cases h : q.bt f
      · rw [h] at this; exact (h0 f hf).trans (SimpleGraph.Reachable.symm this)
      · rw [h] at this; exact SimpleGraph.Reachable.symm this
    have hzz : ∀ x, (TG q).Reachable x (x * zG) := fun x ↦ by
      have hcase : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
      rcases hcase (q.ty x) with h | h | h
      · exact h0 x h
      · have hf : q.ty (x * zG * zG) = 0 := by rw [hq.h3, hq.h3, h]; rfl
        have b1 := h0 _ hf
        have b2 := h1 _ hf
        rw [hz] at b1 b2
        exact b1.symm.trans b2
      · have hf : q.ty (x * zG) = 0 := by rw [hq.h3, h]; rfl
        have b2 := h1 _ hf
        rw [hz] at b2
        exact b2.symm
    have hyy : ∀ x, (TG q).Reachable x (x * yG) := fun x ↦ by
      have b1 := hc (x * zG * zG)
      have b2 := hzz (x * zG * zG)
      rw [hz] at b1 b2
      exact b2.symm.trans b1
    have hZ : ∀ c x, (TG q).Reachable x (x * gA (aZ c)) := by
      intro c
      induction c using c_induction with
      | h1 => intro x; rw [map_one, map_one, mul_one]
      | h2 g t u ih =>
        intro x
        rw [map_mul, map_mul, ← mul_assoc]
        refine (ih x).trans ?_
        have h3 : ∀ x, (TG q).Reachable x (x * gA (aZ (ltr t gn))) := by
          cases t; exacts [hyy, hzz]
        rcases z3_cases u with rfl | rfl | rfl
        · rw [map_one, map_one, map_one, mul_one]
        · exact h3 _
        · have := h3 (x * gA (aZ g) * gA (aZ (ltr t gn⁻¹)))
          have e : gA (aZ (ltr t gn⁻¹)) = (gA (aZ (ltr t gn)))⁻¹ := by
            rw [map_inv, map_inv, map_inv]
          rw [e, inv_mul_cancel_right] at this
          rw [e]; exact this.symm
    have hA : ∀ a x, (TG q).Reachable x (x * gA a) := by
      intro a
      induction a using a_induction with
      | h1 => intro x; rw [map_one, mul_one]
      | h2 a c ih =>
        intro x; rw [map_mul, ← gL_jL, ← mul_assoc]; exact (ih x).trans (hL _ _)
      | h3 a c ih => intro x; rw [map_mul, ← mul_assoc]; exact (ih x).trans (hZ _ _)
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨1, fun x ↦ ?_⟩
    induction x using g_induction with
    | h1 => rfl
    | h2 x a ih => exact ih.trans (hA _ _)
    | h3 x y ih => exact ih.trans (hL _ _)
  · rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro u v huv
    obtain ⟨φ, hφ⟩ := exists_pot q hq hb fun a b ↦ if s(a, b) = s(u, v) then 1 else 0
    rw [SimpleGraph.isBridge_iff]
    intro hr
    have key : ∀ {a b}, ((TG q).deleteEdges {s(u, v)}).Walk a b → φ a = φ b := by
      intro a b w
      induction w with
      | nil => rfl
      | @cons a b c h _ ih =>
        rw [← ih]
        obtain ⟨h2, h3⟩ := SimpleGraph.deleteEdges_adj.1 h
        have h4 : s(a, b) ≠ s(u, v) := h3
        rcases ((SimpleGraph.fromRel_adj _ _ _).1 h2).2 with h5 | h5
        · rw [hφ _ _ h5, ite_eq_right h4, add_zero]
        · rw [hφ _ _ h5, ite_eq_right (by rwa [Sym2.eq_swap]), add_zero]
    have h1 : φ u = φ v := hr.elim key
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 huv).2 with h5 | h5
    · have := hφ _ _ h5
      rw [ite_eq_left rfl, ← h1] at this
      exact one_ne_zero (left_eq_add.1 this)
    · have := hφ _ _ h5
      rw [ite_eq_left Sym2.eq_swap, ← h1] at this
      exact one_ne_zero (left_eq_add.1 this)

end

end UniquenessThresholdSpanningTrees
