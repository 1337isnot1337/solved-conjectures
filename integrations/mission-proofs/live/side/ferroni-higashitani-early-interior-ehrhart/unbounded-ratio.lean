import Mathlib
import Definitions.Def_Prove2MeFerroniHigashitaniInteriorEhrhart

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b, the
modules in the import closure of lean/Conjectures/FerroniHigashitani.lean (FerroniHigashitani*
files), curated by OpenAI Codex and Cinna Davis (discovery issue #409). The Cayley-box construction
is credited to Ferroni (arXiv:2609.10513); the question is Question 5.12(a) of L. Ferroni and
A. Higashitani (arXiv:2307.10852). Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: imports removed and each module wrapped in a `section`; no other change to
the source. New for this port: the namespace `FHGenBridge` (a linear coordinate change from the
repository's `Space m` to `Fin (D m) -> R` carrying its standard lattice to integer points, so
that the platform's `polytope`, `dilate`, `IDP` and `interiorCount` become the repository's; this
generalizes to every m the bridge written for the companion dimension-170 port; and an elementary
growth estimate for `prefixCount m 1 * prefixCount m 5 / prefixCount m 3 ^ 2`, the unbounded-ratio
step of the written proof, which the repository's Lean code does not contain), and the final
theorem `solution`.
-/

-- ===== from lean/Conjectures/FerroniHigashitaniBox.lean =====
section
/-! The integer Cayley boxes in the old lattice. Six base coordinates
encode the homogeneous degree, and each of five groups has `m` shared
coordinates and `2 * m` singleton coordinates. -/

open Finset

namespace FerroniHigashitani

abbrev BoxIndex (m : ℕ) := Fin 5 × Fin m × Fin 3

variable {m : ℕ}

def capacity (b : Fin 6 → ℕ) (c : BoxIndex m) : ℕ :=
  if c.2.2 = 0 then b 0 + b c.1.succ else 2 * b c.1.succ

theorem capacity_add (a b : Fin 6 → ℕ) (c : BoxIndex m) :
    capacity (a + b) c = capacity a c + capacity b c := by
  simp only [capacity, Pi.add_apply]
  split_ifs <;> omega

def baseVertex (j : Fin 6) (i : Fin 6) : ℕ := if i = j then 1 else 0

@[simp] theorem sum_baseVertex (j : Fin 6) : ∑ i, baseVertex j i = 1 := by
  simp [baseVertex]

/-- Points of any homogeneous degree in the old lattice and closed cone. -/
structure OldPoint (m : ℕ) where
  b : Fin 6 → ℕ
  x : BoxIndex m → ℕ
  bounded : ∀ c, x c ≤ capacity b c

def OldPoint.degree (p : OldPoint m) : ℕ := ∑ i, p.b i

private theorem exists_positive_base {p : OldPoint m} (hp : 0 < p.degree) :
    ∃ j, 0 < p.b j := by
  by_contra! h
  have hb (i : Fin 6) : p.b i = 0 := by have := h i; omega
  simp [OldPoint.degree, hb] at hp

/-- Split off a degree-one box point over a positive base coordinate. -/
theorem split_degree_one (p : OldPoint m) (hp : 0 < p.degree) :
    ∃ q r : OldPoint m, q.degree = 1 ∧ r.degree + 1 = p.degree ∧
      q.b + r.b = p.b ∧ q.x + r.x = p.x := by
  obtain ⟨j, hj⟩ := exists_positive_base hp
  let a := baseVertex j
  let b : Fin 6 → ℕ := fun i => p.b i - a i
  have hab : a + b = p.b := by
    funext i
    by_cases hi : i = j
    · subst i
      simp only [Pi.add_apply, b, a, baseVertex, ↓reduceIte]
      omega
    · simp [b, a, baseVertex, hi]
  let x (c : BoxIndex m) := min (p.x c) (capacity a c)
  let y (c : BoxIndex m) := p.x c - x c
  let q : OldPoint m := ⟨a, x, fun c => min_le_right _ _⟩
  let r : OldPoint m := ⟨b, y, fun c => by
    have hc := p.bounded c
    rw [← hab, capacity_add] at hc
    dsimp [y, x]
    omega⟩
  have hdq : q.degree = 1 := sum_baseVertex j
  have hdegree : q.degree + r.degree = p.degree := by
    unfold OldPoint.degree q r
    rw [← sum_add_distrib]
    change ∑ i, (a + b) i = _
    rw [hab]
  refine ⟨q, r, hdq, by omega, hab, ?_⟩
  funext c
  change x c + (p.x c - x c) = p.x c
  have hx : x c ≤ p.x c := min_le_left _ _
  omega

/-- Every old-lattice point is the sum of exactly its degree many degree-one
points, with the sum taken separately on the base and spatial coordinates. -/
theorem oldPoint_idp (p : OldPoint m) :
    ∃ f : Fin p.degree → OldPoint m, (∀ t, (f t).degree = 1) ∧
      (∀ i, ∑ t, (f t).b i = p.b i) ∧ (∀ c, ∑ t, (f t).x c = p.x c) := by
  suffices ∀ (k : ℕ) (q : OldPoint m), q.degree = k →
      ∃ f : Fin k → OldPoint m, (∀ t, (f t).degree = 1) ∧
        (∀ i, ∑ t, (f t).b i = q.b i) ∧ (∀ c, ∑ t, (f t).x c = q.x c) from
    this p.degree p rfl
  intro k
  induction k with
  | zero =>
    intro q hq
    have hb (i : Fin 6) : q.b i = 0 := by
      have hi : q.b i ≤ q.degree := single_le_sum (f := q.b) (fun _ _ => Nat.zero_le _) (mem_univ _)
      omega
    have hx (c : BoxIndex m) : q.x c = 0 := by
      have hc := q.bounded c
      simp [capacity, hb] at hc
      exact hc
    exact ⟨Fin.elim0, fun t => t.elim0, fun i => by simp [hb i], fun c => by simp [hx c]⟩
  | succ k ih =>
    intro q hq
    have hpos : 0 < q.degree := by omega
    obtain ⟨u, v, hu, hv, hb, hx⟩ := split_degree_one q hpos
    obtain ⟨f, hf, hfb, hfx⟩ := ih v (by omega)
    refine ⟨Fin.cons u f, ?_, ?_, ?_⟩
    · intro t
      exact Fin.cases hu hf t
    · intro i
      simpa [Fin.sum_univ_succ, hfb] using congrFun hb i
    · intro c
      simpa [Fin.sum_univ_succ, hfx] using congrFun hx c

end FerroniHigashitani
end

-- ===== from lean/Conjectures/FerroniHigashitaniRefined.lean =====
section
/-! Integral coordinates at scale six for the refined Cayley-box lattice.
The entries `b` contain the degree as their sum divided by six. The residue
condition requires that every original spatial coordinate have the same
fractional part. The remaining base coordinate then has that same residue. -/

open Finset

namespace FerroniHigashitani

variable {m : ℕ}

structure ScaledPoint (m : ℕ) where
  b : Fin 6 → ℤ
  x : BoxIndex m → ℤ

def zCapacity (b : Fin 6 → ℤ) (c : BoxIndex m) : ℤ :=
  if c.2.2 = 0 then b 0 + b c.1.succ else 2 * b c.1.succ

def ScaledPoint.residue (v : ScaledPoint m) (r : ℤ) : Prop :=
  (∀ j, v.b j % 6 = r % 6) ∧ (∀ c, v.x c % 6 = r % 6)

def ScaledPoint.closed (v : ScaledPoint m) : Prop :=
  (∀ j, 0 ≤ v.b j) ∧ (∀ c, 0 ≤ v.x c ∧ v.x c ≤ zCapacity v.b c)

def ScaledPoint.strict (v : ScaledPoint m) : Prop :=
  (∀ j, 0 < v.b j) ∧ (∀ c, 0 < v.x c ∧ v.x c < zCapacity v.b c)

def ScaledPoint.atDegree (v : ScaledPoint m) (k : ℕ) : Prop :=
  ∑ j, v.b j = 6 * (k : ℤ)

def encode (p : OldPoint m) (r : ℤ) : ScaledPoint m where
  b j := 6 * (p.b j : ℤ) + r
  x c := 6 * (p.x c : ℤ) + r

theorem encode_residue (p : OldPoint m) (r : ℤ) : (encode p r).residue r := by
  constructor <;> intro i <;> simp [encode]

theorem zCapacity_encode (p : OldPoint m) (r : ℤ) (c : BoxIndex m) :
    zCapacity (encode p r).b c = 6 * (capacity p.b c : ℤ) + 2 * r := by
  simp only [zCapacity, capacity, encode]
  split_ifs <;> push_cast <;> ring

theorem encode_closed (p : OldPoint m) {r : ℤ} (hr : 0 ≤ r) :
    (encode p r).closed := by
  refine ⟨fun j => by simp [encode, hr, add_nonneg], fun c => ?_⟩
  have hc : (p.x c : ℤ) ≤ (capacity p.b c : ℤ) := by exact_mod_cast p.bounded c
  rw [zCapacity_encode]
  dsimp only [encode]
  omega

theorem encode_strict (p : OldPoint m) {r : ℤ} (hr : 0 < r) :
    (encode p r).strict := by
  refine ⟨fun j => by dsimp [encode]; omega, fun c => ?_⟩
  have hc : (p.x c : ℤ) ≤ (capacity p.b c : ℤ) := by exact_mod_cast p.bounded c
  rw [zCapacity_encode]
  dsimp only [encode]
  omega

theorem encode_atDegree_iff (p : OldPoint m) (r : ℤ) (k : ℕ) :
    (encode p r).atDegree k ↔ (p.degree : ℤ) + r = k := by
  simp only [ScaledPoint.atDegree, encode, sum_add_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [show (∑ j, (p.b j : ℤ)) = (p.degree : ℤ) by simp [OldPoint.degree]]
  omega

theorem encode_injective (r : ℤ) : Function.Injective (fun p : OldPoint m => encode p r) := by
  intro p q hpq
  have hb : p.b = q.b := by
    funext j
    have h := congrArg (fun v : ScaledPoint m => v.b j) hpq
    dsimp [encode] at h
    omega
  have hx : p.x = q.x := by
    funext c
    have h := congrArg (fun v : ScaledPoint m => v.x c) hpq
    dsimp [encode] at h
    omega
  cases p
  cases q
  congr

theorem gap_residue {v : ScaledPoint m} {r : ℤ} (hr : v.residue r) (c : BoxIndex m) :
    (zCapacity v.b c - v.x c) % 6 = r % 6 := by
  have h0 := hr.1 0
  have hj := hr.1 c.1.succ
  have hx := hr.2 c
  unfold zCapacity
  split_ifs <;> omega

private theorem recover_coordinate {a r : ℤ} (ha : r ≤ a) (hr : a % 6 = r % 6) :
    6 * ((((a - r) / 6).toNat : ℕ) : ℤ) + r = a := by omega

private theorem recover_old_point (v : ScaledPoint m) {r : ℤ} (hres : v.residue r)
    (hb : ∀ j, r ≤ v.b j) (hx : ∀ c, r ≤ v.x c)
    (hgap : ∀ c, r ≤ zCapacity v.b c - v.x c) :
    ∃ p : OldPoint m, encode p r = v := by
  let b (j : Fin 6) := ((v.b j - r) / 6).toNat
  let x (c : BoxIndex m) := ((v.x c - r) / 6).toNat
  have eb (j : Fin 6) : 6 * (b j : ℤ) + r = v.b j := recover_coordinate (hb j) (hres.1 j)
  have ex (c : BoxIndex m) : 6 * (x c : ℤ) + r = v.x c := recover_coordinate (hx c) (hres.2 c)
  have hbound (c : BoxIndex m) : x c ≤ capacity b c := by
    have h : zCapacity v.b c = 6 * (capacity b c : ℤ) + 2 * r := by
      simp_rw [zCapacity, capacity, ← eb]
      split_ifs <;> push_cast <;> ring
    have hc := hgap c
    rw [h, ← ex c] at hc
    omega
  refine ⟨⟨b, x, hbound⟩, ?_⟩
  exact congrArg₂ ScaledPoint.mk (funext eb) (funext ex)

/-- At a given residue, a closed point is the corresponding nonnegative
translate of an old-lattice cone point. -/
theorem refined_closed_translate (v : ScaledPoint m) {r : ℤ}
    (hr0 : 0 ≤ r) (hr6 : r < 6) (hres : v.residue r) (hc : v.closed) :
    ∃! p : OldPoint m, encode p r = v := by
  obtain ⟨p, hp⟩ := recover_old_point v hres
    (fun j => by have := hres.1 j; have := hc.1 j; omega)
    (fun c => by have := hres.2 c; have := (hc.2 c).1; omega)
    (fun c => by have := gap_residue hres c; have := (hc.2 c).2; omega)
  exact ⟨p, hp, fun q hq => encode_injective r (hq.trans hp.symm)⟩

/-- For an interior point the zero residue is represented by six, giving
the shift by `6g'` in the zero coset. All other residues use their usual
representatives. -/
theorem refined_strict_translate (v : ScaledPoint m) {r : ℤ}
    (hr0 : 0 < r) (hr6 : r ≤ 6) (hres : v.residue r) (hc : v.strict) :
    ∃! p : OldPoint m, encode p r = v := by
  obtain ⟨p, hp⟩ := recover_old_point v hres
    (fun j => by have := hres.1 j; have := hc.1 j; omega)
    (fun c => by have := hres.2 c; have := (hc.2 c).1; omega)
    (fun c => by have := gap_residue hres c; have := (hc.2 c).2; omega)
  exact ⟨p, hp, fun q hq => encode_injective r (hq.trans hp.symm)⟩

end FerroniHigashitani
end

-- ===== from lean/Conjectures/FerroniHigashitaniGeometry.lean =====
section
/-! The Cayley boxes as subsets of the actual real spatial coordinate space.
Their homogeneous forms are affine after fixing the degree. -/

open Finset Set
open scoped Pointwise

namespace FerroniHigashitani

abbrev Space (m : ℕ) := (Fin 5 → ℝ) × (BoxIndex m → ℝ)

variable {m : ℕ}

private def baseProj (i : Fin 5) : Space m →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (LinearMap.fst ℝ _ _)

private def boxProj (c : BoxIndex m) : Space m →ₗ[ℝ] ℝ :=
  (LinearMap.proj c).comp (LinearMap.snd ℝ _ _)

noncomputable def baseForm (k : ℝ) : Fin 6 → (Space m →ᵃ[ℝ] ℝ) :=
  Fin.cases (AffineMap.const ℝ _ k - (∑ i, baseProj i).toAffineMap)
    (fun i => (baseProj i).toAffineMap)

@[simp] theorem baseForm_zero (k : ℝ) (v : Space m) :
    baseForm k 0 v = k - ∑ i, v.1 i := by
  simp [baseForm, baseProj]

@[simp] theorem baseForm_succ (k : ℝ) (i : Fin 5) (v : Space m) :
    baseForm k i.succ v = v.1 i := rfl

theorem sum_baseForm (k : ℝ) (v : Space m) : ∑ j, baseForm k j v = k := by
  rw [Fin.sum_univ_succ]
  simp

noncomputable def realCapacity (b : Fin 6 → ℝ) (c : BoxIndex m) : ℝ :=
  if c.2.2 = 0 then b 0 + b c.1.succ else 2 * b c.1.succ

noncomputable def capacityForm (k : ℝ) (c : BoxIndex m) : Space m →ᵃ[ℝ] ℝ :=
  if c.2.2 = 0 then baseForm k 0 + baseForm k c.1.succ
  else baseForm k c.1.succ + baseForm k c.1.succ

@[simp] theorem capacityForm_apply (k : ℝ) (c : BoxIndex m) (v : Space m) :
    capacityForm k c v = realCapacity (fun j => baseForm k j v) c := by
  unfold capacityForm realCapacity
  split_ifs <;> simp [two_mul]

abbrev FormIndex (m : ℕ) := Fin 6 ⊕ (BoxIndex m × Bool)

noncomputable def form (k : ℝ) : FormIndex m → (Space m →ᵃ[ℝ] ℝ)
  | .inl j => baseForm k j
  | .inr (c, false) => (boxProj c).toAffineMap
  | .inr (c, true) => capacityForm k c - (boxProj c).toAffineMap

private theorem form_surjective (k : ℝ) (i : FormIndex m) :
    Function.Surjective (form k i) := by
  intro t
  rcases i with j | ⟨c, side⟩
  · refine Fin.cases ?_ (fun j => ?_) j
    · refine ⟨(fun _ => (k - t) / 5, fun _ => 0), ?_⟩
      simp [form]
      ring
    · exact ⟨(fun _ => t, fun _ => 0), rfl⟩
  · cases side
    · exact ⟨(fun _ => 0, fun _ => t), rfl⟩
    · let v : Space m := (fun _ => 0, fun _ => 0)
      refine ⟨(v.1, fun _ => capacityForm k c v - t), ?_⟩
      have h (j : Fin 6) :
          baseForm (m := m) k j (v.1, fun _ => capacityForm k c v - t) = baseForm k j v := by
        refine Fin.cases ?_ (fun _ => rfl) j
        simp
      change capacityForm k c (v.1, fun _ => capacityForm k c v - t) -
        (capacityForm k c v - t) = t
      rw [capacityForm_apply]
      simp_rw [h]
      rw [← capacityForm_apply, sub_sub_cancel]

def closedSlice (k : ℝ) : Set (Space m) := ⋂ i, form k i ⁻¹' Ici 0

def strictSlice (k : ℝ) : Set (Space m) := ⋂ i, form k i ⁻¹' Ioi 0

theorem mem_closedSlice_iff (k : ℝ) (v : Space m) : v ∈ closedSlice k ↔
    (∀ j, 0 ≤ baseForm k j v) ∧
      (∀ c, 0 ≤ v.2 c ∧ v.2 c ≤ realCapacity (fun j => baseForm k j v) c) := by
  simp only [closedSlice, mem_iInter, Set.mem_preimage, Set.mem_Ici, Sum.forall, Prod.forall,
    Bool.forall_bool, form, AffineMap.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap, sub_nonneg,
    capacityForm_apply, boxProj, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.proj_apply]

theorem mem_strictSlice_iff (k : ℝ) (v : Space m) : v ∈ strictSlice k ↔
    (∀ j, 0 < baseForm k j v) ∧
      (∀ c, 0 < v.2 c ∧ v.2 c < realCapacity (fun j => baseForm k j v) c) := by
  simp only [strictSlice, mem_iInter, Set.mem_preimage, Set.mem_Ioi, Sum.forall, Prod.forall,
    Bool.forall_bool, form, AffineMap.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap, sub_pos,
    capacityForm_apply, boxProj, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.proj_apply]

theorem closedSlice_convex (k : ℝ) : Convex ℝ (closedSlice k : Set (Space m)) :=
  convex_iInter fun i => convex_Ici (0 : ℝ) |>.affine_preimage (form k i)

/-- The strict inequalities describe the topological interior in the original
spatial coordinates. Each defining form is continuous and open. -/
theorem interior_closedSlice (k : ℝ) : interior (closedSlice k : Set (Space m)) = strictSlice k := by
  unfold closedSlice strictSlice
  rw [interior_iInter_of_finite]
  apply Set.iInter_congr
  intro i
  have hcont := (form (m := m) k i).continuous_of_finiteDimensional
  rw [← ((form k i).isOpenMap hcont (form_surjective k i)).preimage_interior_eq_interior_preimage
    hcont, interior_Ici]

theorem baseForm_scale (k a : ℝ) (v : Space m) (i : Fin 6) :
    baseForm (a * k) i (a • v) = a * baseForm k i v := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have h : (∑ j : Fin 5, (a • v).1 j) = a * ∑ j, v.1 j := by
      simp [Finset.mul_sum]
    rw [baseForm_zero, baseForm_zero, h]
    ring
  · rfl

theorem realCapacity_scale (b : Fin 6 → ℝ) (a : ℝ) (c : BoxIndex m) :
    realCapacity (fun i => a * b i) c = a * realCapacity b c := by
  unfold realCapacity
  split_ifs <;> ring

theorem scale_mem_closedSlice_iff (k : ℝ) {a : ℝ} (ha : 0 < a) (v : Space m) :
    a • v ∈ closedSlice (a * k) ↔ v ∈ closedSlice k := by
  rw [mem_closedSlice_iff, mem_closedSlice_iff]
  simp_rw [baseForm_scale, realCapacity_scale]
  change ((∀ j, 0 ≤ a * baseForm k j v) ∧
    (∀ c, 0 ≤ a * v.2 c ∧ a * v.2 c ≤ a * realCapacity (fun j => baseForm k j v) c)) ↔ _
  simp [mul_nonneg_iff_of_pos_left ha, mul_le_mul_iff_right₀ ha]

theorem closedSlice_dilate (k : ℝ) {a : ℝ} (ha : 0 < a) :
    closedSlice (m := m) (a * k) = a • closedSlice k := by
  ext v
  constructor
  · intro hv
    have h : a • (a⁻¹ • v) = v := by simp [smul_smul, ha.ne']
    exact ⟨a⁻¹ • v, (scale_mem_closedSlice_iff k ha _).mp (by rwa [h]), h⟩
  · rintro ⟨w, hw, rfl⟩
    exact (scale_mem_closedSlice_iff k ha w).mpr hw

end FerroniHigashitani
end

-- ===== from lean/Conjectures/FerroniHigashitaniLattice.lean =====
section
/-! Identification of the integral coset calculation with the spatial
Cayley box over the real numbers. -/

open Finset

namespace FerroniHigashitani

variable {m : ℕ}

/-- The old spatial integral lattice enlarged by the all-one vector divided by six. -/
def refinedLattice (m : ℕ) : Set (Space m) :=
  {v | ∃ (r : ℤ) (y : Fin 5 → ℤ) (x : BoxIndex m → ℤ),
    (∀ i, v.1 i = (y i : ℝ) + (r : ℝ) / 6) ∧
    (∀ c, v.2 c = (x c : ℝ) + (r : ℝ) / 6)}

theorem refinedLattice_add {v w : Space m} (hv : v ∈ refinedLattice m)
    (hw : w ∈ refinedLattice m) : v + w ∈ refinedLattice m := by
  obtain ⟨r, y, x, hy, hx⟩ := hv
  obtain ⟨s, z, a, hz, ha⟩ := hw
  exact ⟨r + s, y + z, x + a,
    fun i => by change v.1 i + w.1 i = _; simp [hy, hz]; ring,
    fun c => by change v.2 c + w.2 c = _; simp [hx, ha]; ring⟩

noncomputable def ScaledPoint.spatial (v : ScaledPoint m) : Space m :=
  (fun i => (v.b i.succ : ℝ) / 6, fun c => (v.x c : ℝ) / 6)

theorem baseForm_spatial {v : ScaledPoint m} {k : ℕ} (hk : v.atDegree k) (j : Fin 6) :
    baseForm (k : ℝ) j v.spatial = (v.b j : ℝ) / 6 := by
  refine Fin.cases ?_ (fun _ => rfl) j
  have h : (∑ j, (v.b j : ℝ)) = 6 * (k : ℝ) := by
    exact_mod_cast hk
  rw [Fin.sum_univ_succ] at h
  rw [baseForm_zero]
  simp only [ScaledPoint.spatial, ← sum_div]
  linarith

theorem realCapacity_spatial (v : ScaledPoint m) (c : BoxIndex m) :
    realCapacity (fun j => (v.b j : ℝ) / 6) c = (zCapacity v.b c : ℝ) / 6 := by
  simp only [realCapacity, zCapacity]
  split_ifs <;> push_cast <;> ring

theorem spatial_mem_closedSlice_iff {v : ScaledPoint m} {k : ℕ} (hk : v.atDegree k) :
    v.spatial ∈ closedSlice (k : ℝ) ↔ v.closed := by
  rw [mem_closedSlice_iff, ScaledPoint.closed]
  simp_rw [baseForm_spatial hk, realCapacity_spatial]
  simp only [ScaledPoint.spatial]
  constructor <;> rintro ⟨hb, hx⟩
  · exact ⟨fun j => by have := hb j; exact_mod_cast (by linarith : 0 ≤ (v.b j : ℝ)),
      fun c => by
        obtain ⟨ha, hc⟩ := hx c
        exact ⟨by exact_mod_cast (by linarith : 0 ≤ (v.x c : ℝ)),
          by exact_mod_cast (by linarith : (v.x c : ℝ) ≤ (zCapacity v.b c : ℝ))⟩⟩
  · exact ⟨fun j => div_nonneg (by exact_mod_cast hb j) (by norm_num), fun c => by
      have ha : 0 ≤ (v.x c : ℝ) := by exact_mod_cast (hx c).1
      have hc : (v.x c : ℝ) ≤ (zCapacity v.b c : ℝ) := by exact_mod_cast (hx c).2
      constructor <;> linarith⟩

theorem spatial_mem_strictSlice_iff {v : ScaledPoint m} {k : ℕ} (hk : v.atDegree k) :
    v.spatial ∈ strictSlice (k : ℝ) ↔ v.strict := by
  rw [mem_strictSlice_iff, ScaledPoint.strict]
  simp_rw [baseForm_spatial hk, realCapacity_spatial]
  simp only [ScaledPoint.spatial]
  constructor <;> rintro ⟨hb, hx⟩
  · exact ⟨fun j => by have := hb j; exact_mod_cast (by linarith : 0 < (v.b j : ℝ)),
      fun c => by
        obtain ⟨ha, hc⟩ := hx c
        exact ⟨by exact_mod_cast (by linarith : 0 < (v.x c : ℝ)),
          by exact_mod_cast (by linarith : (v.x c : ℝ) < (zCapacity v.b c : ℝ))⟩⟩
  · exact ⟨fun j => div_pos (by exact_mod_cast hb j) (by norm_num), fun c => by
      have ha : 0 < (v.x c : ℝ) := by exact_mod_cast (hx c).1
      have hc : (v.x c : ℝ) < (zCapacity v.b c : ℝ) := by exact_mod_cast (hx c).2
      constructor <;> linarith⟩

theorem spatial_injective_atDegree {k : ℕ} {v w : ScaledPoint m}
    (hv : v.atDegree k) (hw : w.atDegree k) (h : v.spatial = w.spatial) : v = w := by
  apply congrArg₂ ScaledPoint.mk
  · funext j
    have e : (v.b j : ℝ) / 6 = (w.b j : ℝ) / 6 := by
      rw [← baseForm_spatial hv, ← baseForm_spatial hw, h]
    exact_mod_cast (by linarith : (v.b j : ℝ) = (w.b j : ℝ))
  · funext c
    have e := congrFun (congrArg Prod.snd h) c
    change (v.x c : ℝ) / 6 = (w.x c : ℝ) / 6 at e
    exact_mod_cast (by linarith : (v.x c : ℝ) = (w.x c : ℝ))

theorem spatial_mem_refinedLattice {v : ScaledPoint m} {r : ℤ} (hr : v.residue r) :
    v.spatial ∈ refinedLattice m := by
  refine ⟨r, fun i => (v.b i.succ - r) / 6, fun c => (v.x c - r) / 6, ?_, ?_⟩
  · intro i
    have hmod := hr.1 i.succ
    have hi : 6 * ((v.b i.succ - r) / 6) + r = v.b i.succ := by omega
    have hcast : 6 * (((v.b i.succ - r) / 6 : ℤ) : ℝ) + (r : ℝ) = v.b i.succ := by
      exact_mod_cast hi
    change (v.b i.succ : ℝ) / 6 = _
    linarith
  · intro c
    have hmod := hr.2 c
    have hc : 6 * ((v.x c - r) / 6) + r = v.x c := by omega
    have hcast : 6 * (((v.x c - r) / 6 : ℤ) : ℝ) + (r : ℝ) = v.x c := by
      exact_mod_cast hc
    change (v.x c : ℝ) / 6 = _
    linarith

theorem exists_scaled_of_mem_refinedLattice {v : Space m} (hv : v ∈ refinedLattice m) (k : ℕ) :
    ∃ (w : ScaledPoint m) (r : ℤ), w.atDegree k ∧ w.residue r ∧ w.spatial = v := by
  obtain ⟨r, y, x, hy, hx⟩ := hv
  let y' (i : Fin 5) : ℤ := 6 * y i + r
  let w : ScaledPoint m := ⟨Fin.cases (6 * k - ∑ i, y' i) y', fun c => 6 * x c + r⟩
  refine ⟨w, r, ?_, ⟨?_, ?_⟩, ?_⟩
  · unfold ScaledPoint.atDegree
    rw [Fin.sum_univ_succ]
    simp [w]
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · change (6 * (k : ℤ) - ∑ i, (6 * y i + r)) % 6 = r % 6
      rw [sum_add_distrib, ← mul_sum]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      omega
    · change (6 * y i + r) % 6 = r % 6
      simp
  · intro c
    simp [w]
  · apply Prod.ext <;> funext i
    · change ((6 * y i + r : ℤ) : ℝ) / 6 = v.1 i
      rw [hy]
      push_cast
      ring
    · change ((6 * x i + r : ℤ) : ℝ) / 6 = v.2 i
      rw [hx]
      push_cast
      ring

end FerroniHigashitani
end

-- ===== from lean/Conjectures/FerroniHigashitaniBasis.lean =====
section
/-! An explicit real linear change of coordinates identifies the refined
lattice with the usual integral coordinate lattice. -/

namespace FerroniHigashitani

noncomputable def toBasis (m : ℕ) : Space m ≃ₗ[ℝ] Space m where
  toFun v := (fun i => if i = 0 then 6 * v.1 0 else v.1 i - v.1 0,
    fun c => v.2 c - v.1 0)
  invFun v := (fun i => if i = 0 then v.1 0 / 6 else v.1 i + v.1 0 / 6,
    fun c => v.2 c + v.1 0 / 6)
  left_inv v := by
    apply Prod.ext <;> funext i
    · by_cases hi : i = 0 <;> simp [hi]
    · simp
  right_inv v := by
    apply Prod.ext <;> funext i
    · by_cases hi : i = 0
      · simp [hi]
        ring
      · simp [hi]
    · simp
  map_add' v w := by
    apply Prod.ext <;> funext i
    · by_cases hi : i = 0 <;> simp [hi] <;> ring
    · simp
      ring
  map_smul' a v := by
    apply Prod.ext <;> funext i
    · by_cases hi : i = 0 <;> simp [hi] <;> ring
    · simp
      ring

def standardLattice (m : ℕ) : Set (Space m) :=
  {v | ∃ (y : Fin 5 → ℤ) (x : BoxIndex m → ℤ),
    (∀ i, v.1 i = (y i : ℝ)) ∧ (∀ c, v.2 c = (x c : ℝ))}

theorem mem_standardLattice_toBasis_iff {m : ℕ} (v : Space m) :
    toBasis m v ∈ standardLattice m ↔ v ∈ refinedLattice m := by
  constructor
  · rintro ⟨y, x, hy, hx⟩
    have h0 := hy 0
    change 6 * v.1 0 = _ at h0
    refine ⟨y 0, fun i => if i = 0 then 0 else y i, x, ?_, ?_⟩
    · intro i
      have hi := hy i
      change (if i = 0 then 6 * v.1 0 else v.1 i - v.1 0) = _ at hi
      by_cases e : i = 0
      · subst i
        simp only [ite_true, Int.cast_zero, zero_add]
        linarith
      · simp only [e, ite_false] at hi ⊢
        linarith
    · intro c
      have hc := hx c
      change v.2 c - v.1 0 = _ at hc
      linarith
  · rintro ⟨r, y, x, hy, hx⟩
    refine ⟨fun i => if i = 0 then 6 * y 0 + r else y i - y 0,
      fun c => x c - y 0, ?_, ?_⟩
    · intro i
      change (if i = 0 then 6 * v.1 0 else v.1 i - v.1 0) = _
      by_cases e : i = 0 <;> simp [e, hy]
      ring
    · intro c
      change v.2 c - v.1 0 = _
      simp [hy, hx]

end FerroniHigashitani
end

-- ===== from lean/Conjectures/FerroniHigashitaniCount.lean =====
section
/-! Count old-lattice Cayley-box points of bounded homogeneous degree.
The finite enumeration is proved complete and duplicate-free for every
dimension and budget before it is used at degrees one, three and five. -/

open Finset

namespace FerroniHigashitani

def compositions : (d n : ℕ) → List (Fin d → ℕ)
  | 0, _ => [Fin.elim0]
  | d + 1, n => (List.range (n + 1)).flatMap fun a =>
      (compositions d (n - a)).map (Fin.cons a)

theorem mem_compositions (d n : ℕ) (b : Fin d → ℕ) :
    b ∈ compositions d n ↔ ∑ i, b i ≤ n := by
  induction d generalizing n with
  | zero =>
    have e : b = Fin.elim0 := funext fun i => i.elim0
    simp [compositions, e]
  | succ d ih =>
    simp only [compositions, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have := (ih (n - a) t).mp ht
      omega
    · intro h
      rw [Fin.sum_univ_succ] at h
      refine ⟨b 0, by omega, Fin.tail b, ?_, Fin.cons_self_tail b⟩
      exact (ih _ _).mpr (by change (∑ i : Fin d, b i.succ) ≤ n - b 0; omega)

theorem compositions_nodup (d n : ℕ) : (compositions d n).Nodup := by
  induction d generalizing n with
  | zero => simp [compositions]
  | succ d ih =>
    rw [compositions, List.nodup_flatMap]
    refine ⟨fun a _ => (ih (n - a)).map ?_, List.nodup_range.imp ?_⟩
    · intro b c h
      simpa using congrArg Fin.tail h
    · intro a b hab f ha hb
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨q, _, h⟩ := List.mem_map.mp hb
      exact hab (by simpa using congrFun h.symm 0)

def compositionsFinset (n : ℕ) : Finset (Fin 6 → ℕ) :=
  ⟨compositions 6 n, compositions_nodup 6 n⟩

@[simp] theorem mem_compositionsFinset (n : ℕ) (b : Fin 6 → ℕ) :
    b ∈ compositionsFinset n ↔ ∑ i, b i ≤ n :=
  mem_compositions 6 n b

def weight (b : Fin 6 → ℕ) : ℕ :=
  ∏ i : Fin 5, (b 0 + b i.succ + 1) * (2 * b i.succ + 1) ^ 2

private theorem prod_capacity_succ (m : ℕ) (b : Fin 6 → ℕ) :
    (∏ c : BoxIndex m, (capacity b c + 1)) = weight b ^ m := by
  simp_rw [Fintype.prod_prod_type]
  have h (i : Fin 5) (j : Fin m) :
      (∏ l : Fin 3, (capacity b (i, j, l) + 1)) =
        (b 0 + b i.succ + 1) * (2 * b i.succ + 1) ^ 2 := by
    simp [Fin.prod_univ_three, capacity, pow_two, mul_assoc]
  simp_rw [h, Fin.prod_const, weight, Finset.prod_pow]

def prefixCount (m n : ℕ) : ℕ :=
  ((compositions 6 n).map (fun b => weight b ^ m)).sum

theorem prefixCount_eq_sum (m n : ℕ) :
    prefixCount m n = ∑ b ∈ compositionsFinset n, weight b ^ m := rfl

noncomputable def oldPrefixEquiv (m n : ℕ) :
    {p : OldPoint m // p.degree ≤ n} ≃
      Σ b : (compositionsFinset n : Set (Fin 6 → ℕ)),
        ∀ c : BoxIndex m, Fin (capacity b.val c + 1) where
  toFun p := ⟨⟨p.val.b, (mem_compositionsFinset n p.val.b).mpr p.property⟩,
    fun c => ⟨p.val.x c, Nat.lt_succ_of_le (p.val.bounded c)⟩⟩
  invFun q := ⟨⟨q.1.val, fun c => (q.2 c).val, fun c => Nat.le_of_lt_succ (q.2 c).isLt⟩,
    (mem_compositionsFinset n q.1.val).mp q.1.property⟩
  left_inv := by intro p; rfl
  right_inv := by intro q; cases q; rfl

theorem finite_oldPrefix (m n : ℕ) : Finite {p : OldPoint m // p.degree ≤ n} :=
  Finite.of_equiv _ (oldPrefixEquiv m n).symm

theorem card_oldPrefix (m n : ℕ) :
    Nat.card {p : OldPoint m // p.degree ≤ n} = prefixCount m n := by
  classical
  rw [Nat.card_congr (oldPrefixEquiv m n), Nat.card_sigma, prefixCount_eq_sum]
  simp_rw [Nat.card_pi, Nat.card_fin, prod_capacity_succ]
  exact Finset.sum_attach (compositionsFinset n) (fun b : Fin 6 → ℕ => weight b ^ m)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- The exact witness uses `m = 11` in the written proof. -/
theorem exact_prefix_violation :
    prefixCount 11 3 ^ 2 < prefixCount 11 1 * prefixCount 11 5 := by
  decide +kernel

end FerroniHigashitani
end

-- ===== from lean/Conjectures/FerroniHigashitaniInterior.lean =====
section
/-! The exact coset bijections count the topological interior of the
real Cayley boxes in the refined lattice. -/

open Finset

namespace FerroniHigashitani

variable {m : ℕ}

theorem base_encode_spatial (p : OldPoint m) (r : ℤ) (j : Fin 5) :
    (encode p r).spatial.1 j = (p.b j.succ : ℝ) + (r : ℝ) / 6 := by
  simp only [ScaledPoint.spatial, encode, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast]
  ring

theorem box_encode_spatial (p : OldPoint m) (r : ℤ) (c : BoxIndex m) :
    (encode p r).spatial.2 c = (p.x c : ℝ) + (r : ℝ) / 6 := by
  simp only [ScaledPoint.spatial, encode, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast]
  ring

/-- The interior integer points through degree six correspond to all old
points of degree at most one less than the given degree. -/
noncomputable def oldPrefixInteriorEquiv (m k : ℕ) (hk0 : 0 < k) (hk6 : k ≤ 6) :
    {p : OldPoint m // p.degree ≤ k - 1} ≃
      {v : Space m // v ∈ interior (closedSlice (k : ℝ)) ∧ v ∈ refinedLattice m} := by
  let r (p : OldPoint m) : ℤ := (k : ℤ) - p.degree
  have hr (p : {p : OldPoint m // p.degree ≤ k - 1}) : 0 < r p.val ∧ r p.val ≤ 6 := by
    have := p.property
    dsimp [r]
    omega
  have hdegree (p : OldPoint m) : (encode p (r p)).atDegree k :=
    (encode_atDegree_iff p (r p) k).mpr (by dsimp [r]; ring)
  let f (p : {p : OldPoint m // p.degree ≤ k - 1}) :
      {v : Space m // v ∈ interior (closedSlice (k : ℝ)) ∧ v ∈ refinedLattice m} :=
    ⟨(encode p.val (r p.val)).spatial, by
      rw [interior_closedSlice, spatial_mem_strictSlice_iff (hdegree p.val)]
      exact ⟨encode_strict p.val (hr p).1, spatial_mem_refinedLattice (encode_residue _ _)⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q h
    have hval : (encode p.val (r p.val)).spatial = (encode q.val (r q.val)).spatial :=
      congrArg Subtype.val h
    have e := spatial_injective_atDegree (hdegree p.val) (hdegree q.val) hval
    have er : r p.val = r q.val := by
      have hp := (encode_residue p.val (r p.val)).1 0
      have hq := (encode_residue q.val (r q.val)).1 0
      rw [e, hq] at hp
      have := hr p
      have := hr q
      omega
    apply Subtype.ext
    exact encode_injective (r q.val) (er ▸ e)
  · intro v
    obtain ⟨w, s, hwdeg, hwres, hwv⟩ := exists_scaled_of_mem_refinedLattice v.property.2 k
    let t : ℤ := if s % 6 = 0 then 6 else s % 6
    have ht : 0 < t ∧ t ≤ 6 := by dsimp [t]; split_ifs <;> omega
    have htres : w.residue t := by
      have e : s % 6 = t % 6 := by dsimp [t]; split_ifs <;> omega
      exact ⟨fun j => (hwres.1 j).trans e, fun c => (hwres.2 c).trans e⟩
    have hwstr : w.strict := by
      apply (spatial_mem_strictSlice_iff hwdeg).mp
      rw [hwv, ← interior_closedSlice]
      exact v.property.1
    obtain ⟨p, hp, _⟩ := refined_strict_translate w ht.1 ht.2 htres hwstr
    have hpdeg := (encode_atDegree_iff p t k).mp (hp.symm ▸ hwdeg)
    have he : r p = t := by dsimp [r]; omega
    have hp_le : p.degree ≤ k - 1 := by omega
    refine ⟨⟨p, hp_le⟩, Subtype.ext ?_⟩
    change (encode p (r p)).spatial = v.val
    rw [he, hp, hwv]

theorem finite_refinedInterior (m k : ℕ) (hk0 : 0 < k) (hk6 : k ≤ 6) :
    Finite {v : Space m // v ∈ interior (closedSlice (k : ℝ)) ∧ v ∈ refinedLattice m} := by
  have := finite_oldPrefix m (k - 1)
  exact Finite.of_equiv _ (oldPrefixInteriorEquiv m k hk0 hk6)

theorem card_refinedInterior (m k : ℕ) (hk0 : 0 < k) (hk6 : k ≤ 6) :
    Nat.card {v : Space m // v ∈ interior (closedSlice (k : ℝ)) ∧ v ∈ refinedLattice m} =
      prefixCount m (k - 1) :=
  (Nat.card_congr (oldPrefixInteriorEquiv m k hk0 hk6).symm).trans (card_oldPrefix m (k - 1))

end FerroniHigashitani
end

-- ===== from lean/Conjectures/FerroniHigashitaniIDP.lean =====
section
/-! Integer decomposition in the refined lattice, including the dilation
used for the counterexample. -/

open Finset
open scoped Pointwise

namespace FerroniHigashitani

variable {m : ℕ}

private def oldOrigin (m : ℕ) : OldPoint m :=
  ⟨fun _ => 0, fun _ => 0, fun _ => Nat.zero_le _⟩

noncomputable def center (m : ℕ) : Space m := (encode (oldOrigin m) 1).spatial

private theorem center_spec (m : ℕ) : center m ∈ closedSlice 1 ∧ center m ∈ refinedLattice m := by
  have hk : (encode (oldOrigin m) 1).atDegree 1 :=
    (encode_atDegree_iff (oldOrigin m) 1 1).mpr (by simp [OldPoint.degree, oldOrigin])
  refine ⟨?_, spatial_mem_refinedLattice (encode_residue _ _)⟩
  simpa only [center, Nat.cast_one] using
    (spatial_mem_closedSlice_iff hk).mpr (encode_closed _ (by norm_num))

/-- Decompose in the degree-one slice of the cone, using old-lattice points
and one copy of the central point for each unit of the residue. -/
theorem refined_idp_slice (k : ℕ) {v : Space m} (hv : v ∈ closedSlice (k : ℝ))
    (hl : v ∈ refinedLattice m) :
    ∃ f : Fin k → Space m, (∀ i, f i ∈ closedSlice 1 ∧ f i ∈ refinedLattice m) ∧
      ∑ i, f i = v := by
  obtain ⟨w, s, hwdeg, hwres, hwv⟩ := exists_scaled_of_mem_refinedLattice hl k
  let r : ℤ := s % 6
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
  have hr6 : r < 6 := Int.emod_lt_of_pos _ (by norm_num)
  have hrres : w.residue r := by simpa [r, ScaledPoint.residue] using hwres
  have hwclosed := (spatial_mem_closedSlice_iff hwdeg).mp (hwv.symm ▸ hv)
  obtain ⟨p, hp, _⟩ := refined_closed_translate w hr0 hr6 hrres hwclosed
  have hpdeg := (encode_atDegree_iff p r k).mp (hp.symm ▸ hwdeg)
  have hrnat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hd : p.degree + r.toNat = k := by omega
  obtain ⟨f, hf, hb, hx⟩ := oldPoint_idp p
  let g (i : Fin p.degree) := (encode (f i) 0).spatial
  have hg (i : Fin p.degree) : g i ∈ closedSlice 1 ∧ g i ∈ refinedLattice m := by
    have hi : (encode (f i) 0).atDegree 1 :=
      (encode_atDegree_iff _ _ _).mpr (by simp [hf i])
    refine ⟨?_, spatial_mem_refinedLattice (encode_residue _ _)⟩
    simpa only [g, Nat.cast_one] using
      (spatial_mem_closedSlice_iff hi).mpr (encode_closed _ (by norm_num))
  let a : Fin (p.degree + r.toNat) → Space m := Fin.append g (fun _ => center m)
  have ha (i : Fin (p.degree + r.toNat)) : a i ∈ closedSlice 1 ∧ a i ∈ refinedLattice m := by
    exact Fin.addCases (fun j => by simpa [a, Fin.append_left] using hg j)
      (fun j => by simpa [a, Fin.append_right] using center_spec m) i
  refine ⟨fun i => a ((finCongr hd).symm i), fun i => ha _, ?_⟩
  rw [Equiv.sum_comp (finCongr hd).symm a, Fin.sum_univ_add]
  simp only [a, Fin.append_left, Fin.append_right, sum_const, card_univ,
    Fintype.card_fin, ← hwv, ← hp]
  change (∑ i, (encode (f i) 0).spatial) + r.toNat • center m = (encode p r).spatial
  have e (j : Fin 5) : (∑ i, ((f i).b j.succ : ℝ)) = (p.b j.succ : ℝ) := by
    exact_mod_cast hb j.succ
  have ea (c : BoxIndex m) : (∑ i, ((f i).x c : ℝ)) = (p.x c : ℝ) := by
    exact_mod_cast hx c
  have hrR : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast hrnat
  apply Prod.ext <;> funext j
  · simp [center, ScaledPoint.spatial, encode, oldOrigin, ← prod_mk_sum, hrR, e]
    ring
  · simp [center, ScaledPoint.spatial, encode, oldOrigin, ← prod_mk_sum, hrR, ea]
    ring

theorem twoSlice_dilate (m : ℕ) (k : ℕ) (hk : 0 < k) :
    (k : ℝ) • (closedSlice (m := m) 2) = closedSlice (((k * 2 : ℕ) : ℝ)) := by
  rw [Nat.cast_mul, Nat.cast_ofNat, closedSlice_dilate 2 (by exact_mod_cast hk)]

/-- The degree-two slice is IDP. The `2k` degree-one summands are paired
to produce `k` degree-two summands. -/
theorem refined_idp_twoSlice (k : ℕ) (hk : 0 < k) {v : Space m}
    (hv : v ∈ (k : ℝ) • closedSlice 2) (hl : v ∈ refinedLattice m) :
    ∃ f : Fin k → Space m, (∀ i, f i ∈ closedSlice 2 ∧ f i ∈ refinedLattice m) ∧
      ∑ i, f i = v := by
  rw [twoSlice_dilate m k hk] at hv
  obtain ⟨g, hg, hsum⟩ := refined_idp_slice (k * 2) hv hl
  let e : Fin k × Fin 2 ≃ Fin (k * 2) := finProdFinEquiv
  let f (i : Fin k) := g (e (i, 0)) + g (e (i, 1))
  refine ⟨f, fun i => ⟨?_, refinedLattice_add (hg _).2 (hg _).2⟩, ?_⟩
  · have hconv := closedSlice_convex (m := m) 1
    obtain ⟨u, hu, he⟩ := hconv.exists_mem_add_smul_eq (hg (e (i, 0))).1 (hg (e (i, 1))).1
      (p := 1) (q := 1) (by norm_num) (by norm_num)
    have he' : (2 : ℝ) • u = f i := by simpa [f, one_add_one_eq_two] using he
    rw [← he']
    simpa only [mul_one] using (scale_mem_closedSlice_iff 1 (a := 2) (by norm_num) u).mpr hu
  · rw [← Equiv.sum_comp e g, Fintype.sum_prod_type] at hsum
    simpa [f, Fin.sum_univ_two] using hsum

end FerroniHigashitani
end

-- ===== from lean/Conjectures/FerroniHigashitaniPolytope.lean =====
section
/-! The real slice is the convex hull of the integral corners of its six
vertex boxes. This verifies the lattice-polytope hypothesis separately from
integer decomposition. -/

open Finset Set
open scoped Pointwise

namespace FerroniHigashitani

variable {m : ℕ}

private noncomputable def vertexY (j : Fin 6) : Fin 5 → ℝ :=
  fun i => baseVertex j i.succ

private noncomputable def vertexCap (j : Fin 6) (c : BoxIndex m) : ℝ :=
  capacity (baseVertex j) c

private theorem vertexCap_nonneg (j : Fin 6) (c : BoxIndex m) : 0 ≤ vertexCap j c := by
  unfold vertexCap
  positivity

private theorem baseForm_vertex (j i : Fin 6) (x : BoxIndex m → ℝ) :
    baseForm 1 i (vertexY j, x) = (baseVertex j i : ℝ) := by
  refine Fin.cases ?_ (fun _ => rfl) i
  have h : (∑ i, (baseVertex j i : ℝ)) = 1 := by exact_mod_cast sum_baseVertex j
  rw [Fin.sum_univ_succ] at h
  simp only [baseForm_zero, vertexY]
  linarith

private theorem capacity_vertex (j : Fin 6) (x : BoxIndex m → ℝ) (c : BoxIndex m) :
    realCapacity (fun i => baseForm 1 i (vertexY j, x)) c = vertexCap j c := by
  simp_rw [baseForm_vertex]
  simp only [realCapacity, vertexCap, capacity]
  split_ifs <;> push_cast <;> rfl

noncomputable def corner (j : Fin 6) (flag : BoxIndex m → Bool) : Space m :=
  (vertexY j, fun c => if flag c then vertexCap j c else 0)

def corners (m : ℕ) : Set (Space m) :=
  Set.range (fun j : Fin 6 × (BoxIndex m → Bool) => corner j.1 j.2)

theorem finite_corners (m : ℕ) : (corners m).Finite := Set.finite_range _

theorem corners_subset_refinedLattice (m : ℕ) : corners m ⊆ refinedLattice m := by
  rintro _ ⟨⟨j, flag⟩, rfl⟩
  use 0, fun i => (baseVertex j i.succ : ℤ),
    fun c => if flag c then (capacity (baseVertex j) c : ℤ) else 0
  simp only [corner, vertexY, vertexCap, Int.cast_zero, zero_div, add_zero, Int.cast_natCast,
    Int.cast_ite, implies_true, true_and]

private theorem corners_subset_closedSlice (m : ℕ) : corners m ⊆ closedSlice 1 := by
  rintro _ ⟨⟨j, flag⟩, rfl⟩
  rw [mem_closedSlice_iff]
  constructor
  · intro i
    simp only [corner, baseForm_vertex]
    positivity
  · intro c
    simp only [corner, capacity_vertex]
    split_ifs <;> exact ⟨by first | exact vertexCap_nonneg _ _ | norm_num,
      by first | exact le_rfl | exact vertexCap_nonneg _ _⟩

private theorem vertexBox_subset_hull (j : Fin 6) (x : BoxIndex m → ℝ)
    (hx : ∀ c, 0 ≤ x c ∧ x c ≤ vertexCap j c) :
    (vertexY j, x) ∈ convexHull ℝ (corners m) := by
  classical
  let endpoints : Set (BoxIndex m → ℝ) := Set.univ.pi fun c => ({0, vertexCap j c} : Set ℝ)
  have h : x ∈ convexHull ℝ endpoints := by
    unfold endpoints
    apply mem_convexHull_pi
    intro c _
    rw [convexHull_pair, segment_eq_Icc (vertexCap_nonneg j c)]
    exact hx c
  let e : (BoxIndex m → ℝ) →ᵃ[ℝ] Space m :=
    (AffineMap.const ℝ _ (vertexY j)).prod (AffineMap.id ℝ _)
  have he : e '' endpoints ⊆ corners m := by
    rintro _ ⟨a, ha, rfl⟩
    let flag (c : BoxIndex m) : Bool := decide (a c = vertexCap j c)
    refine ⟨(j, flag), Prod.ext rfl ?_⟩
    funext c
    have hc := ha c (Set.mem_univ c)
    change (if flag c then vertexCap j c else 0) = a c
    simp only [flag, decide_eq_true_eq]
    rcases hc with h0 | h1
    · change a c = 0 at h0
      by_cases heq : a c = vertexCap j c
      · simp only [heq, ite_true]
      · simp only [heq, ite_false]
        exact h0.symm
    · change a c = vertexCap j c at h1
      simp [h1]
  apply convexHull_mono he
  rw [← e.image_convexHull]
  exact ⟨x, h, rfl⟩

private theorem weighted_vertexCap (b : Fin 6 → ℝ) (c : BoxIndex m) :
    ∑ j, b j * vertexCap j c = realCapacity b c := by
  have hb (i : Fin 6) : ∑ j, b j * (baseVertex j i : ℝ) = b i := by
    simp [baseVertex]
  unfold vertexCap capacity realCapacity
  split_ifs
  · push_cast
    simp_rw [mul_add, sum_add_distrib, hb]
  · push_cast
    simp_rw [mul_left_comm (b _) (2 : ℝ), ← mul_sum, hb]

theorem closedSlice_one_eq_hull (m : ℕ) : closedSlice 1 = convexHull ℝ (corners m) := by
  refine Set.Subset.antisymm ?_ (convexHull_min (corners_subset_closedSlice m) (closedSlice_convex 1))
  intro v hv
  obtain ⟨hb, hx⟩ := (mem_closedSlice_iff 1 v).mp hv
  let b (j : Fin 6) := baseForm 1 j v
  let cap (c : BoxIndex m) := realCapacity b c
  let ratio (c : BoxIndex m) := if cap c = 0 then 0 else v.2 c / cap c
  have hratio (c : BoxIndex m) : 0 ≤ ratio c ∧ ratio c ≤ 1 := by
    have ⟨h0, h1⟩ := hx c
    change v.2 c ≤ cap c at h1
    by_cases he : cap c = 0
    · simp [ratio, he]
    · have hp : 0 < cap c := lt_of_le_of_ne (h0.trans h1) (Ne.symm he)
      simp only [ratio, he, ite_false]
      exact ⟨div_nonneg h0 hp.le, (div_le_one hp).mpr h1⟩
  have hmul (c : BoxIndex m) : ratio c * cap c = v.2 c := by
    have ⟨h0, h1⟩ := hx c
    change v.2 c ≤ cap c at h1
    by_cases he : cap c = 0
    · have hzero : v.2 c = 0 := h0.antisymm' (he ▸ h1)
      simp [ratio, he, hzero]
    · simp [ratio, he]
  let u (j : Fin 6) : Space m := (vertexY j, fun c => ratio c * vertexCap j c)
  have hu (j : Fin 6) : u j ∈ convexHull ℝ (corners m) := by
    apply vertexBox_subset_hull
    intro c
    have hc := vertexCap_nonneg (m := m) j c
    exact ⟨mul_nonneg (hratio c).1 hc, mul_le_of_le_one_left hc (hratio c).2⟩
  have hs := (convex_convexHull ℝ (corners m)).sum_mem (t := Finset.univ)
    (w := b) (z := u) (fun j _ => hb j) (sum_baseForm 1 v) (fun j _ => hu j)
  have he : (∑ j, b j • u j) = v := by
    apply Prod.ext <;> funext i
    · change (∑ j, (b j • u j).1, ∑ j, (b j • u j).2).1 i = v.1 i
      change (∑ j, (b j • u j).1) i = v.1 i
      simp [Finset.sum_apply, u, vertexY, baseVertex, b, eq_comm]
    · change (∑ j, (b j • u j).1, ∑ j, (b j • u j).2).2 i = v.2 i
      change (∑ j, (b j • u j).2) i = v.2 i
      simp only [Finset.sum_apply, u, Prod.smul_mk, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm (b _) (ratio i), ← mul_sum, weighted_vertexCap]
      exact hmul i
  rwa [he] at hs

theorem twoSlice_latticePolytope (m : ℕ) :
    ∃ S : Set (Space m), S.Finite ∧ S ⊆ refinedLattice m ∧
      closedSlice 2 = convexHull ℝ S := by
  let S := (2 : ℝ) • corners m
  refine ⟨S, (finite_corners m).image _, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    change (2 : ℝ) • v ∈ refinedLattice m
    rw [two_smul]
    exact refinedLattice_add (corners_subset_refinedLattice m hv) (corners_subset_refinedLattice m hv)
  · rw [show (2 : ℝ) = 2 * 1 by norm_num, closedSlice_dilate 1 (by norm_num),
      closedSlice_one_eq_hull, convexHull_smul]

end FerroniHigashitani
end

-- ===== from lean/Conjectures/FerroniHigashitani.lean =====
section
/-! The first-three interior Ehrhart counterexample in the usual integral
coordinate lattice. Every count is the cardinality of actual lattice points
in the topological interior of a dilation of one real lattice polytope. -/

open Finset
open scoped Pointwise

namespace FerroniHigashitani

noncomputable def witness (m : ℕ) : Set (Space m) := toBasis m '' closedSlice 2

def InteriorLatticePoints {m : ℕ} (P : Set (Space m)) (k : ℕ) :=
  {v : Space m // v ∈ interior ((k : ℝ) • P) ∧ v ∈ standardLattice m}

theorem witness_latticePolytope (m : ℕ) :
    ∃ S : Set (Space m), S.Finite ∧ S ⊆ standardLattice m ∧ witness m = convexHull ℝ S := by
  obtain ⟨S, hS, hl, he⟩ := twoSlice_latticePolytope m
  refine ⟨toBasis m '' S, hS.image _, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (mem_standardLattice_toBasis_iff v).mpr (hl hv)
  · change toBasis m '' closedSlice 2 = convexHull ℝ (toBasis m '' S)
    rw [he]
    exact (toBasis m).toLinearMap.image_convexHull S

theorem witness_dilate (m k : ℕ) (hk : 0 < k) :
    (k : ℝ) • witness m = toBasis m '' closedSlice (((k * 2 : ℕ) : ℝ)) := by
  rw [← twoSlice_dilate m k hk]
  ext v
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨(k : ℝ) • z, ⟨z, hz, rfl⟩, (toBasis m).map_smul _ _⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨toBasis m z, ⟨z, hz, rfl⟩, ((toBasis m).map_smul _ _).symm⟩

theorem witness_idp (m k : ℕ) (hk : 0 < k) {v : Space m}
    (hv : v ∈ (k : ℝ) • witness m) (hl : v ∈ standardLattice m) :
    ∃ f : Fin k → Space m, (∀ i, f i ∈ witness m ∧ f i ∈ standardLattice m) ∧ ∑ i, f i = v := by
  rw [witness_dilate m k hk] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rw [← twoSlice_dilate m k hk] at hw
  obtain ⟨f, hf, hsum⟩ := refined_idp_twoSlice k hk hw ((mem_standardLattice_toBasis_iff w).mp hl)
  refine ⟨fun i => toBasis m (f i), fun i => ⟨⟨f i, (hf i).1, rfl⟩,
    (mem_standardLattice_toBasis_iff _).mpr (hf i).2⟩, ?_⟩
  simpa only [map_sum] using congrArg (toBasis m) hsum

private noncomputable def interiorBasisEquiv (m k : ℕ) (hk : 0 < k) :
    {v : Space m // v ∈ interior (closedSlice (((k * 2 : ℕ) : ℝ))) ∧ v ∈ refinedLattice m} ≃
      InteriorLatticePoints (witness m) k := by
  let e := toBasis m
  let h := e.toContinuousLinearEquiv.toHomeomorph
  apply e.toEquiv.subtypeEquiv
  intro v
  have hp : h ⁻¹' ((k : ℝ) • witness m) = closedSlice (((k * 2 : ℕ) : ℝ)) := by
    rw [witness_dilate m k hk]
    exact Set.preimage_image_eq _ e.injective
  have hi : e v ∈ interior ((k : ℝ) • witness m) ↔
      v ∈ interior (closedSlice (((k * 2 : ℕ) : ℝ))) := by
    change v ∈ h ⁻¹' interior ((k : ℝ) • witness m) ↔ _
    rw [h.preimage_interior, hp]
  exact and_congr hi.symm (mem_standardLattice_toBasis_iff v).symm

theorem finite_witnessInterior (m k : ℕ) (hk : 0 < k) (hk3 : k ≤ 3) :
    Finite (InteriorLatticePoints (witness m) k) := by
  have := finite_refinedInterior m (k * 2) (by omega) (by omega)
  exact Finite.of_equiv _ (interiorBasisEquiv m k hk)

theorem card_witnessInterior (m k : ℕ) (hk : 0 < k) (hk3 : k ≤ 3) :
    Nat.card (InteriorLatticePoints (witness m) k) = prefixCount m (k * 2 - 1) :=
  (Nat.card_congr (interiorBasisEquiv m k hk).symm).trans
    (card_refinedInterior m (k * 2) (by omega) (by omega))

/-- The first three interior lattice-point counts fail log-concavity for
the written proof's dimension-170 IDP lattice polytope. -/
theorem first_three_interior_ehrhart_counterexample :
    ∃ P : Set (Space 11),
      (∃ S : Set (Space 11), S.Finite ∧ S ⊆ standardLattice 11 ∧ P = convexHull ℝ S) ∧
      (∀ k : ℕ, 0 < k → ∀ v ∈ (k : ℝ) • P, v ∈ standardLattice 11 →
        ∃ f : Fin k → Space 11, (∀ i, f i ∈ P ∧ f i ∈ standardLattice 11) ∧ ∑ i, f i = v) ∧
      (∀ k : ℕ, 0 < k → k ≤ 3 → Finite (InteriorLatticePoints P k)) ∧
      Nat.card (InteriorLatticePoints P 2) ^ 2 <
        Nat.card (InteriorLatticePoints P 1) * Nat.card (InteriorLatticePoints P 3) := by
  refine ⟨witness 11, witness_latticePolytope 11, ?_, finite_witnessInterior 11, ?_⟩
  · intro k hk _ hv hl
    exact witness_idp 11 k hk hv hl
  · rw [card_witnessInterior 11 1 (by decide) (by decide),
      card_witnessInterior 11 2 (by decide) (by decide),
      card_witnessInterior 11 3 (by decide) (by decide)]
    norm_num only [Nat.reduceMul, Nat.reduceSub]
    exact exact_prefix_violation

end FerroniHigashitani
end

open Prove2MeFerroniHigashitaniInteriorEhrhart

open scoped BigOperators

namespace FHGenBridge
open FerroniHigashitani
open Prove2MeFerroniHigashitaniInteriorEhrhart (castPoint polytope dilate IDP interiorCount)
open scoped Pointwise

variable (m : ℕ)

/-- The number of coordinates of `Space m`. -/
abbrev D : ℕ := Fintype.card (Fin 5 ⊕ BoxIndex m)

/-- The coordinate identification of the index sets. -/
noncomputable def idx : Fin 5 ⊕ BoxIndex m ≃ Fin (D m) := Fintype.equivFin _

variable {m}

/-- The linear coordinate change `Space m ≃ ℝ^(D m)`. -/
noncomputable def Lₗ : Space m ≃ₗ[ℝ] (Fin (D m) → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin 5) (BoxIndex m) ℝ ℝ).symm ≪≫ₗ
    LinearEquiv.funCongrLeft ℝ ℝ (idx m).symm

noncomputable def L : Space m ≃L[ℝ] (Fin (D m) → ℝ) := Lₗ.toContinuousLinearEquiv

lemma L_apply (v : Space m) (j : Fin (D m)) : L v j = Sum.elim v.1 v.2 ((idx m).symm j) := by
  rfl

lemma castPoint_injective : Function.Injective (castPoint : (Fin (D m) → ℤ) → (Fin (D m) → ℝ)) := by
  intro x y h
  funext j
  have h' := congrFun h j
  simp only [castPoint] at h'
  exact_mod_cast h'

lemma mem_lattice_iff (v : Space m) :
    v ∈ standardLattice m ↔ ∃ x : Fin (D m) → ℤ, castPoint x = L v := by
  constructor
  · rintro ⟨y, x, hy, hx⟩
    refine ⟨fun j => Sum.elim y x ((idx m).symm j), ?_⟩
    funext j
    rw [L_apply]
    simp only [castPoint]
    generalize (idx m).symm j = s
    cases s <;> simp [hy, hx]
  · rintro ⟨x, hx⟩
    refine ⟨fun i => x (idx m (Sum.inl i)), fun c => x (idx m (Sum.inr c)), ?_, ?_⟩
    · intro i
      have := congrFun hx (idx m (Sum.inl i))
      rw [L_apply, Equiv.symm_apply_apply] at this
      simpa [castPoint] using this.symm
    · intro c
      have := congrFun hx (idx m (Sum.inr c))
      rw [L_apply, Equiv.symm_apply_apply] at this
      simpa [castPoint] using this.symm

lemma castPoint_sum {k : ℕ} (z : Fin k → Fin (D m) → ℤ) :
    castPoint (∑ i, z i) = ∑ i, castPoint (z i) := by
  funext j
  simp [castPoint]

lemma dilate_image (P : Set (Space m)) (k : ℕ) :
    dilate (L '' P) k = L '' ((k : ℝ) • P) := by
  unfold dilate
  rw [← Set.image_smul, Set.image_image, Set.image_image]
  congr 1
  funext x
  exact (L.map_smul (k : ℝ) x).symm

lemma interior_image (A : Set (Space m)) : interior (L '' A) = L '' interior A :=
  (L.toHomeomorph.image_interior A).symm

lemma fwd_mem {P : Set (Space m)} {k : ℕ} {x : Fin (D m) → ℤ}
    (h : castPoint x ∈ interior (dilate (L '' P) k)) :
    L.symm (castPoint x) ∈ interior ((k : ℝ) • P) := by
  rw [dilate_image, interior_image] at h
  obtain ⟨v, hv, hve⟩ := h
  rw [← hve, ContinuousLinearEquiv.symm_apply_apply]
  exact hv

noncomputable def countEquiv (P : Set (Space m)) (k : ℕ) :
    {x : Fin (D m) → ℤ // castPoint x ∈ interior (dilate (L '' P) k)} ≃
      InteriorLatticePoints P k := by
  refine Equiv.ofBijective (fun x => ⟨L.symm (castPoint x.1), ?_, ?_⟩) ⟨?_, ?_⟩
  · exact fwd_mem x.2
  · exact (mem_lattice_iff _).2 ⟨x.1, by rw [ContinuousLinearEquiv.apply_symm_apply]⟩
  · intro x y h
    have h' := congrArg Subtype.val h
    simp only at h'
    exact Subtype.ext (castPoint_injective (L.symm.injective h'))
  · rintro ⟨v, hv, hl⟩
    obtain ⟨x, hx⟩ := (mem_lattice_iff v).1 hl
    refine ⟨⟨x, ?_⟩, ?_⟩
    · rw [dilate_image, interior_image, hx]
      exact ⟨v, hv, rfl⟩
    · apply Subtype.ext
      simp only
      rw [hx, ContinuousLinearEquiv.symm_apply_apply]

lemma interiorCount_eq (P : Set (Space m)) (k : ℕ) :
    interiorCount (L '' P) k = Nat.card (InteriorLatticePoints P k) := by
  unfold interiorCount
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (countEquiv P k)


/-! Growth of the interior counts (new for this port). -/

lemma prefix_ge (m n : ℕ) {b : Fin 6 → ℕ} (hb : b ∈ compositionsFinset n) :
    weight b ^ m ≤ prefixCount m n := by
  rw [prefixCount_eq_sum]
  exact Finset.single_le_sum (f := fun b => weight b ^ m) (fun _ _ => Nat.zero_le _) hb

lemma weight3_le : ∀ b ∈ compositionsFinset 3, weight b ≤ 5832 := by decide +kernel

lemma card3 : (compositionsFinset 3).card = 84 := by decide +kernel

lemma prefix3_le (m : ℕ) : prefixCount m 3 ≤ 84 * 5832 ^ m := by
  rw [prefixCount_eq_sum]
  calc ∑ b ∈ compositionsFinset 3, weight b ^ m ≤ ∑ _b ∈ compositionsFinset 3, 5832 ^ m :=
        Finset.sum_le_sum fun b hb => Nat.pow_le_pow_left (weight3_le b hb) m
    _ = 84 * 5832 ^ m := by rw [Finset.sum_const, card3, smul_eq_mul]

lemma mem1 : (![1,0,0,0,0,0] : Fin 6 → ℕ) ∈ compositionsFinset 1 := by decide +kernel
lemma mem3 : (![0,0,0,0,0,0] : Fin 6 → ℕ) ∈ compositionsFinset 3 := by decide +kernel
lemma mem5 : (![0,1,1,1,1,1] : Fin 6 → ℕ) ∈ compositionsFinset 5 := by decide +kernel
lemma w1 : weight ![1,0,0,0,0,0] = 32 := by decide +kernel
lemma w3 : weight ![0,0,0,0,0,0] = 1 := by decide +kernel
lemma w5 : weight ![0,1,1,1,1,1] = 1889568 := by decide +kernel

lemma nat_bounds (m : ℕ) : 60466176 ^ m ≤ prefixCount m 1 * prefixCount m 5 ∧
    prefixCount m 3 ^ 2 ≤ 7056 * 34012224 ^ m ∧ 1 ≤ prefixCount m 3 := by
  have hA := prefix_ge m 1 mem1
  rw [w1] at hA
  have hB := prefix_ge m 5 mem5
  rw [w5] at hB
  have hC := prefix3_le m
  refine ⟨?_, ?_, ?_⟩
  · calc 60466176 ^ m = 32 ^ m * 1889568 ^ m := by
          rw [← mul_pow]; norm_num
      _ ≤ prefixCount m 1 * prefixCount m 5 := Nat.mul_le_mul hA hB
  · calc prefixCount m 3 ^ 2 ≤ (84 * 5832 ^ m) ^ 2 := Nat.pow_le_pow_left hC 2
      _ = 7056 * 34012224 ^ m := by
          rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
  · have h3 := prefix_ge m 3 mem3
    rw [w3, one_pow] at h3
    exact h3

lemma real_key (a b A B C R : ℝ) (hb : 0 < b) (ha : 0 < a) (hC : 1 ≤ C) (hab : a ≤ A * B)
    (hCb : C ^ 2 ≤ 7056 * b) (hR : 7056 * R < a / b) : R < A * B / C ^ 2 := by
  have hC2 : 0 < C ^ 2 := by positivity
  rw [lt_div_iff₀ hC2]
  have h' : 7056 * R * b < a := by rwa [lt_div_iff₀ hb] at hR
  by_cases hR0 : R ≤ 0
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hR0 hC2.le]
  · rw [not_le] at hR0
    nlinarith [mul_le_mul_of_nonneg_left hCb hR0.le]

lemma ratio_unbounded (R : ℝ) : ∃ m : ℕ,
    R < (prefixCount m 1 : ℝ) * prefixCount m 5 / ((prefixCount m 3 : ℝ) ^ 2) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (7056 * R)
    (show (1 : ℝ) < 60466176 / 34012224 by norm_num)
  refine ⟨m, ?_⟩
  obtain ⟨hn, hd, h1⟩ := nat_bounds m
  have hn' := (Nat.cast_le (α := ℝ)).mpr hn
  have hd' := (Nat.cast_le (α := ℝ)).mpr hd
  have h1' := (Nat.cast_le (α := ℝ)).mpr h1
  push_cast at hn' hd' h1'
  rw [div_pow] at hm
  exact real_key _ _ _ _ _ R (by positivity) (by positivity) h1' hn' hd' hm

end FHGenBridge

open Prove2MeFerroniHigashitaniInteriorEhrhart

open scoped BigOperators Pointwise

theorem solution (R : ℝ) (_hR : 0<R) :
    ∃ d : ℕ, ∃ V : Finset (Fin d → ℤ),
      (interior (polytope V)).Nonempty ∧ IDP (polytope V) ∧
      0 < interiorCount (polytope V) 2 ∧
      R < (interiorCount (polytope V) 1 : ℝ)*interiorCount (polytope V) 3 /
        ((interiorCount (polytope V) 2 : ℝ)^2) := by
  classical
  obtain ⟨m, hm⟩ := FHGenBridge.ratio_unbounded R
  obtain ⟨S, hSfin, hSlat, hPS⟩ := FerroniHigashitani.witness_latticePolytope m
  let P := FerroniHigashitani.witness m
  let L := FHGenBridge.L (m := m)
  have hT : {x : Fin (FHGenBridge.D m) → ℤ | L.symm (castPoint x) ∈ S}.Finite := by
    have hinj : Function.Injective (fun x : Fin (FHGenBridge.D m) → ℤ => L.symm (castPoint x)) :=
      L.symm.injective.comp FHGenBridge.castPoint_injective
    exact hSfin.preimage hinj.injOn
  refine ⟨FHGenBridge.D m, hT.toFinset, ?_⟩
  have himg : castPoint '' (hT.toFinset : Set (Fin (FHGenBridge.D m) → ℤ)) = L '' S := by
    rw [Set.Finite.coe_toFinset]
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, ContinuousLinearEquiv.apply_symm_apply L _⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨x, hx⟩ := (FHGenBridge.mem_lattice_iff s).1 (hSlat hs)
      refine ⟨x, ?_, hx⟩
      change L.symm (castPoint x) ∈ S
      rw [hx, ContinuousLinearEquiv.symm_apply_apply]
      exact hs
  have hpoly : polytope hT.toFinset = L '' P := by
    unfold polytope
    rw [himg]
    show convexHull ℝ (⇑L '' S) = ⇑L '' FerroniHigashitani.witness m
    rw [hPS]
    exact (L.toLinearEquiv.toLinearMap.image_convexHull S).symm
  have hc : ∀ k, 0 < k → k ≤ 3 →
      interiorCount (polytope hT.toFinset) k = FerroniHigashitani.prefixCount m (k * 2 - 1) := by
    intro k hk hk3
    rw [hpoly, FHGenBridge.interiorCount_eq]
    exact FerroniHigashitani.card_witnessInterior m k hk hk3
  have hc1 : interiorCount (polytope hT.toFinset) 1 = FerroniHigashitani.prefixCount m 1 :=
    (hc 1 (by norm_num) (by norm_num)).trans (congrArg _ (by norm_num))
  have hc2 : interiorCount (polytope hT.toFinset) 2 = FerroniHigashitani.prefixCount m 3 :=
    (hc 2 (by norm_num) (by norm_num)).trans (congrArg _ (by norm_num))
  have hc3 : interiorCount (polytope hT.toFinset) 3 = FerroniHigashitani.prefixCount m 5 :=
    (hc 3 (by norm_num) (by norm_num)).trans (congrArg _ (by norm_num))
  rw [hc1, hc2, hc3]
  have hpos : ∀ n, 0 < FerroniHigashitani.prefixCount m n := by
    intro n
    have h := FHGenBridge.prefix_ge m n
      (show (![0,0,0,0,0,0] : Fin 6 → ℕ) ∈ FerroniHigashitani.compositionsFinset n by
        rw [FerroniHigashitani.mem_compositionsFinset]
        exact le_of_eq_of_le (by decide) (Nat.zero_le n))
    rw [FHGenBridge.w3, one_pow] at h
    omega
  refine ⟨?_, ?_, hpos 3, hm⟩
  · have h1 : Nat.card (FerroniHigashitani.InteriorLatticePoints P 1) ≠ 0 := by
      rw [FerroniHigashitani.card_witnessInterior m 1 (by norm_num) (by norm_num)]
      exact (hpos 1).ne'
    have := FerroniHigashitani.finite_witnessInterior m 1 (by norm_num) (by norm_num)
    obtain ⟨⟨v, hv, _⟩⟩ := (Nat.card_ne_zero.1 h1).1
    rw [Nat.cast_one, one_smul] at hv
    rw [hpoly, FHGenBridge.interior_image]
    exact ⟨L v, v, hv, rfl⟩
  · intro k x hk hx
    rw [hpoly, FHGenBridge.dilate_image] at hx
    obtain ⟨v, hv, hve⟩ := hx
    have hl : v ∈ FerroniHigashitani.standardLattice m :=
      (FHGenBridge.mem_lattice_iff v).2 ⟨x, hve.symm⟩
    obtain ⟨f, hf, hsum⟩ := FerroniHigashitani.witness_idp m k hk hv hl
    choose z hz using fun i => (FHGenBridge.mem_lattice_iff (f i)).1 (hf i).2
    refine ⟨z, fun i => ?_, ?_⟩
    · rw [hpoly, hz i]; exact ⟨f i, (hf i).1, rfl⟩
    · apply FHGenBridge.castPoint_injective
      rw [FHGenBridge.castPoint_sum]
      simp_rw [hz]
      rw [← map_sum, hsum, hve]
