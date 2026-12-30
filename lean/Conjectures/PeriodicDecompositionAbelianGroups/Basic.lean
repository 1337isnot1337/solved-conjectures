import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# The decomposition property

For a commutative topological group `A` the difference operator with step `a` is Mathlib's
`fwdDiff a f`, the function `x ↦ f (x + a) - f x`. `DecompositionProperty n A` is the
`n`-decomposition property of the space of bounded continuous real functions on `A`.

The rest of the file is a small calculus for iterated differences `diffs l f` and for the list form
`Dec l f` of a decomposition of `f` into bounded continuous functions whose periods are the entries
of `l`.
-/

open scoped BoundedContinuousFunction

namespace PeriodicDecompositionAbelianGroups

universe u

/-- The `n`-decomposition property of `BC(A)`: if `Δ_{a₁} ⋯ Δ_{aₙ} f = 0` for a bounded continuous
real function `f`, then `f = g₁ + ⋯ + gₙ` with bounded continuous `gⱼ` and `Δ_{aⱼ} gⱼ = 0`. -/
def DecompositionProperty (n : ℕ) (A : Type u) [AddCommGroup A] [TopologicalSpace A] : Prop :=
  ∀ (a : Fin n → A) (f : A →ᵇ ℝ), (List.ofFn a).foldr (fun b h => fwdDiff b h) (f : A → ℝ) = 0 →
    ∃ g : Fin n → A →ᵇ ℝ, (∀ j, fwdDiff (a j) (g j : A → ℝ) = 0) ∧ f = ∑ j, g j

variable {A : Type u} [AddCommGroup A]

/-- The function `f` has the period `a`. -/
def Per (a : A) (f : A → ℝ) : Prop := ∀ x, f (x + a) = f x

lemma per_iff {a : A} {f : A → ℝ} : Per a f ↔ fwdDiff a f = 0 := by
  simp only [funext_iff, fwdDiff, Pi.zero_apply, sub_eq_zero, Per]

lemma Per.add {a : A} {f g : A → ℝ} (hf : Per a f) (hg : Per a g) : Per a (f + g) := fun x => by
  simp [hf x, hg x]

lemma Per.sub {a : A} {f g : A → ℝ} (hf : Per a f) (hg : Per a g) : Per a (f - g) := fun x => by
  simp [hf x, hg x]

lemma Per.zero (a : A) : Per a (0 : A → ℝ) := fun _ => rfl

lemma Per.neg {a : A} {f : A → ℝ} (hf : Per a f) : Per (-a) f := fun x => by
  have := hf (x + -a); simpa using this.symm

lemma Per.nsmul {a : A} {f : A → ℝ} (hf : Per a f) (n : ℕ) : Per (n • a) f := by
  induction n with
  | zero => intro x; simp
  | succ n ih => intro x; rw [succ_nsmul, ← add_assoc, hf, ih]

lemma Per.zsmul {a : A} {f : A → ℝ} (hf : Per a f) (n : ℤ) : Per (n • a) f := by
  cases n with
  | ofNat n => simpa using hf.nsmul n
  | negSucc n => rw [negSucc_zsmul]; exact (hf.nsmul _).neg

lemma Per.shift {a : A} {f : A → ℝ} (hf : Per a f) (b : A) : Per a (fun x => f (x + b)) := fun x => by
  show f (x + a + b) = f (x + b)
  rw [add_right_comm, hf]

/-- The set of all periods of a function is a subgroup. -/
def periods (f : A → ℝ) : AddSubgroup A where
  carrier := {a | Per a f}
  zero_mem' := fun x => by simp
  add_mem' := fun {a b} ha hb x => by rw [← add_assoc, hb, ha]
  neg_mem' := fun ha => ha.neg

/-- The iterated difference `Δ_{a₁} ⋯ Δ_{aₙ} f` for a list of steps. -/
def diffs (l : List A) (f : A → ℝ) : A → ℝ := l.foldr (fun b h => fwdDiff b h) f

@[simp] lemma diffs_nil (f : A → ℝ) : diffs [] f = f := rfl

@[simp] lemma diffs_cons (a : A) (l : List A) (f : A → ℝ) :
    diffs (a :: l) f = fwdDiff a (diffs l f) := rfl

lemma fwdDiff_comm' (a b : A) (f : A → ℝ) : fwdDiff a (fwdDiff b f) = fwdDiff b (fwdDiff a f) := by
  funext x; simp only [fwdDiff]; rw [add_right_comm]; ring

lemma fwdDiff_sub' (a : A) (f g : A → ℝ) : fwdDiff a (f - g) = fwdDiff a f - fwdDiff a g := by
  funext x; simp only [fwdDiff, Pi.sub_apply]; ring

lemma fwdDiff_diffs (a : A) (l : List A) (f : A → ℝ) :
    fwdDiff a (diffs l f) = diffs l (fwdDiff a f) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [diffs_cons, fwdDiff_comm', ih, diffs_cons]

lemma diffs_cons' (a : A) (l : List A) (f : A → ℝ) :
    diffs (a :: l) f = diffs l (fwdDiff a f) := fwdDiff_diffs a l f

lemma diffs_perm {l m : List A} (h : l.Perm m) (f : A → ℝ) : diffs l f = diffs m f := by
  induction h generalizing f with
  | nil => rfl
  | cons a _ ih => rw [diffs_cons, ih, diffs_cons]
  | swap a b l => simp only [diffs_cons]; rw [fwdDiff_comm']
  | trans _ _ h1 h2 => rw [h1, h2]

lemma diffs_add (l : List A) (f g : A → ℝ) : diffs l (f + g) = diffs l f + diffs l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [diffs_cons, ih, fwdDiff_add]

lemma diffs_sub (l : List A) (f g : A → ℝ) : diffs l (f - g) = diffs l f - diffs l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [diffs_cons, ih, fwdDiff_sub']

lemma diffs_smul (l : List A) (c : ℝ) (f : A → ℝ) : diffs l (c • f) = c • diffs l f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [diffs_cons, ih, fwdDiff_const_smul]

@[simp] lemma diffs_zero (l : List A) : diffs l (0 : A → ℝ) = 0 := by
  simpa using diffs_smul l 0 0

lemma diffs_sum {ι : Type*} (l : List A) (s : Finset ι) (f : ι → A → ℝ) :
    diffs l (∑ i ∈ s, f i) = ∑ i ∈ s, diffs l (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, diffs_add, ih]

lemma diffs_shift (l : List A) (f : A → ℝ) (b : A) :
    diffs l (fun x => f (x + b)) = fun x => diffs l f (x + b) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [diffs_cons, ih]; funext x; simp only [fwdDiff]; rw [add_right_comm]

lemma diffs_eq_zero_of_per {l : List A} {a : A} (ha : a ∈ l) {f : A → ℝ} (hf : Per a f) :
    diffs l f = 0 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.1 ha with rfl | h
    · rw [diffs_cons', per_iff.1 hf, diffs_zero]
    · rw [diffs_cons, ih h]; exact fwdDiff_const _ _

lemma Per.diffs {a : A} {f : A → ℝ} (hf : Per a f) (l : List A) : Per a (diffs l f) := by
  rw [per_iff, fwdDiff_diffs, per_iff.1 hf, diffs_zero]

/-- Differences of a pulled back function. -/
lemma diffs_comp {B : Type*} [AddCommGroup B] (j : B →+ A) (l : List B) (f : A → ℝ) :
    diffs l (f ∘ j) = diffs (l.map j) f ∘ j := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [diffs_cons, ih, List.map_cons, diffs_cons]; funext x; simp [fwdDiff]

/-- Boundedness of a real function. -/
def Bdd {X : Type*} (f : X → ℝ) : Prop := ∃ C, ∀ x, |f x| ≤ C

lemma Bdd.add {X : Type*} {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (f + g) := by
  obtain ⟨C, hC⟩ := hf; obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

lemma Bdd.neg {X : Type*} {f : X → ℝ} (hf : Bdd f) : Bdd (-f) := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun x => by simpa using hC x⟩

lemma Bdd.sub {X : Type*} {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Bdd.smul {X : Type*} {f : X → ℝ} (hf : Bdd f) (c : ℝ) : Bdd (c • f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨|c| * C, fun x => by
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)⟩

lemma Bdd.comp {X Y : Type*} {f : X → ℝ} (hf : Bdd f) (g : Y → X) : Bdd (fun y => f (g y)) := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun y => hC _⟩

lemma Bdd.zero {X : Type*} : Bdd (0 : X → ℝ) := ⟨0, fun _ => by simp⟩

lemma Bdd.sum {X ι : Type*} {f : ι → X → ℝ} (s : Finset ι) (hf : ∀ i ∈ s, Bdd (f i)) :
    Bdd (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bdd.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))

/-- If `f` is bounded and `Δ_c f` is `c`-periodic, then `Δ_c f = 0`. This is the step
`f (x + N c) = f x + N Δ_c f x` of the written proof. -/
lemma fwdDiff_eq_zero_of_per {f : A → ℝ} (hf : Bdd f) {c : A} (h : Per c (fwdDiff c f)) :
    fwdDiff c f = 0 := by
  obtain ⟨C, hC⟩ := hf
  funext x
  have key : ∀ N : ℕ, f (x + N • c) = f x + N * fwdDiff c f x := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 := h.nsmul N x
      simp only [fwdDiff] at h1 ih ⊢
      rw [succ_nsmul, ← add_assoc]; push_cast; linarith
  by_contra hne
  have hpos : 0 < |fwdDiff c f x| := abs_pos.2 hne
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / |fwdDiff c f x|)
  rw [div_lt_iff₀ hpos] at hN
  have h1 : (N : ℝ) * fwdDiff c f x = f (x + N • c) - f x := by rw [key]; ring
  have h2 : (N : ℝ) * |fwdDiff c f x| ≤ C + C := by
    rw [← Nat.abs_cast (R := ℝ) N, ← abs_mul, h1]
    exact (abs_sub _ _).trans (add_le_add (hC _) (hC _))
  linarith

variable [TopologicalSpace A]

/-- Bounded continuous functions as a predicate on functions. -/
def BC {X : Type*} [TopologicalSpace X] (f : X → ℝ) : Prop := Continuous f ∧ Bdd f

lemma BC.add {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : BC f) (hg : BC g) : BC (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

lemma BC.sub {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : BC f) (hg : BC g) : BC (f - g) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

lemma BC.zero {X : Type*} [TopologicalSpace X] : BC (0 : X → ℝ) := ⟨continuous_zero, Bdd.zero⟩

lemma BC.smul {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : BC f) (c : ℝ) : BC (c • f) :=
  ⟨hf.1.const_smul c, hf.2.smul c⟩

lemma BC.sum {X ι : Type*} [TopologicalSpace X] {f : ι → X → ℝ} (s : Finset ι)
    (hf : ∀ i ∈ s, BC (f i)) : BC (∑ i ∈ s, f i) :=
  ⟨by simpa only [← Finset.sum_fn] using continuous_finsetSum s fun i hi => (hf i hi).1,
    Bdd.sum s fun i hi => (hf i hi).2⟩

lemma BC.comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → ℝ} (hf : BC f)
    {g : Y → X} (hg : Continuous g) : BC (f ∘ g) := ⟨hf.1.comp hg, hf.2.comp g⟩

lemma BC.shift [IsTopologicalAddGroup A] {f : A → ℝ} (hf : BC f) (b : A) :
    BC (fun x => f (x + b)) := hf.comp (continuous_id.add continuous_const)

lemma BC.fwdDiff [IsTopologicalAddGroup A] {f : A → ℝ} (hf : BC f) (b : A) : BC (fwdDiff b f) :=
  (hf.shift b).sub hf

lemma BC.of_bcf {X : Type*} [TopologicalSpace X] (f : X →ᵇ ℝ) : BC (f : X → ℝ) :=
  ⟨f.continuous, ‖f‖, fun x => by simpa using f.norm_coe_le_norm x⟩

/-- The bundled version of a function with `BC f`. -/
noncomputable def BC.toBCF {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : BC f) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup f hf.1 hf.2.choose
    fun x => by simpa using hf.2.choose_spec x

@[simp] lemma BC.coe_toBCF {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : BC f) :
    (hf.toBCF : X → ℝ) = f := rfl

/-- `Dec l f`: the function `f` is a sum of bounded continuous functions, one for each entry `a` of
the list `l`, where the function that belongs to `a` has the period `a`. -/
def Dec : List A → (A → ℝ) → Prop
  | [], f => f = 0
  | a :: l, f => ∃ g, BC g ∧ Per a g ∧ Dec l (f - g)

lemma Dec.zero (l : List A) : Dec l (0 : A → ℝ) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ⟨0, BC.zero, Per.zero a, by simpa using ih⟩

lemma Dec.add {l : List A} {f g : A → ℝ} (hf : Dec l f) (hg : Dec l g) : Dec l (f + g) := by
  induction l generalizing f g with
  | nil => simp only [Dec] at *; simp [hf, hg]
  | cons a l ih =>
    obtain ⟨u, hu, hu', hu''⟩ := hf
    obtain ⟨v, hv, hv', hv''⟩ := hg
    refine ⟨u + v, hu.add hv, hu'.add hv', ?_⟩
    rw [add_sub_add_comm]; exact ih hu'' hv''

lemma Dec.sum {ι : Type*} {l : List A} {f : ι → A → ℝ} (s : Finset ι)
    (hf : ∀ i ∈ s, Dec l (f i)) : Dec l (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Dec.zero l
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))

lemma Dec.cons {l : List A} {f : A → ℝ} (a : A) (hf : Dec l f) : Dec (a :: l) f :=
  ⟨0, BC.zero, Per.zero a, by simpa using hf⟩

lemma Dec.of_mem {l : List A} {a : A} (ha : a ∈ l) {f : A → ℝ} (hf : BC f) (hp : Per a f) :
    Dec l f := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.1 ha with rfl | h
    · exact ⟨f, hf, hp, by simpa using Dec.zero l⟩
    · exact (ih h).cons b

lemma Dec.perm {l m : List A} (h : l.Perm m) {f : A → ℝ} (hf : Dec l f) : Dec m f := by
  induction h generalizing f with
  | nil => exact hf
  | cons a _ ih => obtain ⟨g, h1, h2, h3⟩ := hf; exact ⟨g, h1, h2, ih h3⟩
  | swap a b l =>
    obtain ⟨g, h1, h2, g', h1', h2', h3⟩ := hf
    exact ⟨g', h1', h2', g, h1, h2, by rwa [sub_right_comm]⟩
  | trans _ _ h1 h2 => exact h2 (h1 hf)

lemma dec_ofFn_iff {n : ℕ} (a : Fin n → A) (f : A → ℝ) :
    Dec (List.ofFn a) f ↔ ∃ g : Fin n → A → ℝ, (∀ j, BC (g j) ∧ Per (a j) (g j)) ∧ f = ∑ j, g j := by
  induction n generalizing f with
  | zero => simp [Dec]
  | succ n ih =>
    rw [List.ofFn_succ]
    constructor
    · rintro ⟨g, h1, h2, h3⟩
      obtain ⟨u, hu, hs⟩ := (ih _ _).1 h3
      refine ⟨Fin.cons g u, fun j => ?_, ?_⟩
      · refine Fin.cases ⟨h1, h2⟩ (fun j => ?_) j
        simpa using hu j
      · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [← hs]; abel
    · rintro ⟨g, h1, h2⟩
      refine ⟨g 0, (h1 0).1, (h1 0).2, (ih _ _).2 ⟨fun j => g j.succ, fun j => h1 _, ?_⟩⟩
      rw [h2, Fin.sum_univ_succ]; abel

/-- The list form of the decomposition property. -/
lemma decompositionProperty_iff {n : ℕ} : DecompositionProperty n A ↔
    ∀ a : Fin n → A, ∀ f : A → ℝ, BC f → diffs (List.ofFn a) f = 0 → Dec (List.ofFn a) f := by
  constructor
  · intro h a f hf hd
    obtain ⟨g, hg, hs⟩ := h a hf.toBCF (by simpa [diffs] using hd)
    refine (dec_ofFn_iff a f).2 ⟨fun j => g j, fun j => ⟨BC.of_bcf _, per_iff.2 (hg j)⟩, ?_⟩
    have := congrArg (fun F : A →ᵇ ℝ => (F : A → ℝ)) hs
    simpa using this
  · intro h a f hd
    obtain ⟨g, hg, hs⟩ := (dec_ofFn_iff a f).1 (h a f (BC.of_bcf f) hd)
    refine ⟨fun j => (hg j).1.toBCF, fun j => per_iff.1 (hg j).2, ?_⟩
    ext x
    have := congrFun hs x
    simpa using this

lemma DecompositionProperty.dec {n : ℕ} (h : DecompositionProperty n A) {l : List A}
    (hl : l.length = n) {f : A → ℝ} (hf : BC f) (hd : diffs l f = 0) : Dec l f := by
  subst hl
  have := decompositionProperty_iff.1 h l.get f hf (by simpa using hd)
  simpa using this

lemma decompositionProperty_of_dec {n : ℕ}
    (h : ∀ l : List A, l.length = n → ∀ f : A → ℝ, BC f → diffs l f = 0 → Dec l f) :
    DecompositionProperty n A :=
  decompositionProperty_iff.2 fun _ f hf hd => h _ (by simp) f hf hd

/-- The property for `n + 1` translations implies the property for `n` translations, `n ≥ 1`. -/
lemma DecompositionProperty.pred {n : ℕ} (h : DecompositionProperty (n + 2) A) :
    DecompositionProperty (n + 1) A := by
  refine decompositionProperty_of_dec fun l hl f hf hd => ?_
  match l, hl with
  | a :: l, hl =>
    have h1 : diffs (a :: a :: l) f = 0 := by
      rw [diffs_cons, hd]; exact fwdDiff_const _ _
    obtain ⟨g, hg, hg', g', h1', h2', h3⟩ := h.dec (l := a :: a :: l) (by simpa using hl) hf h1
    exact ⟨g + g', hg.add h1', hg'.add h2', by rwa [← sub_sub]⟩

end PeriodicDecompositionAbelianGroups
