import Conjectures.HindmanStraussDensityJ.Cubes
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact

/-!
# Means on bounded functions

A mean is a positive normalized linear functional on the bounded real functions of a set. The limits
of averages over boxes in the written proof, along a fixed ultrafilter, are translation invariant
means, and the iterated averages are iterated means.
-/

open Finset
open scoped Classical

namespace HindmanStraussDensityJ

variable {X Y Z : Type*}

/-- Bounded functions. -/
def Bd (f : X → ℝ) : Prop := ∃ K, ∀ x, |f x| ≤ K

theorem Bd.const (c : ℝ) : Bd fun _ : X => c := ⟨|c|, fun _ => le_rfl⟩

theorem Bd.add {f g : X → ℝ} (hf : Bd f) (hg : Bd g) : Bd fun x => f x + g x := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hg
  exact ⟨K + L, fun x => (abs_add_le _ _).trans (add_le_add (hK x) (hL x))⟩

theorem Bd.mul {f g : X → ℝ} (hf : Bd f) (hg : Bd g) : Bd fun x => f x * g x := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hg
  exact ⟨K * L, fun x => by
    rw [abs_mul]
    exact mul_le_mul (hK x) (hL x) (abs_nonneg _) ((abs_nonneg _).trans (hK x))⟩

theorem Bd.smul {f : X → ℝ} (hf : Bd f) (c : ℝ) : Bd fun x => c * f x := (Bd.const c).mul hf

theorem Bd.sub {f g : X → ℝ} (hf : Bd f) (hg : Bd g) : Bd fun x => f x - g x := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

theorem Bd.sum {ι : Type*} {s : Finset ι} {f : ι → X → ℝ} (h : ∀ i ∈ s, Bd (f i)) :
    Bd fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simpa using Bd.const (X := X) 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Bd.comp {f : Y → ℝ} (hf : Bd f) (φ : X → Y) : Bd fun x => f (φ x) :=
  hf.imp fun _ hK x => hK (φ x)

theorem Bd.ind (A : Set X) : Bd (ind A) :=
  ⟨1, fun x => abs_le.2 ⟨by linarith [ind_nonneg A x], ind_le_one A x⟩⟩

theorem Bd.of_le {f : X → ℝ} {a b : ℝ} (h1 : ∀ x, a ≤ f x) (h2 : ∀ x, f x ≤ b) : Bd f :=
  ⟨max |a| |b|, fun x => abs_le_max_abs_abs (h1 x) (h2 x)⟩

/-- Positive normalized linear functionals on the bounded functions. -/
structure Mean (X : Type*) where
  /-- The value at a function. It is only meaningful for bounded functions. -/
  val : (X → ℝ) → ℝ
  add : ∀ {f g}, Bd f → Bd g → val (fun x => f x + g x) = val f + val g
  smul : ∀ {f} (c : ℝ), Bd f → val (fun x => c * f x) = c * val f
  nonneg : ∀ {f}, Bd f → (∀ x, 0 ≤ f x) → 0 ≤ val f
  one : val (fun _ => 1) = 1

namespace Mean

variable (M : Mean X)

theorem const (c : ℝ) : M.val (fun _ => c) = c := by
  have := M.smul c (Bd.const 1)
  simpa [M.one] using this

theorem sub {f g : X → ℝ} (hf : Bd f) (hg : Bd g) :
    M.val (fun x => f x - g x) = M.val f - M.val g := by
  have h1 := M.add hf (hg.smul (-1))
  rw [M.smul (-1) hg] at h1
  simpa [sub_eq_add_neg] using h1

theorem mono {f g : X → ℝ} (hf : Bd f) (hg : Bd g) (h : ∀ x, f x ≤ g x) : M.val f ≤ M.val g := by
  have := M.nonneg (hg.sub hf) fun x => sub_nonneg.2 (h x)
  rw [M.sub hg hf] at this
  linarith

theorem abs_val_le {f : X → ℝ} {K : ℝ} (h : ∀ x, |f x| ≤ K) : |M.val f| ≤ K := by
  have hf : Bd f := ⟨K, h⟩
  refine abs_le.2 ⟨?_, ?_⟩
  · rw [← M.const (-K)]
    exact M.mono (Bd.const _) hf fun x => (abs_le.1 (h x)).1
  · rw [← M.const K]
    exact M.mono hf (Bd.const _) fun x => (abs_le.1 (h x)).2

theorem sum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} (h : ∀ i, Bd (f i)) :
    M.val (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, M.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using M.const 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    rw [M.add (h a) (Bd.sum fun i _ => h i), ih]

/-- A function takes a value close to its mean from below. -/
theorem exists_le {f : X → ℝ} (hf : Bd f) {c : ℝ} (h : M.val f < c) : ∃ x, f x < c := by
  by_contra! hcon
  have := M.mono (Bd.const c) hf hcon
  rw [M.const] at this
  linarith

theorem exists_ge {f : X → ℝ} (hf : Bd f) {c : ℝ} (h : c < M.val f) : ∃ x, c < f x := by
  by_contra! hcon
  have := M.mono hf (Bd.const c) hcon
  rw [M.const] at this
  linarith

/-- The mean of the indicator function of a set. -/
noncomputable def mass (A : Set X) : ℝ := M.val (ind A)

theorem mass_nonneg (A : Set X) : 0 ≤ M.mass A := M.nonneg (Bd.ind A) (ind_nonneg A)

theorem mass_mono {A B : Set X} (h : A ⊆ B) : M.mass A ≤ M.mass B :=
  M.mono (Bd.ind A) (Bd.ind B) fun _ => ind_mono fun hx => h hx

theorem mass_univ : M.mass Set.univ = 1 := by
  rw [← M.one]
  exact congrArg _ (funext fun x => ind_of_mem (Set.mem_univ x))

theorem mass_le_one (A : Set X) : M.mass A ≤ 1 := M.mass_univ ▸ M.mass_mono (Set.subset_univ A)

theorem mass_empty : M.mass ∅ = 0 := by
  rw [← M.const 0]
  exact congrArg _ (funext fun x => ind_of_notMem (Set.notMem_empty x))

theorem mass_union_le (A B : Set X) : M.mass (A ∪ B) ≤ M.mass A + M.mass B := by
  unfold mass
  rw [← M.add (Bd.ind A) (Bd.ind B)]
  refine M.mono (Bd.ind _) ((Bd.ind A).add (Bd.ind B)) fun x => ?_
  have h1 := ind_nonneg A x
  have h2 := ind_nonneg B x
  by_cases hx : x ∈ A
  · rw [ind_of_mem hx]; linarith [ind_le_one (A ∪ B) x]
  · by_cases hx' : x ∈ B
    · rw [ind_of_mem hx']; linarith [ind_le_one (A ∪ B) x]
    · rw [ind_of_notMem (fun h : x ∈ A ∪ B => h.elim hx hx')]; linarith

theorem mass_biUnion_le {ι : Type*} (s : Finset ι) (A : ι → Set X) :
    M.mass (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, M.mass (A i) := by
  induction s using Finset.induction_on with
  | empty => simp [mass_empty]
  | insert a s ha ih =>
    rw [sum_insert ha, set_biUnion_insert]
    exact (M.mass_union_le _ _).trans (by linarith)

theorem mass_compl (A : Set X) : M.mass Aᶜ = 1 - M.mass A := by
  unfold mass
  rw [← M.one, ← M.sub (Bd.const 1) (Bd.ind A)]
  refine congrArg _ (funext fun x => ?_)
  by_cases hx : x ∈ A
  · rw [ind_of_mem hx, ind_of_notMem fun h : x ∈ Aᶜ => h hx]; norm_num
  · rw [ind_of_notMem hx, ind_of_mem (A := Aᶜ) hx]; norm_num

/-- Intersecting with a set of mass one does not change the mass. -/
theorem mass_inter_of_one {A B : Set X} (hB : M.mass B = 1) : M.mass (A ∩ B) = M.mass A := by
  refine le_antisymm (M.mass_mono Set.inter_subset_left) ?_
  have h1 : A ⊆ (A ∩ B) ∪ Bᶜ := fun x hx => by
    by_cases h : x ∈ B
    · exact .inl ⟨hx, h⟩
    · exact .inr h
  have h2 := (M.mass_mono h1).trans (M.mass_union_le _ _)
  rw [mass_compl, hB] at h2
  linarith

theorem nonempty_of_mass_pos {A : Set X} (h : 0 < M.mass A) : A.Nonempty := by
  by_contra hA
  rw [Set.not_nonempty_iff_eq_empty.1 hA, mass_empty] at h
  exact h.false

/-- The image of a mean. -/
def map (φ : X → Y) : Mean Y where
  val f := M.val fun x => f (φ x)
  add hf hg := M.add (hf.comp φ) (hg.comp φ)
  smul c hf := M.smul c (hf.comp φ)
  nonneg hf h := M.nonneg (hf.comp φ) fun x => h (φ x)
  one := M.one

theorem mass_map (φ : X → Y) (A : Set Y) : (M.map φ).mass A = M.mass (φ ⁻¹' A) := rfl

theorem bd_iter {N : Mean Y} {f : X × Y → ℝ} (hf : Bd f) :
    Bd fun x => N.val fun y => f (x, y) :=
  hf.imp fun _ hK x => N.abs_val_le fun y => hK (x, y)

/-- The iterated mean, with the first variable outside. -/
def prod (N : Mean Y) : Mean (X × Y) where
  val f := M.val fun x => N.val fun y => f (x, y)
  add {f g} hf hg := by
    rw [← M.add (bd_iter hf) (bd_iter hg)]
    exact congrArg _ (funext fun x => N.add (hf.comp _) (hg.comp _))
  smul {f} c hf := by
    rw [← M.smul c (bd_iter hf)]
    exact congrArg _ (funext fun x => N.smul c (hf.comp _))
  nonneg hf h := M.nonneg (bd_iter hf) fun x => N.nonneg (hf.comp _) fun y => h (x, y)
  one := by simp only [N.one, M.one]

theorem mass_prod (N : Mean Y) (A : Set (X × Y)) :
    (M.prod N).mass A = M.val fun x => N.mass {y | (x, y) ∈ A} := rfl

theorem bd_mass (N : Mean Y) (A : X → Set Y) : Bd fun x => N.mass (A x) :=
  Bd.of_le (fun _ => N.mass_nonneg _) fun _ => N.mass_le_one _

/-- A set of pairs has large iterated mass if many sections have large mass. -/
theorem mul_le_mass_prod (N : Mean Y) {A : Set X} {B : Set (X × Y)} {c : ℝ}
    (h : ∀ x ∈ A, c ≤ N.mass {y | (x, y) ∈ B}) : c * M.mass A ≤ (M.prod N).mass B := by
  rw [mass_prod, mass, ← M.smul c (Bd.ind A)]
  refine M.mono ((Bd.ind A).smul c) (bd_mass N fun x => {y | (x, y) ∈ B}) fun x => ?_
  by_cases hx : x ∈ A
  · rw [ind_of_mem hx, mul_one]; exact h x hx
  · rw [ind_of_notMem hx, mul_zero]; exact N.mass_nonneg _

theorem mass_prod_eq_one (N : Mean Y) {A : Set X} {B : Set (X × Y)} (hA : M.mass A = 1)
    (h : ∀ x ∈ A, N.mass {y | (x, y) ∈ B} = 1) : (M.prod N).mass B = 1 := by
  refine le_antisymm (mass_le_one _ _) ?_
  have := M.mul_le_mass_prod N (c := 1) (A := A) (B := B) fun x hx => (h x hx).ge
  rwa [hA, one_mul] at this

/-- If the masses of the sets `A x` have mean at least `δ`, then on a set of mass at least `δ / 2`
they are at least `δ / 2`. -/
theorem half_le_mass {f : X → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : δ ≤ M.val f) : δ / 2 ≤ M.mass {x | δ / 2 ≤ f x} := by
  have h2 : M.val f ≤ M.mass {x | δ / 2 ≤ f x} + δ / 2 := by
    rw [← M.const (δ / 2), mass, ← M.add (Bd.ind _) (Bd.const _)]
    refine M.mono (Bd.of_le h0 h1) ((Bd.ind _).add (Bd.const _)) fun x => ?_
    rw [M.const]
    by_cases hx : δ / 2 ≤ f x
    · rw [ind_of_mem (A := {x | δ / 2 ≤ f x}) hx]; linarith [h1 x]
    · rw [ind_of_notMem (A := {x | δ / 2 ≤ f x}) hx]; linarith
  linarith

/-! ### Invariant means -/

/-- Translation invariance. -/
def Inv {G : Type*} [Add G] (M : Mean G) : Prop :=
  ∀ (a : G) {f : G → ℝ}, Bd f → M.val (fun x => f (x + a)) = M.val f

theorem Inv.mass {G : Type*} [Add G] {M : Mean G} (h : M.Inv) (a : G) (A : Set G) :
    M.mass {x | x + a ∈ A} = M.mass A := h a (Bd.ind A)

theorem Inv.map {G H : Type*} [Add G] [Add H] {M : Mean G} (h : M.Inv) {φ : G → H}
    (hφ : ∀ x y, φ (x + y) = φ x + φ y) (hs : Function.Surjective φ) : (M.map φ).Inv := by
  intro a f hf
  obtain ⟨b, rfl⟩ := hs a
  have := h b (hf.comp φ)
  simp only [hφ] at this
  exact this

theorem Inv.prod {G H : Type*} [Add G] [Add H] {M : Mean G} {N : Mean H} (hM : M.Inv)
    (hN : N.Inv) : (M.prod N).Inv := by
  rintro ⟨a, b⟩ f hf
  have h1 : ∀ x, N.val (fun y => f (x + a, y + b)) = N.val fun y => f (x + a, y) := fun x =>
    hN b (f := fun y => f (x + a, y)) (hf.comp _)
  calc M.val (fun x => N.val fun y => f (x + a, y + b))
      = M.val (fun x => N.val fun y => f (x + a, y)) := congrArg _ (funext h1)
    _ = _ := hM a (f := fun x => N.val fun y => f (x, y)) (bd_iter hf)

/-- **The inequality behind Lemma 1.** For a family of sets `A n` the iterated mean of the masses of
the intersections `A n ∩ A m` is at least the square of the mean of the masses. No exchange of means
is involved. -/
theorem sq_le_iterated (M : Mean X) (Λ : Mean Y) (A : X → Set Y) :
    (M.val fun n => Λ.mass (A n)) ^ 2 ≤ M.val fun n => M.val fun m => Λ.mass (A n ∩ A m) := by
  set F : X → ℝ := fun n => Λ.mass (A n) with hF
  set φ : X → ℝ := fun n => M.val fun m => Λ.mass (A n ∩ A m) with hφ
  set δ := M.val F with hδ
  set κ := M.val φ with hκ
  have hFb : Bd F := bd_mass Λ A
  have hφb : Bd φ := ⟨1, fun n => M.abs_val_le fun m => abs_le.2
    ⟨by linarith [Λ.mass_nonneg (A n ∩ A m)], Λ.mass_le_one _⟩⟩
  have hκ0 : 0 ≤ κ := M.nonneg hφb fun n => M.nonneg (bd_mass Λ fun m => A n ∩ A m)
    fun m => Λ.mass_nonneg _
  have hinter : ∀ n m, Λ.mass (A n ∩ A m) = Λ.val fun y => ind (A n) y * ind (A m) y := by
    intro n m
    refine congrArg Λ.val (funext fun y => ?_)
    by_cases h1 : y ∈ A n <;> by_cases h2 : y ∈ A m <;> simp [ind, h1, h2]
  have key : ∀ N₀ N : ℕ, ∃ (S : Y → ℝ) (g : ℝ), Bd S ∧
      (M.val fun n => Λ.val fun y => S y * ind (A n) y) = g ∧
      Λ.val (fun y => S y * S y) + 2 * ((N₀ : ℝ) - N) * g - 2 * N₀ * δ * Λ.val S ≤
        N * (δ + 1) + N * (2 * N₀ - N - 1) * κ - 2 * N * N₀ * δ ^ 2 := by
    intro N₀ N
    induction N with
    | zero =>
      refine ⟨fun _ => 0, 0, Bd.const 0, ?_, ?_⟩
      · simp [Λ.const, M.const]
      · simp [Λ.const]
    | succ N ih =>
      obtain ⟨S, g, hS, hg, hle⟩ := ih
      have hSb : ∀ n, Bd fun y => S y * ind (A n) y := fun n => hS.mul (Bd.ind _)
      have hSb' : Bd fun n => Λ.val fun y => S y * ind (A n) y := by
        obtain ⟨K, hK⟩ := hS
        refine ⟨K, fun n => Λ.abs_val_le fun y => ?_⟩
        rw [abs_mul, abs_of_nonneg (ind_nonneg _ _)]
        nlinarith [hK y, abs_nonneg (S y), ind_nonneg (A n) y, ind_le_one (A n) y]
      let Δ : X → ℝ := fun n => 2 * (Λ.val fun y => S y * ind (A n) y) +
        ((1 - 2 * N₀ * δ) * F n + 2 * ((N₀ : ℝ) - N - 1) * φ n)
      have hΔ : M.val Δ = 2 * g + ((1 - 2 * N₀ * δ) * δ + 2 * ((N₀ : ℝ) - N - 1) * κ) := by
        rw [M.add (hSb'.smul 2) ((hFb.smul _).add (hφb.smul _)), M.smul 2 hSb', hg,
          M.add (hFb.smul _) (hφb.smul _), M.smul _ hFb, M.smul _ hφb]
      obtain ⟨n, hn⟩ := M.exists_le (f := Δ) ((hSb'.smul 2).add ((hFb.smul _).add (hφb.smul _)))
        (c := M.val Δ + 1) (by linarith)
      refine ⟨fun y => S y + ind (A n) y, g + φ n, hS.add (Bd.ind _), ?_, ?_⟩
      · rw [← hg, ← M.add hSb' (bd_mass Λ fun m => A n ∩ A m)]
        refine congrArg _ (funext fun m => ?_)
        rw [hinter, ← Λ.add (hSb m) ((Bd.ind _).mul (Bd.ind _))]
        exact congrArg _ (funext fun y => by ring)
      · have h1 : Λ.val (fun y => (S y + ind (A n) y) * (S y + ind (A n) y)) =
            Λ.val (fun y => S y * S y) + (2 * (Λ.val fun y => S y * ind (A n) y) + F n) := by
          rw [hF]
          dsimp only [mass]
          rw [← Λ.smul 2 (hSb n), ← Λ.add ((hSb n).smul 2) (Bd.ind _),
            ← Λ.add (hS.mul hS) (((hSb n).smul 2).add (Bd.ind _))]
          refine congrArg _ (funext fun y => ?_)
          by_cases h1 : y ∈ A n <;> (simp [ind, h1]; try ring)
        have h2 : Λ.val (fun y => S y + ind (A n) y) = Λ.val S + F n := Λ.add hS (Bd.ind _)
        rw [h1, h2]
        rw [hΔ] at hn
        simp only [Δ] at hn
        push_cast
        nlinarith
  by_contra! hcon
  obtain ⟨N, hN⟩ := exists_nat_gt ((δ + 1) / (δ ^ 2 - κ))
  have hpos : 0 < δ ^ 2 - κ := by linarith
  have hδ0 : 0 ≤ δ := M.nonneg hFb fun n => Λ.mass_nonneg _
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  rw [div_lt_iff₀ hpos] at hN
  obtain ⟨S, g, hS, -, hle⟩ := key N N
  have h1 : 0 ≤ Λ.val fun y => (S y - N * δ) * (S y - N * δ) :=
    Λ.nonneg ((hS.sub (Bd.const _)).mul (hS.sub (Bd.const _))) fun y => mul_self_nonneg _
  have h2 : (Λ.val fun y => (S y - N * δ) * (S y - N * δ)) =
      Λ.val (fun y => S y * S y) + (-(2 * N * δ) * Λ.val S + (N * δ) ^ 2) := by
    rw [← Λ.smul _ hS, ← Λ.const ((N * δ) ^ 2), ← Λ.add (hS.smul _) (Bd.const _),
      ← Λ.add (hS.mul hS) ((hS.smul _).add (Bd.const _))]
    refine congrArg _ (funext fun y => ?_)
    ring
  rw [h2] at h1
  have h3 : (0 : ℝ) ≤ N * κ := by positivity
  nlinarith

end Mean

end HindmanStraussDensityJ
