import Conjectures.HindmanStraussDensityJ.BoxMeans
import Mathlib.Data.Fintype.Fin

/-!
# Choosing a common translate

This file has Lemmas 1 and 2 of the written proof. If `C` has positive density, then for some `n ∈ C`
the tuples all of whose nonempty subsums belong to `C - n` have positive density, for all lengths up
to a given bound at once and with thresholds that do not depend on the bound.
-/

open Finset
open scoped Classical

namespace HindmanStraussDensityJ

/-- The tuples all of whose nonempty subsums belong to `D`. -/
def subsums {G : Type*} [AddCommMonoid G] (σ : Type) (D : Set G) : Set (σ → G) :=
  {x | ∀ I : Finset σ, I.Nonempty → ∑ i ∈ I, x i ∈ D}

/-- The tuples for which `n` and its sums with all subsums belong to `C`. -/
def cube (C : Set ℤ) (s : ℕ) (n : ℤ) : Set (Fin s → ℤ) :=
  {x | ∀ I : Finset (Fin s), n + ∑ i ∈ I, x i ∈ C}

theorem mem_cube_cons {C : Set ℤ} {s : ℕ} {n h : ℤ} {x : Fin s → ℤ} :
    (Fin.cons h x : Fin (s + 1) → ℤ) ∈ cube C (s + 1) n ↔ x ∈ cube C s n ∩ cube C s (n + h) := by
  have key : ∀ I : Finset (Fin (s + 1)), ∑ i ∈ I, (Fin.cons h x : Fin (s + 1) → ℤ) i =
      (if 0 ∈ I then h else 0) + ∑ j ∈ univ.filter (fun j : Fin s => j.succ ∈ I), x j := by
    intro I
    have h1 : ∀ f : Fin (s + 1) → ℤ, ∑ i ∈ I, f i = ∑ i, if i ∈ I then f i else 0 := fun f => by
      rw [sum_ite_mem, univ_inter]
    rw [h1, Fin.sum_univ_succ, sum_filter]
    simp
  constructor
  · intro hx
    refine ⟨fun J => ?_, fun J => ?_⟩
    · have h1 := hx (J.map (Fin.succEmb s))
      rw [key] at h1
      simpa [Fin.succ_ne_zero] using h1
    · have h1 := hx (insert 0 (J.map (Fin.succEmb s)))
      rw [key] at h1
      simpa [Fin.succ_ne_zero, add_assoc] using h1
  · rintro ⟨h1, h2⟩ I
    rw [key]
    split_ifs
    · rw [← add_assoc]; exact h2 _
    · rw [zero_add]; exact h1 _

/-- The evaluation at a point. -/
def Mean.point {X : Type*} (x : X) : Mean X where
  val f := f x
  add _ _ := rfl
  smul _ _ := rfl
  nonneg _ h := h x
  one := rfl

/-- The iterated mean on tuples. -/
noncomputable def Mean.pow (M : Mean ℤ) : ∀ s : ℕ, Mean (Fin s → ℤ)
  | 0 => Mean.point 0
  | s + 1 => (M.prod (M.pow s)).map fun p => Fin.cons p.1 p.2

theorem Mean.Inv.pow {M : Mean ℤ} (h : M.Inv) : ∀ s, (M.pow s).Inv
  | 0 => fun a f _ => congrArg f (Subsingleton.elim _ _)
  | s + 1 => by
    refine (h.prod (Mean.Inv.pow h s)).map (fun x y => ?_) fun x =>
      ⟨(x 0, fun j => x j.succ), funext fun i => ?_⟩
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    · refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- The mean is concentrated on large integers. -/
def Far₁ (M : Mean ℤ) : Prop := ∀ K : ℤ, M.mass {x | K < x} = 1

theorem Far₁.pow {M : Mean ℤ} (h : Far₁ M) : ∀ s, Far (M.pow s)
  | 0 => fun K => by
    refine (congrArg (Mean.mass _) ?_).trans (Mean.mass_univ _)
    exact Set.eq_univ_of_forall fun x j => j.elim0
  | s + 1 => fun K => by
    change (M.prod (M.pow s)).mass
      {p | ∀ j, K < (Fin.cons p.1 p.2 : Fin (s + 1) → ℤ) j} = 1
    refine M.mass_prod_eq_one (M.pow s) (h K) fun x hx => ?_
    refine (congrArg (Mean.mass _) (Set.ext fun y => ?_)).trans (Far₁.pow h s K)
    refine ⟨fun h1 j => by simpa using h1 j.succ, fun h1 j => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hx
    · simpa using h1 j

theorem sq_iterate (M : Mean ℤ) (hM : M.Inv) (C : Set ℤ) (s : ℕ) :
    M.mass C ^ 2 ^ s ≤ M.val fun n => (M.pow s).mass (cube C s n) := by
  induction s with
  | zero =>
    refine le_of_eq ?_
    rw [pow_zero, pow_one]
    refine congrArg M.val (funext fun n => ?_)
    refine ind_congr ⟨fun h I => ?_, fun h => ?_⟩
    · have : ∑ i ∈ I, (0 : Fin 0 → ℤ) i = 0 := by simp
      rw [this, add_zero]; exact h
    · simpa using h ∅
  | succ s ih =>
    have h1 := M.sq_le_iterated (M.pow s) (cube C s)
    have h2 : ∀ n, (M.val fun m => (M.pow s).mass (cube C s n ∩ cube C s m)) =
        (M.pow (s + 1)).mass (cube C (s + 1) n) := by
      intro n
      rw [← hM n (Mean.bd_mass (M.pow s) fun m => cube C s n ∩ cube C s m)]
      refine congrArg M.val (funext fun h => ?_)
      refine congrArg (Mean.mass _) (Set.ext fun x => ?_)
      rw [add_comm h n, ← mem_cube_cons]
      rfl
    simp only [h2] at h1
    rw [pow_succ, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (M.mass_nonneg C) _) ih 2).trans h1

/-- **Lemma 1** for an invariant mean. -/
theorem exists_translate {M : Mean ℤ} (hM : M.Inv) {C : Set ℤ} {δ : ℝ} (hδ : 0 < δ)
    (hC : δ ≤ M.mass C) (s : ℕ) :
    ∃ n ∈ C, δ ^ 2 ^ s / 2 ≤ (M.pow s).mass (subsums (Fin s) {x | n + x ∈ C}) := by
  have h1 := (pow_le_pow_left₀ hδ.le hC (2 ^ s)).trans (sq_iterate M hM C s)
  have h2 : 0 < δ ^ 2 ^ s := by positivity
  obtain ⟨n, hn⟩ := M.exists_ge (Mean.bd_mass (M.pow s) fun n => cube C s n)
    (show δ ^ 2 ^ s / 2 < _ by linarith)
  obtain ⟨x, hx⟩ := Mean.nonempty_of_mass_pos (M.pow s) (A := cube C s n) (by linarith)
  refine ⟨n, by simpa using hx ∅, hn.le.trans (Mean.mass_mono _ fun x hx I _ => hx I)⟩

/-- **Lemma 2** for an invariant mean: one translate works for all lengths up to `R`. -/
theorem exists_common_translate {M : Mean ℤ} (hM : M.Inv) {C : Set ℤ} {δ : ℝ} (hδ : 0 < δ)
    (hC : δ ≤ M.mass C) (R : ℕ) : ∃ n ∈ C, ∀ s ≤ R,
      (δ / 2 ^ (s + 1)) ^ 2 ^ s / 2 ≤ (M.pow s).mass (subsums (Fin s) {x | n + x ∈ C}) := by
  let E : ℕ → Set ℤ := fun s => {n | n ∈ C ∧
    (M.pow s).mass (subsums (Fin s) {x | n + x ∈ C}) < (δ / 2 ^ (s + 1)) ^ 2 ^ s / 2}
  have h1 : ∀ s, M.mass (E s) < δ / 2 ^ (s + 1) := by
    intro s
    by_contra! hcon
    obtain ⟨n, hn, h2⟩ := exists_translate hM (by positivity) hcon s
    have h3 : subsums (Fin s) {x | n + x ∈ E s} ⊆ subsums (Fin s) {x | n + x ∈ C} :=
      fun x hx I hI => (hx I hI).1
    exact absurd (h2.trans (Mean.mass_mono _ h3)) (not_le.2 hn.2)
  have h2 : ∑ s ∈ range (R + 1), δ / 2 ^ (s + 1) < δ := by
    have : ∀ k : ℕ, ∑ s ∈ range k, δ / 2 ^ (s + 1) = δ - δ / 2 ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, ih, pow_succ]; field_simp; ring
    rw [this]
    linarith [show 0 < δ / 2 ^ (R + 1) by positivity]
  by_contra! hcon
  have h3 : C ⊆ ⋃ s ∈ range (R + 1), E s := fun n hn => by
    obtain ⟨s, hs, h4⟩ := hcon n hn
    exact Set.mem_iUnion₂.2 ⟨s, mem_range.2 (by omega), hn, h4⟩
  have h4 := (M.mass_mono h3).trans (M.mass_biUnion_le _ _)
  have h5 := sum_lt_sum_of_nonempty (s := range (R + 1)) ⟨0, by simp⟩ fun s _ => h1 s
  linarith

end HindmanStraussDensityJ
