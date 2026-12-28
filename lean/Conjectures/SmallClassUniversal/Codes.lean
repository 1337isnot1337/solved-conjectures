import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Codes for the branches of a tree with exponentially many nodes

Let `Q 0, Q 1, …` be the levels of a tree with one root in which every node has a child and level
`r` has at most `C ^ r` nodes.  With `m = ⌈4C⌉` there are maps from the strings
`Str m r = Fin 2 × Fin m × ⋯ × Fin m` onto `Q r` that commute with taking parents
(`exists_codes`).  The proof gives every node `x` the weight `∑ (2/m)^(|y|-|x|)` over its
descendants `y`, and keeps at least that many strings above `x`.
-/

namespace SmallClassUniversal

open Finset
open scoped ENNReal

/-- Strings with one entry in `Fin 2` and `r` further entries in `Fin m`. -/
def Str (m : ℕ) : ℕ → Type
  | 0 => Fin 2
  | r + 1 => Str m r × Fin m

instance Str.finite (m : ℕ) : ∀ r, Finite (Str m r)
  | 0 => inferInstanceAs (Finite (Fin 2))
  | r + 1 => by
    have := Str.finite m r
    exact inferInstanceAs (Finite (Str m r × Fin m))

/-- Distribute the elements of `A` over the fibres of `p` with prescribed lower bounds. -/
theorem exists_assignment {A X Z : Type*} [Finite A] [Fintype Z] [DecidableEq X] (φ : A → X)
    (p : Z → X) (hp : Function.Surjective p) (n : Z → ℕ)
    (hn : ∀ x, ∑ z with p z = x, n z ≤ Nat.card {a // φ a = x}) :
    ∃ ψ : A → Z, (∀ a, p (ψ a) = φ a) ∧ ∀ z, n z ≤ Nat.card {a // ψ a = z} := by
  classical
  have hemb : ∀ x, ∃ e : (Σ z : {z // p z = x}, Fin (n z)) → {a // φ a = x},
      Function.Injective e := by
    intro x
    have := Fintype.ofFinite {a // φ a = x}
    have hc : Fintype.card (Σ z : {z // p z = x}, Fin (n z)) ≤ Fintype.card {a // φ a = x} := by
      rw [Fintype.card_sigma, ← Nat.card_eq_fintype_card (α := {a // φ a = x})]
      refine le_trans (le_of_eq ?_) (hn x)
      simp only [Fintype.card_fin]
      rw [Finset.sum_subtype (p := fun z => p z = x)]
      simp
    exact ⟨_, (Function.Embedding.nonempty_of_card_le hc).some.injective⟩
  choose e he using hemb
  let E : (Σ z, Fin (n z)) → A := fun y => (e (p y.1) ⟨⟨y.1, rfl⟩, y.2⟩ : A)
  have hE : ∀ y, φ (E y) = p y.1 := fun y => (e (p y.1) ⟨⟨y.1, rfl⟩, y.2⟩).2
  have hEinj : Function.Injective E := by
    rintro ⟨z, i⟩ ⟨z', i'⟩ h
    have hx : p z = p z' := by rw [← hE ⟨z, i⟩, ← hE ⟨z', i'⟩, h]
    have key : ∀ x (h1 : p z = x) (h2 : p z' = x),
        (e x ⟨⟨z, h1⟩, i⟩ : A) = e x ⟨⟨z', h2⟩, i'⟩ → (⟨z, i⟩ : Σ z, Fin (n z)) = ⟨z', i'⟩ := by
      intro x h1 h2 h3
      have := he x (Subtype.ext h3)
      simp only [Sigma.mk.injEq, Subtype.mk.injEq] at this
      obtain ⟨rfl, h4⟩ := this
      simpa using h4
    refine key (p z') hx rfl ?_
    have h' : ∀ x (hx : p z = x), (e x ⟨⟨z, hx⟩, i⟩ : A) = E ⟨z, i⟩ := by rintro x rfl; rfl
    rw [h' _ hx, h]
  choose c hc using hp
  refine ⟨fun a => if h : ∃ y, E y = a then h.choose.1 else c (φ a), fun a => ?_, fun z => ?_⟩
  · by_cases h : ∃ y, E y = a
    · simp only [h, dite_true]
      rw [← hE, h.choose_spec]
    · simp only [h, dite_false, hc]
  · have hv : ∀ i : Fin (n z), (if h : ∃ y, E y = E ⟨z, i⟩ then h.choose.1
        else c (φ (E ⟨z, i⟩))) = z := by
      intro i
      have h : ∃ y, E y = E ⟨z, i⟩ := ⟨_, rfl⟩
      simp only [h, dite_true]
      rw [hEinj h.choose_spec]
    have := Nat.card_le_card_of_injective
      (fun i : Fin (n z) => (⟨E ⟨z, i⟩, hv i⟩ : {a // (if h : ∃ y, E y = a then h.choose.1
        else c (φ a)) = z})) (by
        intro i j hij
        have h1 : E ⟨z, i⟩ = E ⟨z, j⟩ := Subtype.mk.inj hij
        simpa using hEinj h1)
    simpa using this

section
universe u
variable {Q : ℕ → Type u} [∀ r, Fintype (Q r)] [∀ r, DecidableEq (Q r)]
  (par : ∀ r, Q (r + 1) → Q r)

/-- The number of descendants of a node `k` levels below it. -/
noncomputable def desc : ℕ → ∀ r, Q r → ℝ≥0∞
  | 0, _, _ => 1
  | k + 1, r, x => ∑ z with par r z = x, desc k (r + 1) z

theorem sum_desc (k : ℕ) : ∀ r, ∑ x, desc par k r x = Fintype.card (Q (r + k)) := by
  induction k with
  | zero => intro r; simp [desc]
  | succ k ih =>
    intro r
    simp only [desc]
    rw [Finset.sum_fiberwise, ih (r + 1)]
    have : r + 1 + k = r + (k + 1) := by omega
    simp only [this]

/-- The weight of a node. -/
noncomputable def weight (t : ℝ≥0∞) (r : ℕ) (x : Q r) : ℝ≥0∞ := ∑' k, desc par k r x * t ^ k

theorem weight_eq (t : ℝ≥0∞) (r : ℕ) (x : Q r) :
    weight par t r x = 1 + t * ∑ z with par r z = x, weight par t (r + 1) z := by
  rw [weight, tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · simp [desc]
  · simp only [weight, desc]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [pow_succ]; ring

theorem weight_root_le (C : ℝ) (m : ℕ) (hm : 4 * C ≤ m) (hm0 : 0 < m)
    (hC : ∀ r, (Fintype.card (Q r) : ℝ) ≤ C ^ r) (x : Q 0) :
    weight par (2 / m) 0 x ≤ 2 := by
  have hterm : ∀ k, desc par k 0 x * (2 / m : ℝ≥0∞) ^ k ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    have h1 : desc par k 0 x ≤ Fintype.card (Q k) := by
      have := sum_desc par k 0
      rw [Nat.zero_add] at this
      rw [← this]
      exact Finset.single_le_sum (f := fun x => desc par k 0 x) (fun _ _ => zero_le) (mem_univ x)
    refine (mul_le_mul_left h1 _).trans ?_
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
    have h2 : (2 / m : ℝ≥0∞) = ENNReal.ofReal (2 / m) := by
      rw [ENNReal.ofReal_div_of_pos hm']; simp
    have h3 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos two_pos]; simp
    have h4 : ((Fintype.card (Q k) : ℕ) : ℝ≥0∞) = ENNReal.ofReal (Fintype.card (Q k)) := by simp
    rw [h2, h3, h4, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hC0 : 0 ≤ C := by
      have := (Nat.cast_nonneg (α := ℝ) _).trans (hC 1); simpa using this
    calc (Fintype.card (Q k) : ℝ) * (2 / m) ^ k ≤ C ^ k * (2 / m) ^ k := by gcongr; exact hC k
      _ = (C * (2 / m)) ^ k := by rw [mul_pow]
      _ ≤ (2⁻¹) ^ k := by
        apply pow_le_pow_left₀ (by positivity)
        rw [mul_div_assoc', div_le_iff₀ hm']; linarith
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

/-- One step in the construction of the codes. -/
theorem code_step {m : ℕ} (hm0 : 0 < m) (hsurj : ∀ r, Function.Surjective (par r)) (r : ℕ)
    (φ : Str m r → Q r)
    (hφ : ∀ x, weight par (2 / m) r x ≤ Nat.card {s // φ s = x}) :
    ∃ ψ : Str m (r + 1) → Q (r + 1), (∀ s, par r (ψ s) = φ s.1) ∧
      ∀ z, weight par (2 / m) (r + 1) z ≤ Nat.card {s // ψ s = z} := by
  have hm1 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm0.ne'
  have hm2 : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  have hmul : ∀ x, 2 * ∑ z with par r z = x, weight par (2 / m) (r + 1) z
      ≤ m * Nat.card {s // φ s = x} := by
    intro x
    refine le_trans ?_ (mul_le_mul_right (hφ x) _)
    rw [weight_eq, mul_add, ← mul_assoc, ENNReal.mul_div_cancel hm1 hm2]
    exact le_add_self
  have hge : ∀ z, 1 ≤ weight par (2 / m) (r + 1) z := by
    intro z; rw [weight_eq]; exact le_self_add
  have hn : ∀ z, ∃ n : ℕ, weight par (2 / m) (r + 1) z ≤ n ∧
      (n : ℝ≥0∞) ≤ 2 * weight par (2 / m) (r + 1) z := by
    intro z
    have hfin : weight par (2 / m) (r + 1) z ≠ ⊤ := by
      intro h
      have h1 := hmul (par r z)
      have h2 : weight par (2 / m) (r + 1) z ≤
          ∑ z' with par r z' = par r z, weight par (2 / m) (r + 1) z' :=
        Finset.single_le_sum (f := fun z => weight par (2 / m) (r + 1) z) (fun _ _ => zero_le)
          (by simp)
      rw [h, top_le_iff] at h2
      rw [h2, ENNReal.mul_top two_ne_zero, top_le_iff] at h1
      exact ENNReal.mul_ne_top hm2 (ENNReal.natCast_ne_top _) h1
    have h1 := hge z
    lift weight par (2 / m) (r + 1) z to NNReal using hfin with w
    refine ⟨⌈w⌉₊, by exact_mod_cast Nat.le_ceil w, ?_⟩
    have h1' : (1 : NNReal) ≤ w := by exact_mod_cast h1
    have h2 : (⌈w⌉₊ : NNReal) ≤ 2 * w := by
      have := (Nat.ceil_lt_add_one (zero_le (a := w))).le
      refine this.trans ?_
      rw [two_mul]; gcongr
    exact_mod_cast h2
  choose n hn1 hn2 using hn
  obtain ⟨ψ, h1, h2⟩ := exists_assignment (A := Str m r × Fin m) (fun s => φ s.1) (par r)
    (hsurj r) n (by
      intro x
      have hc : Nat.card {a : Str m r × Fin m // φ a.1 = x} = m * Nat.card {s // φ s = x} := by
        have e : {a : Str m r × Fin m // φ a.1 = x} ≃ {s // φ s = x} × Fin m :=
          { toFun := fun a => (⟨a.1.1, a.2⟩, a.1.2)
            invFun := fun a => ⟨(a.1.1, a.2), a.1.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin, mul_comm]
      rw [hc]
      have h3 : ((∑ z with par r z = x, n z : ℕ) : ℝ≥0∞) ≤ ((m * Nat.card {s // φ s = x} : ℕ)) := by
        push_cast
        refine le_trans ?_ (hmul x)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun z _ => hn2 z
      exact_mod_cast h3)
  exact ⟨ψ, h1, fun z => (hn1 z).trans (by exact_mod_cast h2 z)⟩

/-- Strings over a finite alphabet code all nodes of a tree with at most `C ^ r` nodes on level
`r`, compatibly with taking parents. -/
theorem exists_codes (C : ℝ) (hC1 : 1 ≤ C) (hsurj : ∀ r, Function.Surjective (par r))
    [Nonempty (Q 0)] (hC : ∀ r, (Fintype.card (Q r) : ℝ) ≤ C ^ r) :
    ∃ φ : ∀ r, Str ⌈4 * C⌉₊ r → Q r,
      (∀ r s, par r (φ (r + 1) s) = φ r s.1) ∧ ∀ r, Function.Surjective (φ r) := by
  set m := ⌈4 * C⌉₊ with hm
  have hm0 : 0 < m := Nat.ceil_pos.2 (by linarith)
  have hsub : ∀ x y : Q 0, x = y := by
    have : Fintype.card (Q 0) ≤ 1 := by simpa using hC 0
    exact Fintype.card_le_one_iff.1 this
  have h0 : ∀ x : Q 0, weight par (2 / m) 0 x ≤
      Nat.card {s : Str m 0 // (fun _ => Classical.arbitrary (Q 0)) s = x} := by
    intro x
    refine (weight_root_le par C m (Nat.le_ceil _) hm0 hC x).trans ?_
    have e : {s : Str m 0 // (fun _ => Classical.arbitrary (Q 0)) s = x} ≃ Fin 2 :=
      { toFun := fun s => s.1, invFun := fun s => ⟨s, hsub _ _⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr e]; simp
  let Φ : ∀ r, {φ : Str m r → Q r // ∀ x, weight par (2 / m) r x ≤ Nat.card {s // φ s = x}} :=
    fun r => Nat.rec ⟨_, h0⟩ (fun r φ => ⟨(code_step par hm0 hsurj r φ.1 φ.2).choose,
      (code_step par hm0 hsurj r φ.1 φ.2).choose_spec.2⟩) r
  refine ⟨fun r => (Φ r).1, fun r s =>
    (code_step par hm0 hsurj r (Φ r).1 (Φ r).2).choose_spec.1 s, fun r x => ?_⟩
  have h1 : (1 : ℝ≥0∞) ≤ Nat.card {s // (Φ r).1 s = x} := by
    refine le_trans ?_ ((Φ r).2 x); rw [weight_eq]; exact le_self_add
  have h2 : 0 < Nat.card {s // (Φ r).1 s = x} := by exact_mod_cast h1
  obtain ⟨⟨s, hs⟩⟩ := (Nat.card_pos_iff.1 h2).1
  exact ⟨s, hs⟩

end

end SmallClassUniversal
