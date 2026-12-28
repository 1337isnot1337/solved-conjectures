import Conjectures.SubmaximalMinorsGin.TwoVariables
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Ideal.Operations

/-!
# The specialization of the diagonal products

Let `D k = x + τ k * w` with pairwise different `τ 0, …, τ m`. The products
`D 0 ⋯ D (a - 1) * Y ^ (b - a) * D (b + 1) ⋯ D m` with `a ≤ b ≤ m` generate the ideal
`(x, w, Y) ^ m`. With the two choices `Y = y` and `Y = z` and the strong Lefschetz property in two
variables we obtain the spanning statement that is used for the generic initial ideal.
-/

namespace SubmaximalMinorsGin

open Finset

variable {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R]

/-- The image of the main diagonal of the minor without row `a` and column `b`, or conversely. -/
def diagProd (m : ℕ) (D : ℕ → R) (Y : R) (a b : ℕ) : R :=
  ∏ k ∈ range m, if k < a then D k else if k < b then Y else D (k + 1)

theorem diagProd_eq {m : ℕ} (D : ℕ → R) (Y : R) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    diagProd m D Y a b =
      (∏ k ∈ range a, D k) * Y ^ (b - a) * ∏ k ∈ Ico b m, D (k + 1) := by
  rw [diagProd, ← prod_range_mul_prod_Ico _ hb, ← prod_range_mul_prod_Ico _ hab]
  congr 1
  · congr 1
    · exact prod_congr rfl fun k hk => ite_eq_left (mem_range.mp hk)
    · rw [prod_congr rfl fun k hk => ?_, prod_const, Nat.card_Ico]
      rw [mem_Ico] at hk
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · refine prod_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The products of the linear forms outside an interval span all forms of their degree. -/
theorem forms_mem_span (x w : R) {m : ℕ} {τ : ℕ → K} (hτ : Set.InjOn τ (Set.Iic m)) :
    ∀ e ≤ m, ∀ α β, α + β = e → x ^ α * w ^ β ∈ Submodule.span K
      {f : R | ∃ a b, a ≤ b ∧ b ≤ m ∧ a + (m - b) = e ∧
        f = (∏ k ∈ range a, (x + algebraMap K R (τ k) * w)) *
          ∏ k ∈ Ico b m, (x + algebraMap K R (τ (k + 1)) * w)} := by
  intro e
  induction e with
  | zero =>
    intro _ α β h
    obtain ⟨rfl, rfl⟩ : α = 0 ∧ β = 0 := by omega
    exact Submodule.subset_span ⟨0, m, by omega, le_rfl, by omega, by simp⟩
  | succ e ih =>
    intro he
    set V := Submodule.span K
      {f : R | ∃ a b, a ≤ b ∧ b ≤ m ∧ a + (m - b) = e + 1 ∧
        f = (∏ k ∈ range a, (x + algebraMap K R (τ k) * w)) *
          ∏ k ∈ Ico b m, (x + algebraMap K R (τ (k + 1)) * w)}
    have key : ∀ f ∈ Submodule.span K
        {f : R | ∃ a b, a ≤ b ∧ b ≤ m ∧ a + (m - b) = e ∧
          f = (∏ k ∈ range a, (x + algebraMap K R (τ k) * w)) *
            ∏ k ∈ Ico b m, (x + algebraMap K R (τ (k + 1)) * w)}, x * f ∈ V ∧ w * f ∈ V := by
      intro f hf
      induction hf using Submodule.span_induction with
      | zero => simp
      | add f g _ _ hf hg =>
        rw [mul_add, mul_add]
        exact ⟨V.add_mem hf.1 hg.1, V.add_mem hf.2 hg.2⟩
      | smul c f _ hf =>
        rw [mul_smul_comm, mul_smul_comm]
        exact ⟨V.smul_mem _ hf.1, V.smul_mem _ hf.2⟩
      | mem f hf =>
        obtain ⟨a, b, hab, hb, hd, rfl⟩ := hf
        have hlt : a < b := by omega
        set f := (∏ k ∈ range a, (x + algebraMap K R (τ k) * w)) *
          ∏ k ∈ Ico b m, (x + algebraMap K R (τ (k + 1)) * w)
        have h1 : (x + algebraMap K R (τ a) * w) * f ∈ V :=
          Submodule.subset_span ⟨a + 1, b, hlt, hb, by omega, by rw [prod_range_succ]; ring⟩
        have h2 : (x + algebraMap K R (τ b) * w) * f ∈ V := by
          refine Submodule.subset_span ⟨a, b - 1, by omega, by omega, by omega, ?_⟩
          have : Ico (b - 1) m = insert (b - 1) (Ico b m) := by
            ext k; simp only [mem_Ico, mem_insert]; omega
          rw [this, prod_insert (by simp; omega), Nat.sub_add_cancel (by omega)]
          ring
        have hne : τ a - τ b ≠ 0 := sub_ne_zero.mpr fun h =>
          hlt.ne (hτ (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr hb) h)
        have h3 : w * f ∈ V := by
          have h4 := V.smul_mem (τ a - τ b)⁻¹ (V.sub_mem h1 h2)
          have h5 : (x + algebraMap K R (τ a) * w) * f - (x + algebraMap K R (τ b) * w) * f =
              (τ a - τ b) • (w * f) := by
            rw [Algebra.smul_def, map_sub]; ring
          rwa [h5, smul_smul, inv_mul_cancel₀ hne, one_smul] at h4
        refine ⟨?_, h3⟩
        have h4 := V.sub_mem h1 (V.smul_mem (τ a) h3)
        have h5 : (x + algebraMap K R (τ a) * w) * f - τ a • (w * f) = x * f := by
          rw [Algebra.smul_def]; ring
        rwa [h5] at h4
    intro α β h
    rcases Nat.eq_zero_or_pos α with rfl | hα
    · have h1 := (key _ (ih (by omega) 0 e (by omega))).2
      rw [show β = e + 1 by omega]
      convert h1 using 1
      ring
    · obtain ⟨α, rfl⟩ : ∃ l, α = l + 1 := ⟨α - 1, by omega⟩
      have h1 := (key _ (ih (by omega) α β (by omega))).1
      convert h1 using 1
      ring

/-- An ideal that contains the products `diagProd m D Y a b` contains all products
`x ^ α * w ^ β * Y ^ j` of degree at least `m`. -/
theorem mem_of_diagProd_mem (x w Y : R) {m : ℕ} {τ : ℕ → K} (hτ : Set.InjOn τ (Set.Iic m))
    {Q : Ideal R}
    (hQ : ∀ a b, a ≤ b → b ≤ m → diagProd m (fun k => x + algebraMap K R (τ k) * w) Y a b ∈ Q)
    (α β j : ℕ) (h : m ≤ α + β + j) : x ^ α * w ^ β * Y ^ j ∈ Q := by
  have key : ∀ α β j, α + β + j = m → x ^ α * w ^ β * Y ^ j ∈ Q := by
    intro α β j h
    have h1 := forms_mem_span x w hτ (α + β) (by omega) α β rfl
    refine Submodule.span_induction (p := fun f _ => f * Y ^ j ∈ Q) ?_ (by simp)
      (fun f g _ _ hf hg => by rw [add_mul]; exact Q.add_mem hf hg)
      (fun c f _ hf => by rw [Algebra.smul_def, mul_assoc]; exact Q.mul_mem_left _ hf) h1
    rintro f ⟨a, b, hab, hb, hd, rfl⟩
    have h2 := hQ a b hab hb
    rw [diagProd_eq _ _ hab hb, show b - a = j by omega] at h2
    convert h2 using 1
    ring
  -- lower the exponents until the degree is `m`
  obtain ⟨α', β', j', h1, h2, h3, h4⟩ : ∃ α' β' j', α' ≤ α ∧ β' ≤ β ∧ j' ≤ j ∧
      α' + β' + j' = m :=
    ⟨min α m, min β (m - min α m), m - min α m - min β (m - min α m), by omega, by omega,
      by omega, by omega⟩
  have h5 := Q.mul_mem_left (x ^ (α - α') * w ^ (β - β') * Y ^ (j - j')) (key α' β' j' h4)
  have h6 : x ^ (α - α') * w ^ (β - β') * Y ^ (j - j') * (x ^ α' * w ^ β' * Y ^ j') =
      x ^ α * w ^ β * Y ^ j := by
    rw [← Nat.sub_add_cancel h1, ← Nat.sub_add_cancel h2, ← Nat.sub_add_cancel h3]
    simp only [Nat.add_sub_cancel, pow_add]
    ring
  rwa [h6] at h5

/-- The spanning statement: an ideal that contains the products for `Y = y` and for `Y = z` and the
power `(y + z) ^ (2 (d - c))` contains all monomials of degree `d ≥ c` in `x, w, y, z`. -/
theorem mem_of_slice [CharZero K] (x w y z : R) {c d : ℕ} {τ : ℕ → K}
    (hτ : Set.InjOn τ (Set.Iic (c + 1))) {Q : Ideal R}
    (hy : ∀ a b, a ≤ b → b ≤ c + 1 →
      diagProd (c + 1) (fun k => x + algebraMap K R (τ k) * w) y a b ∈ Q)
    (hz : ∀ a b, a ≤ b → b ≤ c + 1 →
      diagProd (c + 1) (fun k => x + algebraMap K R (τ k) * w) z a b ∈ Q)
    (hL : (y + z) ^ (2 * (d - c)) ∈ Q) (α β i j : ℕ) (h : α + β + i + j = d) :
    x ^ α * w ^ β * (y ^ i * z ^ j) ∈ Q := by
  have hy' := mem_of_diagProd_mem x w y hτ hy
  have hz' := mem_of_diagProd_mem x w z hτ hz
  by_cases ha : c + 1 ≤ α + β
  · have := hy' α β 0 (by omega)
    rw [pow_zero, mul_one] at this
    exact Q.mul_mem_right _ this
  have h1 := two_variables (K := K) y z (c - (α + β)) (i + j) i j rfl
  refine Submodule.span_induction (p := fun f _ => x ^ α * w ^ β * f ∈ Q) ?_ (by simp)
    (fun f g _ _ hf hg => by rw [mul_add]; exact Q.add_mem hf hg)
    (fun a f _ hf => by rw [smul_eq_mul, mul_left_comm]; exact Q.mul_mem_left _ hf) h1
  rintro f (rfl | rfl | rfl)
  · exact hy' _ _ _ (by omega)
  · exact hz' _ _ _ (by omega)
  · rw [show i + j - (c - (α + β)) = d - c by omega]
    exact Q.mul_mem_left _ hL

/-- The products generate the ideal `(x, w, Y) ^ m`. -/
theorem span_diagProd (x w Y : R) {m : ℕ} {τ : ℕ → K} (hτ : Set.InjOn τ (Set.Iic m)) :
    Ideal.span {f | ∃ a b, a ≤ b ∧ b ≤ m ∧
      f = diagProd m (fun k => x + algebraMap K R (τ k) * w) Y a b} =
      Ideal.span {x, w, Y} ^ m := by
  set I := Ideal.span {x, w, Y}
  have hx : x ∈ I := Ideal.subset_span (by simp)
  have hw : w ∈ I := Ideal.subset_span (by simp)
  have hY : Y ∈ I := Ideal.subset_span (by simp)
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨a, b, -, -, rfl⟩
    have h1 := Ideal.prod_mem_prod (s := range m) (I := fun _ => I)
      (x := fun k => if k < a then x + algebraMap K R (τ k) * w else if k < b then Y else
        x + algebraMap K R (τ (k + 1)) * w) fun k _ => by
      split_ifs
      · exact I.add_mem hx (I.mul_mem_left _ hw)
      · exact hY
      · exact I.add_mem hx (I.mul_mem_left _ hw)
    rwa [prod_const, card_range] at h1
  · have h1 : ∀ m, I ^ m ≤ Ideal.span {f | ∃ α β j, α + β + j = m ∧ f = x ^ α * w ^ β * Y ^ j} := by
      intro m
      induction m with
      | zero =>
        rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
        exact Ideal.subset_span ⟨0, 0, 0, rfl, by simp⟩
      | succ m ih =>
        rw [pow_succ]
        refine (Ideal.mul_mono_left ih).trans ?_
        rw [Ideal.span_mul_span, Ideal.span_le]
        rintro _ ⟨_, ⟨α, β, j, h, rfl⟩, g, hg, rfl⟩
        refine Ideal.subset_span ?_
        rcases hg with rfl | rfl | rfl
        · exact ⟨α + 1, β, j, by omega, by ring⟩
        · exact ⟨α, β + 1, j, by omega, by ring⟩
        · exact ⟨α, β, j + 1, by omega, by ring⟩
    refine (h1 m).trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨α, β, j, h, rfl⟩
    exact mem_of_diagProd_mem x w Y hτ
      (fun a b hab hb => Ideal.subset_span (Set.mem_ofPred_eq ▸ ⟨a, b, hab, hb, rfl⟩)) α β j h.ge

end SubmaximalMinorsGin
