import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Fintype
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Generating functions of weighted types

`gf f` is the formal power series whose coefficient at `n` is the number of elements of weight `n`.
All clique generating functions of the paper are obtained from explicit bijections.
-/

namespace EdgePolytopeEhrhart

open PowerSeries

section General

variable {A B : Type*}

/-- Every weight occurs only finitely often. -/
def FinFib (f : A → ℕ) : Prop := ∀ n, Finite {x // f x = n}

/-- The weight generating function. -/
noncomputable def gf (f : A → ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (Nat.card {x // f x = n} : ℚ)

theorem coeff_gf (f : A → ℕ) (n : ℕ) : coeff n (gf f) = Nat.card {x // f x = n} := by
  simp [gf]

theorem gf_equiv (e : A ≃ B) {f : A → ℕ} {g : B → ℕ} (h : ∀ x, g (e x) = f x) : gf f = gf g := by
  ext n
  rw [coeff_gf, coeff_gf]
  congr 1
  exact Nat.card_congr (e.subtypeEquiv fun x => by rw [h])

theorem FinFib.of_inj {f : A → ℕ} {g : B → ℕ} (hg : FinFib g) (φ : A → B)
    (hφ : Function.Injective φ) (h : ∀ x, g (φ x) ≤ f x) : FinFib f := by
  intro n
  have : Finite {y // g y ≤ n} := by
    have hs : {y | g y ≤ n} = ⋃ m ∈ Set.Iic n, {y | g y = m} := by ext; simp
    have : {y | g y ≤ n}.Finite := by
      rw [hs]
      exact (Set.finite_Iic n).biUnion fun m _ => Set.finite_coe_iff.1 (hg m)
    exact this.to_subtype
  exact Finite.of_injective (fun x : {x // f x = n} => (⟨φ x.1, (h x.1).trans x.2.le⟩ : {y // g y ≤ n}))
    fun x y hxy => Subtype.ext (hφ (congrArg (fun z => z.1) hxy))

theorem FinFib.finite_le {f : A → ℕ} (hf : FinFib f) (n : ℕ) : Finite {x // f x ≤ n} := by
  have hs : {y | f y ≤ n} = ⋃ m ∈ Set.Iic n, {y | f y = m} := by ext; simp
  have : {y | f y ≤ n}.Finite := by
    rw [hs]
    exact (Set.finite_Iic n).biUnion fun m _ => Set.finite_coe_iff.1 (hf m)
  exact this.to_subtype

theorem card_split {A : Type*} [Finite A] (p : A → Prop) :
    Nat.card A = Nat.card {x // p x} + Nat.card {x // ¬ p x} := by
  classical
  rw [← Nat.card_sum]
  exact (Nat.card_congr (Equiv.sumCompl p)).symm

theorem gf_split {f : A → ℕ} (hf : FinFib f) (p : A → Prop) :
    gf f = gf (fun x : {x // p x} => f x) + gf (fun x : {x // ¬ p x} => f x) := by
  ext n
  rw [map_add, coeff_gf, coeff_gf, coeff_gf]
  have := hf n
  rw [card_split fun x : {x // f x = n} => p x.1, Nat.cast_add]
  congr 2
  · exact Nat.card_congr ⟨fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩, fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  · exact Nat.card_congr ⟨fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩, fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩,
      fun _ => rfl, fun _ => rfl⟩

theorem gf_sigma {κ : Type*} [Fintype κ] {Y : κ → Type*} (f : ∀ k, Y k → ℕ)
    (hf : ∀ k, FinFib (f k)) : gf (fun x : Σ k, Y k => f x.1 x.2) = ∑ k, gf (f k) := by
  ext n
  rw [map_sum, coeff_gf]
  simp only [coeff_gf]
  have : ∀ k, Finite {x // f k x = n} := fun k => hf k n
  rw [← Nat.cast_sum, ← Nat.card_sigma]
  congr 1
  exact Nat.card_congr
    ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- Splitting a weight into two parts. -/
def prodFiber (f : A → ℕ) (g : B → ℕ) (n : ℕ) :
    {p : A × B // f p.1 + g p.2 = n} ≃
      Σ q : Finset.antidiagonal n, {x // f x = q.1.1} × {y // g y = q.1.2} where
  toFun p := ⟨⟨(f p.1.1, g p.1.2), Finset.mem_antidiagonal.2 p.2⟩, ⟨p.1.1, rfl⟩, ⟨p.1.2, rfl⟩⟩
  invFun q := ⟨(q.2.1.1, q.2.2.1), by
    rw [q.2.1.2, q.2.2.2]; exact Finset.mem_antidiagonal.1 q.1.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨a, b⟩, h⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩
    simp only at hx hy
    subst hx hy
    rfl

theorem FinFib.prod {f : A → ℕ} {g : B → ℕ} (hf : FinFib f) (hg : FinFib g) :
    FinFib (fun p : A × B => f p.1 + g p.2) := by
  intro n
  have := fun n => hf n
  have := fun n => hg n
  exact Finite.of_equiv _ (prodFiber f g n).symm

theorem gf_prod {f : A → ℕ} {g : B → ℕ} (hf : FinFib f) (hg : FinFib g) :
    gf (fun p : A × B => f p.1 + g p.2) = gf f * gf g := by
  ext n
  have := fun n => hf n
  have := fun n => hg n
  rw [coeff_mul, coeff_gf, Nat.card_congr (prodFiber f g n), Nat.card_sigma]
  simp only [Nat.card_prod, coeff_gf]
  push_cast
  exact Finset.sum_coe_sort (Finset.antidiagonal n)
    (fun q => (Nat.card {x // f x = q.1} : ℚ) * Nat.card {y // g y = q.2})

theorem gf_pi_aux {ι : Type} [Fintype ι] : ∀ (Y : ι → Type) (f : ∀ i, Y i → ℕ),
    (∀ i, FinFib (f i)) → FinFib (fun x : ∀ i, Y i => ∑ i, f i (x i)) ∧
      gf (fun x : ∀ i, Y i => ∑ i, f i (x i)) = ∏ i, gf (f i) := by
  classical
  refine Fintype.induction_empty_option
    (P := fun (ι : Type) [Fintype ι] => ∀ (Y : ι → Type) (f : ∀ i, Y i → ℕ),
    (∀ i, FinFib (f i)) → FinFib (fun x : ∀ i, Y i => ∑ i, f i (x i)) ∧
      gf (fun x : ∀ i, Y i => ∑ i, f i (x i)) = ∏ i, gf (f i)) ?_ ?_ ?_ ι
  · intro α β _ e ih Y f hf
    let _ := Fintype.ofEquiv β e.symm
    obtain ⟨h1, h2⟩ := ih (fun i => Y (e i)) (fun i => f (e i)) (fun i => hf _)
    have hs : ∀ x : ∀ i, Y i, ∑ i, f i (x i) = ∑ i, f (e i) (x (e i)) := fun x =>
      (Fintype.sum_equiv e _ _ fun i => rfl).symm
    let φ : (∀ i, Y i) ≃ (∀ i, Y (e i)) := (Equiv.piCongrLeft Y e).symm
    have hφ : ∀ x, φ x = fun i => x (e i) := fun x => rfl
    constructor
    · refine h1.of_inj φ φ.injective fun x => ?_
      rw [hφ, hs]
    · rw [gf_equiv φ (g := fun x => ∑ i, f (e i) (x i)) (fun x => by rw [hφ, hs])]
      exact h2.trans (Fintype.prod_equiv e (fun i => gf (f (e i))) (fun i => gf (f i)) fun i => rfl)
  · intro Y f _
    constructor
    · intro n; infer_instance
    · ext n
      rw [coeff_gf]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, coeff_one]
      by_cases h : n = 0
      · subst h; simp
      · have : IsEmpty {x : ∀ i, Y i // 0 = n} := ⟨fun x => h x.2.symm⟩
        simp [h]
  · intro α _ ih Y f hf
    obtain ⟨h1, h2⟩ := ih (fun i => Y (some i)) (fun i => f (some i)) (fun i => hf _)
    have hp := (hf none).prod h1
    have hq := gf_prod (hf none) h1
    have hs : ∀ x : ∀ i, Y i, f none (Equiv.piOptionEquivProd x).1 +
      ∑ i, f (some i) ((Equiv.piOptionEquivProd x).2 i) = ∑ i, f i (x i) := fun x => by
        rw [Fintype.sum_option]; rfl
    constructor
    · exact hp.of_inj Equiv.piOptionEquivProd (Equiv.injective _) fun x => (hs x).le
    · rw [gf_equiv Equiv.piOptionEquivProd (g := fun p : Y none × ∀ i, Y (some i) =>
        f none p.1 + ∑ i, f (some i) (p.2 i)) hs, hq, h2, Fintype.prod_option]

theorem gf_shift (f : A → ℕ) (c : ℕ) : gf (fun x => f x + c) = X ^ c * gf f := by
  ext n
  rw [coeff_gf, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_gf]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by omega)
  · have : IsEmpty {x // f x + c = n} := ⟨fun x => h (by have := x.2; omega)⟩
    simp

theorem finFib_mul {k : ℕ} (hk : 0 < k) : FinFib (fun n : ℕ => k * n) := by
  intro n
  exact Finite.of_injective (fun x : {x // k * x = n} => (⟨x.1, by
    have := x.2; have := Nat.le_mul_of_pos_left x.1 hk; omega⟩ : Fin (n + 1))) fun x y h =>
      Subtype.ext (by simpa using h)

theorem gf_mul {k : ℕ} (hk : 0 < k) : gf (fun n : ℕ => k * n) * (1 - X ^ k) = 1 := by
  have h := gf_split (finFib_mul hk) (fun n => n = 0)
  have h0 : gf (fun x : {x : ℕ // x = 0} => k * x.1) = 1 := by
    ext n
    rw [coeff_gf, coeff_one]
    by_cases hn : n = 0
    · subst hn
      have : Unique {x : {x : ℕ // x = 0} // k * x.1 = 0} :=
        ⟨⟨⟨⟨0, rfl⟩, rfl⟩⟩, fun x => Subtype.ext (Subtype.ext x.1.2)⟩
      rw [Nat.card_unique]; simp
    · have : IsEmpty {x : {x : ℕ // x = 0} // k * x.1 = n} :=
        ⟨fun x => hn (by rw [← x.2, x.1.2, mul_zero])⟩
      simp [hn]
  have h1 : gf (fun x : {x : ℕ // ¬ x = 0} => k * x.1) = gf (fun n : ℕ => k * n + k) := by
    refine gf_equiv ⟨fun x => x.1 - 1, fun x => ⟨x + 1, by omega⟩, fun x => Subtype.ext ?_,
      fun x => ?_⟩ fun x => ?_
    · have := x.2; simp; omega
    · simp
    · have := x.2
      obtain ⟨m, hm⟩ : ∃ m, x.1 = m + 1 := ⟨x.1 - 1, by omega⟩
      simp [hm, mul_add]
  rw [h0, h1, gf_shift] at h
  linear_combination h

/-- Cumulative counts are obtained by multiplying by `1 / (1 - X)`. -/
theorem coeff_gf_cum {f : A → ℕ} (hf : FinFib f) (n : ℕ) :
    coeff n (gf f * gf (fun n : ℕ => 1 * n)) = Nat.card {x // f x ≤ n} := by
  rw [← gf_prod hf (finFib_mul one_pos), coeff_gf]
  congr 1
  refine Nat.card_congr ⟨fun p => ⟨p.1.1, ?_⟩, fun x => ⟨(x.1, n - f x.1), ?_⟩, ?_, ?_⟩
  · have := p.2; omega
  · have := x.2; simp; omega
  · rintro ⟨⟨x, m⟩, h⟩
    have h : f x + 1 * m = n := h
    simp; omega
  · intro x; rfl

end General

section Cliques

variable {C : Type} [Fintype C] [DecidableEq C]

omit [DecidableEq C] in
theorem vec_mul {k : ℕ} (hk : 0 < k) : FinFib (fun x : C → ℕ => ∑ i, k * x i) ∧
    gf (fun x : C → ℕ => ∑ i, k * x i) * (1 - X ^ k) ^ Fintype.card C = 1 := by
  obtain ⟨h1, h2⟩ := gf_pi_aux (fun _ : C => ℕ) (fun _ n => k * n) (fun _ => finFib_mul hk)
  refine ⟨h1, ?_⟩
  rw [h2, Finset.prod_const, Finset.card_univ, ← mul_pow, gf_mul hk, one_pow]

omit [DecidableEq C] in
theorem finFib_sum : FinFib (fun x : C → ℕ => ∑ i, x i) := by
  simpa using (vec_mul (C := C) one_pos).1

omit [DecidableEq C] in
theorem gf_sum : gf (fun x : C → ℕ => ∑ i, x i) * (1 - X) ^ Fintype.card C = 1 := by
  simpa using (vec_mul (C := C) one_pos).2

/-- Vectors with every coordinate at most half of the total. -/
abbrev Bal (C : Type) [Fintype C] : Type := {x : C → ℕ // ∀ i, 2 * x i ≤ ∑ j, x j}

/-- Vectors in which the coordinate `i` exceeds half of the total. -/
abbrev Bad (i : C) : Type := {x : C → ℕ // ∑ j, x j < 2 * x i}

theorem sum_split (i : C) (x : C → ℕ) : ∑ j, x j = x i + ∑ j : {j // j ≠ i}, x j :=
  Fintype.sum_eq_add_sum_subtype_ne x i

/-- Joining a value at `u` with a vector away from `u`. -/
def join (u : C) (a : ℕ) (y : {j // j ≠ u} → ℕ) (j : C) : ℕ :=
  if h : j = u then a else y ⟨j, h⟩

omit [Fintype C] in
@[simp] theorem join_self (u : C) (a : ℕ) (y : {j // j ≠ u} → ℕ) : join u a y u = a := by
  simp [join]

omit [Fintype C] in
theorem join_val {u : C} (a : ℕ) (y : {j // j ≠ u} → ℕ) {j : C} (h : j ≠ u) :
    join u a y j = y ⟨j, h⟩ := by
  simp [join, h]

omit [Fintype C] in
@[simp] theorem join_ne (u : C) (a : ℕ) (y : {j // j ≠ u} → ℕ) (j : {j // j ≠ u}) :
    join u a y j = y j := join_val a y j.2

theorem sum_join (u : C) (a : ℕ) (y : {j // j ≠ u} → ℕ) : ∑ j, join u a y j = a + ∑ j, y j := by
  rw [sum_split u]; simp

omit [Fintype C] in
theorem join_eta (u : C) (x : C → ℕ) : join u (x u) (fun j => x j) = x := by
  funext j
  by_cases h : j = u
  · subst h; simp
  · exact join_val _ _ h

/-- Removing the dominating coordinate. -/
def badEquiv (i : C) : Bad i ≃ ({j // j ≠ i} → ℕ) × ℕ where
  toFun x := (fun j => x.1 j, x.1 i - ∑ j : {j // j ≠ i}, x.1 j - 1)
  invFun p := ⟨join i (∑ j, p.1 j + p.2 + 1) p.1, by rw [sum_join, join_self]; omega⟩
  left_inv x := by
    apply Subtype.ext
    have h := x.2
    rw [sum_split i] at h
    simp only
    rw [show ∑ j : {j // j ≠ i}, x.1 j + (x.1 i - ∑ j : {j // j ≠ i}, x.1 j - 1) + 1 = x.1 i by
      omega]
    exact join_eta i x.1
  right_inv p := by
    refine Prod.ext (funext fun j => join_ne _ _ _ j) ?_
    simp only [join_self, join_ne]
    omega

theorem card_ne (i : C) : Fintype.card {j // j ≠ i} = Fintype.card C - 1 := by
  simp [Fintype.card_subtype_compl]

theorem Bad.spec {i : C} (x : Bad i) :
    x.1 i = ∑ j, (badEquiv i x).1 j + (badEquiv i x).2 + 1 ∧
    ∑ j, x.1 j = 2 * ∑ j, (badEquiv i x).1 j + (badEquiv i x).2 + 1 := by
  have h := x.2
  rw [sum_split i] at h ⊢
  simp only [badEquiv, Equiv.coe_fn_mk]
  constructor <;> omega

theorem gf_bad_sum (i : C) : FinFib (fun x : Bad i => ∑ j, x.1 j) ∧
    gf (fun x : Bad i => ∑ j, x.1 j) * ((1 - X ^ 2) ^ (Fintype.card C - 1) * (1 - X)) = X := by
  constructor
  · exact finFib_sum.of_inj (fun x : Bad i => x.1) Subtype.val_injective fun _ => le_rfl
  · have h2 := vec_mul (C := {j // j ≠ i}) two_pos
    have h1 := gf_mul one_pos
    rw [gf_equiv (badEquiv i) (g := fun p => (∑ j, 2 * p.1 j + 1 * p.2) + 1) (fun x => by
      rw [x.spec.2, Finset.mul_sum]; ring), gf_shift, gf_prod h2.1 (finFib_mul one_pos)]
    have h2 := h2.2
    rw [card_ne] at h2
    rw [pow_one] at h1 ⊢
    linear_combination X * h2 * (gf (fun n : ℕ => 1 * n) * (1 - X)) + X * h1

theorem gf_bad_double (i : C) : FinFib (fun x : Bad i => 2 * x.1 i) ∧
    gf (fun x : Bad i => 2 * x.1 i) * (1 - X ^ 2) ^ Fintype.card C = X ^ 2 := by
  constructor
  · exact finFib_sum.of_inj (fun x : Bad i => x.1) Subtype.val_injective fun x => x.2.le
  · have h2 := vec_mul (C := {j // j ≠ i}) two_pos
    have h1 := gf_mul two_pos
    rw [gf_equiv (badEquiv i) (g := fun p => (∑ j, 2 * p.1 j + 2 * p.2) + 2) (fun x => by
      rw [x.spec.1, ← Finset.mul_sum]; ring), gf_shift, gf_prod h2.1 (finFib_mul two_pos)]
    have h2 := h2.2
    rw [card_ne] at h2
    have hc : Fintype.card C = Fintype.card C - 1 + 1 := by
      have := Fintype.card_pos_iff.2 ⟨i⟩; omega
    rw [hc, pow_succ (1 - X ^ 2 : ℚ⟦X⟧)]
    linear_combination X ^ 2 * h2 * (gf (fun n : ℕ => 2 * n) * (1 - X ^ 2)) + X ^ 2 * h1

theorem two_le_sum {x : C → ℕ} {i j : C} (h : i ≠ j) : x i + x j ≤ ∑ k, x k := by
  rw [← Finset.sum_pair h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

omit [DecidableEq C] in
theorem finFib_bal : FinFib (fun x : Bal C => ∑ j, x.1 j) :=
  finFib_sum.of_inj (fun x : Bal C => x.1) Subtype.val_injective fun _ => le_rfl

/-- Vectors violating the balance condition have a unique dominating coordinate. -/
noncomputable def notBalEquiv :
    (Σ i : C, Bad i) ≃ {x : C → ℕ // ¬ ∀ i, 2 * x i ≤ ∑ j, x j} :=
  Equiv.ofBijective (fun p => ⟨p.2.1, fun h => absurd (h p.1) (not_le.2 p.2.2)⟩) <| by
    constructor
    · rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ h
      obtain rfl : x = y := congrArg Subtype.val h
      have : i = j := by
        by_contra hij
        have := two_le_sum (x := x) hij
        omega
      subst this; rfl
    · rintro ⟨x, hx⟩
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      exact ⟨⟨i, x, hi⟩, rfl⟩

/-- Lemma 1(2): the balanced-vector generating function. -/
theorem gf_bal : gf (fun x : Bal C => ∑ j, x.1 j) * (1 - X ^ 2) ^ Fintype.card C =
    (1 + X) ^ Fintype.card C - (Fintype.card C : ℚ⟦X⟧) * X * (1 + X) := by
  have h := gf_split (finFib_sum (C := C)) (fun x => ∀ i, 2 * x i ≤ ∑ j, x j)
  rw [← gf_equiv notBalEquiv (f := fun p : Σ i : C, Bad i => ∑ j, p.2.1 j) (fun _ => rfl),
    gf_sigma (fun i (x : Bad i) => ∑ j, x.1 j) (fun i => (gf_bad_sum i).1)] at h
  have hbad : (∑ i : C, gf (fun x : Bad i => ∑ j, x.1 j)) * (1 - X ^ 2) ^ Fintype.card C =
      (Fintype.card C : ℚ⟦X⟧) * X * (1 + X) := by
    rw [Finset.sum_mul, Finset.sum_congr rfl (g := fun _ => X * (1 + X))]
    · simp; ring
    · intro i _
      have hc : Fintype.card C = Fintype.card C - 1 + 1 := by
        have := Fintype.card_pos_iff.2 ⟨i⟩; omega
      have := (gf_bad_sum i).2
      rw [hc, pow_succ (1 - X ^ 2 : ℚ⟦X⟧)]
      linear_combination (1 + X) * this
  have ht := gf_sum (C := C)
  have hp : (1 - X ^ 2 : ℚ⟦X⟧) ^ Fintype.card C =
      (1 - X) ^ Fintype.card C * (1 + X) ^ Fintype.card C := by
    rw [← mul_pow]; ring
  change gf (fun x : C → ℕ => ∑ i, x i) = gf (fun x : Bal C => ∑ j, x.1 j) + _ at h
  linear_combination -(1 - X ^ 2) ^ Fintype.card C * h - hbad +
    gf (fun x : C → ℕ => ∑ i, x i) * hp + (1 + X) ^ Fintype.card C * ht

/-- Vectors on a hub clique satisfying the inequalities away from the hub neighbour `u`. -/
abbrev Valid (u : C) : Type := {x : C → ℕ // ∀ i, i ≠ u → 2 * x i ≤ ∑ j, x j}

/-- The largest coordinate away from `u`. -/
def offMax (u : C) (x : C → ℕ) : ℕ := (Finset.univ.erase u).sup x

/-- Coordinate sum plus the smallest admissible hub weight. -/
def loW (u : C) (x : C → ℕ) : ℕ := max (∑ j, x j) (2 * x u)

/-- Coordinate sum plus the largest admissible hub weight. -/
def hiW (u : C) (x : C → ℕ) : ℕ := ∑ j, x j + min (x u) (∑ j, x j - 2 * offMax u x)

theorem le_offMax {u i : C} (x : C → ℕ) (h : i ≠ u) : x i ≤ offMax u x :=
  Finset.le_sup (f := x) (by simp [h])

theorem offMax_le {u : C} {x : C → ℕ} {m : ℕ} (h : ∀ i, i ≠ u → x i ≤ m) : offMax u x ≤ m :=
  Finset.sup_le fun i hi => h i (by simpa using hi)

omit [DecidableEq C] in
theorem finFib_loW (u : C) : FinFib (fun x : Valid u => loW u x.1) :=
  finFib_sum.of_inj (fun x : Valid u => x.1) Subtype.val_injective fun _ => le_max_left _ _

theorem finFib_hiW (u : C) : FinFib (fun x : Valid u => hiW u x.1) :=
  finFib_sum.of_inj (fun x : Valid u => x.1) Subtype.val_injective fun _ => Nat.le_add_right _ _

/-- The numerator `Q_a`. -/
theorem gf_loW (u : C) : gf (fun x : Valid u => loW u x.1) * (1 - X ^ 2) ^ Fintype.card C =
    (1 + X) ^ Fintype.card C - (Fintype.card C : ℚ⟦X⟧) * X * (1 + X) + X ^ 2 := by
  rw [gf_split (finFib_loW u) (fun x => 2 * x.1 u ≤ ∑ j, x.1 j)]
  have e1 : gf (fun x : {x : Valid u // 2 * x.1 u ≤ ∑ j, x.1 j} => loW u x.1.1) =
      gf (fun x : Bal C => ∑ j, x.1 j) := by
    have h1 : ∀ x : {x : Valid u // 2 * x.1 u ≤ ∑ j, x.1 j}, ∀ i, 2 * x.1.1 i ≤ ∑ j, x.1.1 j := by
      intro x i
      by_cases h : i = u
      · rw [h]; exact x.2
      · exact x.1.2 i h
    exact gf_equiv ⟨fun x => ⟨x.1.1, h1 x⟩, fun x => ⟨⟨x.1, fun i _ => x.2 i⟩, x.2 u⟩,
      fun _ => rfl, fun _ => rfl⟩ fun x => (max_eq_left x.2).symm
  have e2 : gf (fun x : {x : Valid u // ¬ 2 * x.1 u ≤ ∑ j, x.1 j} => loW u x.1.1) =
      gf (fun x : Bad u => 2 * x.1 u) := by
    have h1 : ∀ x : Bad u, ∀ i, i ≠ u → 2 * x.1 i ≤ ∑ j, x.1 j := by
      intro x i hi
      have := two_le_sum (x := x.1) hi
      have := x.2
      omega
    exact gf_equiv ⟨fun x => ⟨x.1.1, not_le.1 x.2⟩, fun x => ⟨⟨x.1, h1 x⟩, not_le.2 x.2⟩,
      fun _ => rfl, fun _ => rfl⟩ fun x => (max_eq_right (not_le.1 x.2).le).symm
  rw [e1, e2, add_mul, gf_bal, (gf_bad_double u).2]

/-- The condition separating the two regimes of the upper hub weight. -/
def Light (u : C) (x : C → ℕ) : Prop := ∀ i : {i // i ≠ u}, 2 * x i ≤ ∑ j : {j // j ≠ u}, x j

theorem gf_hiW_light (u : C) :
    gf (fun x : {x : Valid u // Light u x.1} => hiW u x.1.1) =
      gf (fun p : ℕ × Bal {j // j ≠ u} => 2 * p.1 + ∑ j, p.2.1 j) := by
  have h1 : ∀ p : ℕ × Bal {j // j ≠ u}, ∀ i, i ≠ u →
      2 * join u p.1 p.2.1 i ≤ ∑ j, join u p.1 p.2.1 j := by
    intro p i hi
    have := p.2.2 ⟨i, hi⟩
    rw [sum_join, join_val _ _ hi]
    omega
  have h2 : ∀ p : ℕ × Bal {j // j ≠ u}, Light u (join u p.1 p.2.1) := by
    intro p i
    simpa using p.2.2 i
  let e : {x : Valid u // Light u x.1} ≃ ℕ × Bal {j // j ≠ u} :=
    { toFun := fun x => (x.1.1 u, ⟨fun j => x.1.1 j, x.2⟩)
      invFun := fun p => ⟨⟨join u p.1 p.2.1, h1 p⟩, h2 p⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (join_eta u _))
      right_inv := fun p => Prod.ext (join_self _ _ _)
        (Subtype.ext (funext fun j => join_ne _ _ _ j)) }
  refine gf_equiv e fun x => ?_
  · have h := x.2
    have hs := sum_split u x.1.1
    change 2 * x.1.1 u + ∑ j : {j // j ≠ u}, x.1.1 j = _
    have hm : 2 * offMax u x.1.1 ≤ ∑ j : {j // j ≠ u}, x.1.1 j := by
      have : offMax u x.1.1 ≤ (∑ j : {j // j ≠ u}, x.1.1 j) / 2 :=
        offMax_le fun i hi => by have := h ⟨i, hi⟩; simp only at this; omega
      omega
    simp only [hiW]
    rw [min_eq_left (by omega)]
    omega

/-- The heavy regime: a dominating coordinate `j`, and the excess at `u`. -/
noncomputable def heavyEquiv (u : C) : (Σ j : {j // j ≠ u}, Bad j × ℕ) ≃
    {x : Valid u // ¬ Light u x.1} :=
  Equiv.ofBijective (fun p => ⟨⟨join u (2 * p.2.1.1 p.1 - ∑ j, p.2.1.1 j + p.2.2) p.2.1.1, by
      intro i hi
      have h1 := p.2.1.2
      rw [sum_join, join_val _ _ hi]
      by_cases hj : (⟨i, hi⟩ : {j // j ≠ u}) = p.1
      · rw [hj]; omega
      · have := two_le_sum (x := p.2.1.1) hj
        omega⟩, by
      intro h
      have h1 := p.2.1.2
      have h := h p.1
      simp only [join_ne] at h
      omega⟩) <| by
    constructor
    · rintro ⟨i, ⟨x, hx⟩, a⟩ ⟨j, ⟨y, hy⟩, b⟩ h
      have h := congrArg (fun z => z.1.1) h
      simp only at h
      have hxy : x = y := by
        funext k
        have := congrFun h k.1
        simpa using this
      subst hxy
      have hij : i = j := by
        by_contra hij
        have := two_le_sum (x := x) hij
        omega
      subst hij
      have := congrFun h u
      simp at this
      subst this; rfl
    · rintro ⟨⟨x, hv⟩, hx⟩
      unfold Light at hx
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      have hs := sum_split u x
      have h1 := hv i i.2
      refine ⟨⟨i, ⟨fun j => x j, hi⟩, x u - (2 * x i - ∑ j : {j // j ≠ u}, x j)⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      simp only
      rw [show 2 * x i - ∑ j : {j // j ≠ u}, x j + (x u - (2 * x i - ∑ j : {j // j ≠ u}, x j)) =
        x u by omega]
      exact join_eta u x

theorem hiW_heavy (u : C) (p : Σ j : {j // j ≠ u}, Bad j × ℕ) :
    hiW u (heavyEquiv u p).1.1 = 2 * p.2.1.1 p.1 + 2 * p.2.2 := by
  have h1 := p.2.1.2
  set x := (heavyEquiv u p).1.1 with hx
  have hx' : x = join u (2 * p.2.1.1 p.1 - ∑ j, p.2.1.1 j + p.2.2) p.2.1.1 := rfl
  have hs : ∑ j, x j = 2 * p.2.1.1 p.1 - ∑ j, p.2.1.1 j + p.2.2 + ∑ j, p.2.1.1 j := by
    rw [hx', sum_join]
  have hu : x u = 2 * p.2.1.1 p.1 - ∑ j, p.2.1.1 j + p.2.2 := by rw [hx', join_self]
  have hm : offMax u x = p.2.1.1 p.1 := by
    apply le_antisymm
    · refine offMax_le fun i hi => ?_
      rw [hx', join_val _ _ hi]
      by_cases hj : (⟨i, hi⟩ : {j // j ≠ u}) = p.1
      · rw [hj]
      · have := two_le_sum (x := p.2.1.1) hj
        omega
    · have := le_offMax x p.1.2
      rwa [hx', join_ne] at this
  unfold hiW
  rw [hm, hs, hu, min_eq_right (by omega)]
  omega

/-- The numerator `R_a`. -/
theorem gf_hiW (u : C) : gf (fun x : Valid u => hiW u x.1) * (1 - X ^ 2) ^ Fintype.card C =
    (1 + X) ^ (Fintype.card C - 1) - ((Fintype.card C - 1 : ℕ) : ℚ⟦X⟧) * X := by
  rw [gf_split (finFib_hiW u) (fun x => Light u x.1), gf_hiW_light,
    gf_prod (finFib_mul two_pos) finFib_bal, ← gf_equiv (heavyEquiv u)
      (f := fun p => 2 * p.2.1.1 p.1 + 2 * p.2.2) (hiW_heavy u),
    gf_sigma (fun j (p : Bad j × ℕ) => 2 * p.1.1 j + 2 * p.2)
      (fun j => (gf_bad_double j).1.prod (finFib_mul two_pos))]
  have hc : Fintype.card C = Fintype.card C - 1 + 1 := by
    have := Fintype.card_pos_iff.2 ⟨u⟩; omega
  have h2 := gf_mul two_pos
  have hb := gf_bal (C := {j // j ≠ u})
  have hs : (∑ j : {j // j ≠ u}, gf (fun p : Bad j × ℕ => 2 * p.1.1 j + 2 * p.2)) *
      (1 - X ^ 2) ^ (Fintype.card C - 1) * (1 - X ^ 2) =
      ((Fintype.card C - 1 : ℕ) : ℚ⟦X⟧) * X ^ 2 := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_congr rfl (g := fun _ => X ^ 2)]
    · simp
    · intro j _
      have h3 := gf_bad_double j
      have h4 := h3.2
      rw [card_ne] at h4
      rw [gf_prod h3.1 (finFib_mul two_pos)]
      linear_combination h4 * (gf (fun n : ℕ => 2 * n) * (1 - X ^ 2)) + X ^ 2 * h2
  rw [card_ne] at hb
  rw [hc, pow_succ (1 - X ^ 2 : ℚ⟦X⟧), ← hc]
  linear_combination hs + hb * (gf (fun n : ℕ => 2 * n) * (1 - X ^ 2)) +
    ((1 + X) ^ (Fintype.card C - 1) - ((Fintype.card C - 1 : ℕ) : ℚ⟦X⟧) * X * (1 + X)) * h2

end Cliques

end EdgePolytopeEhrhart
