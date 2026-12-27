import Mathlib
import Definitions.Def_Prove2MeCompoundTrace

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace U573
open MvPolynomial Finset

section stable
variable {σ : Type} [Fintype σ] [DecidableEq σ]

lemma aeval_sum {R : Type} [CommRing R] [Algebra ℝ R] (z : σ → R) (p : MvPolynomial σ ℝ) :
    aeval z p = ∑ e ∈ p.support, algebraMap ℝ R (p.coeff e) * ∏ i, z i ^ e i := by
  rw [aeval_def, eval₂_eq']

lemma aeval_re (x : σ → ℝ) (p : MvPolynomial σ ℝ) :
    aeval (fun i => (x i : ℂ)) p = ((aeval x p : ℝ) : ℂ) := by
  rw [aeval_sum, aeval_sum]; push_cast; rfl

lemma hom_sum {d : ℕ} {p : MvPolynomial σ ℝ} (h : p.IsHomogeneous d) {e : σ →₀ ℕ} (he : p.coeff e ≠ 0) :
    ∑ i, e i = d := by
  have := h he
  rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype]
  · simp
  · simp

lemma aeval_hom {R : Type} [CommRing R] [Algebra ℝ R] {d : ℕ} {p : MvPolynomial σ ℝ} (h : p.IsHomogeneous d)
    (c : R) (z : σ → R) : aeval (fun i => c * z i) p = c ^ d * aeval z p := by
  rw [aeval_sum, aeval_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have h1 := hom_sum h (MvPolynomial.mem_support_iff.mp he)
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]; ring

/-- nonnegative coefficients -/
def NN (p : MvPolynomial σ ℝ) : Prop := ∀ e, 0 ≤ p.coeff e

lemma NN.mul {p q : MvPolynomial σ ℝ} (hp : NN p) (hq : NN q) : NN (p * q) := by
  intro e
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

lemma NN.sum {ι : Type} {s : Finset ι} {f : ι → MvPolynomial σ ℝ} (h : ∀ i ∈ s, NN (f i)) :
    NN (∑ i ∈ s, f i) := by
  intro e
  rw [coeff_sum]
  exact Finset.sum_nonneg fun x hx => h x hx e

lemma NN.C {c : ℝ} (hc : 0 ≤ c) : NN (C c : MvPolynomial σ ℝ) := by
  intro e
  rw [coeff_C]; split_ifs <;> simp [hc]

lemma NN.X (i : σ) : NN (X i : MvPolynomial σ ℝ) := by
  intro e
  rw [coeff_X]; split_ifs <;> simp

lemma NN.pow {p : MvPolynomial σ ℝ} (hp : NN p) (n : ℕ) : NN (p ^ n) := by
  induction n with
  | zero => rw [pow_zero, ← C_1]; exact NN.C zero_le_one
  | succ n ih => rw [pow_succ]; exact ih.mul hp

lemma NN.prod {ι : Type} {s : Finset ι} {f : ι → MvPolynomial σ ℝ} (h : ∀ i ∈ s, NN (f i)) :
    NN (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, ← C_1]; exact NN.C zero_le_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma NN.eval_nonneg {p : MvPolynomial σ ℝ} (hp : NN p) {x : σ → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ aeval x p := by
  rw [aeval_sum]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (hp e) (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _)

lemma NN.eval_mono {p : MvPolynomial σ ℝ} (hp : NN p) {x y : σ → ℝ} (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i) :
    aeval x p ≤ aeval y p := by
  rw [aeval_sum, aeval_sum]
  refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hp e)
  exact Finset.prod_le_prod (fun i _ => pow_nonneg (hx i) _) fun i _ => pow_le_pow_left₀ (hx i) (h i) _

lemma NN.eval_pos {p : MvPolynomial σ ℝ} (hp : NN p) (h0 : p ≠ 0) {x : σ → ℝ} (hx : ∀ i, 0 < x i) :
    0 < aeval x p := by
  rw [aeval_sum]
  refine Finset.sum_pos (fun e he => ?_) (by simpa [Finset.nonempty_iff_ne_empty] using h0)
  exact mul_pos (lt_of_le_of_ne (hp e) (Ne.symm (MvPolynomial.mem_support_iff.mp he)))
    (Finset.prod_pos fun i _ => pow_pos (hx i) _)

lemma NN.pderiv {p : MvPolynomial σ ℝ} (hp : NN p) (v : σ) : NN (pderiv v p) := by
  intro e
  rw [coeff_pderiv]
  exact mul_nonneg (hp _) (by positivity)

/-- the class: homogeneous, nonnegative coefficients, stable in the closed form -/
structure K (d : ℕ) (p : MvPolynomial σ ℝ) : Prop where
  hom : p.IsHomogeneous d
  nn : NN p
  st : ∀ z : σ → ℂ, (∀ i, 0 ≤ (z i).re) → aeval (fun i => (z i).re) p ≤ ‖aeval z p‖

lemma K.mul {d e : ℕ} {p q : MvPolynomial σ ℝ} (hp : K d p) (hq : K e q) : K (d + e) (p * q) where
  hom := hp.hom.mul hq.hom
  nn := hp.nn.mul hq.nn
  st z hz := by
    rw [map_mul, map_mul, norm_mul]
    exact mul_le_mul (hp.st z hz) (hq.st z hz) (hq.nn.eval_nonneg hz) (norm_nonneg _)

lemma K.one : K 0 (1 : MvPolynomial σ ℝ) where
  hom := isHomogeneous_one _ _
  nn := by rw [← C_1]; exact NN.C zero_le_one
  st z hz := by simp

/-- nonnegative linear forms -/
def LF (q : MvPolynomial σ ℝ) : Prop := ∃ a : σ → ℝ, (∀ j, 0 ≤ a j) ∧ q = ∑ j, C (a j) * X j

lemma LF.X (v : σ) : LF (X v : MvPolynomial σ ℝ) := by
  refine ⟨fun j => if j = v then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma LF.zero : LF (0 : MvPolynomial σ ℝ) := ⟨fun _ => 0, fun _ => le_rfl, by simp⟩

lemma LF.add {p q : MvPolynomial σ ℝ} (hp : LF p) (hq : LF q) : LF (p + q) := by
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  exact ⟨fun j => a j + b j, fun j => add_nonneg (ha j) (hb j), by simp [add_mul, Finset.sum_add_distrib]⟩

lemma LF.smul {p : MvPolynomial σ ℝ} (hp : LF p) {c : ℝ} (hc : 0 ≤ c) : LF (C c * p) := by
  obtain ⟨a, ha, rfl⟩ := hp
  exact ⟨fun j => c * a j, fun j => mul_nonneg hc (ha j), by simp [Finset.mul_sum, mul_assoc]⟩

lemma LF.sum {ι : Type} {s : Finset ι} {f : ι → MvPolynomial σ ℝ} (h : ∀ i ∈ s, LF (f i)) :
    LF (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LF.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma LF.nn {p : MvPolynomial σ ℝ} (hp : LF p) : NN p := by
  obtain ⟨a, ha, rfl⟩ := hp
  exact NN.sum fun j _ => (NN.C (ha j)).mul (NN.X j)

lemma LF.hom {p : MvPolynomial σ ℝ} (hp : LF p) : p.IsHomogeneous 1 := by
  obtain ⟨a, ha, rfl⟩ := hp
  exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _

lemma LF.re {p : MvPolynomial σ ℝ} (hp : LF p) (z : σ → ℂ) :
    (aeval z p).re = aeval (fun i => (z i).re) p := by
  obtain ⟨a, ha, rfl⟩ := hp
  simp [map_sum]

lemma LF.K {p : MvPolynomial σ ℝ} (hp : LF p) : K 1 p where
  hom := hp.hom
  nn := hp.nn
  st z hz := by rw [← hp.re]; exact Complex.re_le_norm _

lemma K.prod {ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℝ} (h : ∀ i ∈ s, LF (f i)) :
    K s.card (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using K.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (h a (Finset.mem_insert_self a s)).K.mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma aeval_aeval' {τ : Type} {R : Type} [CommRing R] [Algebra ℝ R] (L : σ → MvPolynomial τ ℝ) (z : τ → R)
    (p : MvPolynomial σ ℝ) : aeval z (aeval L p) = aeval (fun i => aeval z (L i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]

lemma K.bind {τ : Type} [Fintype τ] [DecidableEq τ] {d : ℕ} {p : MvPolynomial σ ℝ} (hp : K d p)
    {L : σ → MvPolynomial τ ℝ} (hL : ∀ i, LF (L i)) : K d (aeval L p) where
  hom := by simpa using hp.hom.aeval L fun i => (hL i).hom
  nn := by
    rw [aeval_sum]
    exact NN.sum fun e _ => (NN.C (hp.nn e)).mul (NN.prod fun i _ => (hL i).nn.pow _)
  st z hz := by
    rw [aeval_aeval', aeval_aeval']
    have h := hp.st (fun i => aeval z (L i)) fun i => by
      rw [(hL i).re]; exact (hL i).nn.eval_nonneg hz
    simpa only [(hL _).re] using h

/-- restriction to a line -/
noncomputable def lin {R : Type} [CommRing R] [Algebra ℝ R] (z w : σ → R) (p : MvPolynomial σ ℝ) : Polynomial R :=
  aeval (fun i => Polynomial.C (z i) + Polynomial.C (w i) * Polynomial.X) p

lemma eval_lin {R : Type} [CommRing R] [Algebra ℝ R] (z w : σ → R) (p : MvPolynomial σ ℝ) (s : R) :
    (lin z w p).eval s = aeval (fun i => z i + w i * s) p := by
  unfold lin
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma eval_lin_zero {R : Type} [CommRing R] [Algebra ℝ R] (z w : σ → R) (p : MvPolynomial σ ℝ) :
    (lin z w p).eval 0 = aeval z p := by
  rw [eval_lin]; simp

lemma derivative_lin {R : Type} [CommRing R] [Algebra ℝ R] (z : σ → R) (v : σ) (p : MvPolynomial σ ℝ) :
    Polynomial.derivative (lin z (Pi.single v 1) p) = lin z (Pi.single v 1) (pderiv v p) := by
  unfold lin
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, pderiv_mul, map_add, map_mul, map_mul, pderiv_X, aeval_X]
    by_cases h : i = v
    · subst h; simp
    · simp [Pi.single_apply, h]

lemma natDegree_lin {R : Type} [CommRing R] [Algebra ℝ R] (z w : σ → R) {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : p.IsHomogeneous d) : (lin z w p).natDegree ≤ d := by
  unfold lin
  rw [aeval_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_
  rw [Polynomial.algebraMap_apply]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  rw [← hom_sum hp (MvPolynomial.mem_support_iff.mp he)]
  refine Finset.sum_le_sum fun i _ => (Polynomial.natDegree_pow_le).trans ?_
  have : (Polynomial.C (z i) + Polynomial.C (w i) * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]; exact Polynomial.natDegree_linear_le
  calc e i * _ ≤ e i * 1 := Nat.mul_le_mul_left _ this
    _ = e i := mul_one _

end stable

section fac

lemma prodlin (m : Multiset ℂ) :
    ((m.map fun a => 1 + Polynomial.C a * Polynomial.X).prod).eval 0 = 1 ∧
    (Polynomial.derivative (m.map fun a => 1 + Polynomial.C a * Polynomial.X).prod).eval 0 = m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Polynomial.derivative_mul]
    constructor
    · simp [ih.1]
    · simp [ih.1, ih.2]

lemma prodroot (m : Multiset ℂ) (h : ∀ r ∈ m, r ≠ 0) :
    ∃ c : ℂ, (m.map fun r => Polynomial.X - Polynomial.C r).prod =
      Polynomial.C c * ((m.map fun r => -r⁻¹).map fun a => 1 + Polynomial.C a * Polynomial.X).prod := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | cons r m ih =>
    obtain ⟨c, hc⟩ := ih fun s hs => h s (Multiset.mem_cons_of_mem hs)
    have hr : r ≠ 0 := h r (Multiset.mem_cons_self r m)
    refine ⟨-r * c, ?_⟩
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [hc]
    have : (Polynomial.X - Polynomial.C r : Polynomial ℂ) =
        Polynomial.C (-r) * (1 + Polynomial.C (-r⁻¹) * Polynomial.X) := by
      rw [mul_add, mul_one, ← mul_assoc, ← Polynomial.C_mul, neg_mul_neg, mul_inv_cancel₀ hr]
      simp; ring
    rw [this, Polynomial.C_mul]; ring

lemma fac (f : Polynomial ℂ) (h0 : f.eval 0 ≠ 0) : ∃ a : Multiset ℂ, Multiset.card a = f.natDegree ∧
    (∀ s, f.eval s = f.eval 0 * (a.map fun b => 1 + b * s).prod) ∧
    (Polynomial.derivative f).eval 0 = f.eval 0 * a.sum ∧ ∀ b ∈ a, b ≠ 0 ∧ f.eval (-b⁻¹) = 0 := by
  have hf : f ≠ 0 := by rintro rfl; simp at h0
  have hs := IsAlgClosed.splits f
  have hr : ∀ r ∈ f.roots, r ≠ 0 := by
    rintro r hr rfl
    exact h0 ((Polynomial.mem_roots hf).mp hr)
  obtain ⟨c, hc⟩ := prodroot f.roots hr
  have e1 := hs.eq_prod_roots
  rw [hc, ← mul_assoc, ← Polynomial.C_mul] at e1
  set a := f.roots.map fun r => -r⁻¹ with ha
  have e0 : f.eval 0 = f.leadingCoeff * c := by
    conv_lhs => rw [e1]
    rw [Polynomial.eval_mul, (prodlin a).1]; simp
  rw [← e0] at e1
  refine ⟨a, by rw [ha, Multiset.card_map, hs.natDegree_eq_card_roots], fun s => ?_, ?_, fun b hb => ?_⟩
  · conv_lhs => rw [e1]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    simp [Function.comp_def]
  · conv_lhs => rw [e1]
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, (prodlin a).2, Polynomial.eval_C]
  · rw [ha, Multiset.mem_map] at hb
    obtain ⟨r, hr1, rfl⟩ := hb
    refine ⟨neg_ne_zero.mpr (inv_ne_zero (hr r hr1)), ?_⟩
    have : -(-r⁻¹)⁻¹ = r := by rw [inv_neg, inv_inv, neg_neg]
    rw [this]; exact (Polynomial.mem_roots hf).mp hr1

lemma amgm (a : Multiset ℝ) (ha : ∀ b ∈ a, 0 ≤ b) {i : ℕ} (hi : 0 < i) (hc : Multiset.card a ≤ i) {s : ℝ} (hs : 0 ≤ s) :
    (a.map fun b => 1 + b * s).prod ≤ (1 + s * a.sum / i) ^ i := by
  have hsum : 0 ≤ a.sum := Multiset.sum_nonneg ha
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  obtain ⟨y, hy⟩ : ∃ y, y = s * a.sum / i := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have h1y : 0 < 1 + y := by linarith
  have key : ∀ m : Multiset ℝ, (∀ b ∈ m, 0 ≤ b) →
      (m.map fun b => 1 + b * s).prod ≤ (1 + y) ^ (Multiset.card m) * Real.exp ((s * m.sum - Multiset.card m * y) / (1 + y)) ∧
      0 ≤ (m.map fun b => 1 + b * s).prod := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; simp
    | cons b m ih =>
      intro hm
      obtain ⟨h1, h2⟩ := ih fun c hc => hm c (Multiset.mem_cons_of_mem hc)
      have hb : 0 ≤ b := hm b (Multiset.mem_cons_self b m)
      have hb2 : 0 ≤ 1 + b * s := by positivity
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.sum_cons]
      refine ⟨?_, mul_nonneg hb2 h2⟩
      have h3 : 1 + b * s ≤ (1 + y) * Real.exp ((b * s - y) / (1 + y)) := by
        have := Real.add_one_le_exp ((b * s - y) / (1 + y))
        calc 1 + b * s = (1 + y) * ((b * s - y) / (1 + y) + 1) := by field_simp; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left this h1y.le
      calc _ ≤ ((1 + y) * Real.exp ((b * s - y) / (1 + y))) * _ := mul_le_mul h3 h1 h2 (by positivity)
        _ = _ := by
          have : (s * (b + m.sum) - ((Multiset.card m + 1 : ℕ) : ℝ) * y) / (1 + y) =
            (b * s - y) / (1 + y) + (s * m.sum - Multiset.card m * y) / (1 + y) := by push_cast; ring
          rw [this, Real.exp_add]; ring
  refine (key a ha).1.trans ?_
  rw [← hy]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hc
  have e : s * a.sum - Multiset.card a * y = k * y := by
    have : s * a.sum = i * y := by rw [hy]; field_simp
    rw [this, hk]; push_cast; ring
  have h4 : Real.exp (y / (1 + y)) ≤ 1 + y := by
    have h5 := Real.add_one_le_exp (-(y / (1 + y)))
    have h6 : -(y / (1 + y)) + 1 = (1 + y)⁻¹ := by field_simp; ring
    rw [h6, Real.exp_neg] at h5
    exact (inv_le_inv₀ h1y (Real.exp_pos _)).mp h5
  rw [e, mul_div_assoc, Real.exp_nat_mul]
  conv_rhs => rw [hk, pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le h4 k) (by positivity)

lemma num {A B k : ℝ} {d : ℕ} (hA : 0 < A) (hB : 0 ≤ B) (hk : 0 < k)
    (h : ∀ s : ℝ, 0 < s → k * s ≤ A * (1 + s * (B / A) / (d + 1 : ℕ)) ^ (d + 1)) :
    k * ((d : ℝ) / (d + 1 : ℕ)) ^ d ≤ B := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · by_contra hc
    simp only [pow_zero, mul_one, not_le] at hc
    have hs : 0 < A / (k - B) + 1 := by have := sub_pos.mpr hc; positivity
    have := h _ hs
    have hne : k - B ≠ 0 := (sub_pos.mpr hc).ne'
    have e : A * (1 + (A / (k - B) + 1) * (B / A) / ((0 + 1 : ℕ) : ℝ)) ^ (0 + 1) = A + (A / (k - B) + 1) * B := by
      push_cast; field_simp
    rw [e] at this
    have e2 : (k - B) * (A / (k - B) + 1) = A + (k - B) := by field_simp
    nlinarith
  · have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rcases hB.eq_or_lt with rfl | hB
    · exfalso
      have := h (A / k + 1) (by positivity)
      have e : k * (A / k + 1) = A + k := by field_simp
      rw [e] at this
      simp at this
      linarith
    · have := h ((d + 1 : ℕ) * A / (d * B)) (by positivity)
      have e : 1 + ((d + 1 : ℕ) * A / (d * B)) * (B / A) / ((d + 1 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) / d := by
        push_cast; field_simp
      rw [e] at this
      have h2 : k ≤ B * (((d + 1 : ℕ) : ℝ) / d) ^ d := by
        have h3 : k * ((d + 1 : ℕ) * A / (d * B)) = (k / B) * (A * (((d + 1 : ℕ) : ℝ) / d)) := by field_simp
        rw [h3, pow_succ] at this
        have h4 : A * ((((d + 1 : ℕ) : ℝ) / d) ^ d * (((d + 1 : ℕ) : ℝ) / d)) =
          (((d + 1 : ℕ) : ℝ) / d) ^ d * (A * (((d + 1 : ℕ) : ℝ) / d)) := by ring
        rw [h4] at this
        have h5 := le_of_mul_le_mul_right this (by positivity)
        rw [div_le_iff₀ hB] at h5
        linarith
      calc k * ((d : ℝ) / (d + 1 : ℕ)) ^ d ≤ B * (((d + 1 : ℕ) : ℝ) / d) ^ d * ((d : ℝ) / (d + 1 : ℕ)) ^ d :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = B := by
          rw [mul_assoc, ← mul_pow]
          have : ((d + 1 : ℕ) : ℝ) / d * ((d : ℝ) / (d + 1 : ℕ)) = 1 := by push_cast; field_simp
          rw [this, one_pow, mul_one]

end fac

section closure
variable {σ : Type} [Fintype σ] [DecidableEq σ]

lemma growth {p : MvPolynomial σ ℝ} (hp : NN p) (v : σ) {x : σ → ℝ} (hx : ∀ i, 0 ≤ x i) {s : ℝ} (hs : 0 ≤ s) :
    aeval x p + s * aeval x (pderiv v p) ≤ aeval (fun i => x i + (Pi.single v 1 : σ → ℝ) i * s) p := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  obtain ⟨c, hc, h⟩ := exists_deriv_eq_slope (fun t => (lin x (Pi.single v 1) p).eval t) hs
    (Polynomial.continuous _).continuousOn (Polynomial.differentiable _).differentiableOn
  rw [Polynomial.deriv, derivative_lin, eval_lin, eval_lin, eval_lin_zero, sub_zero, eq_div_iff hs.ne'] at h
  have h1 : aeval x (pderiv v p) ≤ aeval (fun i => x i + (Pi.single v 1 : σ → ℝ) i * c) (pderiv v p) := by
    refine (hp.pderiv v).eval_mono hx fun i => ?_
    have : 0 ≤ (Pi.single v 1 : σ → ℝ) i := by rw [Pi.single_apply]; split_ifs <;> norm_num
    nlinarith [hc.1]
  nlinarith

lemma single_re (v i : σ) : ((Pi.single v 1 : σ → ℂ) i) = (((Pi.single v 1 : σ → ℝ) i : ℝ) : ℂ) := by
  rw [Pi.single_apply, Pi.single_apply]; split_ifs <;> simp

lemma single_nn (v i : σ) : 0 ≤ (Pi.single v 1 : σ → ℝ) i := by
  rw [Pi.single_apply]; split_ifs <;> norm_num

lemma stepA {d : ℕ} {p : MvPolynomial σ ℝ} (hp : K d p) (v : σ) (z : σ → ℂ) (hz : ∀ i, 0 < (z i).re)
    (hq : 0 < aeval (fun i => (z i).re) (pderiv v p)) : aeval z (pderiv v p) ≠ 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hq
  have nz : ∀ w : σ → ℂ, (∀ i, 0 < (w i).re) → aeval w p ≠ 0 := fun w hw h => by
    have h1 := hp.st w fun i => (hw i).le
    rw [h, norm_zero] at h1
    exact absurd (hp.nn.eval_pos hp0 hw) (not_lt.mpr h1)
  have h0 : (lin z (Pi.single v 1) p).eval 0 ≠ 0 := by rw [eval_lin_zero]; exact nz z hz
  obtain ⟨a, -, h2, h3, h4⟩ := fac _ h0
  rw [derivative_lin, eval_lin_zero] at h3
  rw [h3]
  refine mul_ne_zero h0 ?_
  have hre : ∀ b ∈ a, 0 < b.re := by
    intro b hb
    obtain ⟨hb0, hb1⟩ := h4 b hb
    by_contra hc
    rw [eval_lin] at hb1
    refine nz _ (fun i => ?_) hb1
    have e1 : (b⁻¹).re ≤ 0 := by
      rw [Complex.inv_re]; exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) (Complex.normSq_nonneg b)
    rw [single_re, Complex.add_re, Complex.re_ofReal_mul, Complex.neg_re]
    have := single_nn v i
    nlinarith [hz i, mul_nonneg this (neg_nonneg.mpr e1)]
  rcases Multiset.empty_or_exists_mem a with rfl | ⟨b, hb⟩
  · exfalso
    set M := ‖(lin z (Pi.single v 1) p).eval 0‖
    have key : ∀ s : ℝ, 0 ≤ s → s * aeval (fun i => (z i).re) (pderiv v p) ≤ M := by
      intro s hs
      have e1 := h2 s
      rw [eval_lin] at e1
      have e2 := hp.st (fun i => z i + (Pi.single v 1 : σ → ℂ) i * s) fun i => by
        rw [single_re, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
        nlinarith [hz i, mul_nonneg (single_nn v i) hs]
      rw [e1] at e2
      have e3 := growth hp.nn v (fun i => (hz i).le) hs
      have e4 := hp.nn.eval_nonneg fun i => (hz i).le
      have e5 : (fun i => (z i + (Pi.single v 1 : σ → ℂ) i * s).re) =
          fun i => (z i).re + (Pi.single v 1 : σ → ℝ) i * s := by
        funext i
        rw [single_re, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
      rw [e5] at e2
      simp only [Multiset.map_zero, Multiset.prod_zero, mul_one] at e2
      linarith
    have := key ((M + 1) / aeval (fun i => (z i).re) (pderiv v p)) (div_nonneg (by positivity) hq.le)
    rw [div_mul_cancel₀ _ hq.ne'] at this
    linarith
  · intro hs
    have h5 : a.sum.re = (a.map Complex.re).sum := by
      have := map_multiset_sum Complex.reAddGroupHom a
      simpa using this
    have h6 : 0 < (a.map Complex.re).sum := by
      obtain ⟨m, rfl⟩ := Multiset.exists_cons_of_mem hb
      rw [Multiset.map_cons, Multiset.sum_cons]
      refine add_pos_of_pos_of_nonneg (hre b hb) (Multiset.sum_nonneg fun x hx => ?_)
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hx
      exact (hre c (Multiset.mem_cons_of_mem hc)).le
    rw [← h5, hs] at h6
    simp at h6

lemma norm_prod_ge (a : Multiset ℂ) (h : ∀ b ∈ a, 1 ≤ ‖b‖) : 1 ≤ ‖a.prod‖ := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons b m ih =>
    rw [Multiset.prod_cons, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (h b (Multiset.mem_cons_self b m)) (ih fun c hc => h c (Multiset.mem_cons_of_mem hc))

lemma stepB {d : ℕ} {q : MvPolynomial σ ℝ} (hom : q.IsHomogeneous d)
    (H : ∀ z : σ → ℂ, (∀ i, 0 < (z i).re) → 0 < aeval (fun i => (z i).re) q → aeval z q ≠ 0)
    (z : σ → ℂ) (hz : ∀ i, 0 < (z i).re) (hq : 0 < aeval (fun i => (z i).re) q) :
    aeval (fun i => (z i).re) q ≤ ‖aeval z q‖ := by
  set x : σ → ℝ := fun i => (z i).re with hx
  have H2 : ∀ (w : ℂ) (y : σ → ℝ), 0 < w.re → aeval (fun i => w * (x i : ℂ) + (y i : ℂ) * Complex.I) q ≠ 0 := by
    intro w y hw
    have e : (fun i => (w * (x i : ℂ) + (y i : ℂ) * Complex.I).re) = fun i => w.re * x i := by
      funext i; simp
    refine H _ (fun i => ?_) ?_
    · exact (mul_pos hw (hz i)).trans_eq (congrFun e i).symm
    · rw [e, aeval_hom hom]; exact mul_pos (pow_pos hw d) hq
  set w : σ → ℂ := fun i => ((z i).im : ℂ) * Complex.I with hw
  have hzw : z = fun i => (x i : ℂ) + w i * 1 := by
    funext i; rw [hw, hx, mul_one]; exact (Complex.re_add_im (z i)).symm
  have e0 : (lin (fun i => (x i : ℂ)) w q).eval 0 = ((aeval x q : ℝ) : ℂ) := by
    rw [eval_lin_zero, aeval_re]
  have h0 : (lin (fun i => (x i : ℂ)) w q).eval 0 ≠ 0 := by
    rw [e0]; exact_mod_cast hq.ne'
  obtain ⟨a, -, h2, -, h4⟩ := fac _ h0
  have h5 := h2 1
  rw [eval_lin, ← hzw, e0] at h5
  rw [h5, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le]
  refine le_mul_of_one_le_right hq.le (norm_prod_ge _ fun c hc => ?_)
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hc
  obtain ⟨hb0, hb1⟩ := h4 b hb
  rw [eval_lin] at hb1
  have hre : b.re = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hn | hn
    · have e : (fun i => (x i : ℂ) + w i * -b⁻¹) =
          fun i => (-b⁻¹) * ((-b) * (x i : ℂ) + ((z i).im : ℂ) * Complex.I) := by
        funext i
        change (x i : ℂ) + ((z i).im : ℂ) * Complex.I * -b⁻¹ = _
        linear_combination (-(x i : ℂ)) * inv_mul_cancel₀ hb0
      rw [e, aeval_hom hom] at hb1
      refine absurd hb1 (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hb0))) (H2 (-b) _ ?_))
      simpa using hn
    · have e : (fun i => (x i : ℂ) + w i * -b⁻¹) =
          fun i => (b⁻¹) * (b * (x i : ℂ) + ((-(z i).im : ℝ) : ℂ) * Complex.I) := by
        funext i
        change (x i : ℂ) + ((z i).im : ℂ) * Complex.I * -b⁻¹ = _
        push_cast
        linear_combination (-(x i : ℂ)) * inv_mul_cancel₀ hb0
      rw [e, aeval_hom hom] at hb1
      exact absurd hb1 (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb0)) (H2 b _ hn))
  calc (1 : ℝ) = (1 + b * 1).re := by simp [hre]
    _ ≤ _ := Complex.re_le_norm _

lemma K.pderiv {d : ℕ} {p : MvPolynomial σ ℝ} (hp : K (d + 1) p) (v : σ) : K d (pderiv v p) where
  hom := by simpa using hp.hom.pderiv (i := v)
  nn := hp.nn.pderiv v
  st z hz := by
    have hom : (MvPolynomial.pderiv v p).IsHomogeneous d := by simpa using hp.hom.pderiv (i := v)
    have key : ∀ e : ℝ, 0 < e → aeval (fun i => (z i).re + 1 * e) (MvPolynomial.pderiv v p) ≤
        ‖aeval (fun i => z i + 1 * (e : ℂ)) (MvPolynomial.pderiv v p)‖ := by
      intro e he
      have e1 : (fun i => (z i + 1 * (e : ℂ)).re) = fun i => (z i).re + 1 * e := by funext i; simp
      have h1 : ∀ i, 0 < (z i + 1 * (e : ℂ)).re := fun i =>
        (show 0 < (z i).re + 1 * e by linarith [hz i]).trans_eq (congrFun e1 i).symm
      have h2 : 0 ≤ aeval (fun i => (z i).re + 1 * e) (MvPolynomial.pderiv v p) :=
        (hp.nn.pderiv v).eval_nonneg fun i => by linarith [hz i]
      rcases h2.eq_or_lt with h2 | h2
      · rw [← h2]; exact norm_nonneg _
      · have := stepB hom (fun w hw hq => stepA hp v w hw hq) _ h1 (by rw [e1]; exact h2)
        rwa [e1] at this
    have c1 : Filter.Tendsto (fun e : ℝ => aeval (fun i => (z i).re + 1 * e) (MvPolynomial.pderiv v p))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (aeval (fun i => (z i).re) (MvPolynomial.pderiv v p))) := by
      have := (lin (fun i => (z i).re) (fun _ => 1) (MvPolynomial.pderiv v p)).continuous.tendsto 0
      rw [eval_lin_zero] at this
      refine (this.mono_left nhdsWithin_le_nhds).congr fun e => ?_
      rw [eval_lin]
    have c2 : Filter.Tendsto (fun e : ℝ => ‖aeval (fun i => z i + 1 * (e : ℂ)) (MvPolynomial.pderiv v p)‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖aeval z (MvPolynomial.pderiv v p)‖) := by
      have h3 : Continuous fun e : ℝ => ‖(lin z (fun _ => 1) (MvPolynomial.pderiv v p)).eval (e : ℂ)‖ :=
        ((lin z (fun _ => 1) (MvPolynomial.pderiv v p)).continuous.comp Complex.continuous_ofReal).norm
      have := h3.tendsto 0
      simp only [Complex.ofReal_zero] at this
      rw [eval_lin_zero] at this
      refine (this.mono_left nhdsWithin_le_nhds).congr fun e => ?_
      rw [eval_lin]
    refine le_of_tendsto_of_tendsto c1 c2 ?_
    filter_upwards [self_mem_nhdsWithin] with e he using key e he

/-- one variable is set to zero -/
noncomputable def Z (v : σ) : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ := aeval fun i => if i = v then 0 else X i

lemma K.Z {d : ℕ} {p : MvPolynomial σ ℝ} (hp : K d p) (v : σ) : K d (Z v p) :=
  hp.bind fun i => by split_ifs; exacts [LF.zero, LF.X i]

lemma coeff_Z (v : σ) (p : MvPolynomial σ ℝ) (e : σ →₀ ℕ) (he : e v = 0) : (Z v p).coeff e = p.coeff e := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq]
  | monomial u a =>
    unfold U573.Z
    rw [aeval_monomial]
    by_cases hu : u v = 0
    · have : (u.prod fun i k => (if i = v then (0 : MvPolynomial σ ℝ) else X i) ^ k) = u.prod fun i k => X i ^ k := by
        refine Finsupp.prod_congr fun i hi => ?_
        rw [if_neg]; rintro rfl; exact (Finsupp.mem_support_iff.mp hi) hu
      rw [this, MvPolynomial.algebraMap_eq, ← monomial_eq]
    · have : (u.prod fun i k => (if i = v then (0 : MvPolynomial σ ℝ) else X i) ^ k) = 0 := by
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hu) ?_
        simp [hu]
      rw [this, mul_zero, coeff_zero, coeff_monomial, if_neg]
      rintro rfl; exact hu he

lemma eval_Z {R : Type} [CommRing R] [Algebra ℝ R] (v : σ) (p : MvPolynomial σ ℝ) (z : σ → R) :
    aeval z (Z v p) = aeval (fun i => if i = v then 0 else z i) p := by
  unfold U573.Z
  rw [aeval_aeval']
  congr 2
  funext i; split_ifs <;> simp

lemma gstep {d : ℕ} {p : MvPolynomial σ ℝ} (hp : K (d + 1) p) (v : σ) {x : σ → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h0 : 0 < aeval x p) {s : ℝ} (hs : 0 ≤ s) :
    aeval (fun i => x i + (Pi.single v 1 : σ → ℝ) i * s) p ≤
      aeval x p * (1 + s * (aeval x (MvPolynomial.pderiv v p) / aeval x p) / (d + 1 : ℕ)) ^ (d + 1) := by
  set f := lin (fun i => (x i : ℂ)) (Pi.single v 1) p with hf
  have e0 : f.eval 0 = ((aeval x p : ℝ) : ℂ) := by rw [hf, eval_lin_zero, aeval_re]
  have h00 : f.eval 0 ≠ 0 := by rw [e0]; exact_mod_cast h0.ne'
  obtain ⟨a, h1, h2, h3, h4⟩ := fac _ h00
  have hcard : Multiset.card a ≤ d + 1 := by rw [h1]; exact natDegree_lin _ _ hp.hom
  -- all roots are negative reals
  have hreal : ∀ b ∈ a, b = ((‖b‖ : ℝ) : ℂ) := by
    intro b hb
    obtain ⟨hb0, hb1⟩ := h4 b hb
    by_contra hne
    have hsl : -b⁻¹ ∈ Complex.slitPlane := by
      by_contra hns
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hns
      apply hne
      obtain ⟨r, hr0⟩ : ∃ r, r = (b⁻¹).re := ⟨_, rfl⟩
      have hr : 0 ≤ r := by have := hns.1; rw [Complex.neg_re] at this; linarith
      have him : (b⁻¹).im = 0 := by have := hns.2; rw [Complex.neg_im] at this; linarith
      have hr2 : (r : ℂ) = b⁻¹ := Complex.ext (by simp [hr0]) (by rw [him]; simp)
      have h6 : b = ((r⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv, hr2, inv_inv]
      rw [h6, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr)]
    set u := -b⁻¹ with hu
    have hu0 : u ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hb0)
    obtain ⟨c, hc⟩ : ∃ c, c = Complex.exp (Complex.log u / 2) := ⟨_, rfl⟩
    have hcu : c * c = u := by
      rw [hc, ← Complex.exp_add, add_halves, Complex.exp_log hu0]
    have hcre : 0 < c.re := by
      rw [hc, Complex.exp_re]
      refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
      have h7 := Complex.neg_pi_lt_arg u
      have h8 := (Complex.arg_le_pi u).lt_of_ne (Complex.mem_slitPlane_iff_arg.mp hsl).1
      have : (Complex.log u / 2).im = Complex.arg u / 2 := by
        rw [show (Complex.log u / 2) = Complex.log u / ((2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im, Complex.log_im]
      rw [this]
      constructor <;> linarith
    rw [hf, eval_lin] at hb1
    have e1 : (fun i => (starRingEnd ℂ c) * ((x i : ℂ) + (Pi.single v 1 : σ → ℂ) i * u)) =
        fun i => (starRingEnd ℂ c) * (x i : ℂ) + (((Pi.single v 1 : σ → ℝ) i * Complex.normSq c : ℝ) : ℂ) * c := by
      funext i
      rw [single_re, ← hcu, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]; ring
    have h9 := hp.hom
    have h10 := aeval_hom h9 (starRingEnd ℂ c) fun i => (x i : ℂ) + (Pi.single v 1 : σ → ℂ) i * u
    rw [hb1, mul_zero, e1] at h10
    have e2 : ∀ i, ((starRingEnd ℂ c) * (x i : ℂ) + (((Pi.single v 1 : σ → ℝ) i * Complex.normSq c : ℝ) : ℂ) * c).re =
        c.re * (x i + (Pi.single v 1 : σ → ℝ) i * Complex.normSq c) := by
      intro i
      rw [Complex.add_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul, Complex.conj_re]; ring
    have hpos : ∀ i, 0 ≤ x i + (Pi.single v 1 : σ → ℝ) i * Complex.normSq c := fun i =>
      add_nonneg (hx i) (mul_nonneg (single_nn v i) (Complex.normSq_nonneg c))
    have h11 := hp.st _ fun i => by rw [e2]; exact mul_nonneg hcre.le (hpos i)
    rw [h10, norm_zero] at h11
    simp only [e2] at h11
    rw [aeval_hom h9] at h11
    have h12 : aeval x p ≤ aeval (fun i => x i + (Pi.single v 1 : σ → ℝ) i * Complex.normSq c) p :=
      hp.nn.eval_mono hx fun i => le_add_of_nonneg_right (mul_nonneg (single_nn v i) (Complex.normSq_nonneg c))
    have := mul_pos (pow_pos hcre (d + 1)) (h0.trans_le h12)
    linarith
  obtain ⟨m, hm⟩ : ∃ m : Multiset ℝ, m = a.map fun b => ‖b‖ := ⟨_, rfl⟩
  have ham : a = m.map fun r : ℝ => (r : ℂ) := by
    rw [hm, Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id a]
    exact Multiset.map_congr rfl fun b hb => hreal b hb
  have hsum : aeval x (MvPolynomial.pderiv v p) / aeval x p = m.sum := by
    rw [hf, derivative_lin, eval_lin_zero, ← hf, e0, aeval_re, ham] at h3
    have : (m.map fun r : ℝ => (r : ℂ)).sum = ((m.sum : ℝ) : ℂ) := by
      have := map_multiset_sum Complex.ofRealHom m
      simpa using this.symm
    rw [this] at h3
    have h5 : aeval x (MvPolynomial.pderiv v p) = aeval x p * m.sum := by exact_mod_cast h3
    rw [h5]; field_simp
  have hval : aeval (fun i => x i + (Pi.single v 1 : σ → ℝ) i * s) p = aeval x p * (m.map fun b => 1 + b * s).prod := by
    have h5 := h2 s
    rw [e0, hf, eval_lin, ham, Multiset.map_map] at h5
    have e1 : (fun i => (x i : ℂ) + (Pi.single v 1 : σ → ℂ) i * s) =
        fun i => ((x i + (Pi.single v 1 : σ → ℝ) i * s : ℝ) : ℂ) := by
      funext i; rw [single_re]; push_cast; rfl
    have e2 : (m.map ((fun b : ℂ => 1 + b * s) ∘ fun r : ℝ => (r : ℂ))).prod =
        (((m.map fun b => 1 + b * s).prod : ℝ) : ℂ) := by
      have := map_multiset_prod Complex.ofRealHom (m.map fun b => 1 + b * s)
      rw [Multiset.map_map] at this
      rw [show (((m.map fun b => 1 + b * s).prod : ℝ) : ℂ) = Complex.ofRealHom (m.map fun b => 1 + b * s).prod from rfl, this]
      congr 1
      refine Multiset.map_congr rfl fun b _ => ?_
      simp
    rw [e1, aeval_re, e2] at h5
    exact_mod_cast h5
  rw [hval, hsum]
  refine mul_le_mul_of_nonneg_left (amgm m ?_ d.succ_pos ?_ hs) h0.le
  · intro b hb
    rw [hm] at hb
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp hb
    exact norm_nonneg c
  · rw [hm, Multiset.card_map]; exact hcard

lemma gurv1 {d : ℕ} {p : MvPolynomial σ ℝ} (hp : K (d + 1) p) (v : σ) {x : σ → ℝ} (hx : ∀ i, 0 ≤ x i) {k : ℝ}
    (hk : 0 ≤ k) (h : ∀ s : ℝ, 0 < s → k * s ≤ aeval (fun i => x i + (Pi.single v 1 : σ → ℝ) i * s) p) :
    k * ((d : ℝ) / (d + 1 : ℕ)) ^ d ≤ aeval x (MvPolynomial.pderiv v p) := by
  rcases hk.eq_or_lt with rfl | hk
  · rw [zero_mul]; exact (hp.nn.pderiv v).eval_nonneg hx
  have key : ∀ e : ℝ, 0 < e → k * ((d : ℝ) / (d + 1 : ℕ)) ^ d ≤
      aeval (fun i => x i + (Pi.single v 1 : σ → ℝ) i * e) (MvPolynomial.pderiv v p) := by
    intro e he
    have hx' : ∀ i, 0 ≤ x i + (Pi.single v 1 : σ → ℝ) i * e := fun i =>
      add_nonneg (hx i) (mul_nonneg (single_nn v i) he.le)
    have hA := (mul_pos hk he).trans_le (h e he)
    refine num hA ((hp.nn.pderiv v).eval_nonneg hx') hk fun s hs => ?_
    refine le_trans ?_ (gstep hp v hx' hA hs.le)
    have h1 := h (e + s) (add_pos he hs)
    have h2 : (fun i => x i + (Pi.single v 1 : σ → ℝ) i * e + (Pi.single v 1 : σ → ℝ) i * s) =
        fun i => x i + (Pi.single v 1 : σ → ℝ) i * (e + s) := by funext i; ring
    rw [h2]
    nlinarith [mul_pos hk he]
  have c1 : Filter.Tendsto (fun e : ℝ => aeval (fun i => x i + (Pi.single v 1 : σ → ℝ) i * e) (MvPolynomial.pderiv v p))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (aeval x (MvPolynomial.pderiv v p))) := by
    have := (lin x (Pi.single v 1) (MvPolynomial.pderiv v p)).continuous.tendsto 0
    rw [eval_lin_zero] at this
    refine (this.mono_left nhdsWithin_le_nhds).congr fun e => ?_
    rw [eval_lin]
  refine ge_of_tendsto c1 ?_
  filter_upwards [self_mem_nhdsWithin] with e he using key e he

/-- the exponent with a one at each place of `J` -/
noncomputable def ones (J : Finset σ) : σ →₀ ℕ := ∑ j ∈ J, Finsupp.single j 1

lemma ones_apply (J : Finset σ) (i : σ) : ones J i = if i ∈ J then 1 else 0 := by
  unfold ones
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

/-- Gurvits' coefficient-capacity inequality -/
lemma gurvits (J : Finset σ) : ∀ (p : MvPolynomial σ ℝ) (k : ℝ), K J.card p → 0 ≤ k →
    (∀ x : σ → ℝ, (∀ i, 0 ≤ x i) → k * ∏ i ∈ J, x i ≤ aeval x p) →
    k * ∏ i ∈ Finset.range J.card, ((i : ℝ) / (i + 1 : ℕ)) ^ i ≤ p.coeff (ones J) := by
  induction J using Finset.induction_on with
  | empty =>
    intro p k _ _ h
    have := h (fun _ => 0) fun _ => le_rfl
    have e : aeval (fun _ : σ => (0 : ℝ)) p = p.coeff 0 := by
      have := aeval_zero' (σ := σ) (S₁ := ℝ) p
      simpa [constantCoeff_eq] using this
    rw [e] at this
    simpa [ones] using this
  | insert v J hv ih =>
    intro p k hp hk h
    rw [Finset.card_insert_of_notMem hv] at hp ⊢
    have h1 := ih (Z v (MvPolynomial.pderiv v p)) (k * ((J.card : ℝ) / (J.card + 1 : ℕ)) ^ J.card)
      ((hp.pderiv v).Z v) (by positivity) ?_
    · rw [Finset.prod_range_succ]
      have e : ones (insert v J) = ones J + Finsupp.single v 1 := by
        unfold ones; rw [Finset.sum_insert hv, add_comm]
      have hJ : ones J v = 0 := by rw [ones_apply, if_neg hv]
      rw [coeff_Z _ _ _ hJ, coeff_pderiv, ← e, hJ] at h1
      simp only [Nat.cast_zero, zero_add, mul_one] at h1
      calc _ = _ := by ring
        _ ≤ _ := h1
    · intro x hx
      rw [eval_Z]
      have hx' : ∀ i, 0 ≤ if i = v then 0 else x i := fun i => by split_ifs; exacts [le_rfl, hx i]
      have hP : 0 ≤ ∏ i ∈ J, x i := Finset.prod_nonneg fun i _ => hx i
      have := gurv1 hp v hx' (mul_nonneg hk hP) fun s hs => ?_
      · calc _ = _ := by ring
          _ ≤ _ := this
      · have h2 := h (fun i => (if i = v then 0 else x i) + (Pi.single v 1 : σ → ℝ) i * s) fun i =>
          add_nonneg (hx' i) (mul_nonneg (single_nn v i) hs.le)
        rw [Finset.prod_insert hv] at h2
        have h3 : ∏ i ∈ J, ((if i = v then 0 else x i) + (Pi.single v 1 : σ → ℝ) i * s) = ∏ i ∈ J, x i := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have : i ≠ v := by rintro rfl; exact hv hi
          simp [this]
        rw [h3] at h2
        simp only [if_true, Pi.single_eq_same, zero_add, one_mul] at h2
        calc _ = _ := by ring
          _ ≤ _ := h2

end closure

section comb
open Prove2MeCompoundTrace
variable {n : ℕ}

/-- the kernel polynomial of the `t`-th powers of all compounds, in two families of variables -/
noncomputable def F {R : Type} [CommRing R] [Algebra ℝ R] (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (x y : Fin n → R) : R :=
  ∑ k : Fin (n + 1), ∑ S : Index n k.val, ∑ T : Index n k.val,
    algebraMap ℝ R ((compound A k.val ^ t) S T) * ((∏ a ∈ univ \ S.val, x a) * ∏ b ∈ T.val, y b)

lemma sumk {M : Type} [AddCommMonoid M] (g : Finset (Fin n) → M) :
    ∑ k : Fin (n + 1), ∑ S : Index n k.val, g S.val = ∑ S : Finset (Fin n), g S := by
  have h : ∀ k : Fin (n + 1), ∑ S : Index n k.val, g S.val = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = k.val), g S := by
    intro k
    exact (Finset.sum_subtype (p := fun S : Finset (Fin n) => S.card = k.val) _ (by simp) g).symm
  simp_rw [h]
  have h2 := Finset.sum_fiberwise (s := (univ : Finset (Finset (Fin n))))
    (g := fun S => (⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩ : Fin (n + 1))) (f := g)
  rw [← h2]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext S; simp [Fin.ext_iff]

lemma F_zero {R : Type} [CommRing R] [Algebra ℝ R] (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → R) :
    F A 0 x y = ∏ a, (y a + x a) := by
  unfold F
  have h : ∀ k : Fin (n + 1), ∀ S : Index n k.val, ∑ T : Index n k.val,
      algebraMap ℝ R ((compound A k.val ^ 0) S T) * ((∏ a ∈ univ \ S.val, x a) * ∏ b ∈ T.val, y b) =
      (∏ b ∈ S.val, y b) * ∏ a ∈ univ \ S.val, x a := by
    intro k S
    rw [Finset.sum_eq_single S]
    · simp [mul_comm]
    · intro T _ hT; simp [Matrix.one_apply_ne (Ne.symm hT)]
    · simp
  simp_rw [h]
  rw [sumk (fun S => (∏ b ∈ S, y b) * ∏ a ∈ univ \ S, x a), Finset.prod_add, Finset.powerset_univ]

lemma map_F {R R' : Type} [CommRing R] [Algebra ℝ R] [CommRing R'] [Algebra ℝ R'] (f : R →ₐ[ℝ] R')
    (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (x y : Fin n → R) :
    f (F A t x y) = F A t (fun a => f (x a)) fun a => f (y a) := by
  unfold F
  simp only [map_sum, map_mul, map_prod, AlgHom.commutes]

/-! extraction of the squarefree coefficient -/

section ext
variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- `G` does not involve the variable `v` -/
def Fr (v : σ) (G : MvPolynomial σ ℝ) : Prop := MvPolynomial.pderiv v G = 0 ∧ Z v G = G

lemma Fr.mul {v : σ} {G H : MvPolynomial σ ℝ} (hG : Fr v G) (hH : Fr v H) : Fr v (G * H) :=
  ⟨by rw [pderiv_mul, hG.1, hH.1]; simp, by rw [map_mul, hG.2, hH.2]⟩

lemma Fr.one (v : σ) : Fr v (1 : MvPolynomial σ ℝ) := ⟨pderiv_one, map_one _⟩

lemma Fr.C (v : σ) (c : ℝ) : Fr v (C c : MvPolynomial σ ℝ) :=
  ⟨pderiv_C, by unfold Z; rw [aeval_C, MvPolynomial.algebraMap_eq]⟩

lemma Fr.X {v w : σ} (h : w ≠ v) : Fr v (X w : MvPolynomial σ ℝ) :=
  ⟨pderiv_X_of_ne h, by unfold Z; rw [aeval_X, if_neg h]⟩

lemma Fr.pow {v : σ} {G : MvPolynomial σ ℝ} (hG : Fr v G) (k : ℕ) : Fr v (G ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact Fr.one v
  | succ k ih => rw [pow_succ]; exact ih.mul hG

lemma Fr.prod {ι : Type} {v : σ} {s : Finset ι} {f : ι → MvPolynomial σ ℝ} (h : ∀ i ∈ s, Fr v (f i)) :
    Fr v (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Fr.one v
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- coefficient of `X v` -/
noncomputable def E (v : σ) : MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ :=
  (Z v).toLinearMap ∘ₗ (MvPolynomial.pderiv v : Derivation ℝ (MvPolynomial σ ℝ) (MvPolynomial σ ℝ)).toLinearMap

lemma E_apply (v : σ) (p : MvPolynomial σ ℝ) : E v p = Z v (MvPolynomial.pderiv v p) := rfl

lemma E_pow {v : σ} {G : MvPolynomial σ ℝ} (hG : Fr v G) (k : ℕ) : E v (G * X v ^ k) = if k = 1 then G else 0 := by
  have hX : Z v (X v : MvPolynomial σ ℝ) = 0 := by unfold Z; rw [aeval_X, if_pos rfl]
  rw [E_apply, pderiv_mul, hG.1, zero_mul, zero_add, pderiv_pow, pderiv_X_self, map_mul, hG.2]
  split_ifs with h
  · subst h; simp
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : k - 1 ≠ 0 := by omega
      simp [hX, this]

/-- extraction over a list of variables -/
noncomputable def EE {ι : Type} (m : ι → σ) : List ι → (MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ)
  | [] => LinearMap.id
  | b :: l => (EE m l) ∘ₗ E (m b)

lemma EE_mon {ι : Type} (m : ι → σ) (hm : Function.Injective m) (G : MvPolynomial σ ℝ) (hG : ∀ b, Fr (m b) G)
    (c : ι → ℕ) (l : List ι) (hl : l.Nodup) :
    EE m l (G * (l.map fun b => X (m b) ^ c b).prod) = if ∀ b ∈ l, c b = 1 then G else 0 := by
  classical
  induction l with
  | nil => simp [EE]
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    have hfr : ∀ l' : List ι, b ∉ l' → Fr (m b) ((l'.map fun b => X (m b) ^ c b).prod : MvPolynomial σ ℝ) := by
      intro l'
      induction l' with
      | nil => intro _; simpa using Fr.one (m b)
      | cons a l' ih' =>
        intro h
        rw [List.mem_cons, not_or] at h
        rw [List.map_cons, List.prod_cons]
        exact ((Fr.X fun e => h.1 (hm e).symm).pow _).mul (ih' h.2)
    have e : G * ((b :: l).map fun b => X (m b) ^ c b).prod = (G * (l.map fun b => X (m b) ^ c b).prod) * X (m b) ^ c b := by
      rw [List.map_cons, List.prod_cons]; ring
    rw [e]
    change EE m l (E (m b) _) = _
    rw [E_pow ((hG b).mul (hfr l hl.1))]
    by_cases h : c b = 1
    · rw [if_pos h, ih hl.2]; simp [h]
    · rw [if_neg h, map_zero, if_neg]
      intro h'; exact h (h' b List.mem_cons_self)

lemma K.EE {ι : Type} (m : ι → σ) (l : List ι) : ∀ (d : ℕ) (p : MvPolynomial σ ℝ), K (d + l.length) p → K d (EE m l p) := by
  induction l with
  | nil => intro d p h; simpa [U573.EE] using h
  | cons b l ih =>
    intro d p h
    change K d (U573.EE m l (E (m b) p))
    refine ih d _ ?_
    rw [E_apply]
    refine (K.pderiv ?_ (m b)).Z (m b)
    simpa [List.length_cons, add_assoc] using h

end ext

/-- the exact cover condition -/
def cov {k : ℕ} (T : Finset (Fin n)) (φ : Fin k → Fin n) : Prop :=
  ∀ b, (univ.filter fun i => φ i = b).card + (if b ∈ T then 0 else 1) = 1

instance {k : ℕ} (T : Finset (Fin n)) (φ : Fin k → Fin n) : Decidable (cov T φ) := by unfold cov; infer_instance

lemma cov.card {k : ℕ} {T : Finset (Fin n)} {φ : Fin k → Fin n} (h : cov T φ) : T.card = k := by
  have h1 : ∑ b, (univ.filter fun i => φ i = b).card = k := by
    have := Finset.card_eq_sum_card_fiberwise (f := φ) (s := univ) (t := univ) (by simp)
    simpa using this.symm
  have h2 : ∀ b, (univ.filter fun i => φ i = b).card = if b ∈ T then 1 else 0 := by
    intro b; have := h b; split_ifs at this ⊢ <;> omega
  simp_rw [h2] at h1
  simpa using h1

lemma cov.mem {k : ℕ} {T : Finset (Fin n)} {φ : Fin k → Fin n} (h : cov T φ) (i : Fin k) : φ i ∈ T := by
  by_contra hc
  have := h (φ i)
  rw [if_neg hc] at this
  have h2 : 0 < (univ.filter fun j => φ j = φ i).card := Finset.card_pos.mpr ⟨i, by simp⟩
  omega

lemma cov.inj {k : ℕ} {T : Finset (Fin n)} {φ : Fin k → Fin n} (h : cov T φ) : Function.Injective φ := by
  intro i j hij
  have := h (φ i)
  rw [if_pos (h.mem i)] at this
  have h1 : (univ.filter fun l => φ l = φ i).card ≤ 1 := by omega
  exact Finset.card_le_one.mp h1 i (by simp) j (by simp [hij])

lemma cov_of {k : ℕ} {T : Finset (Fin n)} {φ : Fin k → Fin n} (hc : T.card = k) (hi : Function.Injective φ)
    (hm : ∀ i, φ i ∈ T) : cov T φ := by
  have him : univ.image φ = T := by
    refine Finset.eq_of_subset_of_card_le (fun b hb => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb; exact hm i
    · rw [Finset.card_image_of_injective _ hi, hc]; simp
  intro b
  by_cases hb : b ∈ T
  · rw [if_pos hb, add_zero]
    rw [← him] at hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
    rw [Finset.card_eq_one]
    exact ⟨i, by ext j; simp [hi.eq_iff]⟩
  · rw [if_neg hb]
    have : (univ.filter fun i => φ i = b) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro rfl; exact hb (hm i)
    rw [this]; simp

lemma compound_cov (A : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (U T : Index n k) :
    compound A k U T = ∑ φ : Fin k → Fin n, if cov T.val φ then ∏ i, A (U.val.orderIsoOfFin U.property i) (φ i) else 0 := by
  rw [← Finset.sum_filter]
  have h0 : compound A k U T = (Matrix.of fun i j : Fin k =>
      A (U.val.orderIsoOfFin U.property i) (T.val.orderIsoOfFin T.property j)).transpose.permanent :=
    (Matrix.permanent_transpose _).symm
  rw [h0, Matrix.permanent]
  have hg : ∀ σ : Equiv.Perm (Fin k), cov T.val (fun i => ((T.val.orderIsoOfFin T.property (σ i) : T.val) : Fin n)) := fun σ =>
    cov_of T.property (fun i j h => σ.injective ((T.val.orderIsoOfFin T.property).injective (Subtype.ext h))) fun i => Subtype.property _
  refine Finset.sum_bij (fun σ _ => fun i => ((T.val.orderIsoOfFin T.property (σ i) : T.val) : Fin n)) ?_ ?_ ?_ ?_
  · intro σ _; simpa using hg σ
  · intro σ _ τ _ h
    ext i
    have := congrFun h i
    exact congrArg Fin.val ((T.val.orderIsoOfFin T.property).injective (Subtype.ext this))
  · intro φ hφ
    have h : cov T.val φ := by simpa using hφ
    have hinj : Function.Injective fun i => (T.val.orderIsoOfFin T.property).symm ⟨φ i, h.mem i⟩ := by
      intro i j hij
      have := (T.val.orderIsoOfFin T.property).symm.injective hij
      exact h.inj (congrArg Subtype.val this)
    refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), Finset.mem_univ _, ?_⟩
    funext i
    simp
  · intro σ _; rfl

end comb

section step
open Prove2MeCompoundTrace
variable {n : ℕ}

abbrev Tau (n : ℕ) := (Fin n ⊕ Fin n) ⊕ Fin n

noncomputable def xx (a : Fin n) : MvPolynomial (Tau n) ℝ := X (Sum.inl (Sum.inl a))
noncomputable def yy (a : Fin n) : MvPolynomial (Tau n) ℝ := X (Sum.inl (Sum.inr a))
noncomputable def mm (a : Fin n) : MvPolynomial (Tau n) ℝ := X (Sum.inr a)

lemma fr_xx (b a : Fin n) : Fr (Sum.inr b : Tau n) (xx a) := Fr.X (by simp)
lemma fr_yy (b a : Fin n) : Fr (Sum.inr b : Tau n) (yy a) := Fr.X (by simp)

lemma mon_eq {k : ℕ} (T : Finset (Fin n)) (φ : Fin k → Fin n) :
    (∏ i, mm (φ i)) * ∏ b ∈ univ \ T, mm b =
      ((List.finRange n).map fun b => (X (Sum.inr b : Tau n) : MvPolynomial (Tau n) ℝ) ^
        ((univ.filter fun i => φ i = b).card + (if b ∈ T then 0 else 1))).prod := by
  rw [← Fin.prod_univ_def]
  simp_rw [pow_add]
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [← Finset.prod_fiberwise (s := (univ : Finset (Fin k))) (g := φ)]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [Finset.prod_congr rfl (g := fun _ => mm b) fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.prod_const]
    rfl
  · have : (univ \ T : Finset (Fin n)) = univ.filter fun b => b ∉ T := by ext b; simp
    rw [this, Finset.prod_filter]
    refine Finset.prod_congr rfl fun b _ => ?_
    by_cases hb : b ∈ T <;> simp [hb, mm]

lemma core (A : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (U : Index n k) (G : MvPolynomial (Tau n) ℝ)
    (hG : ∀ b : Fin n, Fr (Sum.inr b) G) :
    EE (fun b : Fin n => (Sum.inr b : Tau n)) (List.finRange n)
      (G * (∏ a ∈ U.val, ∑ b, C (A a b) * mm b) * ∏ a, (yy a + mm a)) =
      G * ∑ T : Index n k, C (compound A k U T) * ∏ b ∈ T.val, yy b := by
  have h1 : (∏ a ∈ U.val, ∑ b, C (A a b) * mm b : MvPolynomial (Tau n) ℝ) =
      ∑ φ : Fin k → Fin n, C (∏ i, A (U.val.orderIsoOfFin U.property i) (φ i)) * ∏ i, mm (φ i) := by
    rw [← Finset.prod_coe_sort, ← Equiv.prod_comp (U.val.orderIsoOfFin U.property).toEquiv, Finset.prod_univ_sum,
      Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [Finset.prod_mul_distrib, map_prod]; rfl
  have h2 : (∏ a, (yy a + mm a) : MvPolynomial (Tau n) ℝ) = ∑ T : Finset (Fin n), (∏ a ∈ T, yy a) * ∏ a ∈ univ \ T, mm a := by
    rw [Finset.prod_add, Finset.powerset_univ]
  rw [h1, Finset.mul_sum, h2, Finset.sum_mul_sum, map_sum]
  simp_rw [map_sum]
  have h3 : ∀ (φ : Fin k → Fin n) (T : Finset (Fin n)),
      EE (fun b : Fin n => (Sum.inr b : Tau n)) (List.finRange n)
        (G * (C (∏ i, A (U.val.orderIsoOfFin U.property i) (φ i)) * ∏ i, mm (φ i)) * ((∏ a ∈ T, yy a) * ∏ a ∈ univ \ T, mm a)) =
      G * (C (if cov T φ then ∏ i, A (U.val.orderIsoOfFin U.property i) (φ i) else 0) * ∏ a ∈ T, yy a) := by
    intro φ T
    have e : G * (C (∏ i, A (U.val.orderIsoOfFin U.property i) (φ i)) * ∏ i, mm (φ i)) * ((∏ a ∈ T, yy a) * ∏ a ∈ univ \ T, mm a) =
        (G * (C (∏ i, A (U.val.orderIsoOfFin U.property i) (φ i)) * ∏ a ∈ T, yy a)) *
          ((∏ i, mm (φ i)) * ∏ a ∈ univ \ T, mm a) := by ring
    rw [e, mon_eq, EE_mon (fun b : Fin n => (Sum.inr b : Tau n)) Sum.inr_injective _ (fun b => (hG b).mul
      ((Fr.C _ _).mul (Fr.prod fun a _ => fr_yy b a))) _ _ (List.nodup_finRange n)]
    by_cases h : cov T φ
    · rw [if_pos h, if_pos fun b _ => h b]
    · rw [if_neg h, if_neg fun h' => h fun b => h' b (List.mem_finRange b)]; simp
  simp_rw [h3]
  rw [Finset.sum_comm, Finset.mul_sum]
  have h4 : ∀ T : Finset (Fin n), ∑ φ : Fin k → Fin n,
      G * (C (if cov T φ then ∏ i, A (U.val.orderIsoOfFin U.property i) (φ i) else 0) * ∏ a ∈ T, yy a) =
      G * (C (∑ φ : Fin k → Fin n, if cov T φ then ∏ i, A (U.val.orderIsoOfFin U.property i) (φ i) else 0) * ∏ a ∈ T, yy a) := by
    intro T
    rw [← Finset.mul_sum, ← Finset.sum_mul, map_sum]
  simp_rw [h4]
  have h5 : ∀ T ∈ (univ : Finset (Finset (Fin n))), T ∉ univ.filter (fun T : Finset (Fin n) => T.card = k) →
      G * (C (∑ φ : Fin k → Fin n, if cov T φ then ∏ i, A (U.val.orderIsoOfFin U.property i) (φ i) else 0) * ∏ a ∈ T, yy a) = 0 := by
    intro T _ hT
    rw [Finset.sum_eq_zero]
    · simp
    · intro φ _
      rw [if_neg]; intro hc; exact hT (by simpa using hc.card)
  rw [← Finset.sum_subset (Finset.filter_subset _ _) h5]
  rw [Finset.sum_subtype (p := fun T : Finset (Fin n) => T.card = k) _ (by simp)]
  exact Finset.sum_congr rfl fun T _ => by rw [compound_cov]

lemma F_step (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    EE (fun b : Fin n => (Sum.inr b : Tau n)) (List.finRange n)
      (F A t xx (fun a => ∑ b, C (A a b) * mm b) * ∏ a, (yy a + mm a)) = F A (t + 1) xx yy := by
  unfold F
  simp_rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun S _ => ?_
  have h : ∀ U : Index n k.val, EE (fun b : Fin n => (Sum.inr b : Tau n)) (List.finRange n)
      (algebraMap ℝ (MvPolynomial (Tau n) ℝ) ((compound A k.val ^ t) S U) *
        ((∏ a ∈ univ \ S.val, xx a) * ∏ a ∈ U.val, ∑ b, C (A a b) * mm b) * ∏ a, (yy a + mm a)) =
      ∑ T : Index n k.val, algebraMap ℝ (MvPolynomial (Tau n) ℝ) ((compound A k.val ^ t) S U * compound A k.val U T) *
        ((∏ a ∈ univ \ S.val, xx a) * ∏ b ∈ T.val, yy b) := by
    intro U
    rw [← mul_assoc, core A U _ fun b => ?_, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun T _ => ?_
      rw [map_mul, MvPolynomial.algebraMap_eq]; ring
    · rw [MvPolynomial.algebraMap_eq]
      exact (Fr.C _ _).mul (Fr.prod fun a _ => fr_xx b a)
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.sum_mul, ← map_sum, pow_succ, Matrix.mul_apply]

lemma F_K (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (t : ℕ) :
    K n (F A t (fun a => (X (Sum.inl a) : MvPolynomial (Fin n ⊕ Fin n) ℝ)) fun a => X (Sum.inr a)) := by
  induction t with
  | zero =>
    rw [F_zero]
    simpa using K.prod (univ : Finset (Fin n)) (f := fun a => (X (Sum.inr a) + X (Sum.inl a) : MvPolynomial (Fin n ⊕ Fin n) ℝ))
      fun a _ => (LF.X _).add (LF.X _)
  | succ t ih =>
    have h1 := ih.bind (L := Sum.elim xx fun a => ∑ b, C (A a b) * mm b) (by
      rintro (a | a)
      · exact LF.X _
      · exact LF.sum fun b _ => (LF.X _).smul (hA a b))
    rw [map_F] at h1
    simp only [aeval_X, Sum.elim_inl, Sum.elim_inr] at h1
    have h2 : K n (∏ a, (yy a + mm a) : MvPolynomial (Tau n) ℝ) := by
      simpa using K.prod (univ : Finset (Fin n)) (f := fun a => (yy a + mm a : MvPolynomial (Tau n) ℝ))
        fun a _ => (LF.X _).add (LF.X _)
    have h3 := K.EE (fun b : Fin n => (Sum.inr b : Tau n)) (List.finRange n) n _ (by
      rw [List.length_finRange]; exact h1.mul h2)
    have h4 := (F_step A t) ▸ h3
    have h5 := h4.bind (L := Sum.elim (fun i => (X i : MvPolynomial (Fin n ⊕ Fin n) ℝ)) fun _ => 0) (by
      rintro (a | a)
      · exact LF.X _
      · exact LF.zero)
    rw [map_F] at h5
    simpa only [xx, yy, aeval_X, Sum.elim_inl] using h5

lemma F_K' (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (t : ℕ) :
    K n (F A t (fun a => (X a : MvPolynomial (Fin n) ℝ)) fun a => X a) := by
  have h5 := (F_K A hA t).bind (L := Sum.elim (fun i => (X i : MvPolynomial (Fin n) ℝ)) fun i => X i) (by
      rintro (a | a) <;> exact LF.X _)
  rw [map_F] at h5
  simpa only [aeval_X, Sum.elim_inl, Sum.elim_inr] using h5

lemma F_coeff (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    (F A t (fun a => (X a : MvPolynomial (Fin n) ℝ)) fun a => X a).coeff (ones univ) =
      ∑ k : Fin (n + 1), Matrix.trace (compound A k.val ^ t) := by
  unfold F
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_sum, Matrix.trace]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [coeff_sum, Matrix.diag_apply]
  have h : ∀ T : Index n k.val, ((∏ a ∈ univ \ S.val, (X a : MvPolynomial (Fin n) ℝ)) * ∏ b ∈ T.val, X b) =
      monomial (ones (univ \ S.val) + ones T.val) 1 := by
    intro T
    have h' : ∀ J : Finset (Fin n), (∏ a ∈ J, (X a : MvPolynomial (Fin n) ℝ)) = monomial (ones J) 1 := by
      intro J; unfold ones; rw [monomial_sum_one]; rfl
    rw [h', h', monomial_mul, one_mul]
  have h2 : ∀ T : Index n k.val, (algebraMap ℝ (MvPolynomial (Fin n) ℝ) ((compound A k.val ^ t) S T) *
      ((∏ a ∈ univ \ S.val, (X a : MvPolynomial (Fin n) ℝ)) * ∏ b ∈ T.val, X b)).coeff (ones univ) =
      if T = S then (compound A k.val ^ t) S T else 0 := by
    intro T
    rw [h, MvPolynomial.algebraMap_eq, coeff_C_mul, coeff_monomial]
    by_cases hT : T = S
    · subst hT
      rw [if_pos rfl, if_pos, mul_one]
      ext b
      rw [Finsupp.add_apply, ones_apply, ones_apply, ones_apply]
      by_cases hb : b ∈ T.val <;> simp [hb]
    · rw [if_neg hT, if_neg, mul_zero]
      intro he
      apply hT
      apply Subtype.ext
      ext b
      have := DFunLike.congr_fun he b
      rw [Finsupp.add_apply, ones_apply, ones_apply, ones_apply] at this
      by_cases hb : b ∈ T.val <;> by_cases hc : b ∈ S.val <;> simp [hb, hc] at this ⊢
  simp_rw [h2]
  simp

end step

section final
open Prove2MeCompoundTrace

lemma perron {I : Type} [Fintype I] [DecidableEq I] (B : Matrix I I ℝ) (hB : ∀ i j, 0 ≤ B i j) (g : I → ℝ)
    (hg : ∀ i, 0 < g i) {z : ℂ} (hz : z ∈ spectrum ℂ (B.map (algebraMap ℝ ℂ))) :
    ‖z‖ ≤ ∑ S, ∑ T, B S T * (g T / g S) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hev : ∀ S, z * v S = ∑ T, (B S T : ℂ) * v T := by
    intro S
    have := congrFun hv0 S
    rw [Matrix.sub_mulVec, Matrix.algebraMap_eq_diagonal, Pi.sub_apply, Pi.zero_apply, Matrix.mulVec_diagonal,
      sub_eq_zero] at this
    simpa [Matrix.mulVec, dotProduct] using this
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hv
  haveI : Nonempty I := ⟨i0⟩
  obtain ⟨S, -, hS⟩ := Finset.exists_max_image (univ : Finset I) (fun i => ‖v i‖ / g i) Finset.univ_nonempty
  have hu : 0 < ‖v S‖ / g S := lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hi0) (hg i0)) (hS i0 (Finset.mem_univ _))
  have hvS : 0 < ‖v S‖ := by
    have := mul_pos hu (hg S); rwa [div_mul_cancel₀ _ (hg S).ne'] at this
  have h1 : ‖z‖ * ‖v S‖ ≤ (∑ T, B S T * (g T / g S)) * ‖v S‖ := by
    rw [← norm_mul, hev, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hB S T), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hB S T)
    have := hS T (Finset.mem_univ _)
    rw [div_le_iff₀ (hg T)] at this
    calc ‖v T‖ ≤ ‖v S‖ / g S * g T := this
      _ = _ := by ring
  refine (le_of_mul_le_mul_right h1 hvS).trans ?_
  exact Finset.single_le_sum (f := fun S => ∑ T, B S T * (g T / g S))
    (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hB i j) (div_pos (hg j) (hg i)).le) (Finset.mem_univ S)

lemma rho_le {I : Type} [Fintype I] [DecidableEq I] (C : Matrix I I ℝ) {z : ℂ}
    (hz : z ∈ spectrum ℂ (C.map (algebraMap ℝ ℂ))) : ‖z‖ ≤ Prove2MeCompoundTrace.spectralRadius C := by
  unfold Prove2MeCompoundTrace.spectralRadius
  exact le_csSup ((Matrix.finite_spectrum _).image _).bddAbove ⟨z, hz, rfl⟩

lemma rho_mem {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (C : Matrix I I ℝ) :
    ∃ z ∈ spectrum ℂ (C.map (algebraMap ℝ ℂ)), ‖z‖ = Prove2MeCompoundTrace.spectralRadius C := by
  unfold Prove2MeCompoundTrace.spectralRadius
  have h : (spectrum ℂ (C.map (algebraMap ℝ ℂ))).Nonempty := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _
  have := (h.image fun z : ℂ => ‖z‖).csSup_mem ((Matrix.finite_spectrum _).image _)
  simpa using this

lemma map_powC {I : Type} [Fintype I] [DecidableEq I] (C : Matrix I I ℝ) (t : ℕ) :
    (C ^ t).map (algebraMap ℝ ℂ) = (C.map (algebraMap ℝ ℂ)) ^ t :=
  Matrix.map_pow C (algebraMap ℝ ℂ) t

lemma trace_le {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (C : Matrix I I ℝ) {t : ℕ} (ht : 0 < t) :
    Matrix.trace (C ^ t) ≤ Fintype.card I * Prove2MeCompoundTrace.spectralRadius C ^ t := by
  set D := (C.map (algebraMap ℝ ℂ)) ^ t with hD
  have h1 : ((Matrix.trace (C ^ t) : ℝ) : ℂ) = Matrix.trace D := by
    rw [hD, ← map_powC]
    simp [Matrix.trace]
  have h2 : ∀ w ∈ D.charpoly.roots, ‖w‖ ≤ Prove2MeCompoundTrace.spectralRadius C ^ t := by
    intro w hw
    have h3 : w ∈ spectrum ℂ D := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hw)
    rw [hD, spectrum.map_pow_of_pos _ ht] at h3
    obtain ⟨z, hz, rfl⟩ := h3
    simp only [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (rho_le C hz) t
  have h4 : ‖Matrix.trace D‖ ≤ Multiset.card D.charpoly.roots * Prove2MeCompoundTrace.spectralRadius C ^ t := by
    rw [Matrix.trace_eq_sum_roots_charpoly]
    refine (norm_multiset_sum_le _).trans ?_
    have := Multiset.sum_le_card_nsmul (D.charpoly.roots.map fun w => ‖w‖) (Prove2MeCompoundTrace.spectralRadius C ^ t) (by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
      exact h2 w hw)
    simpa using this
  have h5 : Multiset.card D.charpoly.roots ≤ Fintype.card I :=
    (Polynomial.card_roots' _).trans (Matrix.charpoly_natDegree_eq_dim D).le
  have h0 : 0 ≤ Prove2MeCompoundTrace.spectralRadius C := by
    obtain ⟨z, -, hz⟩ := rho_mem C; rw [← hz]; exact norm_nonneg z
  rw [← h1, Complex.norm_real] at h4
  calc _ ≤ _ := Real.le_norm_self _
    _ ≤ _ := h4
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (pow_nonneg h0 t)

lemma compound_nn {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (k t : ℕ) :
    ∀ S T : Index n k, 0 ≤ (compound A k ^ t) S T := by
  induction t with
  | zero => intro S T; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ t ih =>
    intro S T
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun U _ => mul_nonneg (ih S U)
      (Finset.sum_nonneg fun σ _ => Finset.prod_nonneg fun i _ => hA _ _)

instance idx_nonempty {n : ℕ} (k : Fin (n + 1)) : Nonempty (Index n k.val) := by
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k.val)
    (by simpa using Nat.lt_succ_iff.mp k.isLt)
  exact ⟨⟨s, hs⟩⟩

lemma capac {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) {t : ℕ} (k : Fin (n + 1))
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    Prove2MeCompoundTrace.spectralRadius (compound A k.val) ^ t * ∏ i, x i ≤ F A t x x := by
  have hnn : ∀ k : Fin (n + 1), 0 ≤ ∑ S : Index n k.val, ∑ T : Index n k.val,
      algebraMap ℝ ℝ ((compound A k.val ^ t) S T) * ((∏ a ∈ univ \ S.val, x a) * ∏ b ∈ T.val, x b) := fun k =>
    Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun T _ => mul_nonneg (compound_nn A hA _ _ S T)
      (mul_nonneg (Finset.prod_nonneg fun i _ => hx i) (Finset.prod_nonneg fun i _ => hx i))
  by_cases h0 : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := h0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
    exact Finset.sum_nonneg fun k _ => hnn k
  · push Not at h0
    have hx' : ∀ i, 0 < x i := fun i => lt_of_le_of_ne (hx i) (Ne.symm (h0 i))
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ k))
    obtain ⟨z, hz, hzr⟩ := rho_mem (compound A k.val)
    have hz' : z ^ t ∈ spectrum ℂ ((compound A k.val ^ t).map (algebraMap ℝ ℂ)) := by
      rw [map_powC, spectrum.map_pow_of_nonempty ⟨z, hz⟩]; exact ⟨z, hz, rfl⟩
    have hg : ∀ S : Index n k.val, 0 < ∏ i ∈ S.val, x i := fun S => Finset.prod_pos fun i _ => hx' i
    have h1 := perron _ (compound_nn A hA k.val t) (fun S : Index n k.val => ∏ i ∈ S.val, x i) hg hz'
    rw [norm_pow, hzr] at h1
    refine (mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun i _ => hx i)).trans (le_of_eq ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    have h2 : ∏ i, x i = (∏ i ∈ univ \ S.val, x i) * ∏ i ∈ S.val, x i :=
      (Finset.prod_sdiff (Finset.subset_univ _)).symm
    have h3 := (hg S).ne'
    rw [h2, Algebra.algebraMap_self, RingHom.id_apply]
    field_simp

lemma const_eq (d : ℕ) : ∏ i ∈ Finset.range d, ((i : ℝ) / (i + 1 : ℕ)) ^ i = (d.factorial : ℝ) / (d : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, ih, div_pow, Nat.factorial_succ, pow_succ]
    have h1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have h2 : (d : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_mul]
      field_simp

theorem main {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (t : ℕ) (ht : 0 < t) :
    let r := (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty
      (fun k => Prove2MeCompoundTrace.spectralRadius (compound A k.val))
    let traces := ∑ k : Fin (n+1), Matrix.trace (compound A k.val ^ t)
    (n.factorial : ℝ) / (n : ℝ)^n * r^t ≤ traces ∧ traces ≤ (2 : ℝ)^n * r^t := by
  intro r traces
  have hr0 : ∀ k : Fin (n + 1), 0 ≤ Prove2MeCompoundTrace.spectralRadius (compound A k.val) := by
    intro k; obtain ⟨z, -, hz⟩ := rho_mem (compound A k.val); rw [← hz]; exact norm_nonneg z
  constructor
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (n + 1)))
      (fun k => Prove2MeCompoundTrace.spectralRadius (compound A k.val))
    have hk' : r = Prove2MeCompoundTrace.spectralRadius (compound A k.val) := hk
    have h := gurvits (univ : Finset (Fin n)) (F A t (fun a => (X a : MvPolynomial (Fin n) ℝ)) fun a => X a) (r ^ t)
      (by rw [Finset.card_univ, Fintype.card_fin]; exact F_K' A hA t) (by rw [hk']; exact pow_nonneg (hr0 k) t) (by
        intro x hx
        rw [map_F]
        simp only [aeval_X]
        rw [hk']; exact capac A hA k x hx)
    rw [F_coeff, Finset.card_univ, Fintype.card_fin, const_eq] at h
    rw [mul_comm]; exact h
  · have h : ∀ k : Fin (n + 1), Matrix.trace (compound A k.val ^ t) ≤ (n.choose k.val : ℝ) * r ^ t := by
      intro k
      refine (trace_le _ ht).trans ?_
      have hc : Fintype.card (Index n k.val) = n.choose k.val := by simp
      rw [hc]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr0 k) ?_ t) (Nat.cast_nonneg _)
      exact Finset.le_sup' (fun k : Fin (n + 1) => Prove2MeCompoundTrace.spectralRadius (compound A k.val)) (Finset.mem_univ k)
    refine (Finset.sum_le_sum fun k _ => h k).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k => (n.choose k : ℝ)), ← Nat.cast_sum, Nat.sum_range_choose]
    push_cast; rfl

end final

end U573

open Prove2MeCompoundTrace
open scoped BigOperators

theorem solution {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (t : ℕ) (ht : 0 < t) :
    let r := (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty
      (fun k => spectralRadius (compound A k.val))
    let traces := ∑ k : Fin (n+1), Matrix.trace (compound A k.val ^ t)
    (n.factorial : ℝ) / (n : ℝ)^n * r^t ≤ traces ∧ traces ≤ (2 : ℝ)^n * r^t := by exact U573.main A hA t ht
