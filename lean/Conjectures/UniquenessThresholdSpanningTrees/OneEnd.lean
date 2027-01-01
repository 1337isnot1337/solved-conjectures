import Conjectures.UniquenessThresholdSpanningTrees.Graph
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-!
# The group `A` has one end

The theorem `finite_or_cofinite` says that a function on `A` with values in `ℤ/2` which is invariant
up to finite sets is constant outside a finite set. This is the statement that `A` has one end, which
is used in the proof of Lemma 1. The proof pairs the coboundary of the function with functions that
are invariant under subgroups.
-/

open Set
open MinimalSpanningForests (ltr idx)

namespace UniquenessThresholdSpanningTrees

noncomputable section

open scoped Classical

/-- The increment of `ψ` along `s`. -/
def inc (ψ : A → ZMod 2) (s x : A) : ZMod 2 := ψ (x * s) + ψ x

lemma z2_add_eq_zero {a b : ZMod 2} : a + b = 0 ↔ a = b := by revert a b; decide

/-- The element `c` of `A`. -/
def cA : A := aC cc

lemma cA_eq : cA = lt true true gn * lt true false gn := map_mul _ _ _

lemma cA_eq' : cA = lt false true gn * lt false false gn := by
  have := aZ_cc 1
  rw [zpow_one] at this
  rw [cA, ← this]; exact map_mul _ _ _

lemma cA_zpow (i : ℤ) : cA ^ i = aC (cc ^ i) := (map_zpow _ _ _).symm

lemma cA_zpow_injective : Function.Injective fun i : ℤ ↦ cA ^ i := fun i j h ↦ by
  simp only [cA_zpow] at h
  exact cc_zpow_injective (aC_injective h)

lemma lt_gn_pow (z t : Bool) : lt z t gn * lt z t gn * lt z t gn = 1 := by
  have h : gn * gn * gn = 1 := by decide
  cases z <;> simp only [lt, Bool.cond_true, Bool.cond_false, ← map_mul, h, map_one]

/-- A function that is invariant under a letter is invariant under its powers. -/
lemma inv_lt {k : A → ZMod 2} {z t : Bool} (h : ∀ x, k (x * lt z t gn) = k x) (u : Z3) (x : A) :
    k (x * lt z t u) = k x := by
  have h2 : ∀ x, k (x * lt z t gn⁻¹) = k x := fun x ↦ by
    rw [← h, mul_assoc, ← lt_inv, inv_mul_cancel, mul_one]
  rcases z3_cases u with rfl | rfl | rfl
  · rw [lt_one, mul_one]
  · exact h x
  · exact h2 x

lemma finsum_mul_right (f : A → ZMod 2) (s : A) : ∑ᶠ x, f (x * s) = ∑ᶠ x, f x :=
  finsum_comp_equiv (Equiv.mulRight s)

variable {ψ : A → ZMod 2}

lemma fin_mul {d : A → ZMod 2} (hd : (Function.support d).Finite) (k : A → ZMod 2) :
    (Function.support fun x ↦ d x * k x).Finite :=
  hd.subset fun x h h' ↦ h (by change d x * k x = 0; rw [h', zero_mul])

lemma fin_shift {d : A → ZMod 2} (hd : (Function.support d).Finite) (s : A) :
    (Function.support fun x ↦ d (x * s)).Finite :=
  hd.preimage (mul_left_injective s).injOn

/-- The increments along a letter are orthogonal to the functions that are invariant under it. -/
lemma sum_letter {z t : Bool} (h : (Function.support (inc ψ (lt z t gn))).Finite) {k : A → ZMod 2}
    (hk : ∀ x, k (x * lt z t gn) = k x) : ∑ᶠ x, inc ψ (lt z t gn) x * k x = 0 := by
  set s := lt z t gn with hs
  have hf := fin_mul h k
  have h1 := finsum_mul_right (fun x ↦ inc ψ s x * k x) s
  have h2 := finsum_mul_right (fun x ↦ inc ψ s (x * s) * k (x * s)) s
  have h3 : ∑ᶠ x, (inc ψ s (x * s * s) * k (x * s * s) + (inc ψ s (x * s) * k (x * s) +
      inc ψ s x * k x)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun x ↦ ?_
    have h4 : x * s * s * s = x := by
      rw [mul_assoc, mul_assoc, ← mul_assoc s s s, hs, lt_gn_pow, mul_one]
    simp only [hk, inc, h4]
    generalize ψ x = a; generalize ψ (x * s) = b; generalize ψ (x * s * s) = c
    generalize k x = d
    revert a b c d; decide
  have f1 := fin_shift hf s
  have f2 := fin_shift f1 s
  rw [finsum_add_distrib f2 ((f1.union hf).subset (Function.support_add _ _)),
    finsum_add_distrib f1 hf] at h3
  rw [h2, h1] at h3
  generalize ∑ᶠ x, inc ψ s x * k x = a at h3 ⊢
  revert a; decide

section Fin

variable (h : ∀ z t, (Function.support (inc ψ (lt z t gn))).Finite)

lemma inc_cA (z : Bool) (x : A) :
    inc ψ cA x = inc ψ (lt z true gn) x + inc ψ (lt z false gn) (x * lt z true gn) := by
  have e : cA = lt z true gn * lt z false gn := by cases z; exacts [cA_eq', cA_eq]
  rw [e, inc, inc, inc, mul_assoc]
  generalize ψ x = a; generalize ψ (x * lt z true gn) = b; generalize ψ _ = c
  revert a b c; decide

include h

lemma fin_cA : (Function.support (inc ψ cA)).Finite := by
  refine ((h true true).union (fin_shift (h true false) (lt true true gn))).subset fun x hx ↦ ?_
  by_contra hcon
  rw [mem_union, not_or] at hcon
  refine hx ?_
  rw [inc_cA true, Function.notMem_support.1 hcon.1, Function.notMem_support.1 hcon.2, add_zero]

/-- The sum with a function that is invariant under both letters of a factor. -/
lemma sum_factor {z : Bool} {k : A → ZMod 2} (hk : ∀ t x, k (x * lt z t gn) = k x) :
    ∑ᶠ x, inc ψ cA x * k x = 0 := by
  have e : ∀ x, inc ψ cA x * k x = inc ψ (lt z true gn) x * k x +
      inc ψ (lt z false gn) (x * lt z true gn) * k (x * lt z true gn) := fun x ↦ by
    rw [inc_cA z, add_mul, hk]
  rw [finsum_congr e, finsum_add_distrib (fin_mul (h z true) k)
    (fin_shift (fin_mul (h z false) k) _), sum_letter (h z true) (hk true),
    finsum_mul_right (fun x ↦ inc ψ (lt z false gn) x * k x), sum_letter (h z false) (hk false),
    add_zero]

/-- The increments along `c` are orthogonal to the functions that are invariant under `c`. -/
lemma sum_cA {k : A → ZMod 2} (hk : ∀ x, k (x * cA) = k x) : ∑ᶠ x, inc ψ cA x * k x = 0 := by
  have hk' : ∀ (i : ℤ) x, k (x * cA ^ i) = k x := by
    intro i
    induction i using Int.induction_on with
    | zero => intro x; rw [zpow_zero, mul_one]
    | succ n ih => intro x; rw [zpow_add_one, ← mul_assoc, hk, ih]
    | pred n ih =>
      intro x
      rw [← hk, mul_assoc, ← zpow_add_one, sub_add_cancel, ih]
  obtain ⟨a, -, h1, h2⟩ := exists_glue_a (fun _ ↦ 0) k (fun x i ↦ by
    rw [← cA_zpow, hk', sub_self, sub_self]) 0
  have h3 := sum_factor h (z := true) (k := a) fun t x ↦ by rw [lt, Bool.cond_true, h1]; simp
  have h4 := sum_factor h (z := false) (k := fun x ↦ a x + k x) fun t x ↦ by
    change a (x * aZ _) + k (x * aZ _) = _
    rw [h2]
    generalize a x = a; generalize k x = b; generalize k _ = c
    revert a b c; decide
  have e : ∀ x, inc ψ cA x * k x = inc ψ cA x * a x + inc ψ cA x * (a x + k x) := fun x ↦ by
    rw [← mul_add]; congr 1
    generalize a x = a; generalize k x = b
    revert a b; decide
  rw [finsum_congr e, finsum_add_distrib (fin_mul (fin_cA h) _) (fin_mul (fin_cA h) _), h3, h4,
    add_zero]

omit h in
/-- A telescoping sum along a coset of `⟨c⟩`. -/
lemma sum_range (x : A) (a : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range n, inc ψ cA (x * cA ^ (a + j)) = ψ (x * cA ^ (a + n)) + ψ (x * cA ^ a) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, Nat.cast_zero, add_zero, CharTwo.add_self_eq_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, inc, mul_assoc, ← zpow_add_one,
      show a + ((n + 1 : ℕ) : ℤ) = a + n + 1 by push_cast; ring]
    generalize ψ (x * cA ^ (a + n)) = b; generalize ψ (x * cA ^ a) = d
    generalize ψ (x * cA ^ (a + n + 1)) = c
    revert b c d; decide

omit h in
/-- A sum along a part of a coset of `⟨c⟩`. -/
lemma sum_part (x : A) (I : Set ℤ) (a : ℤ) (n : ℕ) (hI : ∀ i : ℤ, a ≤ i → i < a + n → i ∈ I)
    (h0 : ∀ i ∈ I, i < a ∨ a + n ≤ i → inc ψ cA (x * cA ^ i) = 0) :
    ∑ᶠ y, inc ψ cA y * indicator ((fun i : ℤ ↦ x * cA ^ i) '' I) 1 y =
      ψ (x * cA ^ (a + n)) + ψ (x * cA ^ a) := by
  have hinj : Function.Injective fun j : ℕ ↦ x * cA ^ (a + j) := fun i j hij ↦ by
    have := cA_zpow_injective (mul_left_cancel hij); omega
  rw [← sum_range, ← Finset.sum_image (f := fun y ↦ inc ψ cA y) (g := fun j : ℕ ↦ x * cA ^ (a + j))
    hinj.injOn, finsum_eq_sum_of_support_subset (s := (Finset.range n).image fun j : ℕ ↦
      x * cA ^ (a + j))]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    have := Finset.mem_range.1 hj
    rw [indicator_of_mem (mem_image_of_mem _ (hI _ (by omega) (by omega))), Pi.one_apply, mul_one]
  · intro y hy
    by_cases hyI : y ∈ (fun i : ℤ ↦ x * cA ^ i) '' I
    · obtain ⟨i, hi, rfl⟩ := hyI
      by_contra hcon
      refine hy ?_
      dsimp only
      rw [h0 i hi, zero_mul]
      by_contra hr
      push Not at hr
      refine hcon (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(i - a).toNat, ?_, ?_⟩))
      · exact Finset.mem_range.2 (by omega)
      · rw [show a + ((i - a).toNat : ℤ) = i by omega]
    · exact (hy (by dsimp only; rw [indicator_of_notMem hyI, mul_zero])).elim

/-- The increments along a coset of `⟨c⟩` vanish far away. -/
lemma exists_far (x : A) : ∃ n : ℕ, ∀ i : ℤ, n ≤ i ∨ i ≤ -n → inc ψ cA (x * cA ^ i) = 0 := by
  have hf : {i : ℤ | inc ψ cA (x * cA ^ i) ≠ 0}.Finite :=
    (fin_cA h).preimage ((mul_right_injective x).comp cA_zpow_injective).injOn
  obtain ⟨n, hn⟩ := (hf.image fun i : ℤ ↦ i.natAbs).bddAbove
  refine ⟨n + 1, fun i hi ↦ ?_⟩
  by_contra hcon
  have := hn ⟨i, hcon, rfl⟩
  change i.natAbs ≤ n at this
  omega

/-- The limits of the function along a coset of `⟨c⟩` in both directions agree. -/
lemma exists_lim (x : A) : ∃ l, ∃ n : ℕ, ∀ i : ℤ, n ≤ i ∨ i ≤ -n → ψ (x * cA ^ i) = l := by
  obtain ⟨n, hn⟩ := exists_far h x
  have hup : ∀ m : ℕ, ψ (x * cA ^ ((n : ℤ) + m)) = ψ (x * cA ^ (n : ℤ)) := fun m ↦ by
    have := sum_range (ψ := ψ) x n m
    rw [Finset.sum_eq_zero fun j _ ↦ hn _ (by omega)] at this
    exact z2_add_eq_zero.1 this.symm
  have hdn : ∀ m : ℕ, ψ (x * cA ^ (-(n : ℤ) - m)) = ψ (x * cA ^ (-(n : ℤ))) := fun m ↦ by
    have := sum_range (ψ := ψ) x (-(n : ℤ) - m) m
    rw [Finset.sum_eq_zero fun j hj ↦ hn _ (by have := Finset.mem_range.1 hj; omega),
      sub_add_cancel] at this
    exact (z2_add_eq_zero.1 this.symm).symm
  have h1 := sum_part (ψ := ψ) x univ (-(n : ℤ)) (2 * n) (fun _ _ _ ↦ mem_univ _)
    fun i _ hi ↦ hn i (by push_cast at hi; omega)
  rw [sum_cA h] at h1
  · have h2 := (z2_add_eq_zero.1 h1.symm).symm
    rw [show (-(n : ℤ) + (2 * n : ℕ)) = n by push_cast; ring] at h2
    refine ⟨ψ (x * cA ^ (n : ℤ)), n, fun i hi ↦ ?_⟩
    rcases le_total 0 i with h0 | h0
    · rw [← hup (i - n).toNat]; congr 3; omega
    · rw [← h2, ← hdn (-i - n).toNat]; congr 3; omega
  · intro y
    refine indicator_const_eq_indicator_const (c := (1 : ZMod 2)) ?_
    simp only [image_univ, mem_range]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i - 1, by rw [zpow_sub_one, ← mul_assoc, hi, mul_inv_cancel_right]⟩
    · rintro ⟨i, hi⟩; exact ⟨i + 1, by rw [zpow_add_one, ← mul_assoc, hi]⟩

/-! ## The limits do not depend on the coset -/

/-- The embeddings of the two factors. -/
def az (z : Bool) : C →* A := cond z aC aZ

omit h in
lemma az_ltr (z t : Bool) (u : Z3) : az z (ltr t u) = lt z t u := by cases z <;> rfl

omit h in
lemma az_injective (z : Bool) : Function.Injective (az z) := by
  cases z; exacts [aZ_injective, aC_injective]

/-- The elements of the factor `z` that do not begin with a letter of type `true`. -/
def half (z : Bool) : Set A := az z '' {w | pt true w = 1}

omit h in
lemma half_false (z : Bool) (y : A) :
    indicator (half z) (1 : A → ZMod 2) (y * lt z false gn) = indicator (half z) 1 y := by
  refine indicator_const_eq_indicator_const (c := (1 : ZMod 2)) ?_
  rw [← az_ltr]
  constructor
  · rintro ⟨w, hw, e⟩
    refine ⟨w * ltr false gn⁻¹, ?_, ?_⟩
    · rw [mem_ofPred, pt_mul_ne (by decide)]; exact hw
    · rw [map_mul, e, mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, mul_one]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w * ltr false gn, ?_, map_mul _ _ _⟩
    rw [mem_ofPred, pt_mul_ne (by decide)]; exact hw

omit h in
lemma half_true (z : Bool) (y : A) :
    indicator (half z) (1 : A → ZMod 2) (y * lt z true gn) = indicator (half z) 1 y +
      indicator {1} 1 y + indicator {(lt z true gn)⁻¹} 1 y := by
  have hmem : ∀ w, az z w ∈ half z ↔ pt true w = 1 := fun w ↦
    ⟨fun ⟨w', h1, h2⟩ ↦ az_injective z h2 ▸ h1, fun h ↦ ⟨w, h, rfl⟩⟩
  have e1 : ∀ w, az z w = 1 ↔ w = 1 := fun w ↦ map_eq_one_iff _ (az_injective z)
  have e2 : ∀ w, az z w = (lt z true gn)⁻¹ ↔ w = ltr true gn⁻¹ := fun w ↦ by
    rw [lt_inv, ← az_ltr, (az_injective z).eq_iff]
  by_cases hy : y ∈ (az z).range
  · obtain ⟨w, rfl⟩ := hy
    rw [← az_ltr, ← map_mul]
    simp only [indicator_apply, hmem, mem_singleton_iff, e1, az_ltr, e2, Pi.one_apply]
    by_cases hw : ∃ v, w = ltr true v
    · obtain ⟨v, rfl⟩ := hw
      have h3 : ∀ u : Z3, (ltr true v : C) = ltr true u ↔ v = u := fun u ↦
        ⟨fun e ↦ by rw [← pt_ltr true v, e, pt_ltr], fun e ↦ by rw [e]⟩
      have h4 : (ltr true v : C) = 1 ↔ v = 1 := by rw [← h3 1, map_one]
      simp only [← map_mul, pt_ltr, h3, h4]
      clear h3 h4 hmem e1 e2
      revert v; decide
    · push Not at hw
      rw [pt_mul_eq hw, ite_eq_right (hw gn⁻¹), add_zero]
      have h5 : w ≠ 1 := fun e ↦ hw 1 (by rw [e, map_one])
      simp only [h5, ite_false, add_zero]
  · have h1 : ∀ x ∈ (az z).range, y * x ∉ (az z).range := fun x hx h ↦
      hy ((Subgroup.mul_mem_cancel_right _ hx).1 h)
    have h2 : half z ⊆ (az z).range := by rintro _ ⟨w, -, rfl⟩; exact ⟨w, rfl⟩
    have h3 : lt z true gn ∈ (az z).range := ⟨_, az_ltr _ _ _⟩
    rw [indicator_of_notMem fun h ↦ h1 _ h3 (h2 h), indicator_of_notMem fun h ↦ hy (h2 h),
      indicator_of_notMem, indicator_of_notMem]
    · simp
    · rintro rfl; exact hy (inv_mem h3)
    · rintro rfl; exact hy (one_mem _)

omit h in
lemma sum_single (d : A → ZMod 2) (a : A) :
    ∑ᶠ y, d y * indicator ({a} : Set A) 1 y = d a := by
  rw [finsum_eq_single _ a, indicator_of_mem (mem_singleton a), Pi.one_apply, mul_one]
  intro y hy
  rw [indicator_of_notMem (by exact hy), mul_zero]

lemma sum_half (z : Bool) : ∑ᶠ y, inc ψ cA y * indicator (half z) 1 y =
    ψ cA + ψ ((lt z true gn)⁻¹ * cA) := by
  set s := lt z true gn with hs
  set t := lt z false gn with ht
  have hc : cA = s * t := by cases z; exacts [cA_eq', cA_eq]
  let g : A → ZMod 2 := fun y ↦ indicator (half z) 1 y + indicator {1} 1 y
  have hg : ∀ y, g (y * s) = g y := fun y ↦ by
    have e : indicator ({1} : Set A) (1 : A → ZMod 2) (y * s) = indicator {s⁻¹} 1 y :=
      indicator_const_eq_indicator_const (c := (1 : ZMod 2)) mul_eq_one_iff_eq_inv
    simp only [g]
    rw [e, half_true, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have e : ∀ y, inc ψ cA y * indicator (half z) 1 y = (inc ψ s y * g y +
      inc ψ s y * indicator {1} 1 y) + ((inc ψ t (y * s) * indicator (half z) 1 (y * s) +
      inc ψ t (y * s) * indicator {1} 1 y) + inc ψ t (y * s) * indicator {s⁻¹} 1 y) := fun y ↦ by
    simp only [g]
    rw [inc_cA z, half_true]
    generalize inc ψ s y = a; generalize inc ψ t (y * s) = b
    generalize indicator (half z) (1 : A → ZMod 2) y = c
    generalize indicator _ (1 : A → ZMod 2) y = d; generalize indicator _ (1 : A → ZMod 2) y = e
    revert a b c d e; decide
  have f1 := h z true
  have f2 := fin_shift (h z false) s
  have f3 := fin_shift (fin_mul (h z false) (indicator (half z) 1)) s
  rw [finsum_congr e, finsum_add_distrib, finsum_add_distrib (fin_mul f1 _) (fin_mul f1 _),
    finsum_add_distrib, finsum_add_distrib f3 (fin_mul f2 _), sum_letter (h z true) hg, sum_single,
    finsum_mul_right (fun y ↦ inc ψ t y * indicator (half z) 1 y),
    sum_letter (h z false) (half_false z), sum_single (fun y ↦ inc ψ t (y * s)),
    sum_single (fun y ↦ inc ψ t (y * s))]
  · rw [hc, inc, inc, inc, one_mul, inv_mul_cancel, inv_mul_cancel_left, one_mul]
    generalize ψ s = a; generalize ψ 1 = b; generalize ψ (s * t) = c; generalize ψ t = d
    revert a b c d; decide
  · exact (f3.union (fin_mul f2 _)).subset (Function.support_add _ _)
  · exact fin_mul f2 _
  · exact ((fin_mul f1 _).union (fin_mul f1 _)).subset (Function.support_add _ _)
  · exact (((f3.union (fin_mul f2 _)).subset (Function.support_add _ _)).union
      (fin_mul f2 _)).subset (Function.support_add _ _)

omit h in
lemma ray_mul (a y : A) : indicator ((fun i : ℤ ↦ a * cA ^ i) '' Iic 0) (1 : A → ZMod 2) (y * cA) =
    indicator ((fun i : ℤ ↦ a * cA ^ i) '' Iic 0) 1 y + indicator {a} 1 y := by
  by_cases hy : ∃ i : ℤ, y = a * cA ^ i
  · obtain ⟨i, rfl⟩ := hy
    have h1 : ∀ j : ℤ, a * cA ^ j ∈ (fun i : ℤ ↦ a * cA ^ i) '' Iic 0 ↔ j ≤ 0 := fun j ↦
      ⟨fun ⟨k, hk, e⟩ ↦ cA_zpow_injective (mul_left_cancel e) ▸ hk, fun h ↦ ⟨j, h, rfl⟩⟩
    have h2 : a * cA ^ i ∈ ({a} : Set A) ↔ i = 0 := by
      rw [mem_singleton_iff, mul_eq_left]
      exact ⟨fun e ↦ cA_zpow_injective (e.trans (zpow_zero _).symm), fun e ↦ by rw [e, zpow_zero]⟩
    rw [mul_assoc, ← zpow_add_one]
    simp only [indicator_apply, h1, h2, Pi.one_apply]
    rcases lt_trichotomy i 0 with h | rfl | h
    · rw [ite_eq_left (by omega), ite_eq_left h.le, ite_eq_right h.ne, add_zero]
    · decide
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h.ne', add_zero]
  · push Not at hy
    rw [indicator_of_notMem, indicator_of_notMem, indicator_of_notMem, add_zero]
    · intro e; exact hy 0 (by rw [zpow_zero, mul_one]; exact e)
    · rintro ⟨i, -, e⟩; exact hy i e.symm
    · rintro ⟨i, -, e⟩; exact hy (i - 1) (by rw [zpow_sub_one, ← mul_assoc]; exact (mul_inv_eq_of_eq_mul e).symm)

omit h in
/-- The sum along a half of a coset of `⟨c⟩`. -/
lemma sum_ray {a : A} {l : ZMod 2} {n : ℕ} (hn : ∀ i : ℤ, n ≤ i ∨ i ≤ -n → ψ (a * cA ^ i) = l) :
    ∑ᶠ y, inc ψ cA y * indicator ((fun i : ℤ ↦ a * cA ^ i) '' Iic 0) 1 y = ψ (a * cA) + l := by
  rw [sum_part a (Iic 0) (-(n : ℤ)) (n + 1) (fun i _ hi ↦ by rw [mem_Iic]; push_cast at hi; omega)
    fun i hi hi' ↦ ?_, hn (-(n : ℤ)) (by omega),
    show -(n : ℤ) + (n + 1 : ℕ) = 1 by push_cast; ring, zpow_one]
  rw [mem_Iic] at hi
  have hi' : i < -n := by push_cast at hi'; omega
  rw [inc, mul_assoc, ← zpow_add_one, hn i (by omega),
    hn (i + 1) (by omega), CharTwo.add_self_eq_zero]

/-- The limits along the cosets of `1` and of the inverse of a letter of type `true` agree. -/
lemma lim_one (z : Bool) {l l' : ZMod 2} {n n' : ℕ} (h1 : ∀ i : ℤ, n ≤ i ∨ i ≤ -n → ψ (1 * cA ^ i) = l)
    (h2 : ∀ i : ℤ, n' ≤ i ∨ i ≤ -n' → ψ ((lt z true gn)⁻¹ * cA ^ i) = l') : l = l' := by
  have hc : cA = lt z true gn * lt z false gn := by cases z; exacts [cA_eq', cA_eq]
  let P : Set A := (fun i : ℤ ↦ 1 * cA ^ i) '' Iic 0
  let Q : Set A := (fun i : ℤ ↦ (lt z true gn)⁻¹ * cA ^ i) '' Iic 0
  have hk := sum_cA h (k := fun y ↦ indicator (half z) 1 y + (indicator P 1 y + indicator Q 1 y))
    fun y ↦ by
      have e : indicator (half z) (1 : A → ZMod 2) (y * cA) =
          indicator (half z) 1 (y * lt z true gn) := by rw [hc, ← mul_assoc, half_false]
      rw [e, half_true, ray_mul, ray_mul]
      generalize indicator (half z) (1 : A → ZMod 2) y = a
      generalize indicator P (1 : A → ZMod 2) y = b
      generalize indicator Q (1 : A → ZMod 2) y = c
      generalize indicator _ (1 : A → ZMod 2) y = d; generalize indicator _ (1 : A → ZMod 2) y = e
      revert a b c d e; decide
  have f := fin_cA h
  simp only [mul_add] at hk
  rw [finsum_add_distrib (fin_mul f _) (((fin_mul f _).union (fin_mul f _)).subset
    (Function.support_add _ _)), finsum_add_distrib (fin_mul f _) (fin_mul f _), sum_half h,
    sum_ray h1, sum_ray h2, one_mul] at hk
  generalize ψ cA = a at hk; generalize ψ _ = b at hk
  clear h1 h2
  revert a b l l'; decide

/-- The limit along the coset of `x`. -/
def lim (x : A) : ZMod 2 := (exists_lim h x).choose

lemma lim_spec (x : A) : ∃ n : ℕ, ∀ i : ℤ, n ≤ i ∨ i ≤ -n → ψ (x * cA ^ i) = lim h x :=
  (exists_lim h x).choose_spec

lemma lim_eq {x : A} {l : ZMod 2} {n : ℕ} (hn : ∀ i : ℤ, n ≤ i ∨ i ≤ -n → ψ (x * cA ^ i) = l) :
    lim h x = l := by
  obtain ⟨m, hm⟩ := lim_spec h x
  rw [← hm (n + m : ℕ) (by omega),
    hn (n + m : ℕ) (by omega)]

lemma lim_cA (x : A) : lim h (x * cA) = lim h x := by
  obtain ⟨m, hm⟩ := lim_spec h x
  refine lim_eq h (n := m + 1) fun i hi ↦ ?_
  rw [mul_assoc, ← zpow_one_add, hm _ (by push_cast at hi; omega)]

lemma lim_lt (z t : Bool) (x : A) : lim h (x * lt z t gn) = lim h x := by
  have h1 : ∀ x, lim h (x * (lt z true gn)⁻¹) = lim h x := by
    intro x
    obtain ⟨n, hn⟩ := lim_spec h x
    obtain ⟨m, hm⟩ := lim_spec h (x * (lt z true gn)⁻¹)
    refine (lim_one (ψ := fun y ↦ ψ (x * y)) (fun z t ↦ ?_) z (n := n) (n' := m)
      (fun i hi ↦ by rw [one_mul]; exact hn i hi)
      fun i hi ↦ by rw [← mul_assoc]; exact hm i hi).symm
    refine ((h z t).preimage (mul_right_injective x).injOn).subset fun y hy ↦ ?_
    rw [mem_preimage, Function.mem_support, inc, mul_assoc]; exact hy
  have h2 : ∀ x, lim h (x * lt z true gn) = lim h x := fun x ↦ by rw [← h1, mul_inv_cancel_right]
  cases t
  · have e : lt z false gn = (lt z true gn)⁻¹ * cA := by
      have hc : cA = lt z true gn * lt z false gn := by cases z; exacts [cA_eq', cA_eq]
      rw [hc, inv_mul_cancel_left]
    rw [e, ← mul_assoc, lim_cA, h1]
  · exact h2 x

lemma lim_const (x : A) : lim h x = lim h 1 := by
  have h1 : ∀ z c x, lim h (x * az z c) = lim h x := fun z c ↦ by
    induction c using c_induction with
    | h1 => intro x; rw [map_one, mul_one]
    | h2 g t u ih =>
      intro x
      rw [map_mul, ← mul_assoc, az_ltr, inv_lt (fun y ↦ lim_lt h z t y), ih]
  induction x using a_induction with
  | h1 => rfl
  | h2 x c ih => exact (h1 true c x).trans ih
  | h3 x c ih => exact (h1 false c x).trans ih

/-- **`A` has one end.** A function with finite increments is constant outside a finite set. -/
theorem finite_or_cofinite : ∃ c, {x | ψ x ≠ c}.Finite := by
  refine ⟨lim h 1, ?_⟩
  let D := Function.support (inc ψ cA)
  have hD : D.Finite := fin_cA h
  have hsub : {x | ψ x ≠ lim h 1} ⊆ ⋃ q ∈ D ×ˢ D, {x | ∃ j k : ℕ, q.1 * cA ^ j = x ∧
      x * cA ^ k = q.2} := by
    intro x hx
    rw [mem_ofPred, ← lim_const h x] at hx
    obtain ⟨n, hn⟩ := lim_spec h x
    have hup : ∃ k : ℕ, inc ψ cA (x * cA ^ (k : ℤ)) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have := sum_range (ψ := ψ) x 0 n
      rw [Finset.sum_eq_zero fun j _ ↦ by rw [zero_add]; exact hcon j, zero_add, zpow_zero, mul_one,
        hn n (by omega)] at this
      exact hx (z2_add_eq_zero.1 this.symm).symm
    have hdn : ∃ k : ℕ, inc ψ cA (x * cA ^ (-(k : ℤ))) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have := sum_range (ψ := ψ) x (-n) n
      rw [Finset.sum_eq_zero fun j hj ↦ by
        have := Finset.mem_range.1 hj
        have := hcon (n - j)
        rwa [show -((n - j : ℕ) : ℤ) = -(n : ℤ) + j by omega] at this,
        neg_add_cancel, zpow_zero, mul_one, hn (-n) (by omega)] at this
      exact hx (z2_add_eq_zero.1 this.symm)
    obtain ⟨k, hk⟩ := hup
    obtain ⟨j, hj⟩ := hdn
    refine mem_iUnion₂.2 ⟨(x * cA ^ (-(j : ℤ)), x * cA ^ (k : ℤ)), ⟨hj, hk⟩, j, k, ?_, ?_⟩
    · rw [zpow_neg, zpow_natCast, inv_mul_cancel_right]
    · rw [zpow_natCast]
  refine ((hD.prod hD).biUnion fun q _ ↦ ?_).subset hsub
  by_cases hq : ∃ m : ℕ, q.1 * cA ^ m = q.2
  · obtain ⟨m, hm⟩ := hq
    refine ((finite_Iic m).image fun j ↦ q.1 * cA ^ j).subset ?_
    rintro x ⟨j, k, rfl, h2⟩
    refine ⟨j, ?_, rfl⟩
    rw [← hm, mul_assoc, ← pow_add, mul_right_inj, ← zpow_natCast, ← zpow_natCast] at h2
    have := cA_zpow_injective h2
    rw [mem_Iic]; omega
  · refine finite_empty.subset ?_
    rintro x ⟨j, k, rfl, h2⟩
    exact hq ⟨j + k, by rw [pow_add, ← mul_assoc, h2]⟩

end Fin

end

end UniquenessThresholdSpanningTrees
