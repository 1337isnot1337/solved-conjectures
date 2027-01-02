import Conjectures.GilbreathPrimeWindowSieve.Sieve
import Conjectures.GilbreathPrimeWindowSieve.Fraction

/-!
# Consequences: rare small and two-valued row blocks

* `block_fraction_bound`: for fixed depth `r`, length `w` and target sizes `≤ T`, the fraction
  of the primes `p_i ≤ X` starting a row block `arr r i, …, arr r (i+w-1)` with entries in
  prescribed sets is `≪ (log X)^{-w/(r+1)} (1 + log log log X)^{r+w+1}`;
* `two_valued_fraction_bound`: the same for blocks whose `w ≥ 2` entries all lie in `{0, d}`
  for some `d`, with exponent `(w-1)/(r+2)`;
* `typical_entry_large`: at any fixed depth, the fraction of entries `≤ A` tends to `0`.
The fractions are taken relative to `π(X)`.
-/

namespace GilbreathPrimeWindowSieve

open Finset Real Filter Asymptotics Topology
open scoped Classical

/-- Number of starts `1 ≤ i`, `p_i ≤ X`, with `arr r (i + l) ∈ Bs l` for all `l < w`. -/
noncomputable def blockCount (r w : ℕ) (Bs : Fin w → Finset ℤ) (X : ℝ) : ℕ :=
  ((Icc 1 ⌊X⌋₊).filter fun i => (nthPrime i : ℝ) ≤ X ∧ ∀ l : Fin w, arr r (i + l) ∈ Bs l).card

/-- Number of starts `1 ≤ i`, `p_i ≤ X`, whose depth-`r` row block of length `w` takes values
in `{0, d}` for a single `d`. -/
noncomputable def twoValuedCount (r w : ℕ) (X : ℝ) : ℕ :=
  ((Icc 1 ⌊X⌋₊).filter fun i => (nthPrime i : ℝ) ≤ X ∧
    ∃ d : ℤ, ∀ l, l < w → arr r (i + l) = 0 ∨ arr r (i + l) = d).card

/-- Conditions for a row block. -/
def blockCond (r w : ℕ) (Bs : Fin w → Finset ℤ) (l : Fin w) : Cond (r + w) where
  depth := r
  endpoint := l + r
  depth_le := by omega
  endpoint_lt := by have := l.2; omega
  target := fun _ => Bs l

theorem blockCount_eq (r w : ℕ) (Bs : Fin w → Finset ℤ) (X : ℝ) :
    blockCount r w Bs X = startCount (blockCond r w Bs) X := by
  unfold blockCount startCount
  congr 1
  apply filter_congr
  intro i _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro l
  rw [Cond.holds_iff]
  simp [blockCond]

theorem sieve_expr_nonneg {X H : ℝ} (hX : 2 ≤ X) (hH : 2 ≤ H) (m n : ℕ) (P : ℝ) (hP : 0 ≤ P) :
    0 ≤ X / H + √X + X * H ^ m / Real.log X ^ n *
      (1 + Real.log (Real.log (3 * H))) ^ n * P := by
  have h1 := Real.log_nonneg (one_le_log_three_mul hH)
  have h2 : 0 < Real.log X := Real.log_pos (by linarith)
  have : 0 ≤ H ^ m := by positivity
  have : 0 ≤ X / H := by positivity
  positivity

/-- Generic form: the sieve bound for `s` conditions on `k = s + d - 1` gaps with targets of
size `≤ T` gives the fraction bound with exponent `s/d`. -/
theorem generic_fraction_bound (hSel : SelbergPrimeTupleUpperBound) (k s d T : ℕ) (hd : 1 ≤ d)
    (hksd : k + 1 = s + d) : ∃ C X₁ : ℝ, 0 ≤ C ∧ ∀ X : ℝ, X₁ ≤ X →
      ∀ cs : Fin s → Cond k, Function.Injective (fun j => (cs j).endpoint) →
      (∀ j l, ((cs j).target l).card ≤ T) →
        (startCount cs X : ℝ) / Nat.primeCounting ⌊X⌋₊ ≤
          C * Real.log X ^ (-((s : ℝ) / d)) * (1 + Real.log (Real.log (Real.log X))) ^ (k + 1) := by
  obtain ⟨C, X0, hsb⟩ := sieve_bound hSel k
  obtain ⟨C', X1, hfr⟩ := fraction_core k s d hd hksd (max C 0) ((T : ℝ) ^ s)
    (le_max_right _ _) (by positivity)
  have hC' : 0 ≤ C' := by
    -- evaluate at a large point with `n = 0`
    obtain ⟨h2, hHX, hn⟩ := hfr (max X1 (max X0 100)) (le_max_left _ _)
    set X := max X1 (max X0 100)
    have hX100 : (100 : ℝ) ≤ X := le_trans (le_max_right _ _) (le_max_right _ _)
    have h := hn 0 (mul_nonneg (le_max_right _ _) (sieve_expr_nonneg (by linarith) h2 _ _ _
      (by positivity)))
    rw [zero_div] at h
    have hy : 0 < Real.log X := Real.log_pos (by linarith)
    have hlll : 0 < (1 + Real.log (Real.log (Real.log X))) ^ (k + 1) := by
      apply pow_pos
      have : 0 ≤ Real.log (Real.log (Real.log X)) := by
        apply Real.log_nonneg
        rw [← Real.log_exp 1]
        apply Real.log_le_log (exp_pos 1)
        rw [← Real.log_exp (exp 1)]
        apply Real.log_le_log (exp_pos _)
        have h3 : exp (exp 1) ≤ exp 3 := exp_le_exp.2 (by have := Real.exp_one_lt_d9; linarith)
        have h4 : exp 3 ≤ 100 := by
          have := Real.exp_one_lt_d9
          have e : exp 3 = exp 1 * exp 1 * exp 1 := by rw [← exp_add, ← exp_add]; norm_num
          have h1 : exp 1 ≤ 3 := by linarith
          have : exp 1 * exp 1 ≤ 3 * 3 := mul_le_mul h1 h1 (by positivity) (by norm_num)
          have : exp 1 * exp 1 * exp 1 ≤ 3 * 3 * 3 := mul_le_mul this h1 (by positivity) (by norm_num)
          rw [e]; linarith
        linarith
      linarith
    have hpos : 0 < Real.log X ^ (-((s : ℝ) / d)) := by positivity
    by_contra hneg
    push Not at hneg
    have : C' * Real.log X ^ (-((s : ℝ) / d)) * (1 + Real.log (Real.log (Real.log X))) ^ (k + 1) < 0 := by
      have := mul_neg_of_neg_of_pos hneg hpos
      exact mul_neg_of_neg_of_pos this hlll
    linarith
  refine ⟨C', max X0 X1, hC', ?_⟩
  intro X hX cs hinj hT
  have hX0 : X0 ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : X1 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hH2, hHX, hn⟩ := hfr X hX1
  have hX2 : 2 ≤ X := le_trans hH2 hHX
  apply hn
  have h := hsb X hX0 _ hH2 hHX s cs hinj (fun _ => T) hT
  rw [prod_const, card_univ, Fintype.card_fin] at h
  refine le_trans h ?_
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (sieve_expr_nonneg hX2 hH2 _ _ _ (by positivity))

/-- **Small row blocks are rare.** Assuming the Selberg sieve bound: for fixed depth `r`,
length `w` and size bound `T` there are `C, X₁` such that for `X ≥ X₁` and all target sets
`B_0, …, B_{w-1}` of at most `T` integers, the fraction of the primes `≤ X` at which the row
block lies in the targets is at most `C (log X)^{-w/(r+1)} (1 + log log log X)^{r+w+1}`. -/
theorem block_fraction_bound (hSel : SelbergPrimeTupleUpperBound) (r w T : ℕ) :
    ∃ C X₁ : ℝ, 0 ≤ C ∧ ∀ X : ℝ, X₁ ≤ X → ∀ Bs : Fin w → Finset ℤ, (∀ l, (Bs l).card ≤ T) →
      (blockCount r w Bs X : ℝ) / Nat.primeCounting ⌊X⌋₊ ≤
        C * Real.log X ^ (-((w : ℝ) / (r + 1))) *
          (1 + Real.log (Real.log (Real.log X))) ^ (r + w + 1) := by
  obtain ⟨C, X₁, hC, h⟩ := generic_fraction_bound hSel (r + w) w (r + 1) T (by omega) (by omega)
  refine ⟨C, X₁, hC, fun X hX Bs hBs => ?_⟩
  rw [blockCount_eq]
  have := h X hX (blockCond r w Bs) (fun a b hab => Fin.ext (by
    simp only [blockCond] at hab; omega)) (fun j _ => hBs j)
  have e : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
  rw [e] at this
  exact this

/-- Extract the gaps from the list of the first gaps of a window. -/
def listFn (L : List ℤ) : ℕ → ℤ := fun t => L.getD t 0

theorem listFn_ofFn {n : ℕ} (g : ℕ → ℤ) {t : ℕ} (ht : t < n) :
    listFn (List.ofFn fun u : Fin n => g u) t = g t := by
  simp [listFn, List.getD_eq_getElem?_getD, ht]

/-- The conditions for a two-valued block whose first nonzero entry is at `f`: entries
before `f` vanish, entries after `f` lie in `{0, entry f}` (a target that depends on earlier
gaps only). -/
def pivotCond (r w : ℕ) (f : Fin (w + 1)) (j : Fin w) : Cond (r + (w + 1)) where
  depth := r
  endpoint := f.succAbove j + r
  depth_le := by omega
  endpoint_lt := by have := (f.succAbove j).2; omega
  target := if ((f.succAbove j : Fin (w + 1)) : ℕ) < f then fun _ => {0}
    else fun L => {0, absDiff (listFn L) r f}

/-- **Two-valued row blocks are rare.** Assuming the Selberg sieve bound: for fixed `r` and
`w ≥ 2` there are `C, X₁` such that for `X ≥ X₁` the fraction of the primes `≤ X` starting a
depth-`r` row block of length `w` with all entries in `{0, d}` for some `d` is at most
`C (log X)^{-(w-1)/(r+2)} (1 + log log log X)^{r+w+1}`. -/
theorem two_valued_fraction_bound (hSel : SelbergPrimeTupleUpperBound) (r w : ℕ) (hw : 2 ≤ w) :
    ∃ C X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
      (twoValuedCount r w X : ℝ) / Nat.primeCounting ⌊X⌋₊ ≤
        C * Real.log X ^ (-(((w : ℝ) - 1) / (r + 2))) *
          (1 + Real.log (Real.log (Real.log X))) ^ (r + w + 1) := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  obtain ⟨CZ, XZ, hCZ, hZ⟩ := block_fraction_bound hSel r (w' + 1) 1
  obtain ⟨CF, XF, hCF, hF⟩ := generic_fraction_bound hSel (r + (w' + 1)) w' (r + 2) 2
    (by omega) (by omega)
  refine ⟨CZ + (w' + 1) * CF, max (max XZ XF) 100, ?_⟩
  intro X hX
  have hXZ : XZ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXF : XF ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX100 : 100 ≤ X := le_trans (le_max_right _ _) hX
  have hπ : 0 < (Nat.primeCounting ⌊X⌋₊ : ℝ) :=
    lt_of_lt_of_le (by have : 0 < Real.log X := Real.log_pos (by linarith); positivity)
      (pi_lower hX100)
  set Z : Fin (w' + 1) → Finset ℤ := fun _ => {0}
  -- the covering
  set U := (Icc 1 ⌊X⌋₊).filter fun i => (nthPrime i : ℝ) ≤ X ∧
    ∃ d : ℤ, ∀ l, l < w' + 1 → arr r (i + l) = 0 ∨ arr r (i + l) = d
  set V0 := (Icc 1 ⌊X⌋₊).filter fun i => (nthPrime i : ℝ) ≤ X ∧
    ∀ l : Fin (w' + 1), arr r (i + l) ∈ Z l
  set V : Fin (w' + 1) → Finset ℕ := fun f => (Icc 1 ⌊X⌋₊).filter fun i =>
    (nthPrime i : ℝ) ≤ X ∧ ∀ j, (pivotCond r w' f j).holds fun t => gap (i + t)
  have hcover : U ⊆ V0 ∪ univ.biUnion V := by
    intro i hi
    obtain ⟨hIcc, hpX, d, hd⟩ := mem_filter.1 hi
    by_cases hall : ∀ l : Fin (w' + 1), arr r (i + l) = 0
    · exact mem_union_left _ (mem_filter.2 ⟨hIcc, hpX, fun l => by simp [Z, hall l]⟩)
    · push Not at hall
      have hex : ∃ l, l < w' + 1 ∧ arr r (i + l) ≠ 0 := by
        obtain ⟨l, hl⟩ := hall; exact ⟨l, l.2, hl⟩
      set f0 := Nat.find hex
      have hf0 := Nat.find_spec hex
      have hmin : ∀ l, l < f0 → arr r (i + l) = 0 := by
        intro l hl
        by_contra hne
        exact Nat.find_min hex hl ⟨by have := hf0.1; omega, hne⟩
      set f : Fin (w' + 1) := ⟨f0, hf0.1⟩
      have hfd : arr r (i + f0) = d := (hd f0 hf0.1).resolve_left hf0.2
      refine mem_union_right _ (mem_biUnion.2 ⟨f, mem_univ _, mem_filter.2 ⟨hIcc, hpX, ?_⟩⟩)
      intro j
      rw [Cond.holds_iff]
      set l := f.succAbove j
      have hlf : (l : ℕ) ≠ f0 := by
        intro h; exact Fin.succAbove_ne f j (Fin.ext h)
      simp only [pivotCond, Nat.add_sub_cancel]
      by_cases hlt : (l : ℕ) < f0
      · have : ((f.succAbove j : Fin (w' + 1)) : ℕ) < f := hlt
        simp only [this, ite_true, mem_singleton]
        exact hmin l hlt
      · have : ¬ ((f.succAbove j : Fin (w' + 1)) : ℕ) < f := hlt
        simp only [this, ite_false, mem_insert, mem_singleton]
        have hent : absDiff (listFn (List.ofFn fun u : Fin (l + r) => gap (i + u))) r f0 =
            arr r (i + f0) := by
          unfold arr
          rw [← absDiff_shift]
          apply absDiff_congr
          intro t _ ht2
          exact listFn_ofFn (fun u => gap (i + u)) (by omega)
        change arr r (i + l) = 0 ∨ arr r (i + l) = absDiff (listFn
          (List.ofFn fun u : Fin (l + r) => gap (i + u))) r f0
        rw [hent, hfd]
        exact hd l l.2
  have hcard : (U.card : ℝ) ≤ V0.card + ∑ f, ((V f).card : ℝ) := by
    have h1 := card_le_card hcover
    have h2 := card_union_le V0 (univ.biUnion V)
    have h3 : (univ.biUnion V).card ≤ ∑ f, (V f).card := card_biUnion_le
    have : U.card ≤ V0.card + ∑ f, (V f).card := by omega
    exact_mod_cast this
  -- the bounds
  set y := Real.log X
  have hy1 : 1 ≤ y := by
    rw [← Real.log_exp 1]; apply Real.log_le_log (exp_pos 1)
    have := Real.exp_one_lt_d9; linarith
  set L3 := (1 + Real.log (Real.log y)) ^ (r + (w' + 1) + 1)
  have hL3 : 0 ≤ L3 := by
    apply pow_nonneg
    have : 0 ≤ Real.log (Real.log y) := by
      apply Real.log_nonneg
      rw [← Real.log_exp 1]; apply Real.log_le_log (exp_pos 1)
      rw [← Real.log_exp (exp 1)]; apply Real.log_le_log (exp_pos _)
      have h3 : exp (exp 1) ≤ exp 3 := exp_le_exp.2 (by have := Real.exp_one_lt_d9; linarith)
      have h4 : exp 3 ≤ 100 := by
        have := Real.exp_one_lt_d9
        have e : exp 3 = exp 1 * exp 1 * exp 1 := by rw [← exp_add, ← exp_add]; norm_num
        have h1 : exp 1 ≤ 3 := by linarith
        have : exp 1 * exp 1 ≤ 3 * 3 := mul_le_mul h1 h1 (by positivity) (by norm_num)
        have : exp 1 * exp 1 * exp 1 ≤ 3 * 3 * 3 := mul_le_mul this h1 (by positivity) (by norm_num)
        rw [e]; linarith
      linarith
    linarith
  set e1 := y ^ (-(((w' : ℝ) + 1) / (r + 1)))
  set e2 := y ^ (-((w' : ℝ) / ((r : ℝ) + 2)))
  have he12 : e1 ≤ e2 := by
    apply Real.rpow_le_rpow_of_exponent_le hy1
    rw [neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hZb : (V0.card : ℝ) / Nat.primeCounting ⌊X⌋₊ ≤ CZ * e2 * L3 := by
    have h := hZ X hXZ Z (fun l => by simp [Z])
    have : (blockCount r (w' + 1) Z X : ℝ) = V0.card := by rfl
    rw [this] at h
    refine le_trans h ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he12 hCZ) hL3
  have hFb : ∀ f, ((V f).card : ℝ) / Nat.primeCounting ⌊X⌋₊ ≤ CF * e2 * L3 := by
    intro f
    have hinj : Function.Injective fun j => (pivotCond r w' f j).endpoint := by
      intro a b hab
      simp only [pivotCond] at hab
      exact Fin.succAbove_right_injective (p := f) (Fin.ext (by omega))
    have hT : ∀ j L, ((pivotCond r w' f j).target L).card ≤ 2 := by
      intro j L
      simp only [pivotCond]
      split_ifs
      · simp
      · exact le_trans (card_insert_le _ _) (by simp)
    have h := hF X hXF (pivotCond r w' f) hinj hT
    have e : (startCount (pivotCond r w' f) X : ℝ) = (V f).card := by rfl
    rw [e] at h
    push_cast at h
    exact h
  have hU : (twoValuedCount r (w' + 1) X : ℝ) = U.card := rfl
  rw [hU]
  calc (U.card : ℝ) / Nat.primeCounting ⌊X⌋₊
      ≤ (V0.card + ∑ f, ((V f).card : ℝ)) / Nat.primeCounting ⌊X⌋₊ :=
        div_le_div_of_nonneg_right hcard hπ.le
    _ = (V0.card : ℝ) / Nat.primeCounting ⌊X⌋₊ +
          ∑ f, ((V f).card : ℝ) / Nat.primeCounting ⌊X⌋₊ := by rw [add_div, sum_div]
    _ ≤ CZ * e2 * L3 + ∑ _f : Fin (w' + 1), CF * e2 * L3 :=
        add_le_add hZb (sum_le_sum fun f _ => hFb f)
    _ = (CZ + (w' + 1) * CF) * e2 * L3 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ = _ := by
        have e : ((↑(w' + 1) : ℝ) - 1) = (w' : ℝ) := by push_cast; ring
        rw [e]


theorem tendsto_rpow_neg_mul_loglog_pow {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    Tendsto (fun y : ℝ => y ^ (-ε) * (1 + Real.log (Real.log y)) ^ m) atTop (𝓝 0) := by
  have hlo := (isLittleO_log_rpow_rpow_atTop (m : ℝ) hε).tendsto_div_nhds_zero
  have hup : Tendsto (fun y : ℝ => 2 ^ m * (Real.log y ^ (m : ℝ) / y ^ ε)) atTop (𝓝 0) := by
    have := hlo.const_mul (2 ^ m); rwa [mul_zero] at this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [eventually_ge_atTop (exp 1)] with y hy
    have hy0 : 0 < y := lt_of_lt_of_le (exp_pos 1) hy
    have hly : 1 ≤ Real.log y := by rw [← Real.log_exp 1]; exact Real.log_le_log (exp_pos 1) hy
    have : 0 ≤ Real.log (Real.log y) := Real.log_nonneg hly
    positivity
  · filter_upwards [eventually_ge_atTop (exp 1)] with y hy
    have hy0 : 0 < y := lt_of_lt_of_le (exp_pos 1) hy
    have hly : 1 ≤ Real.log y := by rw [← Real.log_exp 1]; exact Real.log_le_log (exp_pos 1) hy
    have h0 : 0 ≤ Real.log (Real.log y) := Real.log_nonneg hly
    have h1 : Real.log (Real.log y) ≤ Real.log y := by
      have := Real.log_le_sub_one_of_pos (show 0 < Real.log y by linarith); linarith
    have hb : (1 + Real.log (Real.log y)) ^ m ≤ (2 * Real.log y) ^ m :=
      pow_le_pow_left₀ (by linarith) (by linarith) m
    rw [mul_pow] at hb
    rw [Real.rpow_neg hy0.le, Real.rpow_natCast]
    have hyε : 0 < y ^ ε := Real.rpow_pos_of_pos hy0 ε
    rw [show 2 ^ m * (Real.log y ^ m / y ^ ε) = (y ^ ε)⁻¹ * (2 ^ m * Real.log y ^ m) by
      field_simp]
    exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- **A typical entry at any fixed depth is large.** Assuming the Selberg sieve bound: for every
depth `r` and every bound `A`, the fraction of the primes `p_i ≤ X` (`i ≥ 1`) with
`arr r i ≤ A` tends to `0`. -/
theorem typical_entry_large (hSel : SelbergPrimeTupleUpperBound) (r : ℕ) (A : ℤ) :
    Tendsto (fun X : ℝ => ((((Icc 1 ⌊X⌋₊).filter fun i =>
        (nthPrime i : ℝ) ≤ X ∧ arr r i ≤ A).card : ℕ) : ℝ) / Nat.primeCounting ⌊X⌋₊)
      atTop (𝓝 0) := by
  classical
  obtain ⟨C, X₁, hC, hb⟩ := block_fraction_bound hSel r 1 (A.toNat + 1)
  set Bs : Fin 1 → Finset ℤ := fun _ => Icc 0 A
  have hBs : ∀ l, (Bs l).card ≤ A.toNat + 1 := by
    intro l; simp only [Bs, Int.card_Icc]; omega
  have hε : (0 : ℝ) < (1 : ℝ) / (r + 1) := by positivity
  have hg : Tendsto (fun X : ℝ => C * Real.log X ^ (-((1 : ℝ) / (r + 1))) *
      (1 + Real.log (Real.log (Real.log X))) ^ (r + 1 + 1)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_mul_loglog_pow hε (r + 1 + 1)).comp
      Real.tendsto_log_atTop).const_mul C
    rw [mul_zero] at this
    refine this.congr fun X => ?_
    simp only [Function.comp]; ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
  · filter_upwards with X
    positivity
  · filter_upwards [eventually_ge_atTop X₁] with X hX
    have h := hb X hX Bs hBs
    push_cast at h
    refine le_trans ?_ h
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold blockCount
    exact_mod_cast card_le_card (by
      intro i hi
      rw [mem_filter] at hi ⊢
      refine ⟨hi.1, hi.2.1, fun l => ?_⟩
      have hl : (l : ℕ) = 0 := by have := l.2; omega
      rw [hl, Nat.add_zero]
      have hi1 : 1 ≤ i := (mem_Icc.1 hi.1).1
      have hnn : 0 ≤ arr r i := by
        cases r with
        | zero => exact (gap_spec hi1).2
        | succ r => exact abs_nonneg _
      exact mem_Icc.2 ⟨hnn, hi.2.2⟩)

end GilbreathPrimeWindowSieve
