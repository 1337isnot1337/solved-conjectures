import Conjectures.GorensteinFourSI.Kernel

/-!
# A form over the ground field

The fixed forms killed by the generic linear form span a large space. Contraction by a second
general form makes the whole fixed space too large for the space of binary equations, unless the
binary form of the long row is the restriction of a form over the ground field.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form hilbertFunction)
open ZanelloLevelFirstHalf (quo finrank_quo_add finrank_map_add mul_mem_pol)

section Sums

theorem sum_min_eq_rows (b n : ℕ) :
    ∑ v ∈ Finset.range n, min (v + 1) b = ∑ j ∈ Finset.range b, (n - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : ∀ b, ∑ j ∈ Finset.range b, (n + 1 - j) =
        ∑ j ∈ Finset.range b, (n - j) + min (n + 1) b := by
      intro b
      induction b with
      | zero => simp
      | succ b ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; omega
    exact (h b).symm

theorem sum_rows_eq (b n : ℕ) : ∑ l ∈ Finset.range n, ∑ v ∈ Finset.range (l + 1), min (v + 1) b =
    ∑ j ∈ Finset.range b, tri (n - j) := by
  simp only [sum_min_eq_rows]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  induction n with
  | zero => simp [tri_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.lt_or_ge n j with h | h
    · rw [show n + 1 - j = 0 by omega, show n - j = 0 by omega, tri_zero]
    · rw [show n + 1 - j = n - j + 1 by omega, tri_succ]

theorem sum_sub_eq {b n : ℕ} (h : b ≤ n + 1) :
    ∑ j ∈ Finset.range b, (n - j) + tri (b - 1) = b * n := by
  induction b with
  | zero => simp [tri_zero]
  | succ b ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, add_mul, ← ih (by omega)]
    rcases b with _ | b
    · simp [tri_zero]
    · rw [tri_succ, Nat.add_sub_cancel]
      omega

/-- The upper bound for the dimension of the fixed space is below the lower bound. -/
theorem sum_upper_lt {q b : ℕ} {R : Multiset ℕ} (hq : 2 * b < q) (hR : R.sum ≤ b) (hb : 1 ≤ b) :
    ∑ l ∈ Finset.range (R.sum - 1), (tri (q - (l + 1)) + (R.map fun x => tri (x - (l + 1))).sum) <
      ∑ j ∈ Finset.range b, tri (q + (b - 1) / 2 + 1 - j) := by
  set c := (b - 1) / 2 with hc
  have h1 : ∑ l ∈ Finset.range (R.sum - 1), (R.map fun x => tri (x - (l + 1))).sum ≤ tet b := by
    rw [finset_sum_multiset_sum]
    refine (multiset_sum_mono R (g := tet) fun x hx => ?_).trans ((sum_tet_le R).trans (tet_mono hR))
    clear hx
    generalize R.sum - 1 = m
    induction m generalizing x with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ']
      rcases x with _ | x
      · simp [tri_zero]
      · have h2 := ih x
        rw [tet_succ, zero_add, Nat.add_sub_cancel]
        simp only [show ∀ l, x + 1 - (l + 1 + 1) = x - (l + 1) by omega]
        omega
  have h2 : ∑ l ∈ Finset.range (R.sum - 1), tri (q - (l + 1)) ≤
      ∑ l ∈ Finset.range (b - 1), tri (q - (l + 1)) :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
  have h3 : ∑ j ∈ Finset.range b, tri (q - j) + (c + 1) * ∑ j ∈ Finset.range b, (q - j) ≤
      ∑ j ∈ Finset.range b, tri (q + c + 1 - j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [show q + c + 1 - j = q - j + (c + 1) by omega, tri_add]
    have : (c + 1) * (q - j) = (q - j) * (c + 1) := mul_comm _ _
    omega
  have h4 : ∑ j ∈ Finset.range b, tri (q - j) =
      ∑ l ∈ Finset.range (b - 1), tri (q - (l + 1)) + tri q := by
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
    rw [Finset.sum_range_succ', Nat.add_sub_cancel, Nat.sub_zero]
  have h5 := sum_sub_eq (show b ≤ q + 1 by omega)
  have h6 := two_mul_tri (b - 1)
  have h7 : tet b < tri q + (c + 1) * ∑ j ∈ Finset.range b, (q - j) := by
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
    rw [Nat.add_sub_cancel] at h5 h6
    have h8 := six_mul_tet (b' + 1)
    have h9 : 0 < tri q := by
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      rw [tri_succ]
      omega
    set T := ∑ j ∈ Finset.range (b' + 1), (q - j)
    have h10 : (b' + 1) * (b' + 1) ≤ T := by
      have : (b' + 1) * (2 * (b' + 1) + 1) ≤ (b' + 1) * q := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    have h11 : b' + 1 ≤ 2 * (c + 1) := by omega
    have h12 : (b' + 1) * ((b' + 1) * (b' + 1)) ≤ 2 * (c + 1) * T := Nat.mul_le_mul h11 h10
    nlinarith
  rw [Finset.sum_add_distrib]
  omega

end Sums

variable {K : Type*} [Field K] {Φ : Fun (Fin 4) K} {e i q b r : ℕ} {R : Multiset ℕ}

theorem move_mem_fixedKernel {j : Fin 4} (hj : j ≠ 3) (l : Fin 4) {f : Sf K}
    (hf : f ∈ fixedKernel Φ i) : move j l f ∈ fixedKernel Φ i := by
  refine ⟨move_mem_span_phi j l hf.1, ?_⟩
  have h1 : move j l (X 3 * f) ∈ gen Φ := move_mem_gen j l hf.2
  rwa [Derivation.leibniz, move_X, ite_eq_right (Ne.symm hj), smul_zero, add_zero] at h1

/-- **The binary form of the long row is the restriction of a form over the ground field.** -/
theorem LongRow.exists_form [CharZero K] (hK : TwoSection K) (hΦ : Φ ∈ Form (Fin 4) K e)
    (h0 : Φ ≠ 0) (hL : LongRow Φ e i q b r R) (hie : 2 * (i + 1) ≤ e) :
    ∃ P ∈ Pol (Fin 4) K (i + 1 - q), P ≠ 0 ∧
      ∀ y ∈ Pol (Fin 2) (Fr K) (q - 1), y * lineMap K P ∈ lineForms (gen Φ) i := by
  have : CharZero (Fr K) := charZero_of_injective_algebraMap (algebraMap K (Fr K)).injective
  refine hL.descent.resolve_right ?_
  rintro ⟨ν, hν, h⟩
  have hup := hL.finrank_fixedSpace_le hν h
  have hd := hL.le_degree
  have hb := hL.two_mul_lt
  have hR := hL.sum_add_le
  have hR1 := hL.one_le_sum
  have hlt := sum_upper_lt hb (show R.sum ≤ b by omega) (by omega)
  have hs := hL.two_mul_sect_le hK hΦ h0 hie
  have hgt := hL.kernel_gt
  have hle : fixedKernel Φ i ≤ Pol (Fin 4) (Fr K) (i - 1) := inf_le_left.trans fixedSpace_le
  obtain ⟨δ, hδ, -, hδ'⟩ := exists_contraction (α := 0) (β := 1) (μ := 2) (n := i - 1)
    (k := e + 1 - i) (by decide) (by decide) (lift_mem hΦ) (by omega)
    (Dα := move 2 0) (Dβ := move 2 1) (by rw [move_X, ite_eq_left rfl])
    (by rw [move_X, ite_eq_left rfl]) (fun f hf => move_mem_gen 2 0 hf)
    (fun f hf => move_mem_gen 2 1 hf) hle (fun f hf => move_mem_fixedKernel (by decide) 0 hf)
    (fun f hf => move_mem_fixedKernel (by decide) 1 hf) (fun f hf => hf.2)
  have hfin : FiniteDimensional (Fr K) (fixedSpace Φ i) := finiteDimensional_of_le fixedSpace_le
  -- the ranks of the powers of the second form
  have hpow := sum_pow_le (D := move 3 2) (J := gen Φ) (L := X 3) (M := X 2)
    (by rw [move_X, ite_eq_left rfl]) (by rw [move_X, ite_eq_right (by decide)])
    (fun f hf => move_mem_gen 3 2 hf) (W := fixedKernel Φ i) (T := fixedSpace Φ i)
    (fun f hf => move_mem_span_phi 3 2 hf) inf_le_left (fun f hf => hf.2) (e + 1 - i + 1)
  have hquo := finrank_quo_add (gen Φ) (fixedSpace Φ i)
  have hsum : ∑ u ∈ Finset.range (e + 1 - i + 1), finrank (Fr K) (((fixedKernel Φ i).map
      (LinearMap.mulLeft (Fr K) (X 2 ^ u))).map (quo (gen Φ))) =
      ∑ l ∈ Finset.range (e + 1 - i + 1), ∑ v ∈ Finset.range (l + 1), δ v := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    rw [← hδ l (by omega), show e + 1 - i + 1 - 1 - l = e + 1 - i - l by omega]
  have htop := hδ (e + 1 - i) le_rfl
  rw [Nat.sub_self, pow_zero, LinearMap.mulLeft_one, Submodule.map_id] at htop
  change finrank (Fr K) ((fixedKernel Φ i).map (quo (gen Φ))) = _ at htop
  rw [htop] at hs
  have hrows := sum_rows_le hδ' (b := b) (D := q + (b - 1) / 2) (by omega) (by
    rw [sum_min_eq_rows]
    have h1 := sum_sub_eq (show b ≤ q + (b - 1) / 2 + 1 + 1 by omega)
    have h2 := two_mul_tri (b - 1)
    have h3 := (sum_tri_le R).trans (tri_mono (show R.sum ≤ b - r by omega))
    have h4 := two_mul_tri (b - r)
    rw [show q + b + 1 = q + (b + 1) by omega, tri_add] at hgt
    have h5 := two_mul_tri (b + 1)
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + r := ⟨b - r, by omega⟩
    have h6 : (b' + r) * ((b' + r - 1) / 2) ≤ tri (b' + r - 1) := by
      have h7 : (b' + r) * (2 * ((b' + r - 1) / 2)) ≤ (b' + r) * (b' + r - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h8 : (b' + r - 1) * (b' + r - 1 + 1) = (b' + r) * (b' + r - 1) := by
        rw [Nat.sub_add_cancel (by omega), mul_comm]
      nlinarith
    rw [Nat.add_sub_cancel] at h3 h4
    have h9 : r * (r - 1) ≤ r * r := Nat.mul_le_mul_left _ (by omega)
    have h10 : (b' + r) * (q + (b' + r - 1) / 2 + 1) =
        (b' + r) * (q + 1) + (b' + r) * ((b' + r - 1) / 2) := by ring
    nlinarith)
  rw [sum_rows_eq] at hrows
  rw [hsum] at hpow
  have h1 : finrank (Fr K) ((fixedSpace Φ i).map (quo (gen Φ))) ≤
      finrank (Fr K) (fixedSpace Φ i) :=
    (Nat.le_add_right _ _).trans hquo.le
  exact absurd (hrows.trans (hpow.trans (h1.trans hup))) (not_le.2 hlt)

end GorensteinFourSI
