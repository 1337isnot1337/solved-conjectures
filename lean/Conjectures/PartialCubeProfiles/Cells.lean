import Conjectures.PartialCubeProfiles.Pattern
import Conjectures.PartialCubeProfiles.Block

/-! # Cells of a mesoscopic grid

The lattice is divided into cubic cells of a given side. The expected occupation is nearly constant on
the cells. A deterministic lemma compares a recursion with the exponential of its rates. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PartialCubeProfiles

/-- Comparison of a decreasing recursion with an exponential. The martingale part of the recursion
enters through a sum of weighted increments, stopped when the exponent passes the level `T`. -/
lemma seq_bound {a D u e : ℕ → ℝ} {C T : ℝ} (hT : 0 ≤ T) (ha0 : a 0 = C) (hanti : ∀ j, a (j + 1) ≤ a j)
    (hpos : ∀ j, 0 ≤ a j) (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1)
    (he : ∀ j, |a (j + 1) - D j - a j * (1 - u j)| ≤ e j) (M : ℕ) :
    |a M - C * Real.exp (-∑ j ∈ Finset.range M, u j)| ≤ C * Real.exp (-(T - 1)) +
      |∑ j ∈ Finset.range M, (if ∑ i ∈ Finset.range (j + 1), u i ≤ T then
        Real.exp (∑ i ∈ Finset.range (j + 1), u i) else 0) * D j| +
      Real.exp T * ∑ j ∈ Finset.range M, (e j + C * u j ^ 2) := by
  set Θ : ℕ → ℝ := fun j => ∑ i ∈ Finset.range j, u i with hΘ
  have hΘs : ∀ j, Θ (j + 1) = Θ j + u j := fun j => Finset.sum_range_succ _ _
  have hΘ0 : ∀ j, 0 ≤ Θ j := fun j => Finset.sum_nonneg fun i _ => hu0 i
  set g : ℕ → ℝ := fun j => if Θ (j + 1) ≤ T then Real.exp (Θ (j + 1)) else 0 with hg
  set Y : ℕ → ℝ := fun M => ∑ j ∈ Finset.range M, g j * D j with hY
  set S : ℕ → ℝ := fun M => ∑ j ∈ Finset.range M, (e j + C * u j ^ 2) with hS
  have hC : 0 ≤ C := ha0 ▸ hpos 0
  have haC : ∀ j, a j ≤ C := fun j => by
    induction j with
    | zero => exact ha0.le
    | succ j ih => exact (hanti j).trans ih
  have he0 : ∀ j, 0 ≤ e j := fun j => (abs_nonneg _).trans (he j)
  have hS0 : ∀ M, 0 ≤ S M := fun M => Finset.sum_nonneg fun j _ =>
    add_nonneg (he0 j) (mul_nonneg hC (_root_.sq_nonneg _))
  have hSs : ∀ M, S (M + 1) = S M + (e M + C * u M ^ 2) := fun M => Finset.sum_range_succ _ _
  have hYs : ∀ M, Y (M + 1) = Y M + g M * D M := fun M => Finset.sum_range_succ _ _
  have hQ : ∀ M, Θ M ≤ T → |a M * Real.exp (Θ M) - C - Y M| ≤ Real.exp T * S M := by
    intro M
    induction M with
    | zero => intro _; simp [hΘ, hY, hS, ha0]
    | succ M ih =>
      intro h
      have h1 : Θ M ≤ T := by rw [hΘs] at h; linarith [hu0 M]
      have h2 := ih h1
      have hgM : g M = Real.exp (Θ (M + 1)) := by simp only [hg]; rw [ite_eq_left h]
      rw [hYs, hgM, hSs]
      have hE1 : Real.exp (Θ (M + 1)) = Real.exp (Θ M) * Real.exp (u M) := by rw [hΘs, Real.exp_add]
      have e1 : a (M + 1) * Real.exp (Θ (M + 1)) - C - (Y M + Real.exp (Θ (M + 1)) * D M) =
          (a M * Real.exp (Θ M) - C - Y M) +
          (Real.exp (Θ (M + 1)) * (a (M + 1) - D M - a M * (1 - u M)) +
          Real.exp (Θ M) * a M * (Real.exp (u M) * (1 - u M) - 1)) := by rw [hE1]; ring
      have h3 : |Real.exp (Θ (M + 1)) * (a (M + 1) - D M - a M * (1 - u M))| ≤ Real.exp T * e M := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (Real.exp_le_exp.2 h) (he M) (abs_nonneg _) (Real.exp_pos _).le
      have h4 : |Real.exp (u M) * (1 - u M) - 1| ≤ u M ^ 2 := by
        have h5 := Real.add_one_le_exp (u M)
        have h6 := Real.add_one_le_exp (-u M)
        have h7 : Real.exp (u M) * Real.exp (-u M) = 1 := by rw [← Real.exp_add]; simp
        rw [abs_le]
        constructor
        · nlinarith [hu0 M, hu1 M]
        · nlinarith [Real.exp_pos (u M), _root_.sq_nonneg (u M)]
      have h5 : |Real.exp (Θ M) * a M * (Real.exp (u M) * (1 - u M) - 1)| ≤
          Real.exp T * (C * u M ^ 2) := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hpos M)), mul_assoc]
        exact mul_le_mul (Real.exp_le_exp.2 h1) (mul_le_mul (haC M) h4 (abs_nonneg _) hC)
          (mul_nonneg (hpos M) (abs_nonneg _)) (Real.exp_pos _).le
      rw [e1]
      refine (abs_add_le _ _).trans ((add_le_add h2 ((abs_add_le _ _).trans (add_le_add h3 h5))).trans
        (le_of_eq (by ring)))
  have hconv : ∀ M, Θ M ≤ T → |a M - C * Real.exp (-Θ M)| ≤ |Y M| + Real.exp T * S M := fun M h => by
    have h1 := hQ M h
    have h2 : a M - C * Real.exp (-Θ M) = Real.exp (-Θ M) * (a M * Real.exp (Θ M) - C) := by
      have : Real.exp (-Θ M) * Real.exp (Θ M) = 1 := by rw [← Real.exp_add]; simp
      linear_combination -(a M) * this
    rw [h2, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h3 : |a M * Real.exp (Θ M) - C| ≤ |Y M| + Real.exp T * S M := by
      have := abs_add_le (a M * Real.exp (Θ M) - C - Y M) (Y M)
      rw [sub_add_cancel] at this; linarith
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 (by linarith [hΘ0 M]))).trans h3
  have hR : ∀ M, T < Θ M → a M ≤ C * Real.exp (-(T - 1)) + |Y M| + Real.exp T * S M := by
    intro M
    induction M with
    | zero => intro h; simp [hΘ] at h; linarith
    | succ M ih =>
      intro h
      have hYe : Y (M + 1) = Y M := by rw [hYs]; simp only [hg]; rw [ite_eq_right (not_le.2 h)]; ring
      have hSm : Real.exp T * S M ≤ Real.exp T * S (M + 1) := by
        rw [hSs]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (add_nonneg (he0 M) (mul_nonneg hC (_root_.sq_nonneg _))))
          (Real.exp_pos _).le
      rw [hYe]
      rcases lt_or_ge T (Θ M) with h1 | h1
      · have := ih h1; linarith [hanti M]
      · have h2 := (abs_le.1 (hconv M h1)).2
        have h3 : C * Real.exp (-Θ M) ≤ C * Real.exp (-(T - 1)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by rw [hΘs] at h; linarith [hu1 M])) hC
        linarith [hanti M]
  change |a M - C * Real.exp (-Θ M)| ≤ C * Real.exp (-(T - 1)) + |Y M| + Real.exp T * S M
  have hCe : 0 ≤ C * Real.exp (-(T - 1)) := by positivity
  have hES : 0 ≤ Real.exp T * S M := mul_nonneg (Real.exp_pos _).le (hS0 M)
  rcases lt_or_ge T (Θ M) with h | h
  · have h1 := hR M h
    have h2 : C * Real.exp (-Θ M) ≤ C * Real.exp (-(T - 1)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hC
    have h3 : 0 ≤ C * Real.exp (-Θ M) := by positivity
    rw [abs_le]; constructor <;> linarith [hpos M, abs_nonneg (Y M)]
  · linarith [hconv M h]

variable {d : ℕ}

/-- The index of the cell of side `s` that contains a site. -/
noncomputable def bx (s : ℝ) (z : Site d) : Site d := fun i => ⌊(z i : ℝ) / s⌋

/-- The sites of a cell. -/
noncomputable def cell (s : ℝ) (β : Site d) : Finset (Site d) :=
  Fintype.piFinset fun i => Finset.Ico ⌈(β i : ℝ) * s⌉ ⌈((β i : ℝ) + 1) * s⌉

lemma mem_cell {s : ℝ} (hs : 0 < s) {β z : Site d} : z ∈ cell s β ↔ bx s z = β := by
  simp only [cell, Fintype.mem_piFinset, Finset.mem_Ico, bx, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Int.floor_eq_iff, Int.ceil_le, Int.lt_ceil, le_div_iff₀ hs, div_lt_iff₀ hs]

/-- The number of sites of a cell. -/
noncomputable def cnt (s : ℝ) (β : Site d) : ℝ := (cell s β).card

lemma cnt_eq (s : ℝ) (β : Site d) (hs : 0 < s) :
    cnt s β = ∏ i, ((⌈((β i : ℝ) + 1) * s⌉ : ℝ) - ⌈(β i : ℝ) * s⌉) := by
  rw [cnt, cell, Fintype.card_piFinset]; push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Int.card_Ico]
  have : ⌈(β i : ℝ) * s⌉ ≤ ⌈((β i : ℝ) + 1) * s⌉ := Int.ceil_le_ceil (by nlinarith)
  have h2 : (((⌈((β i : ℝ) + 1) * s⌉ - ⌈(β i : ℝ) * s⌉).toNat : ℤ) : ℝ) =
      ((⌈((β i : ℝ) + 1) * s⌉ - ⌈(β i : ℝ) * s⌉ : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
  rw [← Int.cast_natCast, h2]; push_cast; ring

lemma side_bounds (s b : ℝ) : s - 1 ≤ (⌈(b + 1) * s⌉ : ℝ) - ⌈b * s⌉ ∧
    (⌈(b + 1) * s⌉ : ℝ) - ⌈b * s⌉ ≤ s + 1 := by
  have h1 := Int.le_ceil ((b + 1) * s)
  have h2 := Int.ceil_lt_add_one ((b + 1) * s)
  have h3 := Int.le_ceil (b * s)
  have h4 := Int.ceil_lt_add_one (b * s)
  constructor <;> nlinarith

lemma cnt_ge {s : ℝ} (hs : 1 ≤ s) (β : Site d) : (s - 1) ^ d ≤ cnt s β := by
  rw [cnt_eq s β (by linarith)]
  calc (s - 1) ^ d = ∏ _i : Fin d, (s - 1) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by linarith) fun i _ => (side_bounds s (β i)).1

lemma cnt_le {s : ℝ} (hs : 1 ≤ s) (β : Site d) : cnt s β ≤ (s + 1) ^ d := by
  rw [cnt_eq s β (by linarith)]
  calc _ ≤ ∏ _i : Fin d, (s + 1) := Finset.prod_le_prod₀
        (fun i _ => (by linarith : (0:ℝ) ≤ s - 1).trans (side_bounds s (β i)).1)
        fun i _ => (side_bounds s (β i)).2
    _ = _ := by simp

lemma cnt_ge_half {s : ℝ} (hs : 2 ≤ s) (β : Site d) : (s / 2) ^ d ≤ cnt s β :=
  (pow_le_pow_left₀ (by linarith) (by linarith) d).trans (cnt_ge (by linarith) β)

lemma cnt_pos {s : ℝ} (hs : 2 ≤ s) (β : Site d) : 0 < cnt s β :=
  (by positivity : 0 < (s / 2) ^ d).trans_le (cnt_ge_half hs β)

section law
variable [NeZero d]

lemma Oc_sum {ι : Type*} (S : Finset ι) (ℓ : ℕ) (ψ : ι → Site d → ℝ) :
    Oc ℓ (fun y => ∑ i ∈ S, ψ i y) = ∑ i ∈ S, Oc ℓ (ψ i) := by
  simp only [Oc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun i _ => integrable_pos (ψ i) j

lemma Oc_mul (ℓ : ℕ) (a : ℝ) (ψ : Site d → ℝ) : Oc ℓ (fun y => a * ψ y) = a * Oc ℓ ψ := by
  simp only [Oc, Finset.mul_sum, integral_const_mul]

/-- The expected occupation of a cell, per site, for a piece that starts at `y`. -/
noncomputable def Lhat (s : ℝ) (ℓ : ℕ) (y β : Site d) : ℝ :=
  Oc ℓ (fun v => if bx s (y + v) = β then 1 else 0) / cnt s β

lemma Lhat_nonneg (s : ℝ) (ℓ : ℕ) (y β : Site d) : 0 ≤ Lhat s ℓ y β :=
  div_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => by
    beta_reduce; split_ifs <;> norm_num) (Nat.cast_nonneg _)

lemma Lhat_le {s : ℝ} (hs : 2 ≤ s) (ℓ : ℕ) (y β : Site d) : Lhat s ℓ y β ≤ ℓ / (s / 2) ^ d := by
  have h := (le_abs_self _).trans (abs_Oc_le ℓ (ψ := fun v : Site d => if bx s (y + v) = β then (1 : ℝ) else 0)
    (B := 1) fun v => by split_ifs <;> simp)
  rw [mul_one] at h
  exact div_le_div₀ (Nat.cast_nonneg _) h (by positivity) (cnt_ge_half hs β)

/-- On the scale of the cells the expected occupation is nearly constant. -/
theorem smooth {s : ℝ} (hs : 2 ≤ s) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (B : Finset (Site d)) {ψ : Site d → ℝ}
    (hψ1 : ∀ z, |ψ z| ≤ 1) (hψB : ∀ z, bx s z ∉ B → ψ z = 0) (y : Site d) :
    |Oc ℓ (fun v => ψ (y + v)) - ∑ β ∈ B, ∑ z ∈ cell s β, ψ z * Lhat s ℓ y β| ≤
      8 ^ d * (12 * d ^ 2) * s * √ℓ := by
  classical
  have hs0 : 0 < s := by linarith
  have hd := d_pos (d := d)
  let D : Finset (Site d) := Fintype.piFinset fun _ => Finset.Icc (-⌈s⌉) ⌈s⌉
  let φ : Site d → Site d → ℝ := fun u v => if bx s (v + u) = bx s v then ψ v / cnt s (bx s v) else 0
  have hdiff : ∀ v v' : Site d, bx s v = bx s v' → v - v' ∈ D := fun v v' h => by
    simp only [D, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have h1 := congrFun h i
    simp only [bx] at h1
    have a1 := Int.floor_le ((v i : ℝ) / s)
    have a2 := Int.lt_floor_add_one ((v i : ℝ) / s)
    have a3 := Int.floor_le ((v' i : ℝ) / s)
    have a4 := Int.lt_floor_add_one ((v' i : ℝ) / s)
    rw [h1] at a1 a2
    have b1 : ((v i : ℝ) - v' i) / s < 1 := by rw [sub_div]; linarith
    have b2 : -1 < ((v i : ℝ) - v' i) / s := by rw [sub_div]; linarith
    rw [div_lt_iff₀ hs0] at b1
    rw [lt_div_iff₀ hs0] at b2
    have hc := Int.le_ceil s
    constructor
    · have : ((-⌈s⌉ : ℤ) : ℝ) ≤ ((v - v') i : ℤ) := by push_cast [Pi.sub_apply]; linarith
      exact_mod_cast this
    · have : (((v - v') i : ℤ) : ℝ) ≤ (⌈s⌉ : ℤ) := by push_cast [Pi.sub_apply]; linarith
      exact_mod_cast this
  have hsum1 : ∀ v, ∑ u ∈ D, φ u v = ψ v := fun v => by
    simp only [φ]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (D.filter fun u => bx s (v + u) = bx s v).card = (cell s (bx s v)).card := by
      refine Finset.card_bij (fun u _ => v + u) (fun u hu => ?_) (fun a _ b _ h => add_left_cancel h)
        fun z hz => ?_
      · exact (mem_cell hs0).2 (Finset.mem_filter.1 hu).2
      · have hz := (mem_cell hs0).1 hz
        exact ⟨z - v, Finset.mem_filter.2 ⟨hdiff z v hz, by rw [add_sub_cancel]; exact hz⟩,
          add_sub_cancel _ _⟩
    rw [this]; change cnt s (bx s v) * (ψ v / cnt s (bx s v)) = ψ v
    have := (cnt_pos hs (bx s v)).ne'; field_simp
  have hsum2 : ∀ v, ∑ u ∈ D, φ u (v + -u) = (∑ z ∈ cell s (bx s v), ψ z) / cnt s (bx s v) := fun v => by
    have h1 : ∀ u, φ u (v + -u) =
        if bx s (v - u) = bx s v then ψ (v - u) / cnt s (bx s v) else 0 := fun u => by
      simp only [φ, ← sub_eq_add_neg, sub_add_cancel]
      by_cases h : bx s (v - u) = bx s v
      · rw [ite_eq_left h, ite_eq_left h.symm, h]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
    simp only [h1]
    rw [← Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_bij (fun u _ => v - u) (fun u hu => ?_) (fun a _ b _ h => sub_right_injective h)
        (fun z hz => ?_) fun u _ => rfl
    · exact (mem_cell hs0).2 (Finset.mem_filter.1 hu).2
    · have hz := (mem_cell hs0).1 hz
      exact ⟨v - z, Finset.mem_filter.2 ⟨hdiff v z hz.symm, by rw [sub_sub_cancel]; exact hz⟩,
        sub_sub_cancel _ _⟩
  have hL : ∑ β ∈ B, ∑ z ∈ cell s β, ψ z * Lhat s ℓ y β =
      Oc ℓ (fun v => (∑ z ∈ cell s (bx s (y + v)), ψ z) / cnt s (bx s (y + v))) := by
    have h1 : ∀ v, (∑ z ∈ cell s (bx s (y + v)), ψ z) / cnt s (bx s (y + v)) =
        ∑ β ∈ B, (∑ z ∈ cell s β, ψ z) / cnt s β * if bx s (y + v) = β then 1 else 0 := fun v => by
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq B (bx s (y + v)) fun β => (∑ z ∈ cell s β, ψ z) / cnt s β]
      split_ifs with h
      · rfl
      · rw [Finset.sum_eq_zero fun z hz => hψB z (by rw [(mem_cell hs0).1 hz]; exact h), zero_div]
    simp only [h1]
    rw [Oc_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Oc_mul, Lhat, ← Finset.sum_mul]; ring
  rw [hL]
  have e1 : Oc ℓ (fun v => ψ (y + v)) - Oc ℓ (fun v => (∑ z ∈ cell s (bx s (y + v)), ψ z) /
      cnt s (bx s (y + v))) =
      ∑ u ∈ D, (Oc ℓ (fun v => φ u (y + v)) - Oc ℓ (fun v => φ u (y + (v + -u)))) := by
    rw [Finset.sum_sub_distrib, ← Oc_sum, ← Oc_sum]
    simp only [hsum1, ← add_assoc, hsum2]
  rw [e1]
  have hc0 : 0 < (s / 2) ^ d := by positivity
  have hbd : ∀ u ∈ D, |Oc ℓ (fun v => φ u (y + v)) - Oc ℓ (fun v => φ u (y + (v + -u)))| ≤
      2 * d * s * (6 * d * (1 / (s / 2) ^ d) * √ℓ) := fun u hu => by
    have h1 : ∀ v, |φ u (y + v)| ≤ 1 / (s / 2) ^ d := fun v => by
      simp only [φ]
      split_ifs
      · rw [abs_div, abs_of_pos (cnt_pos hs _)]
        exact div_le_div₀ zero_le_one (hψ1 _) hc0 (cnt_ge_half hs _)
      · simp; positivity
    have h2 := Oc_shift (-u) hℓ (ψ := fun v => φ u (y + v)) h1
    rw [abs_sub_comm]
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h3 : ∀ i, (((-u) i).natAbs : ℝ) ≤ 2 * s := fun i => by
      have h4 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hu i)
      have h5 : (((-u) i).natAbs : ℤ) ≤ ⌈s⌉ := by
        rw [Pi.neg_apply, Int.natAbs_neg, Int.natCast_natAbs, abs_le]; exact h4
      have h6 : ((((-u) i).natAbs : ℤ) : ℝ) ≤ (⌈s⌉ : ℝ) := by exact_mod_cast h5
      have := Int.ceil_lt_add_one s
      rw [Int.cast_natCast] at h6; linarith
    rw [n1]; push_cast
    refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
    simp; linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hbd).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hD : (D.card : ℝ) ≤ (4 * s) ^ d := by
    have h1 : D.card = ((2 * ⌈s⌉ + 1).toNat) ^ d := by
      simp only [D, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 2; ring
    have h0 : 0 < ⌈s⌉ := Int.ceil_pos.2 hs0
    have h2 : (((2 * ⌈s⌉ + 1).toNat : ℕ) : ℝ) = 2 * ⌈s⌉ + 1 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
    rw [h1]; push_cast; rw [h2]
    have := Int.ceil_lt_add_one s
    have h3 : (0 : ℝ) < ⌈s⌉ := by exact_mod_cast h0
    exact pow_le_pow_left₀ (by linarith) (by linarith) d
  have h8 : (4 * s) ^ d = 8 ^ d * (s / 2) ^ d := by rw [← mul_pow]; congr 1; ring
  calc _ ≤ (4 * s) ^ d * (2 * d * s * (6 * d * (1 / (s / 2) ^ d) * √ℓ)) :=
        mul_le_mul_of_nonneg_right hD (by positivity)
    _ = _ := by rw [h8]; field_simp; norm_num

end law

end PartialCubeProfiles
