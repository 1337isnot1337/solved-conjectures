import Conjectures.HallTenenbaumMinimum.Records
import Conjectures.HallTenenbaumMinimum.Primes
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Hall–Tenenbaum minimum: the local weights of the upper estimate

The weight of a record entry is the product of three factors: `wt` from the pointwise bound (6)
of `SIEVE.md`, `cnt` from the counting bound (7) and `sv` from the saving (8). This file bounds
the local sums used in Section 4 of `SIEVE.md`.
-/

namespace HallTenenbaumMinimum

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- The polynomial weight `(e + 1) ^ κ` of an exponent. -/
noncomputable def wfun (κ e : ℕ) : ℝ := ((e : ℝ) + 1) ^ κ

/-- The factor of the pointwise bound. -/
noncomputable def wt (P : ℕ) (Y : ℝ) (κ p : ℕ) (t : Option (ι × ℕ)) : ℝ :=
  t.elim 1 (fun ie => if (p : ℝ) ≤ Y ∧ (p ≤ P ∨ 2 ≤ ie.2) then wfun κ ie.2 else 1)

/-- The factor of the counting bound. -/
noncomputable def cnt (P : ℕ) (Y : ℝ) (p : ℕ) (t : Option (ι × ℕ)) : ℝ :=
  t.elim 1 (fun ie => if P < p ∧ (p : ℝ) ≤ Y then
    1 / ((p : ℝ) ^ ie.2 * (1 - (Fintype.card ι : ℝ) / p)) else 1 / (p : ℝ) ^ ie.2)

/-- The factor of the saving. -/
noncomputable def sv (P : ℕ) (ρ : ℝ) (p : ℕ) (t : Option (ι × ℕ)) : ℝ :=
  t.elim 1 (fun ie => if P < p then ((p : ℝ) ^ ρ) ^ ie.2 else 1)

/-- The weight of a record entry. -/
noncomputable def gw (P : ℕ) (Y ρ : ℝ) (κ p : ℕ) (t : Option (ι × ℕ)) : ℝ :=
  wt P Y κ p t * cnt P Y p t * sv P ρ p t

/-- The index marked by an entry: a prime of `(P, Y]` dividing the shift `i` exactly once. -/
noncomputable def markOf (P : ℕ) (Y : ℝ) (p : ℕ) (t : Option (ι × ℕ)) : Option ι :=
  if P < p ∧ (p : ℝ) ≤ Y then t.bind (fun ie => if ie.2 = 1 then some ie.1 else none) else none

/-- The allowed entries. -/
noncomputable def states (Emax : ℕ) : Finset (Option (ι × ℕ)) :=
  insert none ((univ ×ˢ Icc 1 Emax).image some)

theorem wfun_one_le (κ e : ℕ) : 1 ≤ wfun κ e := one_le_pow₀ (by linarith [e.cast_nonneg (α := ℝ)])

theorem exists_wfun_bound (κ : ℕ) : ∃ Cw : ℝ, 0 ≤ Cw ∧
    ∀ S : Finset ℕ, ∑ e ∈ S, wfun κ e * (1 / 2) ^ e ≤ Cw := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ κ * (1 / 2 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one κ (by norm_num)
  have h2 : Summable (fun e : ℕ => wfun κ e * (1 / 2) ^ e) := by
    have h3 := ((summable_nat_add_iff 1).2 h1).mul_left 2
    refine h3.congr fun e => ?_
    simp only [wfun]; push_cast; ring
  refine ⟨∑' e, wfun κ e * (1 / 2) ^ e, tsum_nonneg fun e => mul_nonneg
    (zero_le_one.trans (wfun_one_le κ e)) (by positivity), fun S => ?_⟩
  exact h2.sum_le_tsum S (fun e _ => mul_nonneg (zero_le_one.trans (wfun_one_le κ e))
    (by positivity))

theorem exists_sqrt_bound : ∃ Z : ℝ, ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n) →
    ∑ n ∈ S, √(n : ℝ) / (n : ℝ) ^ 2 ≤ Z := by
  have h1 := Real.summable_nat_rpow_inv.2 (show (1 : ℝ) < 3 / 2 by norm_num)
  refine ⟨∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹, fun S hS => ?_⟩
  refine le_trans (sum_le_sum fun n hn => le_of_eq ?_)
    (h1.sum_le_tsum S (fun n _ => by positivity))
  have hn : (0 : ℝ) < n := by exact_mod_cast hS n hn
  have e1 : (n : ℝ) ^ (3 / 2 : ℝ) = n * √(n : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn,
      Real.rpow_one]
  have e2 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn.le
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn
  rw [e1]
  field_simp
  nlinarith [e2]

theorem sum_states (Emax : ℕ) (φ : Option (ι × ℕ) → Prop) [DecidablePred φ] (g : Option (ι × ℕ) → ℝ) :
    ∑ t ∈ (states Emax).filter φ, g t = (if φ none then g none else 0) +
      ∑ ie ∈ ((univ : Finset ι) ×ˢ Icc 1 Emax).filter (fun ie => φ (some ie)), g (some ie) := by
  have h1 : none ∉ (univ ×ˢ Icc 1 Emax).image (some : ι × ℕ → Option (ι × ℕ)) := by simp
  rw [states, filter_insert]
  have h2 : ((univ ×ˢ Icc 1 Emax).image some).filter φ =
      ((univ ×ˢ Icc 1 Emax).filter (fun ie => φ (some ie))).image some := by
    rw [filter_image]
  split_ifs with h
  · rw [sum_insert (fun hm => h1 (mem_of_mem_filter _ hm)), h2,
      sum_image (fun a _ b _ hab => Option.some_injective _ hab)]
  · rw [h2, sum_image (fun a _ b _ hab => Option.some_injective _ hab), zero_add]

theorem sum_prod_Icc_le (Emax : ℕ) (S : Finset (ι × ℕ)) (hS : S ⊆ univ ×ˢ Icc 1 Emax)
    (g : ℕ → ℝ) (hg : ∀ e, 0 ≤ g e) :
    ∑ ie ∈ S, g ie.2 ≤ Fintype.card ι * ∑ e ∈ Icc 1 Emax, g e := by
  calc _ ≤ ∑ ie ∈ univ ×ˢ Icc 1 Emax, g ie.2 :=
        sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => hg _)
    _ = _ := by
        rw [sum_product]
        simp only [sum_const, card_univ, nsmul_eq_mul]

/-- The ratio `p ^ ρ / p` is at most one half. -/
theorem ratio_le_half {ρ : ℝ} (hρ : ρ ≤ 1 / 4) {p : ℕ} (hp : 16 ≤ p) :
    (p : ℝ) ^ ρ / p ≤ 1 / 2 ∧ ((p : ℝ) ^ ρ / p) ^ 2 ≤ √(p : ℝ) / (p : ℝ) ^ 2 := by
  have hp1 : (16 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have h1 : (p : ℝ) ^ ρ ≤ (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hρ
  have h2 : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √(p : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, Real.sqrt_eq_rpow]; norm_num
  have h3 : √(p : ℝ) ≤ p / 4 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have h4 : 0 ≤ (p : ℝ) ^ ρ := by positivity
  have h5 : ((p : ℝ) ^ ρ) ^ 2 ≤ √(p : ℝ) := by
    rw [← h2]; exact pow_le_pow_left₀ h4 h1 2
  constructor
  · rw [div_le_iff₀ hp0]
    have h6 : (p : ℝ) ^ (1 / 4 : ℝ) ≤ √(p : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  · rw [div_pow]; gcongr

/-- `y ^ e ≤ 4 y ^ 2 / 2 ^ e` for `e ≥ 2` and `y ≤ 1 / 2`. -/
theorem pow_le_of_two_le {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) {e : ℕ} (he : 2 ≤ e) :
    y ^ e ≤ 4 * y ^ 2 * (1 / 2) ^ e := by
  have h1 : (2 * y) ^ e ≤ (2 * y) ^ 2 := pow_le_pow_of_le_one (by positivity) (by linarith) he
  rw [mul_pow, mul_pow] at h1
  have h2 : (0 : ℝ) < 2 ^ e := by positivity
  calc y ^ e = 2 ^ e * y ^ e * (1 / 2) ^ e := by
        rw [mul_comm (2 ^ e : ℝ), mul_assoc, ← mul_pow]; norm_num
    _ ≤ 2 ^ 2 * y ^ 2 * (1 / 2) ^ e := by gcongr
    _ = _ := by norm_num

theorem pow_le_of_one_le {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) {e : ℕ} (he : 1 ≤ e) :
    y ^ e ≤ 2 * y * (1 / 2) ^ e := by
  have h1 : (2 * y) ^ e ≤ (2 * y) ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) he
  rw [mul_pow, pow_one] at h1
  calc y ^ e = 2 ^ e * y ^ e * (1 / 2) ^ e := by
        rw [mul_comm (2 ^ e : ℝ), mul_assoc, ← mul_pow]; norm_num
    _ ≤ 2 * y * (1 / 2) ^ e := by gcongr

theorem sum_half_pow_le (Emax : ℕ) : ∑ e ∈ Icc 1 Emax, (1 / 2 : ℝ) ^ e ≤ 1 := by
  have h1 : ∑ e ∈ Icc 1 Emax, (1 / 2 : ℝ) ^ e ≤ ∑ e ∈ range (Emax + 1), (1 / 2 : ℝ) ^ e * (1 / 2) := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (show Icc 1 Emax ⊆
      (range Emax).image (· + 1) by
        intro e he
        rw [mem_Icc] at he
        exact mem_image.2 ⟨e - 1, mem_range.2 (by omega), by omega⟩) (fun _ _ _ => by positivity))
    rw [sum_image (fun a _ b _ h => by simpa using h)]
    calc _ = ∑ e ∈ range Emax, (1 / 2 : ℝ) ^ e * (1 / 2) := by
          exact sum_congr rfl fun e _ => by rw [pow_succ]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          (fun _ _ _ => by positivity)
  refine h1.trans ?_
  rw [← sum_mul, geom_sum_eq (by norm_num)]
  have : 0 ≤ (1 / 2 : ℝ) ^ (Emax + 1) := by positivity
  have e : ((1 / 2 : ℝ) ^ (Emax + 1) - 1) / (1 / 2 - 1) * (1 / 2) = 1 - (1 / 2) ^ (Emax + 1) := by
    field_simp; ring
  linarith

theorem inv_one_sub_le {k p : ℕ} (hkp : 2 * k ≤ p) (hp : 0 < p) :
    0 < 1 - (k : ℝ) / p ∧ 1 / (1 - (k : ℝ) / p) ≤ 2 := by
  have h1 : (2 : ℝ) * k ≤ p := by exact_mod_cast hkp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (k : ℝ) / p ≤ 1 / 2 := by rw [div_le_iff₀ hp0]; linarith
  have h3 : 0 < 1 - (k : ℝ) / p := by linarith
  refine ⟨h3, ?_⟩
  rw [div_le_iff₀ h3]; linarith

/-- The local sums over unmarked entries. -/
noncomputable def cfun (k P : ℕ) (Y A Cw : ℝ) (p : ℕ) : ℝ :=
  if p ≤ P then k * Cw else if (p : ℝ) ≤ Y then 8 * k * Cw * (√(p : ℝ) / (p : ℝ) ^ 2)
  else 2 * k * A / p

/-- The local weight of the marked entries. -/
noncomputable def αfun (k P : ℕ) (Y ρ : ℝ) (p : ℕ) : ℝ :=
  if P < p ∧ (p : ℝ) ≤ Y then (p : ℝ) ^ ρ / (p * (1 - (k : ℝ) / p)) else 0

theorem αfun_nonneg {k P : ℕ} (hPk : 2 * k ≤ P) {Y ρ : ℝ} (p : ℕ) : 0 ≤ αfun k P Y ρ p := by
  unfold αfun
  split_ifs with h
  · have := (inv_one_sub_le (hPk.trans h.1.le) (by omega)).1
    positivity
  · exact le_rfl

theorem local_none_le {P : ℕ} (hP : 16 ≤ P) (hPk : 2 * Fintype.card ι ≤ P) {Y ρ A Cw : ℝ}
    (hρ : ρ ≤ 1 / 4) {κ : ℕ}
    (hCw : ∀ S : Finset ℕ, ∑ e ∈ S, wfun κ e * (1 / 2) ^ e ≤ Cw) (Emax : ℕ) {p : ℕ}
    (hp : 2 ≤ p) (hA : Y < p → (p : ℝ) ^ ρ ≤ A) :
    ∑ t ∈ (states (ι := ι) Emax).filter (fun t => markOf P Y p t = none), gw P Y ρ κ p t ≤
      1 + cfun (Fintype.card ι) P Y A Cw p := by
  set k := Fintype.card ι
  rw [sum_states]
  have hnone : markOf P Y p (none : Option (ι × ℕ)) = none := by simp [markOf]
  have hg1 : gw P Y ρ κ p (none : Option (ι × ℕ)) = 1 := by simp [gw, wt, cnt, sv]
  rw [ite_eq_left hnone, hg1, add_le_add_iff_left]
  have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hCw0 : 0 ≤ Cw := le_trans (by simp) (hCw ∅)
  have hpow : ∀ e : ℕ, 1 / (p : ℝ) ^ e ≤ (1 / 2) ^ e := fun e => by
    rw [one_div_pow]; gcongr
  set y := (p : ℝ) ^ ρ / p with hy
  have hy0 : 0 ≤ y := by positivity
  have hsvy : ∀ e : ℕ, P < p → (1 / (p : ℝ) ^ e) * ((p : ℝ) ^ ρ) ^ e = y ^ e := fun e _ => by
    rw [hy, div_pow]; ring
  unfold cfun
  split_ifs with h1 h2
  · -- small primes
    have hb : ∀ ie ∈ ((univ : Finset ι) ×ˢ Icc 1 Emax).filter (fun ie => markOf P Y p (some ie) = none),
        gw P Y ρ κ p (some ie) ≤ wfun κ ie.2 * (1 / 2) ^ ie.2 := by
      intro ie _
      have hsv : sv P ρ p (some ie) = 1 := by simp [sv, show ¬ P < p by omega]
      have hcnt : cnt P Y p (some ie) = 1 / (p : ℝ) ^ ie.2 := by
        simp [cnt, show ¬ P < p by omega]
      have hwt : wt P Y κ p (some ie) ≤ wfun κ ie.2 := by
        simp only [wt, Option.elim]; split_ifs
        · exact le_rfl
        · exact wfun_one_le κ _
      rw [gw, hsv, hcnt, mul_one]
      exact mul_le_mul hwt (hpow _) (by positivity) (zero_le_one.trans (wfun_one_le κ _))
    calc _ ≤ ∑ ie ∈ ((univ : Finset ι) ×ˢ Icc 1 Emax).filter (fun ie => markOf P Y p (some ie) = none),
          wfun κ ie.2 * (1 / 2) ^ ie.2 := sum_le_sum hb
      _ ≤ k * ∑ e ∈ Icc 1 Emax, wfun κ e * (1 / 2) ^ e :=
          sum_prod_Icc_le Emax _ (filter_subset _ _) _ (fun e => mul_nonneg
            (zero_le_one.trans (wfun_one_le κ e)) (by positivity))
      _ ≤ k * Cw := by gcongr; exact hCw _
  · -- medium primes
    have hPp : P < p := by omega
    obtain ⟨hy1, hy2⟩ := ratio_le_half (ρ := ρ) hρ (p := p) (by omega)
    rw [← hy] at hy1 hy2
    obtain ⟨hk1, hk2⟩ := inv_one_sub_le (hPk.trans hPp.le) (by omega)
    have hb : ∀ ie ∈ ((univ : Finset ι) ×ˢ Icc 1 Emax).filter (fun ie => markOf P Y p (some ie) = none),
        gw P Y ρ κ p (some ie) ≤ 8 * (√(p : ℝ) / (p : ℝ) ^ 2) * (wfun κ ie.2 * (1 / 2) ^ ie.2) := by
      intro ie hie
      obtain ⟨hie1, hie2⟩ := mem_filter.1 hie
      have he1 : 1 ≤ ie.2 := (mem_Icc.1 (mem_product.1 hie1).2).1
      have he2 : ie.2 ≠ 1 := by
        intro he
        simp [markOf, hPp, h2, he] at hie2
      have he3 : 2 ≤ ie.2 := by omega
      have hwt : wt P Y κ p (some ie) = wfun κ ie.2 := by
        simp only [wt, Option.elim]; rw [ite_eq_left ⟨h2, Or.inr he3⟩]
      have hcnt : cnt P Y p (some ie) = 1 / (p : ℝ) ^ ie.2 * (1 / (1 - (k : ℝ) / p)) := by
        simp only [cnt, Option.elim]; rw [ite_eq_left ⟨hPp, h2⟩]; field_simp; rfl
      have hsv : sv P ρ p (some ie) = ((p : ℝ) ^ ρ) ^ ie.2 := by
        simp only [sv, Option.elim]; rw [ite_eq_left hPp]
      have e1 : gw P Y ρ κ p (some ie) = wfun κ ie.2 * y ^ ie.2 * (1 / (1 - (k : ℝ) / p)) := by
        rw [gw, hwt, hcnt, hsv, ← hsvy ie.2 hPp]; ring
      have h3 := pow_le_of_two_le hy0 hy1 he3
      have hw0 : 0 ≤ wfun κ ie.2 := zero_le_one.trans (wfun_one_le κ _)
      rw [e1]
      calc _ ≤ wfun κ ie.2 * (4 * y ^ 2 * (1 / 2) ^ ie.2) * 2 := by gcongr
        _ = 8 * y ^ 2 * (wfun κ ie.2 * (1 / 2) ^ ie.2) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ ∑ ie ∈ ((univ : Finset ι) ×ˢ Icc 1 Emax).filter (fun ie => markOf P Y p (some ie) = none),
          8 * (√(p : ℝ) / (p : ℝ) ^ 2) * (wfun κ ie.2 * (1 / 2) ^ ie.2) := sum_le_sum hb
      _ ≤ k * ∑ e ∈ Icc 1 Emax, 8 * (√(p : ℝ) / (p : ℝ) ^ 2) * (wfun κ e * (1 / 2) ^ e) :=
          sum_prod_Icc_le Emax _ (filter_subset _ _) _ (fun e => mul_nonneg (by positivity) (mul_nonneg
            (zero_le_one.trans (wfun_one_le κ e)) (by positivity)))
      _ ≤ k * (8 * (√(p : ℝ) / (p : ℝ) ^ 2) * Cw) := by rw [← mul_sum]; gcongr; exact hCw _
      _ = _ := by ring
  · -- the window
    have hPp : P < p := by omega
    have hYp : Y < p := by push Not at h2; exact h2
    obtain ⟨hy1, -⟩ := ratio_le_half (ρ := ρ) hρ (p := p) (by omega)
    rw [← hy] at hy1
    have hb : ∀ ie ∈ ((univ : Finset ι) ×ˢ Icc 1 Emax).filter (fun ie => markOf P Y p (some ie) = none),
        gw P Y ρ κ p (some ie) ≤ 2 * y * (1 / 2) ^ ie.2 := by
      intro ie hie
      have he1 : 1 ≤ ie.2 := (mem_Icc.1 (mem_product.1 (mem_filter.1 hie).1).2).1
      have hwt : wt P Y κ p (some ie) = 1 := by
        simp only [wt, Option.elim]; rw [ite_eq_right (fun h => h2 h.1)]
      have hcnt : cnt P Y p (some ie) = 1 / (p : ℝ) ^ ie.2 := by
        simp only [cnt, Option.elim]; rw [ite_eq_right (fun h => h2 h.2)]
      have hsv : sv P ρ p (some ie) = ((p : ℝ) ^ ρ) ^ ie.2 := by
        simp only [sv, Option.elim]; rw [ite_eq_left hPp]
      rw [gw, hwt, hcnt, hsv, one_mul, hsvy ie.2 hPp]
      exact pow_le_of_one_le hy0 hy1 he1
    have hyA : y ≤ A / p := by rw [hy]; gcongr; exact hA hYp
    calc _ ≤ ∑ ie ∈ ((univ : Finset ι) ×ˢ Icc 1 Emax).filter (fun ie => markOf P Y p (some ie) = none),
          2 * y * (1 / 2) ^ ie.2 := sum_le_sum hb
      _ ≤ k * ∑ e ∈ Icc 1 Emax, 2 * y * (1 / 2) ^ e :=
          sum_prod_Icc_le Emax _ (filter_subset _ _) (fun e => 2 * y * (1 / 2) ^ e)
            (fun e => by positivity)
      _ ≤ k * (2 * y * 1) := by
          rw [← mul_sum]; gcongr; exact sum_half_pow_le Emax
      _ ≤ k * (2 * (A / p) * 1) := by gcongr
      _ = _ := by ring

theorem local_some_le {P : ℕ} (hPk : 2 * Fintype.card ι ≤ P) {Y ρ : ℝ} {κ : ℕ} (Emax : ℕ)
    {p : ℕ} (i : ι) :
    ∑ t ∈ (states (ι := ι) Emax).filter (fun t => markOf P Y p t = some i), gw P Y ρ κ p t ≤
      αfun (Fintype.card ι) P Y ρ p := by
  rw [sum_states]
  have hnone : markOf P Y p (none : Option (ι × ℕ)) ≠ some i := by simp [markOf]
  rw [ite_eq_right hnone, zero_add]
  unfold αfun
  split_ifs with h
  · have hsub : ((univ : Finset ι) ×ˢ Icc 1 Emax).filter (fun ie => markOf P Y p (some ie) = some i) ⊆
        {(i, 1)} := by
      intro ie hie
      have h2 := (mem_filter.1 hie).2
      simp only [markOf, ite_eq_left h, Option.bind_some] at h2
      split_ifs at h2 with h3
      · rw [mem_singleton]
        simp only [Option.some.injEq] at h2
        exact Prod.ext h2 h3
    have hg : ∀ ie : ι × ℕ, 0 ≤ gw P Y ρ κ p (some ie) := by
      intro ie
      obtain ⟨hk1, -⟩ := inv_one_sub_le (hPk.trans h.1.le) (by omega)
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
      simp only [gw, wt, cnt, sv, Option.elim]
      split_ifs <;> first | positivity | exact mul_nonneg (mul_nonneg
        (zero_le_one.trans (wfun_one_le κ _)) (by positivity)) (by positivity)
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun ie _ _ => hg ie)).trans (le_of_eq ?_)
    rw [sum_singleton]
    simp only [gw, wt, cnt, sv, Option.elim]
    rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_left h.1]
    ring
  · rw [filter_eq_empty_iff.2 (fun ie _ => by simp [markOf, h]), sum_empty]

/-- The product of the unmarked local sums is bounded. -/
theorem prod_cfun_le {k P : ℕ} {Y A Cw Z : ℝ} (hA : 0 ≤ A) (hCw : 0 ≤ Cw)
    (hZ : ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n) → ∑ n ∈ S, √(n : ℝ) / (n : ℝ) ^ 2 ≤ Z)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 1 ≤ p) (hwin : ∑ p ∈ Q.filter (fun p : ℕ => Y < p), 1 / (p : ℝ) ≤ 4) :
    ∏ p ∈ Q, (1 + cfun k P Y A Cw p) ≤
      (1 + k * Cw) ^ (P + 1) * Real.exp (8 * k * Cw * Z + 8 * k * A) := by
  rw [← prod_filter_mul_prod_filter_not Q (fun p => p ≤ P)]
  have hc0 : ∀ p ∈ Q, 0 ≤ cfun k P Y A Cw p := by
    intro p hp
    have : (0 : ℝ) < p := by exact_mod_cast hQ p hp
    unfold cfun; split_ifs <;> positivity
  apply mul_le_mul _ _ (prod_nonneg fun p hp => by
    linarith [hc0 p (mem_of_mem_filter _ hp)]) (by positivity)
  · have e1 : ∏ p ∈ Q.filter (fun p => p ≤ P), (1 + cfun k P Y A Cw p) =
        (1 + k * Cw) ^ (Q.filter (fun p => p ≤ P)).card := by
      rw [← prod_const]
      exact prod_congr rfl fun p hp => by simp [cfun, (mem_filter.1 hp).2]
    rw [e1]
    apply pow_le_pow_right₀ (by have : (0 : ℝ) ≤ k * Cw := by positivity
                                linarith)
    calc _ ≤ (range (P + 1)).card := card_le_card (fun p hp => mem_range.2 (by
            have := (mem_filter.1 hp).2; omega))
      _ = P + 1 := card_range _
  · calc _ ≤ ∏ p ∈ Q.filter (fun p => ¬ p ≤ P), Real.exp (cfun k P Y A Cw p) :=
          prod_le_prod₀ (fun p hp => by linarith [hc0 p (mem_of_mem_filter _ hp)])
            (fun p _ => by linarith [Real.add_one_le_exp (cfun k P Y A Cw p)])
      _ = Real.exp (∑ p ∈ Q.filter (fun p => ¬ p ≤ P), cfun k P Y A Cw p) := (Real.exp_sum _ _).symm
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          have h1 : ∀ p ∈ Q.filter (fun p => ¬ p ≤ P), cfun k P Y A Cw p ≤
              8 * k * Cw * (√(p : ℝ) / (p : ℝ) ^ 2) +
                (if Y < p then 2 * k * A * (1 / (p : ℝ)) else 0) := by
            intro p hp
            have hpQ := (mem_filter.1 hp)
            have : (0 : ℝ) < p := by exact_mod_cast hQ p hpQ.1
            have h8 : (0 : ℝ) ≤ 8 * k * Cw * (√(p : ℝ) / (p : ℝ) ^ 2) := by positivity
            have h9 : 2 * k * A / (p : ℝ) = 2 * k * A * (1 / (p : ℝ)) := by ring
            unfold cfun
            rw [ite_eq_right hpQ.2]
            split_ifs
            all_goals linarith
          refine (sum_le_sum h1).trans ?_
          rw [sum_add_distrib, ← mul_sum, ← sum_filter]
          have h2 : ∑ p ∈ Q.filter (fun p => ¬ p ≤ P), √(p : ℝ) / (p : ℝ) ^ 2 ≤ Z :=
            hZ _ (fun n hn => hQ n (mem_of_mem_filter _ hn))
          have h3 : ∑ p ∈ (Q.filter (fun p => ¬ p ≤ P)).filter (fun p : ℕ => Y < p),
              2 * k * A * (1 / (p : ℝ)) ≤ 2 * k * A * 4 := by
            rw [← mul_sum]
            gcongr
            refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) hwin
            intro p hp
            simp only [mem_filter] at hp ⊢
            exact ⟨hp.1.1, hp.2⟩
          have h4 : 8 * k * Cw * ∑ p ∈ Q.filter (fun p => ¬ p ≤ P), √(p : ℝ) / (p : ℝ) ^ 2 ≤
              8 * k * Cw * Z := by gcongr
          linarith

/-- `exp t ≤ 1 + t exp t` for `t ≥ 0`. -/
theorem exp_le_one_add (t : ℝ) : Real.exp t ≤ 1 + t * Real.exp t := by
  have h1 := Real.add_one_le_exp (-t)
  have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos t]

/-- **The mean of the marked weights.** -/
theorem sum_αfun_le {k P : ℕ} (hP : 1 ≤ P) (hPk : 2 * k ≤ P) {Y ρ H : ℝ} (hY : 1 ≤ Y)
    (hρ0 : 0 ≤ ρ) (hH : 0 ≤ H) (hρH : ρ * Real.log Y ≤ H) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    ∑ p ∈ Q, αfun k P Y ρ p ≤ ∑ p ∈ pool P Y, 1 / (p : ℝ) +
      (2 * H * Real.exp H + 2 * k * (1 + H * Real.exp H)) := by
  have hY0 : 0 ≤ Y := by linarith
  have h1 : ∑ p ∈ Q, αfun k P Y ρ p ≤ ∑ p ∈ pool P Y, αfun k P Y ρ p := by
    rw [← sum_filter_ne_zero]
    apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => αfun_nonneg hPk p)
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    unfold αfun at hp2
    split_ifs at hp2 with h
    · exact (mem_pool hY0).2 ⟨hQ p hp1, h.1, h.2⟩
    · exact absurd rfl hp2
  refine h1.trans ?_
  have hb : ∀ p ∈ pool P Y, αfun k P Y ρ p ≤ 1 / (p : ℝ) +
      Real.exp H * ρ * (Real.log p / p) + 2 * k * (1 + H * Real.exp H) * (1 / (p : ℝ) ^ 2) := by
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := (mem_pool hY0).1 hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1.pos
    have hkp : (2 : ℝ) * k ≤ p := by exact_mod_cast (hPk.trans hp2.le)
    have hlog0 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have hlogp : ρ * Real.log p ≤ H :=
      le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hp0 hp3) hρ0) hρH
    have hrp : (p : ℝ) ^ ρ ≤ 1 + Real.exp H * (ρ * Real.log p) := by
      rw [Real.rpow_def_of_pos hp0, mul_comm (Real.log p)]
      have h2 := exp_le_one_add (ρ * Real.log p)
      have h3 : Real.exp (ρ * Real.log p) ≤ Real.exp H := Real.exp_le_exp.2 hlogp
      nlinarith [mul_nonneg hρ0 hlog0]
    have hinv : 1 / ((p : ℝ) * (1 - (k : ℝ) / p)) ≤ 1 / p + 2 * k * (1 / (p : ℝ) ^ 2) := by
      have e1 : (p : ℝ) * (1 - (k : ℝ) / p) = p - k := by field_simp
      rw [e1]
      have h4 : (0 : ℝ) < p - k := by
        have : (0 : ℝ) ≤ k := by positivity
        linarith
      rw [div_le_iff₀ h4]
      have e2 : (1 / (p : ℝ) + 2 * k * (1 / (p : ℝ) ^ 2)) * (p - k) =
          1 + (k / p) * (1 - 2 * k / p) := by field_simp; ring
      rw [e2]
      have h5 : 0 ≤ (k : ℝ) / p := by positivity
      have h6 : 0 ≤ 1 - 2 * (k : ℝ) / p := by
        rw [sub_nonneg, div_le_one hp0]; exact hkp
      nlinarith
    unfold αfun
    rw [ite_eq_left ⟨hp2, hp3⟩, div_eq_mul_one_div ((p : ℝ) ^ ρ)]
    have hrp0 : 0 ≤ (p : ℝ) ^ ρ := by positivity
    calc (p : ℝ) ^ ρ * (1 / (p * (1 - (k : ℝ) / p)))
        ≤ (1 + Real.exp H * (ρ * Real.log p)) * (1 / p + 2 * k * (1 / (p : ℝ) ^ 2)) :=
          mul_le_mul hrp hinv (by
            have := (inv_one_sub_le (hPk.trans hp2.le) hp1.pos).1
            positivity) (by positivity)
      _ = 1 / p + Real.exp H * ρ * (Real.log p / p) +
          2 * k * (1 + Real.exp H * (ρ * Real.log p)) * (1 / (p : ℝ) ^ 2) := by ring
      _ ≤ _ := by
          have : Real.exp H * (ρ * Real.log p) ≤ H * Real.exp H := by
            rw [mul_comm H]; exact mul_le_mul_of_nonneg_left hlogp (Real.exp_pos H).le
          gcongr
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  have h2 := sum_log_pool_le P hY
  have h3 := sum_inv_sq_le hP (pool P Y) (fun n hn => ((mem_pool hY0).1 hn).2.1)
  have hP1 : (1 : ℝ) / P ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hP)]; exact_mod_cast hP
  have h4 : Real.exp H * ρ * ∑ p ∈ pool P Y, Real.log p / p ≤ 2 * H * Real.exp H := by
    calc _ ≤ Real.exp H * ρ * (2 * Real.log Y) := by
          gcongr
      _ = 2 * Real.exp H * (ρ * Real.log Y) := by ring
      _ ≤ 2 * Real.exp H * H := by gcongr
      _ = _ := by ring
  have h5 : 2 * k * (1 + H * Real.exp H) * ∑ p ∈ pool P Y, 1 / (p : ℝ) ^ 2 ≤
      2 * k * (1 + H * Real.exp H) := by
    have : 0 ≤ 2 * (k : ℝ) * (1 + H * Real.exp H) := by positivity
    nlinarith
  linarith

end HallTenenbaumMinimum
