import Conjectures.ExcursionCoverage.Near
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The second moment -/

open MeasureTheory Set
open scoped ENNReal

namespace ExcursionCoverage

lemma geom_bound {σ : ℝ} (hσ : 0 < σ) (F : Finset ℕ) :
    ∑ i ∈ F, Real.exp (-(σ * i)) ≤ 1 + 1 / σ := by
  have h1 : Real.exp (-σ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 : ∀ i : ℕ, Real.exp (-(σ * i)) = Real.exp (-σ) ^ i := fun i => by
    rw [← Real.exp_nat_mul]; ring_nf
  simp only [h2]
  have hs := summable_geometric_of_lt_one (Real.exp_pos _).le h1
  refine (hs.sum_le_tsum F fun i _ => by positivity).trans ?_
  rw [tsum_geometric_of_lt_one (Real.exp_pos _).le h1]
  have h3 : Real.exp (-σ) ≤ 1 / (1 + σ) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp σ])
  have h4 : σ / (1 + σ) ≤ 1 - Real.exp (-σ) := by
    have : σ / (1 + σ) = 1 - 1 / (1 + σ) := by field_simp; ring
    linarith
  calc (1 - Real.exp (-σ))⁻¹ ≤ (σ / (1 + σ))⁻¹ := by gcongr
    _ = _ := by rw [inv_div]; field_simp; ring

lemma nat_sum {σ T : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T) (F : Finset ℕ) :
    ∑ i ∈ F, Real.exp (-(σ * |(i : ℝ) - T|)) ≤ 2 * (1 + 1 / σ) := by
  rw [← Finset.sum_filter_add_sum_filter_not F (fun i => ⌈T⌉₊ ≤ i), two_mul]
  refine add_le_add ?_ ?_
  · have hinj : Set.InjOn (fun i => i - ⌈T⌉₊) ((F.filter fun i => ⌈T⌉₊ ≤ i : Finset ℕ) : Set ℕ) := by
      intro a ha b hb h
      have h1 := (Finset.mem_filter.1 ha).2; have h2 := (Finset.mem_filter.1 hb).2
      dsimp only at h; omega
    refine le_trans ?_ (geom_bound hσ ((F.filter fun i => ⌈T⌉₊ ≤ i).image fun i => i - ⌈T⌉₊))
    rw [Finset.sum_image hinj]
    refine Finset.sum_le_sum fun i hi => Real.exp_le_exp.2 (neg_le_neg ?_)
    have h1 := (Finset.mem_filter.1 hi).2
    rw [Nat.cast_sub h1]
    gcongr
    exact (sub_le_sub_left (Nat.le_ceil T) _).trans (le_abs_self _)
  · have hinj : Set.InjOn (fun i => ⌊T⌋₊ - i) ((F.filter fun i => ¬ ⌈T⌉₊ ≤ i : Finset ℕ) : Set ℕ) := by
      intro a ha b hb h
      have h1 := (Finset.mem_filter.1 ha).2; have h2 := (Finset.mem_filter.1 hb).2
      have h3 := Nat.ceil_le_floor_add_one T
      dsimp only at h; omega
    refine le_trans ?_ (geom_bound hσ ((F.filter fun i => ¬ ⌈T⌉₊ ≤ i).image fun i => ⌊T⌋₊ - i))
    rw [Finset.sum_image hinj]
    refine Finset.sum_le_sum fun i hi => Real.exp_le_exp.2 (neg_le_neg ?_)
    have h1 := (Finset.mem_filter.1 hi).2
    have h3 := Nat.ceil_le_floor_add_one T
    rw [Nat.cast_sub (by omega)]
    gcongr
    rw [abs_sub_comm]
    exact (sub_le_sub_right (Nat.floor_le hT) _).trans (le_abs_self _)

/-- Times in distinct cells of rank `q`. -/
lemma grid_sum {σ T : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T) (q : ℕ) (F : Finset ℕ)
    (hF : Set.InjOn (fun m : ℕ => ⌊(q : ℝ) * Real.log m⌋₊) (F : Set ℕ)) :
    ∑ m ∈ F, Real.exp (-(σ * |(q : ℝ) * Real.log m - T|)) ≤ 2 * Real.exp σ * (1 + 1 / σ) := by
  have h1 := nat_sum hσ hT (F.image fun m : ℕ => ⌊(q : ℝ) * Real.log m⌋₊)
  rw [Finset.sum_image hF] at h1
  calc _ ≤ ∑ m ∈ F, Real.exp σ * Real.exp (-(σ * |((⌊(q : ℝ) * Real.log m⌋₊ : ℕ) : ℝ) - T|)) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h0 : 0 ≤ (q : ℝ) * Real.log m := mul_nonneg (Nat.cast_nonneg q) (Real.log_natCast_nonneg m)
        have h2 := Nat.floor_le h0
        have h3 := Nat.lt_floor_add_one ((q : ℝ) * Real.log m)
        set a := (q : ℝ) * Real.log m
        have h4 : |((⌊a⌋₊ : ℕ) : ℝ) - T| ≤ |a - T| + 1 := by
          have h5 := abs_add_le (((⌊a⌋₊ : ℕ) : ℝ) - a) (a - T)
          rw [sub_add_sub_cancel] at h5
          have h6 : |((⌊a⌋₊ : ℕ) : ℝ) - a| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
          linarith
        have := mul_le_mul_of_nonneg_left h4 hσ.le
        linarith
    _ ≤ Real.exp σ * (2 * (1 + 1 / σ)) := by rw [← Finset.mul_sum]; gcongr
    _ = _ := by ring

/-- A family of times with counts `f`, at most one in each cell. -/
def Sep (f : ℕ → ℕ) (E : Finset ℕ) : Prop :=
  Set.InjOn (fun n : ℕ => (f n, ⌊(f n : ℝ) * Real.log n⌋₊)) (E : Set ℕ)

/-- Summation over all ranks. -/
lemma rank_sum {f : ℕ → ℕ} {E : Finset ℕ} (hE : Sep f E) (φ σ : ℕ → ℝ) (hφ : ∀ q, 0 ≤ φ q)
    (hσ : ∀ q, 1 ≤ q → 0 < σ q) (hf : ∀ n ∈ E, 1 ≤ f n) (n : ℕ) :
    ∑ m ∈ E, φ (f m) * Real.exp (-(σ (f m) * |(f m : ℝ) * Real.log m - (f m : ℝ) * Real.log n|)) ≤
      ∑ q ∈ E.image f, φ q * (2 * Real.exp (σ q) * (1 + 1 / σ q)) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := E.image f) fun m hm => Finset.mem_image_of_mem f hm]
  refine Finset.sum_le_sum fun q hq => ?_
  have hq1 : 1 ≤ q := by obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hq; exact hf m hm
  have h1 : ∀ m ∈ E.filter fun m => f m = q, φ (f m) *
      Real.exp (-(σ (f m) * |(f m : ℝ) * Real.log m - (f m : ℝ) * Real.log n|)) =
      φ q * Real.exp (-(σ q * |(q : ℝ) * Real.log m - (q : ℝ) * Real.log n|)) := by
    intro m hm; rw [(Finset.mem_filter.1 hm).2]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (grid_sum (hσ q hq1)
    (mul_nonneg (Nat.cast_nonneg q) (Real.log_natCast_nonneg n)) q _ ?_) (hφ q)
  intro a ha b hb h
  have ha' := Finset.mem_filter.1 ha; have hb' := Finset.mem_filter.1 hb
  refine hE ha'.1 hb'.1 ?_
  dsimp only at h ⊢
  rw [ha'.2, hb'.2, h]

/-- The function that dominates the sums over ranks. -/
noncomputable def psi (c : ℝ) (q : ℕ) : ℝ := 2 * Real.exp c * (1 + (1 + q) / c) * Real.exp (-(c * q))

lemma psi_nonneg {c : ℝ} (hc : 0 < c) (q : ℕ) : 0 ≤ psi c q := by unfold psi; positivity

lemma psi_summable {c : ℝ} (hc : 0 < c) : Summable (psi c) := by
  have h0 := Real.summable_pow_mul_exp_neg_nat_mul 0 hc
  have h1 := Real.summable_pow_mul_exp_neg_nat_mul 1 hc
  have h := (h0.mul_left (2 * Real.exp c * (1 + 1 / c))).add (h1.mul_left (2 * Real.exp c * (1 / c)))
  refine h.congr fun q => ?_
  rw [psi, show -(c * (q : ℝ)) = -c * q by ring]; ring

/-- The pair bound, in a form that does not depend on the order of the two times. -/
noncomputable def pb (x c : ℝ) (k l n m : ℕ) : ℝ :=
  w x k * (Real.exp (-(c * l)) * Real.exp (-(c / l * |(l : ℝ) * Real.log m - (l : ℝ) * Real.log n|))) +
  w x k * ((if k ≤ l then Real.exp (-(c * (l - k : ℕ))) else 0) *
    Real.exp (-(c * k / l * |(l : ℝ) * Real.log m - (l : ℝ) * Real.log n|)))

lemma pb_nonneg (x c : ℝ) {k : ℕ} (hk : 1 ≤ k) (l n m : ℕ) : 0 ≤ pb x c k l n m := by
  have := w_pos x hk
  unfold pb; split_ifs <;> positivity

lemma pair_bound {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : ∃ C > 0, ∃ c > 0, ∃ K : ℝ, 1 ≤ K ∧
    ∀ k l n m : ℕ, 1 ≤ k → 1 ≤ l → K * k ^ 5 ≤ n → K * l ^ 5 ≤ m →
      W (Ev k n (x * n) ∩ Ev l m (x * m)) ≤ ENNReal.ofReal
        (C * (w x k * w x l + pb x c k l n m + pb x c l k m n)) := by
  obtain ⟨C1, hC1, c1, hc1, K1, hK1, hfar⟩ := far_pair h0 h1
  obtain ⟨C2, hC2, c2, hc2, K2, hK2, hnear⟩ := near_pair h0 h1
  set c := min (c1 / 2) c2 with hc
  have hc0 : 0 < c := by positivity
  -- reduction to ordered times
  have key : ∀ k l n m : ℕ, 1 ≤ k → 1 ≤ l → max K1 K2 * k ^ 5 ≤ n → max K1 K2 * l ^ 5 ≤ m → n ≤ m →
      W (Ev k n (x * n) ∩ Ev l m (x * m)) ≤ ENNReal.ofReal
        ((C1 + C2) * (w x k * w x l + pb x c k l n m + pb x c l k m n)) := by
    intro k l n m hk hl hn hm hnm
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hK0 : 0 < max K1 K2 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hnp : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
    have hmp : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
    have hnmr : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have hwk := w_pos x hk
    have hwl := w_pos x hl
    have p1 := pb_nonneg x c hk l n m
    have p2 := pb_nonneg x c hl k m n
    have hlog : Real.log ((m : ℝ) / n) = Real.log m - Real.log n := Real.log_div hmp.ne' hnp.ne'
    have hlog0 : 0 ≤ Real.log (m : ℝ) - Real.log n := by
      rw [← hlog]; exact Real.log_nonneg ((one_le_div hnp).2 hnmr)
    have habs : ∀ q : ℕ, |(q : ℝ) * Real.log m - (q : ℝ) * Real.log n| = q * Real.log ((m : ℝ) / n) := by
      intro q; rw [← mul_sub, ← hlog, abs_of_nonneg (by rw [hlog]; positivity)]
    have habs' : ∀ q : ℕ, |(q : ℝ) * Real.log n - (q : ℝ) * Real.log m| = q * Real.log ((m : ℝ) / n) := by
      intro q; rw [abs_sub_comm]; exact habs q
    have hlr0 : 0 ≤ Real.log ((m : ℝ) / n) := by rw [hlog]; exact hlog0
    by_cases hc' : 2 * (n : ℝ) ≤ x * m
    · refine (hfar k l n m hk hl ?_ ?_ hc').trans (ENNReal.ofReal_le_ofReal ?_)
      · refine le_trans ?_ hn; gcongr <;> first | exact le_max_left _ _ | norm_num
      · refine le_trans ?_ hm; gcongr <;> first | exact le_max_left _ _ | norm_num
      have h3 : (if (m : ℝ) < l * n then Real.exp (-(c1 * l)) else 0) ≤
          Real.exp (-(c * l)) * Real.exp (-(c / l * |(l : ℝ) * Real.log m - (l : ℝ) * Real.log n|)) := by
        split_ifs with h4
        · rw [← Real.exp_add, habs]
          refine Real.exp_le_exp.2 ?_
          have h5 : Real.log ((m : ℝ) / n) ≤ l := by
            have h6 : (m : ℝ) / n ≤ l := by rw [div_le_iff₀ hnp]; exact h4.le
            have h7 := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) / n by positivity)
            linarith
          have e : c / l * (l * Real.log ((m : ℝ) / n)) = c * Real.log ((m : ℝ) / n) := by field_simp
          rw [e]
          have h8 : c * Real.log ((m : ℝ) / n) ≤ c * l := by gcongr
          have h9 : 2 * c ≤ c1 := by have : c ≤ c1 / 2 := min_le_left _ _
                                     linarith
          have h10 : 2 * c * l ≤ c1 * l := by gcongr
          linarith
        · positivity
      have h11 : w x k * (if (m : ℝ) < l * n then Real.exp (-(c1 * l)) else 0) ≤ pb x c k l n m := by
        rw [pb]
        refine le_add_of_le_of_nonneg (by gcongr) ?_
        split_ifs <;> positivity
      have h12 : 0 ≤ w x k * w x l + pb x c k l n m + pb x c l k m n := by positivity
      calc _ = C1 * (w x k * w x l + w x k * (if (m : ℝ) < l * n then Real.exp (-(c1 * l)) else 0)) := by ring
        _ ≤ C1 * (w x k * w x l + pb x c k l n m + pb x c l k m n) := by
            refine mul_le_mul_of_nonneg_left ?_ hC1.le; linarith
        _ ≤ _ := by refine mul_le_mul_of_nonneg_right ?_ h12; linarith
    · push Not at hc'
      refine (hnear k l n m hk hl ?_ ?_ hnm hc').trans (ENNReal.ofReal_le_ofReal ?_)
      · refine le_trans ?_ hn; gcongr; exact le_max_right _ _
      · refine le_trans ?_ hm; gcongr; exact le_max_right _ _
      have h12 : 0 ≤ w x k * w x l + pb x c k l n m + pb x c l k m n := by positivity
      have hcc : c ≤ c2 := min_le_right _ _
      have h13 : w x (min k l) * Real.exp (-(c2 * (|(k : ℝ) - l| + (min k l : ℕ) * Real.log (m / n)))) ≤
          pb x c k l n m + pb x c l k m n := by
        rcases le_total k l with hkl | hkl
        · refine le_add_of_le_of_nonneg ?_ p2
          rw [pb, min_eq_left hkl, ite_eq_left hkl, habs]
          refine le_add_of_nonneg_of_le (by positivity) ?_
          rw [← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hwk.le
          have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
          rw [Nat.cast_sub hkl, abs_sub_comm, abs_of_nonneg (by linarith)]
          have e : c * k / l * (l * Real.log ((m : ℝ) / n)) = c * (k * Real.log ((m : ℝ) / n)) := by field_simp
          rw [e]
          have : c * (((l : ℝ) - k) + k * Real.log ((m : ℝ) / n)) ≤
              c2 * (((l : ℝ) - k) + k * Real.log ((m : ℝ) / n)) := by
            refine mul_le_mul_of_nonneg_right hcc (add_nonneg (by linarith) (by positivity))
          linarith
        · refine le_add_of_nonneg_of_le p1 ?_
          rw [pb, min_eq_right hkl, ite_eq_left hkl, habs']
          refine le_add_of_nonneg_of_le (by positivity) ?_
          rw [← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hwl.le
          have hkl' : (l : ℝ) ≤ k := by exact_mod_cast hkl
          rw [Nat.cast_sub hkl, abs_of_nonneg (by linarith)]
          have e : c * l / k * (k * Real.log ((m : ℝ) / n)) = c * (l * Real.log ((m : ℝ) / n)) := by field_simp
          rw [e]
          have : c * (((k : ℝ) - l) + l * Real.log ((m : ℝ) / n)) ≤
              c2 * (((k : ℝ) - l) + l * Real.log ((m : ℝ) / n)) := by
            refine mul_le_mul_of_nonneg_right hcc (add_nonneg (by linarith) (by positivity))
          linarith
      calc _ = C2 * (w x (min k l) *
            Real.exp (-(c2 * (|(k : ℝ) - l| + (min k l : ℕ) * Real.log (m / n))))) := by ring
        _ ≤ C2 * (w x k * w x l + pb x c k l n m + pb x c l k m n) := by
            refine mul_le_mul_of_nonneg_left ?_ hC2.le
            have : 0 ≤ w x k * w x l := by positivity
            linarith
        _ ≤ _ := by refine mul_le_mul_of_nonneg_right ?_ h12; linarith
  refine ⟨C1 + C2, by positivity, c, hc0, max K1 K2, hK1.trans (le_max_left _ _),
    fun k l n m hk hl hn hm => ?_⟩
  rcases le_total n m with h | h
  · exact key k l n m hk hl hn hm h
  · rw [inter_comm]
    refine (key l k m n hl hk hm hn h).trans (le_of_eq ?_)
    congr 1; ring

end ExcursionCoverage
