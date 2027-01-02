import Conjectures.RelayInitialSlope.Report
import Conjectures.RelayInitialSlope.Component

/-!
# A row meeting two components

If some row of the relay channel meets a closed set and its complement, a one-letter test which uses
this row rarely gives unit slope.
-/

set_option linter.unusedSectionVars false

open Finset Filter Topology
open scoped Classical

namespace RelayInitialSlope

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {W : X → Y → ℝ} {V : X → Z → ℝ}
  {T : Y → Z → ℝ} {Ps : X → ℝ}

/-- An input law as a law on blocks of length one. -/
def one (P : X → ℝ) (x : Fin 1 → X) : ℝ := P (x 0)

lemma sum_one_block {S : Type*} [Fintype S] (f : (Fin 1 → S) → ℝ) :
    ∑ s, f s = ∑ a, f fun _ => a := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) S).symm]
  exact sum_congr rfl fun a _ => congrArg f (funext fun i => rfl)

lemma one_isLaw {P : X → ℝ} (hP : IsLaw P) : IsLaw (one P) :=
  ⟨fun x => hP.nonneg _, by rw [sum_one_block]; exact hP.sum_one⟩

lemma blk_one (W : X → Y → ℝ) (x : Fin 1 → X) (y : Fin 1 → Y) : blk W x y = W (x 0) (y 0) := by
  simp [blk]

lemma out_one (P : X → ℝ) (W : X → Y → ℝ) (y : Fin 1 → Y) : out (one P) (blk W) y = out P W (y 0) := by
  unfold out
  rw [sum_one_block]
  simp [one, blk_one]

lemma acc_one (V : X → Z → ℝ) (J : Z → Bool) (x : Fin 1 → X) :
    acc (blk V) (fun z : Fin 1 → Z => J (z 0)) x = acc V J (x 0) := by
  unfold acc
  rw [sum_one_block]
  simp [blk_one]

lemma hit_one (P : X → ℝ) (W : X → Y → ℝ) (V : X → Z → ℝ) (J : Z → Bool) (y : Fin 1 → Y) :
    hit (one P) (blk W) (blk V) (fun z : Fin 1 → Z => J (z 0)) y = hit P W V J (y 0) := by
  unfold hit
  rw [sum_one_block]
  simp [one, blk_one, acc_one]

section
variable (hW : IsChannel W) (hV : IsChannel V) (hT : DegradedBy W V T)
  (hPs : CapacityAchieving W Ps)
include hW hV hT hPs

/-- The loss of an input law on one letter is at most its mass outside the optimal law times `C`. -/
lemma loss_one_le {P₁ : X → ℝ} (hP₁ : IsLaw P₁) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (1 : ℕ) * mutInfo Ps W - mutInfo (one (mix ε Ps P₁)) (blk W) ≤ ε * mutInfo Ps W := by
  have hP := mix_isLaw h0 h1 hPs.1 hP₁
  have hq := out_isLaw hPs.1 hW
  have hne : ∀ x y, W x y ≠ 0 → out Ps W y ≠ 0 := fun x y h => (out_pos_of_row hW hPs h).ne'
  have e1 : mutInfo (one (mix ε Ps P₁)) (blk W) = mutInfo (mix ε Ps P₁) W := by
    have a1 := block_loss hW hPs (one_isLaw hP)
    have a2 := mutInfo_eq hW hPs hP
    have e2 : dv (out (one (mix ε Ps P₁)) (blk W)) (piLaw fun _ => out Ps W) =
        dv (out (mix ε Ps P₁) W) (out Ps W) := by
      unfold dv
      rw [sum_one_block]
      simp [out_one, piLaw]
    have e3 : ∑ x, one (mix ε Ps P₁) x * ∑ i, gapAt W Ps (x i) =
        ∑ x, mix ε Ps P₁ x * gapAt W Ps x := by
      rw [sum_one_block]; simp [one]
    rw [e2, e3, Nat.cast_one, one_mul] at a1
    linarith
  rw [e1, Nat.cast_one, one_mul]
  -- the information is concave in the input
  set r := out (mix ε Ps P₁) W with hr
  have hlow : (1 - ε) * mutInfo Ps W ≤ mutInfo (mix ε Ps P₁) W := by
    by_cases hε : ε = 1
    · rw [hε, sub_self, zero_mul]; exact MI_nonneg (ioLaw_isLaw (hε ▸ hP) hW) _ _
    have h1' : ε < 1 := lt_of_le_of_ne h1 hε
    have hrpos : ∀ x y, W x y ≠ 0 → Ps x ≠ 0 → 0 < r y := fun x y h h' => by
      have := (out_isLaw hPs.1 hW).nonneg y
      have h3 := out_pos_of_row hW hPs h
      have h4 := (out_isLaw hP₁ hW).nonneg y
      rw [hr, out_mix]; nlinarith
    have hrq : ∀ y, 0 < out Ps W y → 0 < r y := fun y h3 => by
      have h4 := (out_isLaw hP₁ hW).nonneg y
      rw [hr, out_mix]; nlinarith
    have hrl : IsLaw r := out_isLaw hP hW
    have b1 := mutInfo_golden hPs.1 hW (q := r) fun x y h h' => (hrpos x y h' h).ne'
    have b2 := dv_nonneg hq hrl hrq
    rw [mutInfo_eq_sum hP hW]
    have b3 : ∀ x, (1 - ε) * (Ps x * dv (W x) r) ≤ mix ε Ps P₁ x * dv (W x) r := fun x => by
      by_cases hx : mix ε Ps P₁ x = 0
      · have : Ps x = 0 := by
          have h3 := hPs.1.nonneg x
          have h4 := mul_nonneg h0 (hP₁.nonneg x)
          unfold mix at hx
          nlinarith
        simp [hx, this]
      have h5 : 0 ≤ dv (W x) r := dv_nonneg (hW x) hrl fun y hy =>
        (hrl.nonneg y).lt_of_ne (out_ne_zero hP hW hx hy.ne').symm
      have h6 := mul_nonneg (mul_nonneg h0 (hP₁.nonneg x)) h5
      unfold mix; linarith
    calc (1 - ε) * mutInfo Ps W ≤ (1 - ε) * ∑ x, Ps x * dv (W x) r :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ _ := by rw [mul_sum]; exact sum_le_sum fun x _ => b3 x
  linarith

omit hPs in
/-- The side of the closed set which the used rows giving `y₀` avoid. -/
lemma exists_side {S : Finset Z} (hS : ClosedSet V Ps S) {x₀ : X} {z z' : Z} (hz : z ∈ S)
    (hz' : z' ∉ S) (hv : V x₀ z ≠ 0) (hv' : V x₀ z' ≠ 0) (y₀ : Y) :
    ∃ J : Z → Bool, (∀ x, Ps x ≠ 0 → acc V J x = 0 ∨ acc V J x = 1) ∧
      (∀ x, Ps x ≠ 0 → W x y₀ ≠ 0 → acc V J x = 0) ∧ 0 < acc V J x₀ := by
  obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := T y₀)
    (by rw [(hT.1 y₀).sum_one]; exact one_ne_zero)
  have hrow : ∀ x, W x y₀ ≠ 0 → V x t ≠ 0 := fun x hx => by
    rw [hT.2]
    exact ne_of_gt (sum_pos' (fun y _ => mul_nonneg ((hW x).nonneg y) ((hT.1 y).nonneg t))
      ⟨y₀, mem_univ _, mul_pos (((hW x).nonneg y₀).lt_of_ne hx.symm)
        (((hT.1 y₀).nonneg t).lt_of_ne ht.symm)⟩)
  let D : (Z → Prop) → Z → Bool := fun B z => decide (B z)
  have hall : ∀ (B : Z → Prop) (x : X), (∀ z, V x z ≠ 0 → B z) → acc V (D B) x = 1 :=
    fun B x h => by
      rw [← (hV x).sum_one]
      refine sum_congr rfl fun z _ => ?_
      by_cases hv : V x z = 0
      · simp [hv]
      · simp [D, h z hv]
  have hno : ∀ (B : Z → Prop) (x : X), (∀ z, V x z ≠ 0 → ¬ B z) →
      acc V (D B) x = 0 := fun B x h => by
      refine sum_eq_zero fun z _ => ?_
      by_cases hv : V x z = 0
      · simp [hv]
      · simp [D, h z hv]
  have hsome : ∀ (B : Z → Prop) (x : X) (z : Z), V x z ≠ 0 → B z →
      0 < acc V (D B) x := fun B x z h h' =>
    sum_pos' (fun z _ => by split_ifs; exacts [(hV x).nonneg z, le_rfl]) ⟨z, mem_univ _, by
      simpa [D, h'] using ((hV x).nonneg z).lt_of_ne h.symm⟩
  by_cases hts : t ∈ S
  · refine ⟨D (· ∉ S), fun x hx => ?_, fun x hx hw => ?_, hsome (· ∉ S) _ _ hv' hz'⟩
    · rcases hS x hx with h | h
      · exact Or.inr (hall (· ∉ S) x fun z hv hzs => hv (h z hzs))
      · exact Or.inl (hno (· ∉ S) x fun z hv hzs => hv (h z hzs))
    · rcases hS x hx with h | h
      · exact absurd (h t hts) (hrow x hw)
      · exact hno (· ∉ S) x fun z hv hzs => hv (h z hzs)
  · refine ⟨D (· ∈ S), fun x hx => ?_, fun x hx hw => ?_, hsome (· ∈ S) _ _ hv hz⟩
    · rcases hS x hx with h | h
      · exact Or.inl (hno (· ∈ S) x fun z hv hzs => hv (h z hzs))
      · exact Or.inr (hall (· ∈ S) x fun z hv => by by_contra hzs; exact hv (h z hzs))
    · rcases hS x hx with h | h
      · exact hno (· ∈ S) x fun z hv hzs => hv (h z hzs)
      · exact absurd (h t hts) (hrow x hw)

/-- **Unit slope from a spanning row.** -/
theorem unit_slope_of_spanning [Nonempty X] {S : Finset Z} (hS : ClosedSet V Ps S) {x₀ : X} {z z' : Z}
    (hz : z ∈ S) (hz' : z' ∉ S) (hv : V x₀ z ≠ 0) (hv' : V x₀ z' ≠ 0) :
    HasDerivWithinAt (capacity W V) 1 (Set.Ici 0) 0 := by
  have hp := hPs.1
  have hq := out_isLaw hp hW
  -- an output reached from the row, and the side of the closed set which its used rows avoid
  obtain ⟨y₀, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := W x₀)
    (by rw [(hW x₀).sum_one]; exact one_ne_zero)
  have w0 : 0 < W x₀ y₀ := ((hW x₀).nonneg y₀).lt_of_ne hy.symm
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := exists_side hW hV hT hS hz hz' hv hv' y₀
  set κ := W x₀ y₀ * acc V J x₀ with hκ
  have κ0 : 0 < κ := mul_pos w0 hJ3
  set q := out Ps W y₀ with hqd
  have q0 : 0 < q := out_pos_of_row hW hPs hy
  set C := mutInfo Ps W with hC
  have C0 : 0 ≤ C := MI_nonneg (ioLaw_isLaw hp hW) _ _
  refine unit_slope_of_tests hW hPs hV fun δ hδ => ?_
  set K := (C + 1) / (δ * κ) with hK
  have K0 : 0 < K := by positivity
  set ε := min (1 / 2) (q / (2 * κ * 2 ^ K)) with hε
  have ε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have ε1 : ε ≤ 1 / 2 := min_le_left _ _
  have ε2 : ε * (2 * κ * 2 ^ K) ≤ q := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  let P₁ : X → ℝ := fun x => if x = x₀ then 1 else 0
  have hP₁ : IsLaw P₁ := ⟨fun x => by simp only [P₁]; split_ifs <;> norm_num, by simp [P₁]⟩
  have hP := mix_isLaw ε0.le (by linarith : ε ≤ 1) hp hP₁
  have bW := blk_isChannel (ι := Fin 1) hW
  have bV := blk_isChannel (ι := Fin 1) hV
  have hnoise : reportNoise (one (mix ε Ps P₁)) (blk W) (blk V) (fun z : Fin 1 → Z => J (z 0)) ≤ ε := by
    rw [reportNoise_eq bV _ (one_isLaw hP) bW, sum_one_block]
    have e : ∀ x, one (mix ε Ps P₁) (fun _ => x) * h2 (acc (blk V) (fun z : Fin 1 → Z => J (z 0)) fun _ => x) ≤
        ε * P₁ x := fun x => by
      rw [acc_one]
      change mix ε Ps P₁ x * h2 (acc V J x) ≤ _
      have a1 : Ps x * h2 (acc V J x) = 0 := by
        by_cases hx : Ps x = 0
        · rw [hx, zero_mul]
        · rcases hJ1 x hx with h | h <;> simp [h, h2]
      have a2 := mul_le_of_le_one_right (mul_nonneg ε0.le (hP₁.nonneg x)) (h2_le_one (acc V J x))
      have a3 : mix ε Ps P₁ x * h2 (acc V J x) =
          (1 - ε) * (Ps x * h2 (acc V J x)) + ε * P₁ x * h2 (acc V J x) := by unfold mix; ring
      rw [a3, a1, mul_zero, zero_add]; exact a2
    refine (sum_le_sum fun x _ => e x).trans_eq ?_
    rw [← mul_sum, hP₁.sum_one, mul_one]
  have hhit : hit (mix ε Ps P₁) W V J y₀ = ε * κ := by
    rw [hit_mix]
    have a1 : hit Ps W V J y₀ = 0 := sum_eq_zero fun x _ => by
      by_cases hx : Ps x = 0
      · rw [hx, zero_mul]
      by_cases hw : W x y₀ = 0
      · rw [hw, zero_mul, mul_zero]
      · rw [hJ2 x hx hw, mul_zero, mul_zero]
    have a2 : hit P₁ W V J y₀ = κ := by simp [hit, P₁, hκ]
    rw [a1, a2]; ring
  have hout : q / 2 ≤ out (mix ε Ps P₁) W y₀ := by
    have := (out_isLaw hP₁ hW).nonneg y₀
    rw [out_mix, ← hqd]; nlinarith
  have hcost : ε * κ * K ≤ reportCost (one (mix ε Ps P₁)) (blk W) (blk V) (fun z : Fin 1 → Z => J (z 0)) := by
    refine le_trans ?_ (reportCost_ge bV _ (one_isLaw hP) bW)
    rw [sum_one_block]
    simp only [hit_one, out_one]
    have hpos : ∀ y, 0 ≤ hit (mix ε Ps P₁) W V J y *
        Real.logb 2 (out (mix ε Ps P₁) W y / hit (mix ε Ps P₁) W V J y) := fun y => by
      have a1 := hit_nonneg hV J hP hW y
      have a2 := hit_le_out hV J hP hW y
      rcases a1.eq_or_lt with h | h
      · rw [← h, zero_mul]
      · exact mul_nonneg a1 (Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ h]; linarith))
    refine le_trans ?_ (single_le_sum (fun y _ => hpos y) (mem_univ y₀))
    rw [hhit]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.le_logb_iff_rpow_le (by norm_num) (div_pos (by linarith) (by positivity)),
      le_div_iff₀ (by positivity)]
    linarith
  have hKδ : δ * (ε * κ * K) = ε * (C + 1) := by rw [hK]; field_simp
  refine ⟨1, one_pos, one (mix ε Ps P₁), one_isLaw hP, fun z : Fin 1 → Z => J (z 0),
    lt_of_lt_of_le (by positivity) hcost, ?_⟩
  have hl := loss_one_le hW hV hT hPs hP₁ ε0.le (by linarith : ε ≤ 1)
  have := mul_le_mul_of_nonneg_left hcost hδ.le
  linarith

end

end RelayInitialSlope
