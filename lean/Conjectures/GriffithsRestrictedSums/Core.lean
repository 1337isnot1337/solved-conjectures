import Conjectures.GriffithsRestrictedSums.Limit
import Conjectures.GriffithsRestrictedSums.Moments

/-!
# The expected fraction for fixed offset types

For a set `P` of indices with offsets uniform on the large scale, the expected fraction of distinct
subset sums is compared with the binomial average `Gm`. The error is an explicit function of the
parameters, and it tends to zero under growth conditions on them.
-/

namespace GriffithsRestrictedSums

open Finset Filter Topology

/-! ### Explicit error -/

/-- Recursive bound for the weight of the exceptional families. -/
noncomputable def bb (K : ℝ) (p : ℕ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => (2 ^ r + K) * bb K p r + K ^ (r + 1) * dlt p (r + 1)

lemma bb_nonneg {K : ℝ} (hK : 0 ≤ K) (p : ℕ) : ∀ r, 0 ≤ bb K p r
  | 0 => le_rfl
  | r + 1 => by
    have h1 := bb_nonneg hK p r
    have h2 := dlt_nonneg p (r + 1)
    unfold bb; positivity

/-- The numerical error in the `r`-th factorial moment. -/
noncomputable def ERR (K : ℝ) (p : ℕ) (E L : ℝ) (r : ℕ) : ℝ :=
  bb K p r + ((L + E) ^ r - L ^ r) + L ^ r * dlt p r

lemma pow_diff_mono {a b E : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hE : 0 ≤ E) (r : ℕ) :
    (a + E) ^ r - a ^ r ≤ (b + E) ^ r - b ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : 0 ≤ (a + E) ^ r - a ^ r :=
      sub_nonneg.2 (pow_le_pow_left₀ ha (by linarith) r)
    have h2 : (a + E) ^ r ≤ (b + E) ^ r := pow_le_pow_left₀ (by positivity) (by linarith) r
    calc (a + E) ^ (r + 1) - a ^ (r + 1) = a * ((a + E) ^ r - a ^ r) + E * (a + E) ^ r := by ring
      _ ≤ b * ((b + E) ^ r - b ^ r) + E * (b + E) ^ r :=
        add_le_add (mul_le_mul hab ih h1 (ha.trans hab)) (mul_le_mul_of_nonneg_left h2 hE)
      _ = _ := by ring

section frac

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expected fraction of distinct subset sums for given offset types. -/
noncomputable def frac (P : Finset ι) (q Λ : ℕ) : ℝ :=
  (∑ ω : ι → Fin Λ, (V (fun i => off P q Λ i (ω i)) univ : ℝ)) /
    ((Λ : ℝ) ^ Fintype.card ι * 2 ^ Fintype.card ι)

lemma badSum_le_bb {P : Finset ι} (hP : 2 ≤ P.card) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ∀ r, badSum P κ r ≤ bb (2 ^ Fintype.card ι * κ) P.card r
  | 0 => (badSum_zero hP κ).le
  | r + 1 => by
    refine (badSum_succ hκ hκ1 (by omega) r).trans ?_
    unfold bb
    exact add_le_add_left (mul_le_mul_of_nonneg_left (badSum_le_bb hP hκ hκ1 r)
      (by positivity)) _

lemma sum_inter_compl (P : Finset ι) (f : ℕ → ℝ) : ∑ T : Finset ι, f (T ∩ Pᶜ).card =
    2 ^ P.card * ∑ u ∈ range (Pᶜ.card + 1), (Pᶜ.card.choose u : ℝ) * f u := by
  have h1 : ∑ T : Finset ι, f (T ∩ Pᶜ).card =
      ∑ x ∈ P.powerset ×ˢ Pᶜ.powerset, f x.2.card := by
    refine sum_nbij' (fun T => (T ∩ P, T ∩ Pᶜ)) (fun x => x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
    · intro T _
      exact mem_product.2 ⟨mem_powerset.2 inter_subset_right, mem_powerset.2 inter_subset_right⟩
    · intro _ _; exact mem_univ _
    · intro T _
      ext i; simp only [mem_inter, mem_union, mem_compl]; tauto
    · rintro ⟨a, b⟩ h
      obtain ⟨ha, hb⟩ := mem_product.1 h
      have ha := mem_powerset.1 ha
      have hb := mem_powerset.1 hb
      refine Prod.ext ?_ ?_ <;> ext i <;> have h1 := @ha i <;> have h2 := @hb i <;>
        simp only [mem_compl] at h2 <;> simp only [mem_inter, mem_union, mem_compl] <;> tauto
    · intro _ _; rfl
  rw [h1, sum_product]
  dsimp only
  rw [sum_const, card_powerset, sum_powerset_apply_card]
  simp only [nsmul_eq_mul]
  push_cast; rfl

/-- The density scale. -/
noncomputable def Xs (m p Λ : ℕ) : ℝ := 2 ^ (m + p) / (√m * Λ)

lemma lam_eq {m : ℕ} (hm : 0 < m) (p Λ u : ℕ) : lam m p Λ u = Xs m p Λ * wm m u := by
  have : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  unfold lam Xs wm
  rw [pow_add]; field_simp

theorem frac_bound {P : Finset ι} {q τ : ℕ} (hq : 0 < q) (hτ : 0 < τ) (hw : Pᶜ.card ≤ τ)
    (hP : 2 ≤ P.card) (hm : 0 < Pᶜ.card) (k : ℕ) {L : ℝ} (hL : Xs Pᶜ.card P.card (q * τ) ≤ L) :
    |frac P q (q * τ) - Gm Pᶜ.card (Xs Pᶜ.card P.card (q * τ))| ≤
      ∑ r ∈ range (k + 2), ERR (2 ^ Fintype.card ι * (1 / q)) P.card
        (2 ^ P.card * ee Pᶜ.card P.card q (q * τ) (Dd Pᶜ.card)) L r + 2 * tl L (k + 1) := by
  set m := Pᶜ.card
  set p := P.card
  set Λ := q * τ
  set X := Xs m p Λ
  have hX : 0 ≤ X := by simp only [X, Xs]; positivity
  set s := Fintype.card ι
  have hs : s = p + m := (card_add_card_compl P).symm
  have hDd : 0 ≤ Dd m := (abs_nonneg _).trans (cz_step m 0)
  set E := 2 ^ p * ee m p q Λ (Dd m)
  have hE : 0 ≤ E := mul_nonneg (by positivity) (ee_nonneg _ _ _ _ hDd)
  set lm : Finset ι → ℝ := fun T => lam m p Λ (T ∩ Pᶜ).card
  have hlm0 : ∀ T, 0 ≤ lm T := fun T => by simp only [lm, lam]; positivity
  have hlm : ∀ T, lm T ≤ L := fun T => by
    simp only [lm]; rw [lam_eq hm]
    exact (mul_le_of_le_one_right hX (wm_le_one _ _)).trans hL
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hκ : (0 : ℝ) ≤ 1 / q := by positivity
  have hκ1 : (1 : ℝ) / q ≤ 1 := by rw [div_le_one (by linarith)]; exact hq1
  set EX : Finset ι → ℝ := fun T =>
    (∑ ω : ι → Fin Λ, 1 / (1 + (R P q Λ T ω : ℝ))) / (Λ : ℝ) ^ s
  have hone : ∀ T, |EX T - G₀ (lm T)| ≤
      ∑ r ∈ range (k + 2), ERR (2 ^ s * (1 / q)) p E L r + 2 * tl L (k + 1) := by
    intro T
    have h1 := recip_moment P T hq hτ hw (by omega) (cz_step m) k
    have h2 := G₀_series (hlm0 T) (hlm T) (k + 1)
    have h3 := (term_le_tl (hlm0 T) (k + 1)).trans (tl_mono (hlm0 T) (hlm T) (k + 1))
    have h4 : ∑ r ∈ range (k + 2), err P q Λ (Dd m) (lm T) r ≤
        ∑ r ∈ range (k + 2), ERR (2 ^ s * (1 / q)) p E L r := by
      refine sum_le_sum fun r _ => ?_
      unfold err ERR
      refine add_le_add (add_le_add (badSum_le_bb hP hκ hκ1 r)
        (pow_diff_mono (hlm0 T) (hlm T) hE r)) ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hlm0 T) (hlm T) r) (dlt_nonneg _ _)
    have h1' := abs_le.1 h1
    have h2' := abs_le.1 h2
    change _ ≤ EX T - _ ∧ EX T - _ ≤ _ at h1'
    rw [abs_le]; constructor <;> linarith
  have e1 : frac P q Λ = (∑ T, EX T) / 2 ^ s := by
    unfold frac
    simp only [V_eq_sum, EX]
    rw [sum_comm, ← sum_div, div_div]
  have e2 : Gm m X = (∑ T, G₀ (lm T)) / 2 ^ s := by
    simp only [lm]
    rw [sum_inter_compl P fun u => G₀ (lam m p Λ u), hs, pow_add]
    unfold Gm
    rw [mul_div_mul_left _ _ (by positivity), sum_div]
    refine sum_congr rfl fun u _ => ?_
    rw [lam_eq hm]; ring
  rw [e1, e2, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ s),
    div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun T _ => hone T).trans ?_)
  rw [card_univ, Fintype.card_finset, nsmul_eq_mul, mul_comm]
  push_cast; rfl

end frac

/-! ### Limits of the error -/

lemma tendsto_pow_mul_dlt (N r : ℕ) :
    Tendsto (fun p : ℕ => (p : ℝ) ^ N * dlt p r) atTop (𝓝 0) := by
  set ρ : ℝ := 1 - 1 / 2 ^ (r + 1)
  have h2 : (2 : ℝ) ≤ 2 ^ (r + 1) := by
    rw [pow_succ]; have : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    linarith
  have h3 : 1 / (2 : ℝ) ^ (r + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  have h4 : 0 < 1 / (2 : ℝ) ^ (r + 1) := by positivity
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  have h5 : 1 - 1 / (2 : ℝ) ^ r ≤ ρ := by
    have : 1 / (2 : ℝ) ^ (r + 1) = 1 / 2 ^ r / 2 := by rw [pow_succ]; field_simp
    have : 0 < 1 / (2 : ℝ) ^ r := by positivity
    simp only [ρ]; linarith
  have h6 : 0 ≤ 1 - 1 / (2 : ℝ) ^ r := by
    have : 1 / (2 : ℝ) ^ r ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    linarith
  have h7 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (N + 1)
    (by rw [abs_of_pos hρ0]; exact hρ1)).const_mul (2 ^ r / ρ)
  rw [mul_zero] at h7
  refine squeeze_zero' (Eventually.of_forall fun p => mul_nonneg (by positivity) (dlt_nonneg p r))
    ?_ h7
  filter_upwards [eventually_ge_atTop 1] with p hp
  have h8 : (1 - 1 / (2 : ℝ) ^ r) ^ (p - 1) ≤ ρ ^ p / ρ := by
    refine (pow_le_pow_left₀ h6 h5 (p - 1)).trans (le_of_eq ?_)
    rw [eq_div_iff hρ0.ne', ← pow_succ, Nat.sub_add_cancel hp]
  unfold dlt
  calc _ = (p : ℝ) ^ (N + 1) * 2 ^ r * (1 - 1 / (2 : ℝ) ^ r) ^ (p - 1) := by ring
    _ ≤ (p : ℝ) ^ (N + 1) * 2 ^ r * (ρ ^ p / ρ) := mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = _ := by ring

section limits

variable {I : Type*} {l : Filter I} {K E L : I → ℝ} {p : I → ℕ} {A : ℕ}

lemma tendsto_bb (hp : Tendsto p l atTop) (hK0 : ∀ᶠ i in l, 0 ≤ K i)
    (hK : ∀ᶠ i in l, K i ≤ (p i : ℝ) ^ A) (r : ℕ) : ∀ N : ℕ,
    Tendsto (fun i => (p i : ℝ) ^ N * bb (K i) (p i) r) l (𝓝 0) := by
  induction r with
  | zero => intro N; simp only [bb, mul_zero]; exact tendsto_const_nhds
  | succ r ih =>
    intro N
    have h1 := (((ih N).const_mul (2 ^ r)).add (ih (N + A))).add
      ((tendsto_pow_mul_dlt (N + A * (r + 1)) (r + 1)).comp hp)
    simp only [mul_zero, add_zero] at h1
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [hK0] with i hi
      exact mul_nonneg (by positivity) (bb_nonneg hi _ _)
    · filter_upwards [hK0, hK] with i hi hi'
      have b1 := bb_nonneg hi (p i) r
      have b2 := dlt_nonneg (p i) (r + 1)
      have b3 : K i ^ (r + 1) ≤ (p i : ℝ) ^ (A * (r + 1)) := by
        rw [pow_mul]; exact pow_le_pow_left₀ hi hi' _
      simp only [bb, Function.comp]
      have e1 : (p i : ℝ) ^ N * ((2 ^ r + K i) * bb (K i) (p i) r) ≤
          2 ^ r * ((p i : ℝ) ^ N * bb (K i) (p i) r) +
            (p i : ℝ) ^ (N + A) * bb (K i) (p i) r := by
        have := mul_le_mul_of_nonneg_right hi' (mul_nonneg (by positivity :
          (0 : ℝ) ≤ (p i : ℝ) ^ N) b1)
        rw [pow_add]; linarith
      have e2 : (p i : ℝ) ^ N * (K i ^ (r + 1) * dlt (p i) (r + 1)) ≤
          (p i : ℝ) ^ (N + A * (r + 1)) * dlt (p i) (r + 1) := by
        rw [pow_add (p i : ℝ) N, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b3 b2) (by positivity)
      rw [mul_add]
      exact add_le_add e1 e2

lemma tendsto_ERR (hp : Tendsto p l atTop) (hK0 : ∀ᶠ i in l, 0 ≤ K i)
    (hK : ∀ᶠ i in l, K i ≤ (p i : ℝ) ^ A) (hE : Tendsto E l (𝓝 0)) (L : ℝ) (r : ℕ) :
    Tendsto (fun i => ERR (K i) (p i) (E i) L r) l (𝓝 0) := by
  have h1 := tendsto_bb hp hK0 hK r 0
  have h2 := (((hE.const_add L).pow r).sub_const (L ^ r))
  have h3 := ((tendsto_pow_mul_dlt 0 r).comp hp).const_mul (L ^ r)
  have h4 := (h1.add h2).add h3
  simp only [pow_zero, one_mul, add_zero, sub_self, mul_zero] at h4
  simpa [ERR] using h4

end limits

end GriffithsRestrictedSums
