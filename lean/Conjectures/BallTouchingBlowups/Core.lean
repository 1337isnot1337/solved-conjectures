import Conjectures.BallTouchingBlowups.Count
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The main construction

`exists_treeMap` is Theorem 2 of the written proof for one graph. The constant depends only on `ε`,
the constants of property (P) and the edge density.
-/

namespace BallTouchingBlowups

open Real Filter
open scoped Classical

universe u

variable {V : Type u}

/-! ## The bags -/

namespace Run

variable {P : Par V} {G : SimpleGraph V} {K z : ℝ}
  {step : ℕ → Region V → List (Region V) × Finset V × Finset V} {R₀ : Region V}
  (r : Run P G K z step R₀)
include r

/-- The deleted vertices near a region belong to the set `Z` of all deleted vertices. -/
lemma X_subset {Z : Finset V} (h₀ : R₀.X ⊆ Z)
    (hZ : ∀ i < P.s, ∀ R ∈ level step R₀ i, (step i R).2.2 ⊆ Z) :
    ∀ i ≤ P.s, ∀ R ∈ level step R₀ i, R.X ⊆ Z := by
  intro i
  induction i with
  | zero =>
    intro _ R hR
    obtain rfl : R = R₀ := by simpa [level] using hR
    exact h₀
  | succ i ih =>
    intro hi Q hQ
    obtain ⟨R, hR, hQ⟩ := List.mem_flatMap.1 hQ
    have hs := (r.level_spec i (by omega)).1 R hR
    have o := r.round i (by omega) R hs.1 hs.2.1
    exact (o.near Q hQ).2.trans (Finset.union_subset (ih (by omega) R hR) (hZ i (by omega) R hR))

/-- The number of vertices of the cuts that are made in one region. -/
lemma S_card_le {cD : ℝ} (hcD : ∀ j, P.D (j + 1) ^ P.ε ≤ cD * P.D j)
    {i : ℕ} (hi : i < P.s) {R : Region V} (hR : R ∈ level step R₀ i) :
    ((step i R).2.1.card : ℝ) ≤ 640 * P.A * K * cD * P.m := by
  have h := r.valid
  have hA := h.A_pos
  have hm := h.m_pos
  have hn := h.n_pos
  have hK := r.K_ge
  have hK0 : 0 < K := by linarith
  have hDi := h.D_pos i
  have hDi' := h.D_pos (i + 1)
  have hs := (r.level_spec i hi.le).1 R hR
  have o := r.round i hi R hs.1 hs.2.1
  have hν : 2 * P.nu G (i + 1) (R.start i) ≤ 8 * K * (P.D (i + 1) / P.D i) := by
    have h1 := h.nu_start_le_mul hi R
    have h2 := mul_le_mul_of_nonneg_left hs.2.1 (by positivity : 0 ≤ 4 * (P.D (i + 1) / P.D i))
    linarith
  have hU : ((R.start i).U.card : ℝ) ≤ K * P.n / P.D i := by
    have h1 := (h.card_le_nu hi.le R).trans hs.2.1
    have h2 : ((R.start i).U.card : ℝ) ≤ R.U.card := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    refine h2.trans ?_
    rw [le_div_iff₀ hDi]
    rw [mul_div_assoc', div_le_iff₀ hn] at h1
    linarith
  have hν0 := mul_nonneg (zero_le_two (α := ℝ)) (h.nu_nonneg (i + 1) (R.start i))
  have c1 := rpow_le_rpow hν0 hν h.ε_pos.le
  have c2 := rpow_le_rpow (Nat.cast_nonneg _) hU h.r_pos.le
  have c3 := mul_le_mul c1 c2 (rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  refine o.S_card.trans ?_
  unfold Par.tot
  rw [pf_zero]
  refine (mul_le_mul_of_nonneg_left c3 (by positivity)).trans ?_
  have e : (8 * K * (P.D (i + 1) / P.D i)) ^ P.ε * (K * P.n / P.D i) ^ (1 - P.ε) =
      ((8 * K) ^ P.ε * K ^ (1 - P.ε)) * (P.D (i + 1) ^ P.ε / P.D i) * P.m := by
    rw [mul_rpow (by positivity) (by positivity), div_rpow hDi'.le hDi.le,
      div_rpow (by positivity) hDi.le, mul_rpow hK0.le hn.le, ← h.m_eq]
    have e1 : P.D i ^ P.ε * P.D i ^ (1 - P.ε) = P.D i := by rw [← rpow_add hDi]; simp
    have := rpow_pos_of_pos hDi P.ε
    have := rpow_pos_of_pos hDi (1 - P.ε)
    calc _ = (8 * K) ^ P.ε * K ^ (1 - P.ε) * P.D (i + 1) ^ P.ε * P.m /
          (P.D i ^ P.ε * P.D i ^ (1 - P.ε)) := by field_simp
      _ = _ := by rw [e1]; field_simp
  rw [e]
  have d1 : (8 * K) ^ P.ε * K ^ (1 - P.ε) ≤ 8 * K := by
    calc (8 * K) ^ P.ε * K ^ (1 - P.ε) ≤ (8 * K) ^ P.ε * (8 * K) ^ (1 - P.ε) := by
          have := rpow_le_rpow hK0.le (by linarith : K ≤ 8 * K) h.r_pos.le
          gcongr
      _ = 8 * K := by rw [← rpow_add (by positivity)]; simp
  have d2 : P.D (i + 1) ^ P.ε / P.D i ≤ cD := (div_le_iff₀ hDi).2 (hcD i)
  have d3 := mul_le_mul d1 d2 (by positivity) (by positivity)
  have d4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d3 hm.le)
    (by positivity : 0 ≤ 4 * P.A * 20)
  linarith

/-- The tree-partition of a region of round `i`, from the last round to the first one. -/
lemma exists_treeMap_level {Z : Finset V} {w₁ cD B : ℝ} (h₀ : R₀.X ⊆ Z)
    (hZ : ∀ i < P.s, ∀ R ∈ level step R₀ i, (step i R).2.2 ⊆ Z)
    (hcD : ∀ j, P.D (j + 1) ^ P.ε ≤ cD * P.D j)
    (hw₁ : K * P.m ≤ w₁) (hw₂ : 640 * P.A * K * cD * P.m ≤ w₁)
    (hsplit : ∀ C : Finset V, (C.card : ℝ) ≤ B → Splits G C w₁ (4 * w₁))
    (hB : P.s * z ≤ B) (hB2 : K * P.n / P.D P.s ≤ B) :
    ∀ k i, i + k = P.s → ∀ R ∈ level step R₀ i,
      ∃ f, TreeMap G Z R.U (fun u => ∃ v ∈ R.F, G.Adj u v) (4 * w₁) f := by
  have h := r.valid
  have hm := h.m_pos
  have hn := h.n_pos
  have hw0 : 0 ≤ w₁ := le_trans (mul_nonneg (by linarith [r.K_ge]) hm.le) hw₁
  have hT : ∀ i ≤ P.s, ∀ R ∈ level step R₀ i, ((R.touch G).card : ℝ) ≤ w₁ := by
    intro i hi R hR
    have hs := (r.level_spec i hi).1 R hR
    exact ((R.touch_card_le G).trans (h.edges_le i R)).trans
      ((mul_le_mul_of_nonneg_right hs.2.1 hm.le).trans hw₁)
  intro k
  induction k with
  | zero =>
    intro i hi R hR
    obtain rfl : i = P.s := by omega
    refine exists_treeMap_last hw0 le_rfl (hT _ le_rfl R hR) (hsplit _ (le_trans ?_ hB2))
    have h1 := (h.card_le_nu le_rfl R).trans ((r.level_spec _ le_rfl).1 R hR).2.1
    rw [mul_div_assoc', div_le_iff₀ hn] at h1
    rw [le_div_iff₀ (h.D_pos _)]
    linarith
  | succ k ih =>
    intro i hi R hR
    have hs := (r.level_spec i (by omega)).1 R hR
    have o := r.round i (by omega) R hs.1 hs.2.1
    refine exists_treeMap_step hs.1 o le_rfl (hZ i (by omega) R hR)
      (r.X_subset h₀ hZ i (by omega) R hR) (hT i (by omega) R hR) ?_
      ((r.S_card_le hcD (by omega) hR).trans hw₂) (hsplit _ (le_trans ?_ hB)) fun Q hQ => ?_
    · have h1 := (h.front_le (by omega : i < P.s) R).trans
        ((mul_le_mul_of_nonneg_right hs.2.1 hm.le).trans hw₁)
      rw [card_eq_sum]; exact h1
    · have h1 := hs.2.2.2 (i + 1) (by omega) (by omega)
      have h2 : ((R.nextSlab i).card : ℝ) ≤ R.slab (i + 1) := by
        unfold Region.nextSlab Region.slab
        refine Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_)
        obtain ⟨h3, h4, -⟩ := Finset.mem_filter.1 hv
        exact Finset.mem_filter.2 ⟨h3, h4⟩
      refine (h2.trans h1).trans (mul_le_mul_of_nonneg_right ?_ r.z_nonneg)
      exact_mod_cast (by omega : i ≤ P.s)
    · exact ih (i + 1) (by omega) Q (List.mem_flatMap.2 ⟨R, hR, hQ⟩)

end Run

/-! ## Large numbers of vertices -/

lemma eventually_log_le {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    ∀ᶠ n : ℝ in atTop, c * (1 + log n) ^ 3 ≤ n ^ δ := by
  have h1 : ∀ᶠ n : ℝ in atTop, log n ≤ 1 / 2 * n ^ (δ / 4) := by
    have := (isLittleO_log_rpow_atTop (by positivity : 0 < δ / 4)).bound
      (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [this, eventually_ge_atTop 1] with n hn hn1
    rw [norm_of_nonneg (log_nonneg hn1), norm_of_nonneg (by positivity)] at hn
    exact hn
  filter_upwards [h1, (tendsto_rpow_atTop (by positivity : 0 < δ / 4)).eventually_ge_atTop
    (max c 2), eventually_ge_atTop 1] with n hn hc hn1
  have hn0 : 0 < n := by linarith
  have hl := log_nonneg hn1
  have h2 : 1 + log n ≤ n ^ (δ / 4) := by linarith [le_max_right c 2]
  have h3 : (1 + log n) ^ 3 ≤ (n ^ (δ / 4)) ^ 3 := by gcongr
  calc c * (1 + log n) ^ 3 ≤ n ^ (δ / 4) * (n ^ (δ / 4)) ^ 3 :=
        mul_le_mul ((le_max_left _ _).trans hc) h3 (by positivity) (by positivity)
    _ = (n ^ (δ / 4)) ^ 4 := by ring
    _ = n ^ δ := by rw [← rpow_natCast, ← rpow_mul hn0.le]; congr 1; push_cast; ring

/-- The conditions for the number `n` of vertices. -/
lemma eventually_conditions {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) : ∀ᶠ n : ℝ in atTop, 1 ≤ n ∧ 16 ≤ n ^ (ε ^ 2) ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ log n →
        s * (c₁ * (1 + log n) * (20 * (s * n ^ (-(5 / 4 * ε ^ 2))) * n)) ≤ n ^ (1 - ε ^ 2)) ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ log n → s * (c₂ * n ^ (ε ^ 3) *
        (20 * s * (n ^ (-(5 / 4 * ε ^ 2))) ^ (1 - 1 / ε))) ≤ n ^ (1 - ε) := by
  have hδ : 0 < 1 - ε - ε ^ 3 - 5 / 4 * ε * (1 - ε) := by
    have h1 : ε ^ 3 ≤ 1 / 8 := by
      calc ε ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
        _ = 1 / 8 := by norm_num
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 2 - ε) (by linarith : 0 ≤ 1 - 5 / 4 * ε)]
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop (by positivity : 0 < ε ^ 2)).eventually_ge_atTop 16,
    eventually_log_le (by positivity : 0 < 1 / 4 * ε ^ 2) (20 * c₁),
    eventually_log_le hδ (20 * c₂)] with n hn h16 h1 h2
  have hn0 : 0 < n := by linarith
  have hl := log_nonneg hn
  refine ⟨hn, h16, fun s hs0 hs => ?_, fun s hs0 hs => ?_⟩
  · have h3 : s ≤ 1 + log n := by linarith
    calc s * (c₁ * (1 + log n) * (20 * (s * n ^ (-(5 / 4 * ε ^ 2))) * n)) =
          20 * c₁ * (s * (1 + log n) * s) * (n ^ (-(5 / 4 * ε ^ 2)) * n) := by ring
      _ ≤ 20 * c₁ * ((1 + log n) * (1 + log n) * (1 + log n)) *
          (n ^ (-(5 / 4 * ε ^ 2)) * n) := by gcongr
      _ = 20 * c₁ * (1 + log n) ^ 3 * (n ^ (-(5 / 4 * ε ^ 2)) * n) := by ring
      _ ≤ n ^ (1 / 4 * ε ^ 2) * (n ^ (-(5 / 4 * ε ^ 2)) * n) := by gcongr
      _ = n ^ (1 - ε ^ 2) := by
        nth_rewrite 3 [← rpow_one n]
        rw [← rpow_add hn0, ← rpow_add hn0]; congr 1; ring
  · have h3 : s ≤ 1 + log n := by linarith
    have h4 : 1 ≤ 1 + log n := by linarith
    calc s * (c₂ * n ^ (ε ^ 3) * (20 * s * (n ^ (-(5 / 4 * ε ^ 2))) ^ (1 - 1 / ε))) =
          20 * c₂ * (s * s * 1) * (n ^ (ε ^ 3) * (n ^ (-(5 / 4 * ε ^ 2))) ^ (1 - 1 / ε)) := by ring
      _ ≤ 20 * c₂ * ((1 + log n) * (1 + log n) * (1 + log n)) *
          (n ^ (ε ^ 3) * (n ^ (-(5 / 4 * ε ^ 2))) ^ (1 - 1 / ε)) := by gcongr
      _ = 20 * c₂ * (1 + log n) ^ 3 *
          (n ^ (ε ^ 3) * (n ^ (-(5 / 4 * ε ^ 2))) ^ (1 - 1 / ε)) := by ring
      _ ≤ n ^ (1 - ε - ε ^ 3 - 5 / 4 * ε * (1 - ε)) *
          (n ^ (ε ^ 3) * (n ^ (-(5 / 4 * ε ^ 2))) ^ (1 - 1 / ε)) := by gcongr
      _ = n ^ (1 - ε) := by
        rw [← rpow_mul hn0.le, ← rpow_add hn0, ← rpow_add hn0]; congr 1; field_simp; ring

/-- Finitely many small sets are contained in one small set. -/
lemma exists_union {β : Type*} (l : List β) (f : β → Finset V) :
    ∃ T : Finset V, (∀ b ∈ l, f b ⊆ T) ∧ (T.card : ℝ) ≤ (l.map fun b => ((f b).card : ℝ)).sum := by
  induction l with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨T, h1, h2⟩ := ih
    refine ⟨f a ∪ T, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact Finset.subset_union_left
      · exact (h1 b hb).trans Finset.subset_union_right
    · have : ((f a ∪ T).card : ℝ) ≤ (f a).card + T.card := by exact_mod_cast Finset.card_union_le _ _
      simp only [List.map_cons, List.sum_cons]
      linarith

lemma RoundOut.mono {P : Par V} {G : SimpleGraph V} {i : ℕ} {K c z z' : ℝ} {R : Region V}
    {L : List (Region V)} {S X : Finset V} (o : RoundOut P G i K R c z L S X) (hz : z ≤ z') :
    RoundOut P G i K R c z' L S X :=
  { o with slab := fun Q hQ j hij hjs => (o.slab Q hQ j hij hjs).trans (by linarith) }

/-! ## The theorem for one graph -/

set_option maxHeartbeats 400000 in
-- The proof collects all constants and conditions in one place.
/-- Theorem 2 of the written proof for one graph. The constant depends only on `ε`, the constants of the
cut property and the edge density. The set `Z` is deleted, and `f` is a tree-partition of the
rest. -/
theorem exists_treeMap {ε e₀ A A₀ σ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (he₀ : 0 ≤ e₀)
    (hA : 1 ≤ A) (hA₀ : 1 ≤ A₀) (hσ : 0 < σ) (hσ2 : σ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), Nonempty V →
      CutProperty G (1 / ε) A A₀ σ →
      ∑ v, ((Finset.univ.filter fun u => G.Adj v u).card : ℝ) ≤ e₀ * Fintype.card V →
      ∃ (Z : Finset V) (f : V → List (Label V)),
        (Z.card : ℝ) ≤ C * (Fintype.card V : ℝ) ^ (1 - ε) ∧
        TreeMap G Z Finset.univ (fun _ => False) (C * (Fintype.card V : ℝ) ^ (1 - ε)) f := by
  have hε1 : ε < 1 := by linarith
  have hr : 0 < 1 - ε := by linarith
  -- the constants
  obtain ⟨K₀, hK₀1, hK₀⟩ := exists_potential hε hε1 hσ (by linarith)
    (by positivity : 0 ≤ 1000 * A)
  set K : ℝ := max (max (15 * A₀) K₀) (max 4 ((2000 * A / σ) ^ (1 / ε))) with hKdef
  have hK1 : 15 * A₀ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK2 : K₀ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK3 : 4 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK4 : (2000 * A / σ) ^ (1 / ε) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK0 : 0 < K := by linarith
  have hKx : ∀ x, K < x → 1000 * A * x ^ (1 - ε) ≤ σ / 2 * x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have h1 := rpow_le_rpow (by positivity) (hK4.trans hx.le) hε.le
    rw [← rpow_mul (by positivity), one_div_mul_cancel hε.ne', rpow_one, div_le_iff₀ hσ] at h1
    have h2 : x = x ^ ε * x ^ (1 - ε) := by rw [← rpow_add hx0]; simp
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ x ^ (1 - ε))
    nlinarith
  obtain ⟨g, hg⟩ := hK₀ K hK2
  obtain ⟨ψ, c₁, hc₁, hψ0, hψ, hψlog⟩ := exists_height hσ (by linarith) (by linarith : 1 ≤ K)
  obtain ⟨cD, hcD, hsched⟩ := exists_schedule hε hε1
  set t : ℝ := 3000 * A + 8 with ht
  set c₂ : ℝ := t ^ 2 * A ^ (1 / ε) with hc₂
  obtain ⟨N₀, hN₀⟩ := (eventually_atTop.1 (eventually_conditions hε hε2 hc₁.le
    (by positivity : 0 ≤ c₂)))
  have hsp : ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ (V : Type u) (G : SimpleGraph V), CutProperty G (1 / ε) A A₀ σ →
      ∀ (U : Finset V) (r : ℝ), 0 < r → ∃ (Y : Finset V) (κ : V → Finset V),
      Y ⊆ U ∧ (∀ v ∈ U \ Y, v ∈ κ v ∧ ((κ v).card : ℝ) ≤ r) ∧
      (∀ u ∈ U \ Y, ∀ v ∈ U \ Y, G.Adj u v → κ u = κ v) ∧
      (Y.card : ℝ) ≤ C₃ * U.card * r ^ (-ε) := by
    obtain ⟨C₃, h1, h2⟩ := exists_split hε hε1 hσ (by linarith : σ < 1) (by linarith : 0 < A)
      (by linarith : 0 < A₀)
    exact ⟨C₃, h1, fun V G hG => h2 V G hG⟩
  obtain ⟨C₃, hC₃, hsplit⟩ := hsp
  set C₁ : ℝ := K + 640 * A * K * cD + C₃ * K with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set C : ℝ := 4 * C₁ + (e₀ + (1 + 160 * A * t * (12 * e₀))) + |N₀| with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun V _ G hV hG hdeg => ?_⟩
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn1 : 1 ≤ n := Nat.one_le_cast.2 Fintype.card_pos
  have hn0 : 0 < n := by linarith
  set m : ℝ := n ^ (1 - ε) with hm
  have hm1 : 1 ≤ m := one_le_rpow hn1 hr.le
  have hm0 : 0 < m := by linarith
  -- few vertices
  rcases lt_or_ge n N₀ with hsmall | hlarge
  · refine ⟨Finset.univ, fun _ => [], ?_, ?_⟩
    · rw [Finset.card_univ, ← hn]
      have h1 : n ≤ C := by
        have := le_abs_self N₀
        have : 0 ≤ 4 * C₁ + (e₀ + (1 + 160 * A * t * (12 * e₀))) := by positivity
        linarith
      nlinarith
    · exact ⟨by simp, by simp, fun x => by simp; positivity⟩
  obtain ⟨-, h16, hslab, hdel⟩ := hN₀ n hlarge
  obtain ⟨D, s, S⟩ := hsched n hn1 h16
  -- the data
  set d : V → ℕ := fun v => (Finset.univ.filter fun u => G.Adj v u).card with hd
  set W : Finset V := Finset.univ.filter fun v => (d v : ℝ) ≤ m with hW
  set γ : ℝ := n ^ (-(5 / 4 * ε ^ 2)) with hγ
  let P : Par V := ⟨ε, n, m, γ, A, A₀, σ, D, s, d, fun j => threshold ε d W m (n * D j)⟩
  have hDs : ∀ j ≤ s, D j ≤ n := by
    intro j hj
    refine (S.mono hj).trans ?_
    rw [S.last]
    calc n ^ (ε ^ 2) ≤ n ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hn1 (by nlinarith)
      _ = n := rpow_one n
  have hP : P.Valid G :=
    { ε_pos := hε, ε_le := hε2, n_ge := hn1, m_eq := rfl, γ_pos := rpow_pos_of_pos hn0 _
      A_ge := hA, A₀_ge := hA₀, σ_pos := hσ, σ_le := hσ2, D_ge := S.one_le, D_grow := S.grow
      D_pow := S.grow_pow, D_le := hDs, cut := hG
      deg := fun u T => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)) }
  have hcard : ∀ T : Finset V, (T.card : ℝ) ≤ n := fun T => by
    rw [hn]; exact_mod_cast Finset.card_le_univ T
  have hsumW : ∑ v ∈ W, (d v : ℝ) ≤ e₀ * n :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ =>
      Nat.cast_nonneg _).trans hdeg
  have hWd : ∀ v ∈ W, (d v : ℝ) ≤ m := fun v hv => (Finset.mem_filter.1 hv).2
  set X₀ : Finset V := Finset.univ.filter fun v => ¬ (d v : ℝ) ≤ m with hX₀
  have hX₀c : (X₀.card : ℝ) ≤ e₀ * m := by
    have h1 : m * X₀.card ≤ e₀ * n := by
      refine le_trans ?_ ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X₀) fun v _ _ =>
        Nat.cast_nonneg _).trans hdeg)
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun v hv => (not_le.1 (Finset.mem_filter.1 hv).2).le
    have h2 : n ≤ m * m := by
      rw [hm, ← rpow_add hn0]
      calc n = n ^ (1 : ℝ) := (rpow_one n).symm
        _ ≤ _ := rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 he₀
    refine le_of_mul_le_mul_left (h1.trans (h3.trans (le_of_eq ?_))) hm0
    ring
  let R₀ : Region V := ⟨W, ∅, X₀, fun _ => ∅, fun _ => ∅⟩
  have hlow : ∀ j, lowDeg ε d W (threshold ε d W m (n * D j)) ≤ n * D j := fun j =>
    lowDeg_threshold (mul_nonneg hn0.le (by linarith [S.one_le j]))
  -- the rounds
  set z : ℝ := c₁ * (1 + log n) * (20 * (s * γ) * n) with hz
  have hγ0 : 0 < γ := rpow_pos_of_pos hn0 _
  have hlog := log_nonneg hn1
  have hz0 : 0 ≤ z := by positivity
  have hround : ∀ i < P.s, ∀ R, Good G P.d P.m P.τ P.s i R → P.nu G i R ≤ K →
      ∃ o : List (Region V) × Finset V × Finset V,
      RoundOut P G (i + 1) K (R.start i) (2 * P.nu G (i + 1) (R.start i)) z o.1 o.2.1 o.2.2 := by
    intro i hi R hR hν
    obtain ⟨L, Sc, X, o⟩ := hP.exists_round hK1 hKx hg hψ0 hψ hcard (by omega : 1 ≤ i + 1) hi hR.start
    refine ⟨(L, Sc, X), o.mono ?_⟩
    refine mul_le_mul_of_nonneg_right (hψlog _ n hn1 ?_) (by positivity)
    have h1 := hP.nu_start_le_mul hi R
    have h2 : D (i + 1) / D i ≤ n := by
      rw [div_le_iff₀ (by linarith [S.one_le i])]
      have := hDs (i + 1) hi
      nlinarith [S.one_le i]
    have h3 := mul_le_mul h2 hν (hP.nu_nonneg i R) hn0.le
    change P.nu G (i + 1) (R.start i) ≤ 4 * (D (i + 1) / D i) * P.nu G i R at h1
    linarith
  choose! step hstep using hround
  have run : Run P G K z step R₀ :=
    { valid := hP, K_ge := by linarith, z_nonneg := hz0, round := hstep
      good := ⟨by simp [R₀], by simp [R₀], fun u _ v hv _ => .inr (Finset.mem_filter.2
        ⟨Finset.mem_univ v, fun h => hv (Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩)⟩),
        by simp [R₀], by simp [R₀], hWd⟩
      nu_le := ?_
      front_empty := fun _ => rfl, slab_empty := fun _ => rfl, card_le := hcard _
      low_le := fun j _ _ => hlow j }
  swap
  · rw [hP.nu_eq]
    have h1 : ∀ j ∈ Finset.Icc 0 P.s, P.lam 0 j * (P.D j * R₀.U.card / P.n +
        lowDeg P.ε P.d R₀.U (P.τ j) / P.n) ≤ (1 / 4) ^ (j - 0) * 2 := by
      intro j _
      have hDj := hP.D_pos j
      have h2 : P.D j * R₀.U.card / P.n ≤ P.D j := by
        rw [div_le_iff₀ hn0]; exact mul_le_mul_of_nonneg_left (hcard _) hDj.le
      have h3 : lowDeg P.ε P.d R₀.U (P.τ j) / P.n ≤ P.D j := by
        rw [div_le_iff₀ hn0, mul_comm]; exact hlow j
      refine (mul_le_mul_of_nonneg_left (add_le_add h2 h3) (hP.lam_pos 0 j).le).trans
        (le_of_eq ?_)
      have h4 : P.D 0 = 1 := S.zero
      unfold Par.lam; rw [h4]; field_simp; ring
    have h2 := Finset.sum_le_sum h1
    rw [← Finset.sum_mul] at h2
    have h3 := geom_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) 0 P.s
    have h4 : R₀.edges G = 0 := by simp [Region.edges, R₀]
    have h5 : ∀ f j, R₀.front f j = 0 := fun f j => by simp [Region.front, R₀]
    simp only [h4, h5, zero_div, mul_zero, add_zero, Finset.sum_const_zero]
    linarith
  -- the deleted vertices
  obtain ⟨Z, hZ, hZc⟩ := exists_union (List.range s) fun i =>
    (exists_union (level step R₀ i) fun R => (step i R).2.2).choose
  have hZc' : (Z.card : ℝ) ≤ ∑ i ∈ Finset.range P.s,
      ((level step R₀ i).map fun R => ((step i R).2.2.card : ℝ)).sum := by
    refine hZc.trans (le_trans (List.sum_le_sum fun i _ =>
      (exists_union (level step R₀ i) fun R => (step i R).2.2).choose_spec.2) (le_of_eq ?_))
    simp only [Finset.sum, Finset.range, Multiset.range, Multiset.map_coe, Multiset.sum_coe]
    rfl
  have hthr : ∑ j ∈ Finset.Icc 1 P.s, P.D j ^ P.ε * highDeg P.d R₀.U (P.τ j) ^ (1 - P.ε) ≤
      12 * e₀ * P.m :=
    sum_threshold_le hε hε2 hn0 (fun j => by linarith [S.one_le j]) S.grow_pow hWd hsumW s
  have hdel' := run.deleted_le (t := t) (M := n ^ (ε ^ 3)) rfl S.before (by
    refine le_trans (le_of_eq ?_) (hdel s (Nat.cast_nonneg s) S.le_log)
    change (s : ℝ) * (t ^ 2 * n ^ (ε ^ 3) * (20 * s * (A ^ (1 / ε) * γ ^ (1 - 1 / ε)))) = _
    rw [hc₂]; ring) hthr
  -- the tree-partition
  have hw₁ : ∀ a, 0 ≤ a → a ≤ C₁ → a * m ≤ C₁ * m := fun a _ h => mul_le_mul_of_nonneg_right h hm0.le
  have hKC : K ≤ C₁ := by rw [hC₁]; linarith [(by positivity : 0 ≤ 640 * A * K * cD + C₃ * K)]
  have hmC : m ≤ 4 * (C₁ * m) := by
    have := hw₁ 1 zero_le_one (by linarith)
    linarith
  obtain ⟨f, hf⟩ := run.exists_treeMap_level (Z := X₀ ∪ Z) (w₁ := C₁ * m) (cD := cD)
    (B := K * n ^ (1 - ε ^ 2)) Finset.subset_union_left (fun i hi R hR => by
      refine Finset.Subset.trans ?_ Finset.subset_union_right
      exact ((exists_union (level step R₀ i) fun R => (step i R).2.2).choose_spec.1 R hR).trans
        (hZ i (List.mem_range.2 hi)))
    S.pow_le (hw₁ K hK0.le hKC) (hw₁ _ (by positivity)
      (by rw [hC₁]; linarith [(by positivity : 0 ≤ C₃ * K)]))
    (fun T hT => by
      obtain ⟨Y, κ, h1, h2, h3, h4⟩ := hsplit V G hG T m hm0
      refine ⟨Y, κ, h1, ?_, fun v hv => ⟨(h2 v hv).1, (h2 v hv).2.trans ?_⟩, h3⟩
      · have h5 : C₃ * T.card * m ^ (-ε) ≤ C₃ * (K * n ^ (1 - ε ^ 2)) * m ^ (-ε) := by gcongr
        have h6 : n ^ (1 - ε ^ 2) * m ^ (-ε) = m := by
          rw [hm, ← rpow_mul hn0.le, ← rpow_add hn0]; congr 1; ring
        have h7 : C₃ * (K * n ^ (1 - ε ^ 2)) * m ^ (-ε) = C₃ * K * m := by
          rw [← mul_assoc, mul_assoc, h6]
        refine h4.trans (h5.trans ((le_of_eq h7).trans (hw₁ _ (by positivity) ?_)))
        rw [hC₁]; linarith [(by positivity : 0 ≤ 640 * A * K * cD)]
      · exact hmC)
    (by
      have h1 := hslab s (Nat.cast_nonneg s) S.le_log
      have h2 : (0 : ℝ) ≤ n ^ (1 - ε ^ 2) := by positivity
      change (s : ℝ) * z ≤ _
      rw [hz]; nlinarith)
    (by
      change K * n / D s ≤ _
      rw [S.last, rpow_sub hn0, rpow_one, mul_div_assoc])
    s 0 (Nat.zero_add s) R₀ (by simp [level])
  have hsub : (Finset.univ : Finset V) \ (X₀ ∪ Z) = R₀.U \ (X₀ ∪ Z) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or, R₀, hW, hX₀,
      Finset.mem_filter]
    tauto
  have hCm : 4 * (C₁ * m) ≤ C * m := by
    have : 0 ≤ (e₀ + (1 + 160 * A * t * (12 * e₀))) + |N₀| := by positivity
    have := mul_le_mul_of_nonneg_right (by rw [hC]; linarith : 4 * C₁ ≤ C) hm0.le
    linarith
  refine ⟨X₀ ∪ Z, f, ?_, ⟨by simp, ?_, fun x => ?_⟩⟩
  · have h1 : ((X₀ ∪ Z).card : ℝ) ≤ X₀.card + Z.card := by
      exact_mod_cast Finset.card_union_le _ _
    have h2 : (Z.card : ℝ) ≤ (1 + 160 * A * t * (12 * e₀)) * m := hZc'.trans hdel'
    have h3 : (e₀ + (1 + 160 * A * t * (12 * e₀))) * m ≤ C * m := by
      refine mul_le_mul_of_nonneg_right ?_ hm0.le
      rw [hC]; linarith [abs_nonneg N₀]
    linarith
  · rw [hsub]; exact hf.adj
  · rw [hsub]; exact (hf.card x).trans hCm

end BallTouchingBlowups
