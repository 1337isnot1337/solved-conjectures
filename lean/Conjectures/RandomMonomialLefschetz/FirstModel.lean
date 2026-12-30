import Conjectures.RandomMonomialLefschetz.CompleteIntersection
import Conjectures.RandomMonomialLefschetz.Counting
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The weak Lefschetz property in the first model

Theorem 1 and Corollary 2 of the written proof.
-/

namespace RandomMonomialLefschetz

open Finset Filter Topology

variable {n : ℕ} {K : Type*} [Field K]

/-- The situation in the proof of Theorem 1: no element of `B` divides `(x_1⋯x_n)^t`, for every `i`
there is an element of `B` with exponent at most `t + T` at `i` and at most `t` elsewhere, and
`B` contains no monomial of low degree in two of the variables. -/
theorem not_hasWLP_of_events {B M : Set (Fin n →₀ ℕ)} {t T D : ℕ} (hD : n * (t + T) + 1 < D)
    (hM : ∀ m ∈ M, D ≤ m.degree) {i₀ i₁ : Fin n} (hi : i₀ ≠ i₁)
    (h0 : ∀ g ∈ B, ∃ i, t < g i)
    (h1 : ∀ i, ∃ g ∈ B, g i ≤ t + T ∧ ∀ j ≠ i, g j ≤ t)
    (h2 : ∀ g ∈ B, g.degree ≤ n * (t + T) + 1 → ∃ i, i ≠ i₀ ∧ i ≠ i₁ ∧ g i ≠ 0) :
    ¬ HasWLP (monIdeal K (B ∪ M)) := by
  let Z : Set (Fin n →₀ ℕ) := {u | (∀ i, t ≤ u i) ∧ u ∉ up B}
  have hlt : ∀ u ∈ Z, ∀ i, u i < t + T := fun u hu i => by
    by_contra hge
    push Not at hge
    obtain ⟨g, hg, hgi, hgj⟩ := h1 i
    refine hu.2 ⟨g, hg, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; exact hgi.trans hge
    · exact (hgj j hj).trans (hu.1 j)
  have hfin : Z.Finite := (finite_degree_le n (n * (t + T))).subset fun u hu =>
    degree_le_card_mul fun i => (hlt u hu i).le
  have hne : Z.Nonempty := by
    refine ⟨Finsupp.equivFunOnFinite.symm fun _ => t, fun i => le_rfl, ?_⟩
    rintro ⟨g, hg, hgw⟩
    obtain ⟨i, hi⟩ := h0 g hg
    exact absurd (hgw i) (not_le.mpr hi)
  obtain ⟨u, huZ, hmax⟩ := Set.exists_max_image Z Finsupp.degree hfin hne
  have hud : u.degree ≤ n * (t + T) := degree_le_card_mul fun i => (hlt u huZ i).le
  have huM : ∀ v ∈ up M, D ≤ v.degree := fun v ⟨m, hm, hmv⟩ =>
    (hM m hm).trans (Finsupp.degree_mono hmv)
  refine not_hasWLP (d := u.degree) hi ?_ (.inr ⟨u, rfl, ?_, fun i => ?_⟩)
  · intro v hv hvd
    rw [up_union] at hv
    rcases hv with ⟨g, hg, hgv⟩ | hv
    · obtain ⟨i, hi0, hi1, hgi⟩ := h2 g hg ((Finsupp.degree_mono hgv).trans (by omega))
      exact ⟨i, hi0, hi1, fun h => hgi (Nat.le_zero.mp (h ▸ hgv i))⟩
    · have := huM v hv
      omega
  · rw [up_union]
    rintro (h | h)
    · exact huZ.2 h
    · have := huM u h
      omega
  · rw [up_union]
    left
    by_contra hnot
    have := hmax _ (show u + Finsupp.single i 1 ∈ Z from
      ⟨fun j => (huZ.1 j).trans (by simp), hnot⟩)
    rw [map_add, Finsupp.degree_single] at this
    omega

/-- The bound behind Theorem 1. -/
theorem prob_hasWLP_le (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t T D : ℕ}
    (hD : n * (t + T) + 1 < D) {M : Set (Fin n →₀ ℕ)} (hM : ∀ m ∈ M, D ≤ m.degree) :
    Pr (low n D) p (fun B => HasWLP (monIdeal K (B ∪ M))) ≤
      p * (t + 1) ^ n + n * Real.exp (-(p * (T * (t + 1) ^ (n - 1)))) +
        p * (n * (t + T) + 2) ^ 2 := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁]
  let Q₀ : Finset (Fin n →₀ ℕ) := box fun _ => range (t + 1)
  let Q : Fin n → Finset (Fin n →₀ ℕ) := fun i =>
    box fun j => if j = i then Ioc t (t + T) else range (t + 1)
  let Q₁ : Finset (Fin n →₀ ℕ) := box fun j => if j = i₀ ∨ j = i₁ then range (n * (t + T) + 2) else {0}
  have hc0 : #Q₀ = (t + 1) ^ n := by simp only [Q₀]; rw [card_box]; simp
  have hc : ∀ i, #(Q i) = T * (t + 1) ^ (n - 1) := fun i => by
    simp only [Q]
    rw [card_box, ← mul_prod_erase univ _ (mem_univ i), ite_eq_left rfl, Nat.card_Ioc,
      Nat.add_sub_cancel_left]
    congr 1
    rw [prod_congr rfl (g := fun _ => t + 1) fun j hj => by
      rw [ite_eq_right (ne_of_mem_erase hj), card_range], prod_const, card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin]
  have hc1 : #Q₁ = (n * (t + T) + 2) ^ 2 := by
    simp only [Q₁]
    rw [card_box, ← prod_subset (subset_univ {i₀, i₁}), prod_pair hi]
    · simp [sq]
    · intro j _ hj
      have : ¬ (j = i₀ ∨ j = i₁) := by simpa using hj
      rw [ite_eq_right this, card_singleton]
  clear_value i₀ i₁
  have hQ : ∀ i, Q i ⊆ low n D := fun i g hg => by
    have hg := mem_box.mp hg
    have hgi : t < g i ∧ g i ≤ t + T := by simpa using hg i
    refine mem_low.mpr ⟨fun h => ?_, ?_⟩
    · rw [h] at hgi; simp at hgi
    · refine (degree_le_card_mul (m := t + T) fun j => ?_).trans (by omega)
      by_cases hj : j = i
      · subst hj; exact hgi.2
      · have := hg j
        rw [ite_eq_right hj, mem_range] at this
        omega
  have hsub : ∀ B ⊆ low n D, HasWLP (monIdeal K ((B : Set (Fin n →₀ ℕ)) ∪ M)) →
      ((∃ g ∈ Q₀, g ∈ B) ∨ ∃ i ∈ (univ : Finset (Fin n)), ∀ g ∈ Q i, g ∉ B) ∨ ∃ g ∈ Q₁, g ∈ B := by
    intro B _ hw
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨e0, e1⟩, e2⟩ := hcon
    refine not_hasWLP_of_events (K := K) (B := (B : Set (Fin n →₀ ℕ))) hD hM hi
      (fun g hg => ?_) (fun i => ?_) (fun g hg hgd => ?_) hw
    · by_contra hne
      push Not at hne
      exact e0 g (mem_box.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le (hne i))) hg
    · obtain ⟨g, hgQ, hgB⟩ := e1 i (mem_univ i)
      have hgQ := mem_box.mp hgQ
      refine ⟨g, hgB, ?_, fun j hj => ?_⟩
      · have := hgQ i
        rw [ite_eq_left rfl, mem_Ioc] at this
        exact this.2
      · have := hgQ j
        rw [ite_eq_right hj, mem_range] at this
        omega
    · by_contra hne
      push Not at hne
      refine e2 g (mem_box.mpr fun i => ?_) hg
      split_ifs with h
      · exact mem_range.mpr (Nat.lt_succ_of_le ((Finsupp.le_degree i g).trans hgd))
      · push Not at h
        exact mem_singleton.mpr (hne i h.1 h.2)
  refine (Pr_mono hp0 hp1 hsub).trans ((Pr_or_le hp0 hp1).trans (add_le_add
    ((Pr_or_le hp0 hp1).trans (add_le_add ?_ ?_)) ?_))
  · refine (Pr_hit_le hp1 _ _ hp0).trans (le_of_eq ?_)
    rw [hc0]; push_cast; ring
  · refine (Pr_exists_le hp0 hp1 _ _).trans ?_
    calc ∑ i : Fin n, Pr (low n D) p (fun B => ∀ g ∈ Q i, g ∉ B)
        ≤ ∑ _i : Fin n, Real.exp (-(p * (T * (t + 1) ^ (n - 1)))) :=
          sum_le_sum fun i _ => Pr_avoid_le_exp hp1 (hQ i) (by rw [hc i]; push_cast; exact le_rfl)
      _ = _ := by simp
  · refine (Pr_hit_le hp1 _ _ hp0).trans (le_of_eq ?_)
    rw [hc1]; push_cast; ring

/-- The bound with parameters that depend only on the target `δ`, in terms of `r = p^(1/n)`. -/
theorem exists_params (hn : 3 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ r₀ > 0, ∃ C : ℝ, ∀ (r : ℝ) (D : ℕ), 0 < r → r ≤ r₀ → C < D * r →
      ∀ M : Set (Fin n →₀ ℕ), (∀ m ∈ M, D ≤ m.degree) →
        Pr (low n D) (r ^ n) (fun B => HasWLP (monIdeal K (B ∪ M))) ≤ δ := by
  set ε := δ / 8 with hε
  have hε0 : 0 < ε := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ n * Real.exp (-m) ≤ δ / 4 := by
    refine ⟨max 0 (-Real.log (δ / (4 * n))), le_max_left _ _, ?_⟩
    calc (n : ℝ) * Real.exp (-max 0 (-Real.log (δ / (4 * n))))
        ≤ n * Real.exp (Real.log (δ / (4 * n))) := by
          gcongr
          linarith [le_max_right 0 (-Real.log (δ / (4 * n)))]
      _ = δ / 4 := by rw [Real.exp_log (by positivity)]; field_simp
  set A := m / ε ^ (n - 1) with hA
  have hA0 : 0 ≤ A := by positivity
  set C : ℝ := n * (ε + A + 1) + 2 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨min ε (δ / (4 * C ^ 2)), by positivity, C, fun r D hr hr0 hD M hM => ?_⟩
  have hrε : r ≤ ε := hr0.trans (min_le_left _ _)
  have hrC : r * C ^ 2 ≤ δ / 4 := by
    have := (le_div_iff₀ (by positivity)).mp (hr0.trans (min_le_right _ _))
    linarith
  have hr1 : r ≤ 1 := hrε.trans (by linarith)
  set t := ⌊ε / r⌋₊ with ht
  set T := ⌈A / r⌉₊ with hT
  have ht1 : (t : ℝ) * r ≤ ε := by
    have := Nat.floor_le (a := ε / r) (by positivity)
    rwa [le_div_iff₀ hr] at this
  have ht2 : ε ≤ (t + 1) * r := by
    have := (Nat.lt_floor_add_one (ε / r)).le
    rwa [div_le_iff₀ hr] at this
  have hT1 : A ≤ T * r := by
    have := Nat.le_ceil (A / r)
    rwa [div_le_iff₀ hr] at this
  have hT2 : (T : ℝ) * r ≤ A + r := by
    have := (Nat.ceil_lt_add_one (a := A / r) (by positivity)).le
    have h1 := mul_le_mul_of_nonneg_right this hr.le
    rwa [add_mul, div_mul_cancel₀ _ hr.ne', one_mul] at h1
  have hH : ((n : ℝ) * (t + T) + 2) * r ≤ C := by
    have : (n : ℝ) * ((t : ℝ) * r + T * r) ≤ n * (ε + A + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hn0.le
    nlinarith
  have hHD : n * (t + T) + 1 < D := by
    have : ((n : ℝ) * (t + T) + 2) * r < D * r := hH.trans_lt hD
    have := lt_of_mul_lt_mul_right this hr.le
    have : n * (t + T) + 2 < D := by exact_mod_cast this
    omega
  refine (prob_hasWLP_le (by omega) (by positivity) (pow_le_one₀ hr.le hr1) hHD hM).trans ?_
  have hb1 : r ^ n * ((t : ℝ) + 1) ^ n ≤ δ / 4 := by
    rw [← mul_pow]
    calc (r * ((t : ℝ) + 1)) ^ n ≤ (2 * ε) ^ n := by
          refine pow_le_pow_left₀ (by positivity) ?_ n
          nlinarith
      _ ≤ (2 * ε) ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
      _ = δ / 4 := by rw [hε]; ring
  have hb2 : m ≤ r ^ n * (T * ((t : ℝ) + 1) ^ (n - 1)) := by
    calc m = A * ε ^ (n - 1) := by rw [hA]; field_simp
      _ ≤ (T * r) * ((t + 1) * r) ^ (n - 1) := by gcongr
      _ = (r ^ (n - 1) * r) * (T * ((t : ℝ) + 1) ^ (n - 1)) := by rw [mul_pow]; ring
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hb3 : r ^ n * ((n : ℝ) * (t + T) + 2) ^ 2 ≤ δ / 4 := by
    calc r ^ n * ((n : ℝ) * (t + T) + 2) ^ 2
        ≤ r ^ 3 * ((n : ℝ) * (t + T) + 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hr1 hn) (by positivity)
      _ = r * (((n : ℝ) * (t + T) + 2) * r) ^ 2 := by ring
      _ ≤ r * C ^ 2 := by gcongr
      _ ≤ _ := hrC
  have hb4 : n * Real.exp (-(r ^ n * (T * ((t : ℝ) + 1) ^ (n - 1)))) ≤ δ / 4 := by
    refine le_trans ?_ hm
    gcongr
  linarith

/-- **Theorem 1.** Let `n ≥ 3`, `p → 0` and `p D^n → ∞` along a filter `l`, for example along all
integers or along an infinite set of integers `D`. Let `J` be a monomial ideal generated in degrees
at least `D`. Then the probability that the quotient by `I + J` has the weak Lefschetz property
tends to `0`, over every field. -/
theorem theorem_1 (K : Type*) [Field K] (hn : 3 ≤ n) {l : Filter ℕ} {p : ℕ → unitInterval}
    (hp : Tendsto (fun D => (p D : ℝ)) l (𝓝 0))
    (hpD : Tendsto (fun D => (p D : ℝ) * (D : ℝ) ^ n) l atTop)
    {M : ℕ → Set (Fin n →₀ ℕ)} (hM : ∀ D, ∀ m ∈ M D, D ≤ m.degree) :
    Tendsto (fun D => prob₁ n D (p D) fun B => HasWLP (monIdeal K B ⊔ monIdeal K (M D)))
      l (𝓝 0) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn0' : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨r₀, hr₀, C, h⟩ := exists_params (K := K) hn (δ := min (δ / 2) 1) (by positivity)
    (min_le_right _ _)
  have h1 : Tendsto (fun D => (p D : ℝ) ^ (n : ℝ)⁻¹) l (𝓝 0) := by
    have := hp.rpow_const (p := (n : ℝ)⁻¹) (.inr hn0'.le)
    rwa [Real.zero_rpow hn0'.ne'] at this
  have h2 : Tendsto (fun D => ((p D : ℝ) * (D : ℝ) ^ n) ^ (n : ℝ)⁻¹) l atTop :=
    (tendsto_rpow_atTop hn0').comp hpD
  filter_upwards [h1.eventually (ge_mem_nhds hr₀), h2.eventually_gt_atTop C,
    hpD.eventually_gt_atTop 0] with D hD1 hD2 hD3
  have hp0 : 0 < (p D : ℝ) := by
    rcases (p D).2.1.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hD3; exact absurd hD3 (lt_irrefl _)
  have hr : ((p D : ℝ) ^ (n : ℝ)⁻¹) ^ n = p D := Real.rpow_inv_natCast_pow (p D).2.1 (by omega)
  have h3 := h ((p D : ℝ) ^ (n : ℝ)⁻¹) D (Real.rpow_pos_of_pos hp0 _) hD1 (by
    rwa [Real.mul_rpow (p D).2.1 (by positivity), Real.pow_rpow_inv_natCast (by positivity) (by omega),
      mul_comm] at hD2) (M D) (hM D)
  rw [hr] at h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (prob₁_nonneg _ _ _ _), prob₁_eq]
  simp only [monIdeal_sup]
  linarith [min_le_left (δ / 2) (1 : ℝ)]

end RandomMonomialLefschetz
