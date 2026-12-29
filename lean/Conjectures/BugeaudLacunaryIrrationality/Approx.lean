import Conjectures.BugeaudLacunaryIrrationality.Score

/-!
# Groups past `m` in the product `Q₀ ξ` (`PROOF.md`, Section 2)

`grp U H u` is the group (Step 3) containing a position `u`. `late_bound`: the products
`c_s 2^(-(s + x))` falling in groups that start past `m` cancel exactly in erased groups,
so their total is bounded by the weight at positions at least the start `T` of the first
surviving group; `high_positions_bound` bounds that weight by `2 H² 2^(-T)`. These feed
estimate (3), proved in `Gap.lean`.
-/

namespace BugeaudLacunaryIrrationality

open Filter Finset
open scoped Classical

/-- The group containing `u` (junk value `(0, 0)` if `u ∉ U`). -/
noncomputable def grp (U : Finset ℕ) (H u : ℕ) : ℕ × ℕ :=
  if h : ∃ lr : ℕ × ℕ, Component U H lr.1 lr.2 ∧ lr.1 ≤ u ∧ u ≤ lr.2 then h.choose else (0, 0)

theorem grp_spec {U : Finset ℕ} {H u : ℕ} (hu : u ∈ U) :
    Component U H (grp U H u).1 (grp U H u).2 ∧ (grp U H u).1 ≤ u ∧ u ≤ (grp U H u).2 := by
  have h : ∃ lr : ℕ × ℕ, Component U H lr.1 lr.2 ∧ lr.1 ≤ u ∧ u ≤ lr.2 := by
    obtain ⟨l, r, h1, h2, h3⟩ := Component.exists H hu
    exact ⟨(l, r), h1, h2, h3⟩
  rw [grp, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

theorem grp_eq {U : Finset ℕ} {H u l r : ℕ} (hC : Component U H l r) (hu : u ∈ U)
    (h : l ≤ u ∧ u ≤ r) : grp U H u = (l, r) := by
  obtain ⟨h1, h2, h3⟩ := grp_spec (H := H) hu
  obtain ⟨e1, e2⟩ := Component.unique h1 hC ⟨h2, h3⟩ h
  exact Prod.ext e1 e2

/-- Contributions of the groups that start past `m`: erased groups cancel exactly and
surviving ones lie at positions at least `T`. -/
theorem late_bound (W S : Finset ℕ) (c : ℕ → ℤ) (H m T : ℕ)
    (hsurv : ∀ l r, Component ((S ×ˢ W).image fun p => p.1 + p.2) H l r → m < l →
      (∑ p ∈ (S ×ˢ W).filter (fun p => l ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ r),
        c p.1 * 2 ^ (r - (p.1 + p.2))) ≠ 0 → T ≤ l) :
    |∑ p ∈ (S ×ˢ W).filter
        (fun p => ¬ (grp ((S ×ˢ W).image fun p => p.1 + p.2) H (p.1 + p.2)).1 ≤ m),
        (c p.1 : ℝ) * (2⁻¹) ^ (p.1 + p.2)|
      ≤ ∑ p ∈ (S ×ˢ W).filter (fun p => T ≤ p.1 + p.2), |(c p.1 : ℝ)| * (2⁻¹) ^ (p.1 + p.2) := by
  set P := S ×ˢ W
  set U := P.image fun p => p.1 + p.2
  set Z := P.filter fun p => ¬ (grp U H (p.1 + p.2)).1 ≤ m
  set g : ℕ × ℕ → ℝ := fun p => if T ≤ p.1 + p.2 then |(c p.1 : ℝ)| * (2⁻¹) ^ (p.1 + p.2) else 0
  have hg0 : ∀ p, 0 ≤ g p := fun p => by simp only [g]; split_ifs <;> positivity
  have hmem : ∀ p ∈ P, p.1 + p.2 ∈ U := fun p hp => Finset.mem_image_of_mem _ hp
  set LS := Z.image fun p => grp U H (p.1 + p.2)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => grp U H (p.1 + p.2)) (t := LS)
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  have hfib : ∀ L ∈ LS, |∑ p ∈ Z.filter (fun p => grp U H (p.1 + p.2) = L),
      (c p.1 : ℝ) * (2⁻¹) ^ (p.1 + p.2)| ≤ ∑ p ∈ Z.filter (fun p => grp U H (p.1 + p.2) = L), g p := by
    intro L hL
    obtain ⟨p₀, hp₀, hL0⟩ := Finset.mem_image.1 hL
    have hp₀P : p₀ ∈ P := (Finset.mem_filter.1 hp₀).1
    obtain ⟨hC, -, -⟩ := grp_spec (H := H) (hmem p₀ hp₀P)
    rw [hL0] at hC
    have hlm : m < L.1 := by
      have := (Finset.mem_filter.1 hp₀).2; rw [hL0] at this; omega
    -- the fiber is the whole group
    have hfeq : Z.filter (fun p => grp U H (p.1 + p.2) = L)
        = P.filter (fun p => L.1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ L.2) := by
      ext p
      simp only [Z, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hp, -⟩, he⟩
        obtain ⟨-, h2, h3⟩ := grp_spec (H := H) (hmem p hp)
        rw [he] at h2 h3
        exact ⟨hp, h2, h3⟩
      · rintro ⟨hp, h⟩
        have he := grp_eq hC (hmem p hp) h
        refine ⟨⟨hp, ?_⟩, he⟩
        rw [he]; omega
    rw [hfeq]
    by_cases hz : (∑ p ∈ P.filter (fun p => L.1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ L.2),
        c p.1 * 2 ^ (L.2 - (p.1 + p.2))) = 0
    · -- erased group: exact cancellation
      have : ∑ p ∈ P.filter (fun p => L.1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ L.2),
          (c p.1 : ℝ) * (2⁻¹) ^ (p.1 + p.2) = 0 := by
        have e : ∑ p ∈ P.filter (fun p => L.1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ L.2),
            (c p.1 : ℝ) * (2⁻¹) ^ (p.1 + p.2)
            = (2⁻¹) ^ L.2 * ((∑ p ∈ P.filter (fun p => L.1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ L.2),
              c p.1 * 2 ^ (L.2 - (p.1 + p.2)) : ℤ) : ℝ) := by
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [inv_pow_eq_mul (Finset.mem_filter.1 hp).2.2]; ring
        rw [e, hz]; simp
      rw [this, abs_zero]
      exact Finset.sum_nonneg fun p _ => hg0 p
    · have hT := hsurv L.1 L.2 hC hlm hz
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun p hp => ?_))
      have hp' := (Finset.mem_filter.1 hp).2
      simp only [g]
      have hTp : T ≤ p.1 + p.2 := by omega
      simp only [hTp, ite_true]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2⁻¹) ^ (p.1 + p.2))]
  calc |∑ L ∈ LS, ∑ p ∈ Z.filter (fun p => grp U H (p.1 + p.2) = L),
          (c p.1 : ℝ) * (2⁻¹) ^ (p.1 + p.2)|
      ≤ ∑ L ∈ LS, |∑ p ∈ Z.filter (fun p => grp U H (p.1 + p.2) = L),
          (c p.1 : ℝ) * (2⁻¹) ^ (p.1 + p.2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ L ∈ LS, ∑ p ∈ Z.filter (fun p => grp U H (p.1 + p.2) = L), g p :=
        Finset.sum_le_sum hfib
    _ = ∑ p ∈ Z, g p :=
        Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) g
    _ ≤ ∑ p ∈ P, g p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => hg0 p)
    _ = _ := by rw [Finset.sum_filter]

/-- The total weight of products at positions at least `T` is at most `2 H² 2^(-T)`. -/
theorem high_positions_bound (W S : Finset ℕ) (c : ℕ → ℤ) (H T : ℕ) (hcard : S.card ≤ H)
    (hc : ∀ s ∈ S, (c s).natAbs ≤ H) :
    ∑ p ∈ (S ×ˢ W).filter (fun p => T ≤ p.1 + p.2), |(c p.1 : ℝ)| * (2⁻¹) ^ (p.1 + p.2)
      ≤ 2 * (H : ℝ) ^ 2 * (2⁻¹) ^ T := by
  rw [Finset.sum_filter, Finset.sum_product]
  calc ∑ s ∈ S, ∑ x ∈ W, (if T ≤ s + x then |(c s : ℝ)| * (2⁻¹) ^ (s + x) else 0)
      = ∑ s ∈ S, |(c s : ℝ)| * ∑ x ∈ W.filter (fun x => T ≤ s + x), (2⁻¹) ^ (s + x) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
    _ ≤ ∑ s ∈ S, |(c s : ℝ)| * (2 * (2⁻¹) ^ T) := by
        refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact sum_half_pow_le _ (fun x => s + x) (fun a _ b _ h => by simpa using h) T
          (fun x hx => (Finset.mem_filter.1 hx).2)
    _ = (∑ s ∈ S, |(c s : ℝ)|) * (2 * (2⁻¹) ^ T) := by rw [Finset.sum_mul]
    _ ≤ (H : ℝ) ^ 2 * (2 * (2⁻¹) ^ T) :=
        mul_le_mul_of_nonneg_right (sum_abs_c_le hcard hc) (by positivity)
    _ = 2 * (H : ℝ) ^ 2 * (2⁻¹) ^ T := by ring

end BugeaudLacunaryIrrationality
