import Conjectures.ErdosBalogDistinctCircumradii.Centered
import Mathlib.GroupTheory.OrderOfElement

/-!
# Small difference sets and regular polygons
-/

namespace ErdosBalogDistinctCircumradii

open Finset
open scoped Pointwise

noncomputable section

/-- The subgroup of order `N` of `ℝ / ℤ`, as a finite set. -/
def mu (N : ℕ) : Finset Turn := by
  classical exact (range N).image fun k : ℕ => (((k : ℝ) / N * 1 : ℝ) : Turn)

theorem mem_mu {N : ℕ} (hN : 0 < N) {x : Turn} : x ∈ mu N ↔ N • x = 0 := by
  classical
  rw [AddCircle.nsmul_eq_zero_iff hN]
  simp only [mu, mem_image, mem_range]

theorem card_mu {N : ℕ} (hN : 0 < N) : (mu N).card = N := by
  classical
  unfold mu
  rw [card_image_of_injOn, card_range]
  intro a ha b hb h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have mem : ∀ k ∈ (range N : Finset ℕ), ((k : ℝ) / N * 1) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    intro k hk
    have : (k : ℝ) < N := by exact_mod_cast mem_range.mp hk
    refine ⟨by positivity, ?_⟩
    rw [mul_one, zero_add, div_lt_one hN']; exact this
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (mem a ha) (mem b hb)).mp h
  field_simp at this
  exact_mod_cast this

theorem zero_mem_mu {N : ℕ} (hN : 0 < N) : (0 : Turn) ∈ mu N := by rw [mem_mu hN, smul_zero]

theorem sub_mem_mu {N : ℕ} (hN : 0 < N) {x y : Turn} (hx : x ∈ mu N) (hy : y ∈ mu N) :
    x - y ∈ mu N := by
  rw [mem_mu hN] at *; rw [smul_sub, hx, hy, sub_zero]

theorem add_mem_mu {N : ℕ} (hN : 0 < N) {x y : Turn} (hx : x ∈ mu N) (hy : y ∈ mu N) :
    x + y ∈ mu N := by
  rw [mem_mu hN] at *; rw [smul_add, hx, hy, zero_add]

theorem neg_mem_mu {N : ℕ} (hN : 0 < N) {x : Turn} (hx : x ∈ mu N) : -x ∈ mu N := by
  rw [← zero_sub]; exact sub_mem_mu hN (zero_mem_mu hN) hx

theorem third_mem_mu {N : ℕ} (hN : 0 < N) : third ∈ mu N ↔ 3 ∣ N := by
  rw [mem_mu hN, third, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hn
    have : (N : ℤ) = 3 * n := by
      have : (N : ℝ) = 3 * n := by rw [hn]; ring
      exact_mod_cast this
    exact_mod_cast Dvd.intro n this.symm
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul]; push_cast; ring

/-- A finite set closed under subtraction is the subgroup of its order. -/
theorem eq_mu_of_sub_closed {D : Finset Turn} (h0 : (0 : Turn) ∈ D)
    (h : ∀ x ∈ D, ∀ y ∈ D, x - y ∈ D) : D = mu D.card := by
  have hc : 0 < D.card := card_pos.mpr ⟨0, h0⟩
  let H : AddSubgroup Turn := AddSubgroup.ofSub (D : Set Turn) ⟨0, h0⟩
    (fun x hx y hy => by rw [← sub_eq_add_neg]; exact h x hx y hy)
  have hH : Nat.card H = D.card := by
    change Nat.card (D : Set Turn) = _
    simp
  refine eq_of_subset_of_card_le (fun x hx => ?_) (card_mu hc).le
  rw [mem_mu hc, ← hH]
  have hx' : x ∈ H := hx
  have := card_nsmul_eq_zero' (G := H) (x := ⟨x, hx'⟩)
  exact congrArg Subtype.val this

/-- The overlap argument. A difference set with fewer than `3 |A| / 2` elements is a subgroup. -/
theorem small_diff {A : Finset Turn} (h : 2 * (A - A).card < 3 * A.card) :
    A - A = mu (A - A).card := by
  classical
  have hne : A.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp at h
  obtain ⟨a0, ha0⟩ := hne
  have big : ∀ d ∈ A - A, A.card < 2 * (A.filter fun x => x - d ∈ A).card := by
    intro d hd
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hd
    have c1 : (A.image fun x => x - a).card = A.card := card_image_of_injective _ sub_left_injective
    have c2 : (A.image fun x => x - b).card = A.card := card_image_of_injective _ sub_left_injective
    have hsub : (A.image fun x => x - a) ∪ (A.image fun x => x - b) ⊆ A - A := by
      intro y hy
      rcases mem_union.mp hy with hy | hy
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact sub_mem_sub hx ha
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact sub_mem_sub hx hb
    have h1 := card_le_card hsub
    have h2 := card_union_add_card_inter (A.image fun x => x - a) (A.image fun x => x - b)
    have h3 : ((A.image fun x => x - a) ∩ (A.image fun x => x - b)).card ≤
        (A.filter fun x => x - (a - b) ∈ A).card := by
      refine (card_le_card (t := (A.filter fun x => x - (a - b) ∈ A).image fun x => x - a)
        fun y hy => ?_).trans card_image_le
      obtain ⟨hy1, hy2⟩ := mem_inter.mp hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy1
      obtain ⟨x', hx', hxx⟩ := mem_image.mp hy2
      refine mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, ?_⟩, rfl⟩
      rw [show x - (a - b) = x' by rw [sub_eq_iff_eq_add] at hxx; rw [hxx]; abel]
      exact hx'
    omega
  refine eq_mu_of_sub_closed (by rw [← sub_self a0]; exact sub_mem_sub ha0 ha0) ?_
  intro d hd e he
  have h1 := big d hd
  have h2 := big e he
  have h3 := card_union_add_card_inter (A.filter fun x => x - d ∈ A) (A.filter fun x => x - e ∈ A)
  have h4 : ((A.filter fun x => x - d ∈ A) ∪ (A.filter fun x => x - e ∈ A)).card ≤ A.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < ((A.filter fun x => x - d ∈ A) ∩
    (A.filter fun x => x - e ∈ A)).card by omega)
  obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
  rw [show d - e = (x - e) - (x - d) by abel]
  exact sub_mem_sub (mem_filter.mp hx2).2 (mem_filter.mp hx1).2

/-- Two subsets of cosets of a subgroup that together have more elements than it realize every
difference. -/
theorem diff_full {N : ℕ} (hN : 0 < N) {A B : Finset Turn} {a b : Turn}
    (hA : ∀ x ∈ A, x - a ∈ mu N) (hB : ∀ y ∈ B, y - b ∈ mu N) (hAB : N < A.card + B.card)
    {d : Turn} (hd : d - (a - b) ∈ mu N) : d ∈ A - B := by
  classical
  have c1 : (A.image fun x => x - a).card = A.card := card_image_of_injective _ sub_left_injective
  have c2 : (B.image fun y => y + d - a).card = B.card :=
    card_image_of_injective _ fun x y h => add_right_cancel (sub_left_injective h)
  have h1 : (A.image fun x => x - a) ∪ (B.image fun y => y + d - a) ⊆ mu N := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz; exact hA x hx
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      rw [show y + d - a = (y - b) + (d - (a - b)) by abel]
      exact add_mem_mu hN (hB y hy) hd
  have h2 := card_le_card h1
  rw [card_mu hN] at h2
  have h3 := card_union_add_card_inter (A.image fun x => x - a) (B.image fun y => y + d - a)
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < ((A.image fun x => x - a) ∩
    (B.image fun y => y + d - a)).card by omega)
  obtain ⟨hz1, hz2⟩ := mem_inter.mp hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz1
  obtain ⟨y, hy, hxy⟩ := mem_image.mp hz2
  rw [show d = x - y by rw [← sub_left_injective hxy]; abel]
  exact sub_mem_sub hx hy

/-- More than half of a regular polygon realizes all its differences. -/
theorem polygon_diff {N : ℕ} {A : Finset Turn} (hA : ∀ x ∈ A, ∀ y ∈ A, N • (x - y) = 0)
    (hN : 0 < N) (hNA : N < 2 * A.card) : A - A = mu N := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have h : ∀ x ∈ A, x - a ∈ mu N := fun x hx => (mem_mu hN).mpr (hA x hx a ha)
  ext d
  constructor
  · intro hd
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
    exact (mem_mu hN).mpr (hA x hx y hy)
  · intro hd
    exact diff_full hN h h (by omega) (by rwa [sub_self, sub_zero])

/-- The count `b(N) = ⌈N / 2⌉ - 1_{3 ∣ N}` of the source. -/
def polygonCount (N : ℕ) : ℕ := (N + 1) / 2 - if 3 ∣ N then 1 else 0

/-- `P` consists of the center of a regular `N`-gon and some of its vertices. The vertices are the
solutions of `(z - c) ^ N = a`. -/
def IsCenteredSelection (P : Finset ℂ) (N : ℕ) : Prop :=
  3 ≤ N ∧ ∃ c ∈ P, ∃ a : ℂ, a ≠ 0 ∧ ∀ z ∈ P, z ≠ c → (z - c) ^ N = a

theorem isCenteredSelection_centered (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {A : Finset Turn} {N : ℕ}
    (hN : 3 ≤ N) (hA : ∀ x ∈ A, ∀ y ∈ A, N • (x - y) = 0) :
    IsCenteredSelection (centered c ρ A) N := by
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  refine ⟨hN, c, mem_centered.mpr (Or.inl rfl), ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · refine ⟨1, one_ne_zero, fun z hz hzc => ?_⟩
    rcases mem_centered.mp hz with h | ⟨a, ha, -⟩
    · exact absurd h hzc
    · simp at ha
  · refine ⟨(ρ * pt b) ^ N, pow_ne_zero _ (mul_ne_zero hρ' ?_), fun z hz hzc => ?_⟩
    · intro h; have := pt_norm b; rw [h, norm_zero] at this; norm_num at this
    · rcases mem_centered.mp hz with h | ⟨a, ha, rfl⟩
      · exact absurd h hzc
      · have h := hA a ha b hb
        rw [smul_sub, sub_eq_zero] at h
        rw [add_sub_cancel_left, mul_pow, mul_pow, ← pt_nsmul, ← pt_nsmul, h]

theorem IsCenteredSelection.exists_param {P : Finset ℂ} {N : ℕ} (h : IsCenteredSelection P N) :
    ∃ (c : ℂ) (ρ : ℝ) (A : Finset Turn), 0 < ρ ∧ P = centered c ρ A ∧ A.card + 1 = P.card ∧
      ∀ x ∈ A, ∀ y ∈ A, N • (x - y) = 0 := by
  obtain ⟨hN, c, hc, α, hα, h⟩ := h
  have hN0 : N ≠ 0 := by omega
  obtain ⟨ρ, hρ, hdist⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ P, z ≠ c → dist z c = ρ := by
    by_cases hex : ∃ z ∈ P, z ≠ c
    · obtain ⟨z0, hz0, hz0c⟩ := hex
      refine ⟨dist z0 c, dist_pos.mpr hz0c, fun z hz hzc => ?_⟩
      have h1 := congrArg norm ((h z hz hzc).trans (h z0 hz0 hz0c).symm)
      rw [norm_pow, norm_pow, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hN0] at h1
      rwa [Complex.dist_eq, Complex.dist_eq]
    · push Not at hex
      exact ⟨1, one_pos, fun z hz hzc => absurd (hex z hz) hzc⟩
  obtain ⟨A, rfl, hA⟩ := ErdosBalogDistinctCircumradii.exists_param hc hρ hdist
  refine ⟨c, ρ, A, hρ, rfl, hA, fun x hx y hy => ?_⟩
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have key : ∀ x ∈ A, (ρ : ℂ) ^ N * pt (N • x) = α := by
    intro x hx
    have := h _ (mem_centered.mpr (Or.inr ⟨x, hx, rfl⟩)) (circle_point_ne c hρ x)
    rwa [add_sub_cancel_left, mul_pow, ← pt_nsmul] at this
  rw [smul_sub, sub_eq_zero]
  exact pt_injective (mul_left_cancel₀ (pow_ne_zero N hρ') ((key x hx).trans (key y hy).symm))

/-- The center is determined by the set if there are at least four circle points. -/
theorem centered_center_unique {c c' : ℂ} {ρ ρ' : ℝ} {A A' : Finset Turn} (hρ : 0 < ρ)
    (hA : 4 ≤ A.card) (hρ' : 0 < ρ') (h : centered c ρ A = centered c' ρ' A') : c = c' := by
  classical
  have hP : 3 ≤ ((centered c ρ A).erase c \ {c'}).card := by
    have h1 := card_centered c hρ A
    have h2 := card_erase_of_mem (mem_centered.mpr (Or.inl rfl) : c ∈ centered c ρ A)
    have h3 := card_le_card_sdiff_add_card (t := {c'}) (s := (centered c ρ A).erase c)
    rw [card_singleton] at h3
    omega
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp (show 2 < _ from hP)
  have key : ∀ w ∈ (centered c ρ A).erase c \ {c'}, dist w c = ρ ∧ dist w c' = ρ' := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_sdiff.mp hw
    obtain ⟨hwc, hw⟩ := mem_erase.mp hw1
    rw [mem_singleton] at hw2
    have hw' := hw
    rw [h] at hw'
    refine ⟨?_, ?_⟩
    · rcases mem_centered.mp hw with h | ⟨a, -, rfl⟩
      · exact absurd h hwc
      · exact dist_circle_point c hρ a
    · rcases mem_centered.mp hw' with h | ⟨a, -, rfl⟩
      · exact absurd h hw2
      · exact dist_circle_point c' hρ' a
  obtain ⟨x1, x2⟩ := key x hx
  obtain ⟨y1, y2⟩ := key y hy
  obtain ⟨z1, z2⟩ := key z hz
  exact center_unique (det_ne_zero_of_dist x1 y1 z1 hxy hxz hyz) x1 y1 z1 x2 y2 z2

/-- For at least four circle points, a centered selection of order `N` is a condition on the
differences of the arguments. -/
theorem isCenteredSelection_iff {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {A : Finset Turn} (hA : 4 ≤ A.card)
    {N : ℕ} : IsCenteredSelection (centered c ρ A) N ↔
      3 ≤ N ∧ ∀ x ∈ A, ∀ y ∈ A, N • (x - y) = 0 := by
  constructor
  · intro h
    obtain ⟨c', ρ', A', hρ', hP, -, hA'⟩ := h.exists_param
    refine ⟨h.1, fun x hx y hy => ?_⟩
    have hc := centered_center_unique hρ hA hρ' hP
    subst hc
    have mem : ∀ x ∈ A, ∃ x' ∈ A', (ρ : ℂ) * pt x = ρ' * pt x' := by
      intro x hx
      have : c + ρ * pt x ∈ centered c ρ' A' := hP ▸ mem_centered.mpr (Or.inr ⟨x, hx, rfl⟩)
      rcases mem_centered.mp this with h | ⟨x', hx', h⟩
      · exact absurd h (circle_point_ne c hρ x)
      · exact ⟨x', hx', add_left_cancel h⟩
    have hρρ : ρ = ρ' := by
      obtain ⟨x', -, h⟩ := mem x hx
      have := congrArg norm h
      rwa [norm_mul, norm_mul, pt_norm, pt_norm, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg hρ'.le, mul_one, mul_one] at this
    subst hρρ
    have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    obtain ⟨x', hx', ex⟩ := mem x hx
    obtain ⟨y', hy', ey⟩ := mem y hy
    rw [pt_injective (mul_left_cancel₀ hρ0 ex), pt_injective (mul_left_cancel₀ hρ0 ey)]
    exact hA' x' hx' y' hy'
  · rintro ⟨hN, h⟩; exact isCenteredSelection_centered c hρ hN h

/-- More than half of the vertices of a regular `N`-gon and its center give `b(N)` radii. -/
theorem IsCenteredSelection.radiusCount_eq {P : Finset ℂ} {N : ℕ} (h : IsCenteredSelection P N)
    (h3 : 4 ≤ P.card) (hN : N < 2 * (P.card - 1)) : radiusCount P = polygonCount N := by
  classical
  obtain ⟨c, ρ, A, hρ, rfl, hA, hd⟩ := h.exists_param
  have hN0 : 0 < N := by have := h.1; omega
  rw [radiusCount_centered c hρ (by omega), polygon_diff hd hN0 (by omega), card_mu hN0]
  simp only [third_mem_mu hN0, polygonCount]

/-- The orders of polygons that support a given selection are the multiples of the order of its
difference group. -/
theorem IsCenteredSelection.order_dvd {P : Finset ℂ} {N N' : ℕ} (h : IsCenteredSelection P N)
    (h3 : 5 ≤ P.card) (hN : N < 2 * (P.card - 1)) (hN' : 3 ≤ N') :
    IsCenteredSelection P N' ↔ N ∣ N' := by
  classical
  obtain ⟨c, ρ, A, hρ, rfl, hA, hd⟩ := h.exists_param
  have hN0 : 0 < N := by have := h.1; omega
  have hD := polygon_diff hd hN0 (by omega)
  rw [isCenteredSelection_iff hρ (by omega)]
  constructor
  · rintro ⟨-, h'⟩
    have hsub : mu N ⊆ mu N' := by
      intro x hx
      rw [← hD] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hx
      exact (mem_mu (by omega)).mpr (h' a ha b hb)
    -- the element `1 / N` has order `N`
    let g : Turn := ((1 / N : ℝ) : Turn)
    have hg : g ∈ mu N := by
      rw [mem_mu hN0]
      change N • ((1 / N : ℝ) : Turn) = 0
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
      exact ⟨1, by rw [nsmul_eq_mul]; field_simp; simp⟩
    have hg' := (mem_mu (by omega)).mp (hsub hg)
    change N' • ((1 / N : ℝ) : Turn) = 0 at hg'
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hg'
    obtain ⟨n, hn⟩ := hg'
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hn
    have : (N' : ℤ) = N * n := by
      have hN0' : (N : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
      have : (N' : ℝ) = N * n := by rw [hn]; field_simp
      exact_mod_cast this
    exact_mod_cast Dvd.intro n this.symm
  · rintro ⟨k, rfl⟩
    exact ⟨hN', fun x hx y hy => by rw [mul_comm, mul_smul, hd x hx y hy, smul_zero]⟩

end

end ErdosBalogDistinctCircumradii
