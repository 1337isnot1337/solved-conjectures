import Conjectures.ErdosPurdyIsoscelesTriangles.CircleCount

/-!
# The circle count without antipodal pairs

For `c ≡ 2 mod 6` with `c ≥ 8`, a set of `c` points of the circle without antipodal pairs has
fewer than `T c` isosceles triangles.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- The ratios of squares of points of `X`. -/
noncomputable def sqr (X : Finset Circle) : Finset Circle :=
  (X ×ˢ X).image fun t => t.1 ^ 2 * (t.2 ^ 2)⁻¹

lemma mem_sqr {X : Finset Circle} {t : Circle} :
    t ∈ sqr X ↔ ∃ a ∈ X, ∃ b ∈ X, a ^ 2 * (b ^ 2)⁻¹ = t := by
  simp [sqr, and_assoc]

/-- The occupancy count of the translates of `y`. -/
noncomputable def occ (D X : Finset Circle) (y : Circle) : ℕ := #{t ∈ D | t * y ∈ X}

theorem circle_no_antipode {X : Finset Circle} (h8 : 8 ≤ #X) (h6 : #X % 6 = 2)
    (hanti : ∀ x ∈ X, -x ∉ X) : 3 * ((∑ x ∈ X, rr X x : ℕ) : ℤ) - 2 * (EE X : ℤ) < 6 * T #X := by
  by_contra hcon
  push Not at hcon
  set c := #X with hc
  have hinj : ∀ x ∈ X, ∀ y ∈ X, x ^ 2 = y ^ 2 → x = y := fun x hx y hy h => by
    rcases sq_eq_sq_circle.1 h with h1 | h1
    · exact h1
    · exact absurd (h1 ▸ hx) (hanti y hy)
  have hT : T c = (c : ℤ) * (c - 2) / 2 := by
    obtain ⟨k, hk⟩ : ∃ k, c = 2 * k := ⟨c / 2, by omega⟩
    unfold T
    rw [ite_eq_right (by omega), hk]
    push_cast
    have e1 : (2 * (k : ℤ) - 1) / 2 = k - 1 := by omega
    rw [e1, show 2 * (k : ℤ) * (2 * k - 2) = (2 * k * (k - 1)) * 2 by ring,
      Int.mul_ediv_cancel _ (by norm_num)]
    ring
  have hle : ∀ x ∈ X, rr X x ≤ c - 2 := fun x hx => by
    have h1 := rr_le hx
    obtain ⟨k, hk⟩ := rr_even X x
    omega
  have hsumle : ∑ x ∈ X, rr X x ≤ c * (c - 2) := by
    rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ hle
  have hT2 : 6 * T c = 3 * ((c * (c - 2) : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ : ∃ k, c = 2 * k + 2 := ⟨c / 2 - 1, by omega⟩
    rw [hT, hk, show 2 * k + 2 - 2 = 2 * k by omega]
    push_cast
    rw [show (2 * (k : ℤ) + 2) * (2 * k + 2 - 2) = ((2 * k + 2) * k) * 2 by ring,
      Int.mul_ediv_cancel _ (by norm_num)]
    ring
  rw [hT2] at hcon
  have hsumle' : ((∑ x ∈ X, rr X x : ℕ) : ℤ) ≤ ((c * (c - 2) : ℕ) : ℤ) := Nat.cast_le.2 hsumle
  have hE0 : EE X = 0 := by omega
  have hsumeq : ∑ x ∈ X, rr X x = c * (c - 2) := by omega
  have hrr : ∀ x ∈ X, rr X x = c - 2 := by
    by_contra hno
    push Not at hno
    obtain ⟨x, hx, hne⟩ := hno
    have : ∑ x ∈ X, rr X x < ∑ _x ∈ X, (c - 2) :=
      sum_lt_sum hle ⟨x, hx, lt_of_le_of_ne (hle x hx) hne⟩
    rw [sum_const, smul_eq_mul, hsumeq] at this
    exact lt_irrefl _ this
  -- reflections miss at most one point
  have hrefl : ∀ x ∈ X, c - 1 ≤ #{y ∈ X | x ^ 2 * y⁻¹ ∈ X} := by
    intro x hx
    have h1 : insert x {y ∈ X | x ^ 2 * y⁻¹ ∈ X ∧ y ^ 2 ≠ x ^ 2} ⊆ {y ∈ X | x ^ 2 * y⁻¹ ∈ X} := by
      refine insert_subset (mem_filter.2 ⟨hx, by rwa [sq, mul_inv_cancel_right]⟩) fun y hy => ?_
      obtain ⟨h2, h3, _⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨h2, h3⟩
    have h2 := card_le_card h1
    rw [card_insert_of_notMem fun h => (mem_filter.1 h).2.2 rfl] at h2
    have h3 : #{y ∈ X | x ^ 2 * y⁻¹ ∈ X ∧ y ^ 2 ≠ x ^ 2} = c - 2 := hrr x hx
    omega
  set D := sqr X with hD
  have hXne : X.Nonempty := card_pos.1 (by omega)
  obtain ⟨x0, hx0⟩ := hXne
  -- translations by elements of `D` miss at most two points
  have htr : ∀ t ∈ D, c - 2 ≤ #{y ∈ X | t * y ∈ X} := by
    intro t ht
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sqr.1 ht
    have h1 := hrefl a ha
    have h2 := hrefl b hb
    -- points whose reflection through `b` lands in the good set of `a`
    have h3 : #{y ∈ X | b ^ 2 * y⁻¹ ∈ X} ≤ #{y ∈ X | a ^ 2 * (b ^ 2)⁻¹ * y ∈ X} +
        #{y ∈ X | ¬ a ^ 2 * y⁻¹ ∈ X} := by
      rw [← card_filter_add_card_filter_not (s := {y ∈ X | b ^ 2 * y⁻¹ ∈ X})
        (fun y => a ^ 2 * (b ^ 2)⁻¹ * y ∈ X)]
      refine Nat.add_le_add (card_le_card fun y hy => ?_)
        (card_le_card_of_injOn (fun y => b ^ 2 * y⁻¹) ?_ ?_)
      · obtain ⟨h4, h5⟩ := mem_filter.1 hy
        exact mem_filter.2 ⟨(mem_filter.1 h4).1, h5⟩
      · intro y hy
        obtain ⟨h4, h5⟩ := mem_filter.1 (mem_coe.1 hy)
        refine mem_coe.2 (mem_filter.2 ⟨(mem_filter.1 h4).2, fun h6 => h5 ?_⟩)
        rwa [mul_inv, inv_inv, ← mul_assoc] at h6
      · intro y _ y' _ h
        exact inv_injective (mul_left_cancel h)
    have h4 := card_filter_add_card_filter_not (s := X) (fun y => a ^ 2 * y⁻¹ ∈ X)
    omega
  have hcount : ∑ y ∈ X, occ D X y = ∑ t ∈ D, #{y ∈ X | t * y ∈ X} := by
    simp only [occ, card_filter]; exact sum_comm
  have hlow : #D * (c - 2) ≤ ∑ y ∈ X, occ D X y := by
    rw [hcount, ← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ htr
  have hocc : ∀ y, occ D X y ≤ c := fun y =>
    card_le_card_of_injOn (fun t => t * y) (fun t ht => (mem_filter.1 (mem_coe.1 ht)).2)
      fun a _ b _ h => mul_right_cancel h
  have hDc : c ≤ #D := by
    refine card_le_card_of_injOn (fun x => x ^ 2 * (x0 ^ 2)⁻¹)
      (fun x hx => mem_sqr.2 ⟨x, hx, x0, hx0, rfl⟩) fun a ha b hb h =>
        hinj a ha b hb (mul_right_cancel h)
  have hDc2 : #D ≤ c + 2 := by
    have h1 : ∑ y ∈ X, occ D X y ≤ c * c := by
      rw [← smul_eq_mul (a := c)]; exact sum_le_card_nsmul _ _ _ fun y _ => hocc y
    by_contra h2
    push Not at h2
    have h3 : (c + 3) * (c - 2) ≤ c * c := (Nat.mul_le_mul_right _ h2).trans (hlow.trans h1)
    obtain ⟨d, hd⟩ : ∃ d, c = d + 8 := ⟨c - 8, by omega⟩
    rw [hd, show d + 8 - 2 = d + 6 by omega] at h3
    nlinarith
  -- `D` is a subgroup
  have hone : (1 : Circle) ∈ D := mem_sqr.2 ⟨x0, hx0, x0, hx0, mul_inv_cancel _⟩
  have hinv : ∀ t ∈ D, t⁻¹ ∈ D := by
    intro t ht
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sqr.1 ht
    exact mem_sqr.2 ⟨b, hb, a, ha, by rw [mul_inv, inv_inv, mul_comm]⟩
  -- points of `X` whose square times `t` is again the square of a point of `X`
  have hY : ∀ t ∈ D, c - 2 ≤ #{y ∈ X | ∃ z ∈ X, z ^ 2 = t * y ^ 2} := by
    intro t ht
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sqr.1 ht
    set A := X.image fun x => x ^ 2 * (a ^ 2)⁻¹ with hA
    set B := X.image fun x => x ^ 2 * (b ^ 2)⁻¹ with hB
    have hAc : #A = c := card_image_of_injOn fun x hx y hy h => hinj x hx y hy (mul_right_cancel h)
    have hBc : #B = c := card_image_of_injOn fun x hx y hy h => hinj x hx y hy (mul_right_cancel h)
    have hAB : #(A ∪ B) ≤ #D := card_le_card (union_subset
      (image_subset_iff.2 fun x hx => mem_sqr.2 ⟨x, hx, a, ha, rfl⟩)
      (image_subset_iff.2 fun x hx => mem_sqr.2 ⟨x, hx, b, hb, rfl⟩))
    have h1 := card_union_add_card_inter A B
    have h2 : #(A ∩ B) ≤ #{y ∈ X | ∃ z ∈ X, z ^ 2 = a ^ 2 * (b ^ 2)⁻¹ * y ^ 2} := by
      refine le_trans (card_le_card (t := {y ∈ X | ∃ z ∈ X, z ^ 2 =
        a ^ 2 * (b ^ 2)⁻¹ * y ^ 2}.image fun x => x ^ 2 * (b ^ 2)⁻¹) fun s hs => ?_) card_image_le
      obtain ⟨h3, h4⟩ := mem_inter.1 hs
      obtain ⟨z, hz, hz'⟩ := mem_image.1 h3
      obtain ⟨y, hy, hy'⟩ := mem_image.1 h4
      refine mem_image.2 ⟨y, mem_filter.2 ⟨hy, z, hz, ?_⟩, hy'⟩
      rw [mul_assoc, mul_comm (b ^ 2)⁻¹, hy', ← hz', mul_comm, inv_mul_cancel_right]
    omega
  have hmul : ∀ t ∈ D, ∀ u ∈ D, t * u ∈ D := by
    intro t ht u hu
    have h1 := hY t⁻¹ (hinv t ht)
    have h2 := hY u hu
    set A := {y ∈ X | ∃ z ∈ X, z ^ 2 = t⁻¹ * y ^ 2}.image fun y => t⁻¹ * y ^ 2 with hA
    have hAc : #A = #{y ∈ X | ∃ z ∈ X, z ^ 2 = t⁻¹ * y ^ 2} :=
      card_image_of_injOn fun x hx y hy h => hinj x (filter_subset _ _ hx) y (filter_subset _ _ hy)
        (mul_left_cancel h)
    set B := {y ∈ X | ∃ z ∈ X, z ^ 2 = u * y ^ 2}.image fun y => u * y ^ 2 with hB
    have hBc : #B = #{y ∈ X | ∃ z ∈ X, z ^ 2 = u * y ^ 2} :=
      card_image_of_injOn fun x hx y hy h => hinj x (filter_subset _ _ hx) y (filter_subset _ _ hy)
        (mul_left_cancel h)
    have hAX : A ∪ B ⊆ X.image fun x => x ^ 2 := by
      refine union_subset (fun s hs => ?_) (fun s hs => ?_)
      all_goals
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hs
        obtain ⟨z, hz, hz'⟩ := (mem_filter.1 hy).2
        exact mem_image.2 ⟨z, hz, hz'⟩
    have h3 := (card_le_card hAX).trans card_image_le
    have h4 := card_union_add_card_inter A B
    have h5 : 0 < #(A ∩ B) := by omega
    obtain ⟨s, hs⟩ := card_pos.1 h5
    obtain ⟨h6, h7⟩ := mem_inter.1 hs
    obtain ⟨y, hy, hy'⟩ := mem_image.1 h6
    obtain ⟨z, hz, hz'⟩ := mem_image.1 h7
    refine mem_sqr.2 ⟨y, (mem_filter.1 hy).1, z, (mem_filter.1 hz).1, ?_⟩
    have h8 : y ^ 2 = t * (u * z ^ 2) := by
      rw [hz', ← hy', mul_inv_cancel_left]
    rw [h8, ← mul_assoc, mul_inv_cancel_right]
  let H : Subgroup Circle :=
    { carrier := D
      one_mem' := hone
      mul_mem' := fun {a b} ha hb => hmul a ha b hb
      inv_mem' := fun {a} ha => hinv a ha }
  have hHmem : ∀ t, t ∈ H ↔ t ∈ D := fun t => Iff.rfl
  have hHcard : Nat.card H = #D := Nat.subtype_card D fun t => (hHmem t).symm
  have hHfin : Finite H := Nat.finite_of_card_ne_zero (by rw [hHcard]; omega)
  have hshift : ∀ y : Circle, ∀ u ∈ D, occ D X (u * y) = occ D X y := by
    intro y u hu
    refine card_bij (fun t _ => t * u) ?_ ?_ ?_
    · intro t ht
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨hmul t h1 u hu, by rwa [mul_assoc]⟩
    · intro a _ b _ h; exact mul_right_cancel h
    · intro t ht
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      exact ⟨t * u⁻¹, mem_filter.2 ⟨hmul t h1 _ (hinv u hu), by
        rwa [← mul_assoc, inv_mul_cancel_right]⟩, by rw [inv_mul_cancel_right]⟩
  have hodd : ¬ 2 ∣ #D := by
    intro h2
    obtain ⟨u, huH, hu2, hu1⟩ := exists_order H Nat.prime_two (by rw [hHcard]; exact h2)
    have hneg : u = -1 := by
      have : u ^ 2 = (1 : Circle) ^ 2 := by rw [hu2, one_pow]
      rcases sq_eq_sq_circle.1 this with h | h
      · exact absurd h hu1
      · exact h
    have hhalf : ∀ y ∈ X, 2 * occ D X y ≤ #D := by
      intro y _
      have h1 : #{t ∈ D | t * y ∈ X} ≤ #{t ∈ D | ¬ t * y ∈ X} := by
        refine card_le_card_of_injOn (fun t => u * t) ?_ fun a _ b _ h => mul_left_cancel h
        intro t ht
        obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 ht)
        refine mem_coe.2 (mem_filter.2 ⟨hmul u huH t h3, fun h5 => hanti _ h4 ?_⟩)
        rwa [mul_assoc, hneg, ← circle_neg] at h5
      have h3 := card_filter_add_card_filter_not (s := D) (fun t => t * y ∈ X)
      unfold occ; omega
    have h3 : 2 * ∑ y ∈ X, occ D X y ≤ c * #D := by
      rw [mul_sum, ← smul_eq_mul (a := c)]; exact sum_le_card_nsmul _ _ _ hhalf
    have h4 : #D * (2 * (c - 2)) ≤ #D * c := by
      calc #D * (2 * (c - 2)) = 2 * (#D * (c - 2)) := by ring
        _ ≤ 2 * ∑ y ∈ X, occ D X y := Nat.mul_le_mul_left _ hlow
        _ ≤ c * #D := h3
        _ = #D * c := mul_comm _ _
    have := Nat.le_of_mul_le_mul_left h4 (by omega)
    omega
  have hDeq : #D = c + 1 := by omega
  -- all of `X` lies in one coset
  have hcoset : ∀ y ∈ X, occ D X y = c := by
    by_contra hno
    push Not at hno
    obtain ⟨y1, hy1, hne⟩ := hno
    set k := occ D X y1 with hk
    have hkc : k < c := lt_of_le_of_ne (hocc y1) hne
    have hk1 : 1 ≤ k := card_pos.2 ⟨1, mem_filter.2 ⟨hone, by rwa [one_mul]⟩⟩
    set A := {y ∈ X | y * y1⁻¹ ∈ D} with hA
    have hAk : #A = k := by
      refine (card_bij (fun t _ => t * y1) ?_ ?_ ?_).symm
      · intro t ht
        obtain ⟨h1, h2⟩ := mem_filter.1 ht
        exact mem_filter.2 ⟨h2, by rwa [mul_inv_cancel_right]⟩
      · intro a _ b _ h; exact mul_right_cancel h
      · intro y hy
        obtain ⟨h1, h2⟩ := mem_filter.1 hy
        exact ⟨y * y1⁻¹, mem_filter.2 ⟨h2, by rwa [inv_mul_cancel_right]⟩, inv_mul_cancel_right _ _⟩
    have hAsum : ∑ y ∈ A, occ D X y = k * k := by
      rw [sum_congr rfl (g := fun _ => k), sum_const, hAk, smul_eq_mul]
      intro y hy
      have h1 := (mem_filter.1 hy).2
      have h2 := hshift y1 _ h1
      rwa [inv_mul_cancel_right] at h2
    have hBsum : ∑ y ∈ X \ A, occ D X y ≤ (c - k) * (c - k) := by
      have h1 : #(X \ A) = c - k := by rw [card_sdiff_of_subset (filter_subset _ _), hAk]
      rw [← smul_eq_mul (a := c - k)]
      nth_rewrite 1 [← h1]
      refine sum_le_card_nsmul _ _ _ fun y hy => ?_
      rw [← h1]
      refine card_le_card_of_injOn (fun t => t * y) (fun t ht => ?_)
        fun a _ b _ h => mul_right_cancel h
      obtain ⟨h2, h3⟩ := mem_filter.1 (mem_coe.1 ht)
      refine mem_coe.2 (mem_sdiff.2 ⟨h3, fun h4 => ?_⟩)
      obtain ⟨h5, h6⟩ := mem_sdiff.1 hy
      refine h6 (mem_filter.2 ⟨h5, ?_⟩)
      have h7 := hmul _ (hinv t h2) _ (mem_filter.1 h4).2
      have h8 : t⁻¹ * (t * y * y1⁻¹) = y * y1⁻¹ := by group
      rwa [h8] at h7
    have htot := sum_sdiff (f := occ D X) (filter_subset (fun y => y * y1⁻¹ ∈ D) X)
    rw [← hA, hAsum] at htot
    rw [hDeq] at hlow
    obtain ⟨m, hm⟩ : ∃ m, c = k + m + 1 := ⟨c - k - 1, by omega⟩
    obtain ⟨n, hn⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have e1 : c - k = m + 1 := by omega
    have e2 : c - 2 = n + m := by omega
    rw [e1] at hBsum
    rw [e2] at hlow
    have h9 : (c + 1) * (n + m) ≤ k * k + (m + 1) * (m + 1) := by omega
    rw [hm, hn] at h9
    have h10 : 6 ≤ n + m := by omega
    nlinarith [Nat.zero_le (n * m)]
  -- so `X` is a coset with one point missing and contains an equilateral triangle
  obtain ⟨u, huH, hu3, hu1⟩ := exists_order H Nat.prime_three (by rw [hHcard, hDeq]; omega)
  have huD : u ∈ D := huH
  have hmiss : ∀ v ∈ D, #{y ∈ X | ¬ v * y ∈ X} ≤ 1 := by
    intro v hv
    have h1 : #{t ∈ D | ¬ t * x0 ∈ X} = 1 := by
      have h2 := card_filter_add_card_filter_not (s := D) (fun t => t * x0 ∈ X)
      have h3 : #{t ∈ D | t * x0 ∈ X} = c := hcoset x0 hx0
      omega
    have hin : ∀ y ∈ X, y * x0⁻¹ ∈ D := by
      have h2 : ({t ∈ D | t * x0 ∈ X}.image fun t => t * x0) = X := by
        refine eq_of_subset_of_card_le (image_subset_iff.2 fun t ht => (mem_filter.1 ht).2) ?_
        rw [card_image_of_injective _ (mul_left_injective x0)]
        exact (hcoset x0 hx0).ge
      intro y hy
      rw [← h2] at hy
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hy
      rw [mul_inv_cancel_right]; exact (mem_filter.1 ht).1
    rw [← h1]
    refine card_le_card_of_injOn (fun y => v * y * x0⁻¹) (fun y hy => ?_) fun a _ b _ h =>
      mul_left_cancel (mul_right_cancel h)
    obtain ⟨h2, h3⟩ := mem_filter.1 (mem_coe.1 hy)
    refine mem_coe.2 (mem_filter.2 ⟨?_, ?_⟩)
    · have h4 := hmul v hv _ (hin y h2)
      rwa [← mul_assoc] at h4
    · change ¬ v * y * x0⁻¹ * x0 ∈ X
      rwa [inv_mul_cancel_right]
  have hYc : 0 < #{y ∈ X | u * y ∈ X ∧ u⁻¹ * y ∈ X} := by
    have h1 := hmiss u huD
    have h2 := hmiss u⁻¹ (hinv u huD)
    have h3 := card_filter_add_card_filter_not (s := X) (fun y => u * y ∈ X ∧ u⁻¹ * y ∈ X)
    have h4 : #{y ∈ X | ¬ (u * y ∈ X ∧ u⁻¹ * y ∈ X)} ≤
        #{y ∈ X | ¬ u * y ∈ X} + #{y ∈ X | ¬ u⁻¹ * y ∈ X} := by
      refine le_trans (card_le_card fun y hy => ?_) (card_union_le _ _)
      obtain ⟨h5, h6⟩ := mem_filter.1 hy
      by_cases h7 : u * y ∈ X
      · exact mem_union_right _ (mem_filter.2 ⟨h5, fun h8 => h6 ⟨h7, h8⟩⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨h5, h7⟩)
    omega
  have := EE_ge (Y := {y ∈ X | u * y ∈ X ∧ u⁻¹ * y ∈ X}) (filter_subset _ _) hu3 hu1
    fun y hy => (mem_filter.1 hy).2
  omega

end ErdosPurdyIsoscelesTriangles
