import Conjectures.Erdos132RareDistances.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Many partial isometries force a rich circle

Direct isometries of the plane are written `z ↦ a z + b` with `‖a‖ = 1`.  If many of them carry a
large part of `Q` into `Q`, and no nonzero translation carries three points of `Q` into `Q`, then
some circle contains many points of `Q`.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-- The affine map with coefficients `g`. -/
def act (g : ℂ × ℂ) (z : ℂ) : ℂ := g.1 * z + g.2

theorem act_dist {g : ℂ × ℂ} (hg : ‖g.1‖ = 1) (z w : ℂ) : dist (act g z) (act g w) = dist z w := by
  rw [Complex.dist_eq, Complex.dist_eq, act, act, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, hg,
    one_mul]

theorem act_inj {g : ℂ × ℂ} (hg : ‖g.1‖ = 1) : Function.Injective (act g) := fun z w h => by
  rw [← dist_eq_zero, ← act_dist hg, h, dist_self]

/-- The points of `Q` carried into `Q`. -/
def dom (Q : Finset ℂ) (g : ℂ × ℂ) : Finset ℂ := Q.filter fun z => act g z ∈ Q

/-- Averaging: two different maps whose quotient moves many points inside many domains. -/
theorem exists_quotient (Q : Finset ℂ) (H : Finset (ℂ × ℂ)) {b : ℝ} (hb : 0 < b)
    (hH : ∀ g ∈ H, ‖g.1‖ = 1) (hdom : ∀ g ∈ H, b * Q.card ≤ (dom Q g).card)
    (hM : 4 ≤ b ^ 4 * H.card) (hQ : 0 < Q.card) :
    ∃ g ∈ H, ∃ g' ∈ H, g ≠ g' ∧ b ^ 4 * H.card / 4 ≤ ((H.filter fun h => b ^ 4 * Q.card / 4 ≤
      ((Q.filter fun q => (∃ x ∈ dom Q h, act g x = q) ∧ ∃ x ∈ dom Q h, act g' x = q).card : ℝ)).card : ℝ) := by
  set m : ℝ := (Q.card : ℝ) with hm
  set M : ℝ := (H.card : ℝ) with hMdef
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast hQ
  have hM0 : 0 < M := by
    by_contra h
    have : b ^ 4 * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    linarith
  let N : (ℂ × ℂ) → ℂ → ℕ := fun h q => (H.filter fun g => ∃ x ∈ dom Q h, act g x = q).card
  let V : (ℂ × ℂ) → (ℂ × ℂ) → (ℂ × ℂ) → ℕ := fun h g g' =>
    (Q.filter fun q => (∃ x ∈ dom Q h, act g x = q) ∧ ∃ x ∈ dom Q h, act g' x = q).card
  -- first Cauchy–Schwarz
  have s1 : b ^ 2 * m * M ^ 2 ≤ ∑ h ∈ H, ∑ g ∈ H, ((dom Q h ∩ dom Q g).card : ℝ) := by
    let c : ℂ → ℝ := fun x => ((H.filter fun g => x ∈ dom Q g).card : ℝ)
    have e1 : ∑ x ∈ Q, c x = ∑ g ∈ H, ((dom Q g).card : ℝ) := by
      simp only [c]
      have : ∀ g ∈ H, ((dom Q g).card : ℝ) = ((Q.filter fun x => x ∈ dom Q g).card : ℝ) := by
        intro g _; congr 2; ext x; simp only [mem_filter, dom]; tauto
      rw [sum_congr rfl this]
      simp only [card_filter]; push_cast; rw [sum_comm]
    have e2 : ∑ x ∈ Q, c x ^ 2 = ∑ h ∈ H, ∑ g ∈ H, ((dom Q h ∩ dom Q g).card : ℝ) := by
      have a1 : ∀ x, c x ^ 2 = ∑ h ∈ H, ∑ g ∈ H, (if x ∈ dom Q h ∩ dom Q g then (1 : ℝ) else 0) := by
        intro x
        simp only [c, card_filter]; push_cast
        rw [sq, sum_mul_sum]
        refine sum_congr rfl fun h _ => sum_congr rfl fun g _ => ?_
        by_cases h1 : x ∈ dom Q h <;> by_cases h2 : x ∈ dom Q g <;> simp [h1, h2]
      simp only [a1]
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun g _ => ?_
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext x; simp only [mem_filter, mem_inter, dom]; tauto
    have e3 := sq_sum_le_card_mul_sum_sq (s := Q) (f := c)
    rw [e1, e2, ← hm] at e3
    have e4 : b * m * M ≤ ∑ g ∈ H, ((dom Q g).card : ℝ) := by
      have := sum_le_sum hdom
      rw [sum_const, nsmul_eq_mul] at this
      linarith
    have e5 : (b * m * M) ^ 2 ≤ m * ∑ h ∈ H, ∑ g ∈ H, ((dom Q h ∩ dom Q g).card : ℝ) :=
      (pow_le_pow_left₀ (by positivity) e4 2).trans e3
    refine le_of_mul_le_mul_left ?_ hm0
    linarith [show (b * m * M) ^ 2 = m * (b ^ 2 * m * M ^ 2) by ring]
  have s2 : ∀ h ∈ H, ∑ q ∈ Q, (N h q : ℝ) = ∑ g ∈ H, ((dom Q h ∩ dom Q g).card : ℝ) := by
    intro h _
    have : ∀ g ∈ H, ((dom Q h ∩ dom Q g).card : ℝ) =
        ((Q.filter fun q => ∃ x ∈ dom Q h, act g x = q).card : ℝ) := by
      intro g hg
      rw [← card_image_of_injective (dom Q h ∩ dom Q g) (act_inj (hH g hg))]
      congr 2; ext q
      simp only [mem_image, mem_inter, mem_filter, dom]
      constructor
      · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h2.2, x, h1, rfl⟩
      · rintro ⟨h1, x, h2, rfl⟩; exact ⟨x, ⟨h2, h2.1, h1⟩, rfl⟩
    rw [sum_congr rfl this]
    simp only [N, card_filter]; push_cast; rw [sum_comm]
  have s3 : ∀ h, ∑ q ∈ Q, (N h q : ℝ) ^ 2 = ∑ g ∈ H, ∑ g' ∈ H, (V h g g' : ℝ) := by
    intro h
    have a1 : ∀ q, (N h q : ℝ) ^ 2 = ∑ g ∈ H, ∑ g' ∈ H,
        (if (∃ x ∈ dom Q h, act g x = q) ∧ ∃ x ∈ dom Q h, act g' x = q then (1 : ℝ) else 0) := by
      intro q
      simp only [N, card_filter]; push_cast
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun g _ => sum_congr rfl fun g' _ => ?_
      by_cases h1 : ∃ x ∈ dom Q h, act g x = q <;> by_cases h2 : ∃ x ∈ dom Q h, act g' x = q <;>
        simp only [h1, h2, ite_true, ite_false, and_true, and_false, mul_one, mul_zero]
    simp only [a1]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun g' _ => ?_
    simp only [V, card_filter]; push_cast; rfl
  have s4 : b ^ 4 * m * M ^ 3 ≤ ∑ h ∈ H, ∑ g ∈ H, ∑ g' ∈ H, (V h g g' : ℝ) := by
    have e1 := sq_sum_le_card_mul_sum_sq (s := H ×ˢ Q) (f := fun p => (N p.1 p.2 : ℝ))
    rw [sum_product, sum_product, sum_congr rfl s2, card_product] at e1
    simp only [s3] at e1
    push_cast at e1
    rw [← hm, ← hMdef] at e1
    have e2 := (pow_le_pow_left₀ (by positivity) s1 2).trans e1
    refine le_of_mul_le_mul_left ?_ (mul_pos hM0 hm0)
    linarith [show (b ^ 2 * m * M ^ 2) ^ 2 = M * m * (b ^ 4 * m * M ^ 3) by ring]
  have hV : ∀ h g g', (V h g g' : ℝ) ≤ m := fun h g g' => by
    rw [hm]; exact_mod_cast card_le_card (filter_subset _ _)
  by_contra hcon
  push Not at hcon
  have s5 : ∀ g ∈ H, ∀ g' ∈ H, g ≠ g' → ∑ h ∈ H, (V h g g' : ℝ) < b ^ 4 * m * M / 2 := by
    intro g hg g' hg' hne
    have h1 := hcon g hg g' hg' hne
    rw [← sum_filter_add_sum_filter_not H (fun h => b ^ 4 * m / 4 ≤ (V h g g' : ℝ))]
    have h2 : ∑ h ∈ H.filter (fun h => b ^ 4 * m / 4 ≤ (V h g g' : ℝ)), (V h g g' : ℝ)
        ≤ (H.filter (fun h => b ^ 4 * m / 4 ≤ (V h g g' : ℝ))).card * m := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun h _ => hV _ _ _
    have h3 : ∑ h ∈ H.filter (fun h => ¬ b ^ 4 * m / 4 ≤ (V h g g' : ℝ)), (V h g g' : ℝ)
        ≤ M * (b ^ 4 * m / 4) := by
      calc _ ≤ ∑ h ∈ H.filter (fun h => ¬ b ^ 4 * m / 4 ≤ (V h g g' : ℝ)), b ^ 4 * m / 4 :=
            sum_le_sum fun h hh => (not_le.1 (mem_filter.1 hh).2).le
        _ ≤ _ := by
            rw [sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hMdef]; exact_mod_cast card_le_card (filter_subset _ _)
    have h4 := mul_lt_mul_of_pos_right h1 hm0
    simp only [V] at h2 h3 ⊢
    linarith
  have s6 : ∑ h ∈ H, ∑ g ∈ H, ∑ g' ∈ H, (V h g g' : ℝ) ≤ m * M ^ 2 + b ^ 4 * m * M / 2 * M ^ 2 := by
    have e1 : ∑ h ∈ H, ∑ g ∈ H, ∑ g' ∈ H, (V h g g' : ℝ)
        = ∑ g ∈ H, ∑ g' ∈ H, ∑ h ∈ H, (V h g g' : ℝ) := by
      rw [sum_comm]; exact sum_congr rfl fun g _ => sum_comm
    rw [e1]
    have e2 : ∀ g ∈ H, ∑ g' ∈ H, ∑ h ∈ H, (V h g g' : ℝ) ≤ m * M + b ^ 4 * m * M / 2 * M := by
      intro g hg
      rw [← add_sum_erase H _ hg]
      refine add_le_add ?_ ?_
      · refine (sum_le_sum fun h _ => hV h g g).trans ?_
        rw [sum_const, nsmul_eq_mul, mul_comm]
      · refine (sum_le_sum fun g' hg' => (s5 g hg g' (mem_erase.1 hg').2 (mem_erase.1 hg').1.symm).le).trans ?_
        rw [sum_const, nsmul_eq_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hMdef]; exact_mod_cast card_le_card (erase_subset _ _)
    refine (sum_le_sum e2).trans ?_
    rw [sum_const, nsmul_eq_mul, ← hMdef]
    exact le_of_eq (by ring)
  have : 0 < m * M ^ 2 := by positivity
  have h1 : m * M ^ 2 * (b ^ 4 * M) ≤ m * M ^ 2 * 2 := by nlinarith [s4.trans s6]
  have := le_of_mul_le_mul_left h1 this
  linarith

/-- No nonzero translation carries three points of `Q` into `Q`. -/
def NoThreeTranslates (Q : Finset ℂ) : Prop :=
  ∀ τ : ℂ, τ ≠ 0 → (Q.filter fun x => x + τ ∈ Q).card ≤ 2

private theorem ar1 {B : ℝ} (hB : 0 < B) (m : ℝ) : 2 * m = 8 / B * (B * m / 4) := by
  field_simp; ring

private theorem ar2 {b c : ℝ} (hb : 0 < b) (hc0 : 0 ≤ c) (hc : c ≤ 9 / b ^ 4) :
    c ^ 2 * 2 ≤ 162 / b ^ 8 := by
  calc _ ≤ (9 / b ^ 4) ^ 2 * 2 := by gcongr
    _ = _ := by field_simp; norm_num

private theorem ar3 {b : ℝ} (hb : 0 < b) (M : ℝ) :
    9 / b ^ 4 * (b ^ 8 * M / 36) = b ^ 4 * M / 4 := by
  field_simp; ring

/-- Many maps with large domains give a rich circle. -/
theorem rotation_step (Q : Finset ℂ) (H : Finset (ℂ × ℂ)) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hT : NoThreeTranslates Q) (hH : ∀ g ∈ H, ‖g.1‖ = 1)
    (hdom : ∀ g ∈ H, b * Q.card ≤ (dom Q g).card) (hM : b * Q.card ≤ H.card)
    (hbig : 200 < b ^ 8 * Q.card) :
    ∃ e : ℂ, ∃ r : ℝ, 0 < r ∧ b ^ 10 * Q.card / 80 ≤ ((Q.filter fun p => dist p e = r).card : ℝ) := by
  have hQ : 0 < Q.card := by
    rcases Nat.eq_zero_or_pos Q.card with h | h
    · rw [h] at hbig; norm_num at hbig
    · exact h
  have hm0 : (0 : ℝ) < Q.card := by exact_mod_cast hQ
  have pw : ∀ i j : ℕ, i ≤ j → b ^ j * Q.card ≤ b ^ i * Q.card := fun i j hij =>
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hb.le hb1 hij) hm0.le
  have pn : ∀ (i k : ℕ) {c : ℝ}, 0 < c → 0 ≤ b ^ i * k / c := fun i k c hc => by positivity
  have pp : ∀ i : ℕ, 0 < b ^ i := fun i => pow_pos hb i
  have big : ∀ i ≤ 8, 200 < b ^ i * Q.card := fun i hi => hbig.trans_le (pw i 8 hi)
  have hM4 : b ^ 5 * Q.card ≤ b ^ 4 * H.card := by
    have := mul_le_mul_of_nonneg_left hM (show 0 ≤ b ^ 4 by positivity)
    linarith [show b ^ 4 * (b * Q.card) = b ^ 5 * Q.card by ring]
  obtain ⟨g, hg, g', hg', hne, hcount⟩ := exists_quotient Q H hb hH hdom
    (by linarith [big 5 (by norm_num)]) hQ
  set H' := H.filter fun h => b ^ 4 * Q.card / 4 ≤
      ((Q.filter fun q => (∃ x ∈ dom Q h, act g x = q) ∧ ∃ x ∈ dom Q h, act g' x = q).card : ℝ)
  have g0 : g.1 ≠ 0 := by intro h; have := hH g hg; rw [h, norm_zero] at this; norm_num at this
  have g0' : g'.1 ≠ 0 := by intro h; have := hH g' hg'; rw [h, norm_zero] at this; norm_num at this
  set α := g.1 / g'.1 with hα
  set β := (g.2 - g'.2) / g'.1 with hβ
  have hα0 : α ≠ 0 := div_ne_zero g0 g0'
  have rel : ∀ x x', act g x = act g' x' → x' = α * x + β := by
    intro x x' h
    unfold act at h
    rw [hα, hβ]; field_simp; linear_combination -h
  have hH'pos : 0 < H'.card := by
    have : (0 : ℝ) < H'.card := by linarith [big 5 (by norm_num)]
    exact_mod_cast this
  -- the quotient is not a translation
  have hα1 : α ≠ 1 := by
    intro h1
    obtain ⟨h, hh⟩ := card_pos.1 hH'pos
    have hc := (mem_filter.1 hh).2
    have hβ0 : β ≠ 0 := by
      intro h0
      have e1 : g.1 = g'.1 := by rw [hα, div_eq_one_iff_eq g0'] at h1; exact h1
      have e2 : g.2 = g'.2 := by
        rw [hβ, div_eq_zero_iff] at h0
        exact sub_eq_zero.1 (h0.resolve_right g0')
      exact hne (Prod.ext e1 e2)
    have h2 := hT β hβ0
    have h3 : (Q.filter fun q => (∃ x ∈ dom Q h, act g x = q) ∧ ∃ x ∈ dom Q h, act g' x = q).card
        ≤ (Q.filter fun x => x + β ∈ Q).card := by
      refine (card_le_card ?_).trans (card_image_le (f := act g))
      intro q hq
      obtain ⟨-, ⟨x, hx, e1⟩, x', hx', e2⟩ := mem_filter.1 hq
      refine mem_image.2 ⟨x, mem_filter.2 ⟨(mem_filter.1 hx).1, ?_⟩, e1⟩
      have := rel x x' (e1.trans e2.symm)
      rw [h1, one_mul] at this
      rw [← this]; exact (mem_filter.1 hx').1
    have h4 : ((Q.filter fun q => (∃ x ∈ dom Q h, act g x = q) ∧
        ∃ x ∈ dom Q h, act g' x = q).card : ℝ) ≤ 2 := by exact_mod_cast h3.trans h2
    linarith [big 4 (by norm_num)]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα1)
  obtain ⟨w, hwβ⟩ : ∃ w, β = (1 - α) * w := ⟨β / (1 - α), by field_simp⟩
  -- rotations about the images of the center
  let F : ℂ → Finset ℂ := fun e => Q.filter fun p => e + α * (p - e) ∈ Q
  have hF : ∀ h ∈ H', b ^ 4 * Q.card / 4 ≤ ((F (act h w)).card : ℝ) := by
    intro h hh
    refine (mem_filter.1 hh).2.trans ?_
    have hn := hH h (mem_filter.1 hh).1
    have : (Q.filter fun q => (∃ x ∈ dom Q h, act g x = q) ∧ ∃ x ∈ dom Q h, act g' x = q)
        ⊆ ((dom Q h).filter fun x => α * x + β ∈ dom Q h).image (act g) := by
      intro q hq
      obtain ⟨-, ⟨x, hx, e1⟩, x', hx', e2⟩ := mem_filter.1 hq
      refine mem_image.2 ⟨x, mem_filter.2 ⟨hx, ?_⟩, e1⟩
      rw [← rel x x' (e1.trans e2.symm)]; exact hx'
    have h2 := (card_le_card this).trans card_image_le
    have h3 : ((dom Q h).filter fun x => α * x + β ∈ dom Q h).card ≤ (F (act h w)).card := by
      rw [← card_image_of_injective _ (act_inj hn)]
      refine card_le_card fun p hp => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨(mem_filter.1 hx1).2, ?_⟩
      have := (mem_filter.1 hx2).2
      convert this using 1
      unfold act; rw [hwβ]; ring
    exact_mod_cast h2.trans h3
  have hFF : ∀ e e' : ℂ, e ≠ e' → (F e ∩ F e').card ≤ 2 := by
    intro e e' hee
    have hτ : (1 - α) * (e - e') ≠ 0 := mul_ne_zero h1α (sub_ne_zero.2 hee)
    refine le_trans ?_ (hT _ hτ)
    refine card_le_card_of_injOn (fun p => e' + α * (p - e')) ?_ ?_
    · intro p hp
      obtain ⟨h1, h2⟩ := mem_inter.1 (mem_coe.1 hp)
      refine mem_coe.2 (mem_filter.2 ⟨(mem_filter.1 h2).2, ?_⟩)
      convert (mem_filter.1 h1).2 using 1; ring
    · intro p _ q _ h
      have := mul_left_cancel₀ hα0 (add_left_cancel h)
      exact sub_left_injective this
  set E := H'.image fun h => act h w
  have hE : (E.card : ℝ) ≤ 9 / b ^ 4 := by
    by_contra hc
    push Not at hc
    have hb4 : 0 < b ^ 4 := pp 4
    have hb41 : b ^ 4 ≤ 1 := pow_le_one₀ hb.le hb1
    have c1 : (⌈8 / b ^ 4⌉₊ : ℝ) ≤ 9 / b ^ 4 := by
      have := Nat.ceil_lt_add_one (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hb4.le)
      have h1 : 1 ≤ 1 / b ^ 4 := by rw [le_div_iff₀ hb4]; linarith
      have : 9 / b ^ 4 = 8 / b ^ 4 + 1 / b ^ 4 := by ring
      linarith
    obtain ⟨E', hE', hcard⟩ := exists_subset_card_eq (s := E) (n := ⌈8 / b ^ 4⌉₊)
      (by exact_mod_cast c1.trans hc.le)
    have h1 := sum_card_le_biUnion E' F 2 fun i _ j _ hij => hFF i j hij
    have h2 : (E'.biUnion F).card ≤ Q.card := card_le_card (biUnion_subset.2 fun i _ => filter_subset _ _)
    have h3 : ∑ e ∈ E', ((F e).card : ℝ) ≤ Q.card + E'.card ^ 2 * 2 := by
      exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
    have h4 : (E'.card : ℝ) * (b ^ 4 * Q.card / 4) ≤ ∑ e ∈ E', ((F e).card : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun e he => ?_
      obtain ⟨h, hh, rfl⟩ := mem_image.1 (hE' he)
      exact hF h hh
    rw [hcard] at h3 h4
    have h5 : 2 * (Q.card : ℝ) ≤ ⌈8 / b ^ 4⌉₊ * (b ^ 4 * Q.card / 4) := by
      calc 2 * (Q.card : ℝ) = 8 / b ^ 4 * (b ^ 4 * Q.card / 4) := ar1 hb4 _
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (pn 4 _ (by norm_num))
    have h6 : (⌈8 / b ^ 4⌉₊ : ℝ) ^ 2 * 2 ≤ 162 / b ^ 8 :=
      ar2 hb (Nat.cast_nonneg _) c1
    have h7 : 162 / b ^ 8 < Q.card := by
      rw [div_lt_iff₀ (pp 8)]; linarith
    linarith
  obtain ⟨e, he, hec⟩ : ∃ e ∈ E, b ^ 8 * H.card / 36 ≤ ((H'.filter fun h => act h w = e).card : ℝ) := by
    by_contra hc
    push Not at hc
    have h1 : (H'.card : ℝ) = ∑ e ∈ E, ((H'.filter fun h => act h w = e).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_image (fun h => act h w) H'
    have hEne : E.Nonempty := (card_pos.1 hH'pos).image _
    have h2 := sum_lt_sum_of_nonempty hEne hc
    rw [sum_const, nsmul_eq_mul, ← h1] at h2
    have h3 : (E.card : ℝ) * (b ^ 8 * H.card / 36) ≤ 9 / b ^ 4 * (b ^ 8 * H.card / 36) :=
      mul_le_mul_of_nonneg_right hE (pn 8 _ (by norm_num))
    have h4 : 9 / b ^ 4 * (b ^ 8 * H.card / 36) = b ^ 4 * H.card / 4 := ar3 hb _
    linarith
  set H2 := H'.filter fun h => act h w = e
  have hH2 : ∀ h ∈ H2, h ∈ H ∧ act h w = e := fun h hh =>
    ⟨(mem_filter.1 (mem_filter.1 hh).1).1, (mem_filter.1 hh).2⟩
  -- one point has many images
  obtain ⟨x, hx, hxc⟩ : ∃ x ∈ Q.erase w, b ^ 9 * H.card / 80 ≤
      ((H2.filter fun h => act h x ∈ Q).card : ℝ) := by
    by_contra hc
    push Not at hc
    have h1 : ∑ x ∈ Q.erase w, ((H2.filter fun h => act h x ∈ Q).card : ℝ)
        = ∑ h ∈ H2, (((Q.erase w).filter fun x => act h x ∈ Q).card : ℝ) := by
      simp only [card_filter]; push_cast; rw [sum_comm]
    have h2 : (H2.card : ℝ) * (b * Q.card - 1) ≤
        ∑ h ∈ H2, (((Q.erase w).filter fun x => act h x ∈ Q).card : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun h hh => ?_
      have a1 := hdom h (hH2 h hh).1
      have a2 : ((Q.erase w).filter fun x => act h x ∈ Q) = (dom Q h).erase w := by
        ext x; simp only [mem_filter, mem_erase, dom]; tauto
      have a3 : ((dom Q h).card : ℝ) ≤ ((dom Q h).erase w).card + 1 := by
        have := pred_card_le_card_erase (s := dom Q h) (a := w)
        exact_mod_cast (by omega : (dom Q h).card ≤ ((dom Q h).erase w).card + 1)
      rw [a2]; linarith
    have h3 : ∑ x ∈ Q.erase w, ((H2.filter fun h => act h x ∈ Q).card : ℝ)
        ≤ Q.card * (b ^ 9 * H.card / 80) := by
      refine (sum_le_sum fun x hx => (hc x hx).le).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (pn 9 _ (by norm_num))
      exact_mod_cast card_le_card (erase_subset _ _)
    have big1 := big 1 (by norm_num)
    rw [pow_one] at big1
    have h4 : (b ^ 8 * H.card / 36) * (b * Q.card * (199 / 200)) ≤ H2.card * (b * Q.card - 1) := by
      exact mul_le_mul hec (by linarith) (by linarith) (Nat.cast_nonneg _)
    have hHpos : (0 : ℝ) < H.card := by linarith
    have h5 : 0 < b ^ 9 * H.card * Q.card := mul_pos (mul_pos (pp 9) hHpos) hm0
    nlinarith [h4, h2, h3, h1, h5]
  have hxw : x ≠ w := (mem_erase.1 hx).1
  refine ⟨e, dist x w, dist_pos.2 hxw, ?_⟩
  have h1 : (H2.filter fun h => act h x ∈ Q).card ≤ (Q.filter fun p => dist p e = dist x w).card := by
    refine card_le_card_of_injOn (fun h => act h x) ?_ ?_
    · intro h hh
      obtain ⟨hh, hq⟩ := mem_filter.1 (mem_coe.1 hh)
      refine mem_coe.2 (mem_filter.2 ⟨hq, ?_⟩)
      rw [← (hH2 h hh).2, act_dist (hH h (hH2 h hh).1)]
    · intro h hh h' hh' he
      have q1 := (hH2 h (mem_filter.1 (mem_coe.1 hh)).1).2
      have q2 := (hH2 h' (mem_filter.1 (mem_coe.1 hh')).1).2
      have q3 := q1.trans q2.symm
      unfold act at he q3
      dsimp only at he
      have q4 : (h.1 - h'.1) * (x - w) = 0 := by linear_combination he - q3
      have q5 := sub_eq_zero.1 ((mul_eq_zero.1 q4).resolve_right (sub_ne_zero.2 hxw))
      refine Prod.ext q5 ?_
      rw [q5] at he; exact add_left_cancel he
  have h2 : b ^ 9 * (b * Q.card) ≤ b ^ 9 * H.card := mul_le_mul_of_nonneg_left hM (pp 9).le
  have h3 : ((H2.filter fun h => act h x ∈ Q).card : ℝ) ≤
    (Q.filter fun p => dist p e = dist x w).card := by exact_mod_cast h1
  linarith [show b ^ 9 * (b * Q.card) = b ^ 10 * Q.card by ring]

end

end Erdos132RareDistances
