import Conjectures.Erdos132RareDistances.Chain

/-!
# The sparse anchor bound

A separated chain each of whose points has a companion at one common distance is small, provided
that no circle is rich.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

theorem cr_act {g : ℂ × ℂ} (hg : ‖g.1‖ = 1) (a b c : ℂ) :
    cr (act g a) (act g b) (act g c) = cr a b c := by
  have hn : g.1.re ^ 2 + g.1.im ^ 2 = 1 := by
    have h2 := Complex.sq_norm g.1
    rw [hg, Complex.normSq_apply] at h2; linarith
  unfold cr act
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  linear_combination ((b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)) * hn

/-- The direct isometry carrying `(x, y x)` to `(x', y x')`. -/
def carrier (y : ℂ → ℂ) (x x' : ℂ) : ℂ × ℂ :=
  ((y x' - x') / (y x - x), x' - (y x' - x') / (y x - x) * x)

private theorem density_pos {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≤ n) :
    0 < m ^ 2 / (10 ^ 9 * n ^ 2) ∧ m ^ 2 / (10 ^ 9 * n ^ 2) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  have := pow_le_pow_left₀ hm.le hmn 2
  nlinarith [sq_nonneg n]

private theorem energy_lower {m n w E : ℝ} (hm : 0 < m) (hn : 0 < n) (hE : 0 ≤ E)
    (h1 : m ^ 4 ≤ 4 * (2 * w * n * E)) (h2 : m * w ≤ 6 * 5000000 * n) :
    2 * (m ^ 2 / (10 ^ 9 * n ^ 2)) * m ^ 3 ≤ E := by
  have h3 : m ^ 5 ≤ 8 * n * (6 * 5000000 * n) * E := by
    calc m ^ 5 = m * m ^ 4 := by ring
      _ ≤ m * (4 * (2 * w * n * E)) := mul_le_mul_of_nonneg_left h1 hm.le
      _ = 8 * n * (m * w) * E := by ring
      _ ≤ _ := by gcongr
  rw [show 2 * (m ^ 2 / (10 ^ 9 * n ^ 2)) * m ^ 3 = 2 * m ^ 5 / (10 ^ 9 * n ^ 2) by ring,
    div_le_iff₀ (by positivity)]
  have : 0 ≤ n ^ 2 * E := by positivity
  nlinarith

private theorem final_rich {m n M : ℝ} (hn : 0 < n)
    (h : (m ^ 2 / (10 ^ 9 * n ^ 2)) ^ 10 * m / 80 ≤ M) :
    m ^ 21 ≤ 80 * (10 ^ 9) ^ 10 * n ^ 20 * M := by
  have h3 : (m ^ 2 / (10 ^ 9 * n ^ 2)) ^ 10 * m / 80 = m ^ 21 / (80 * (10 ^ 9) ^ 10 * n ^ 20) := by
    rw [div_pow, mul_pow]; ring
  rw [h3, div_le_iff₀ (by positivity)] at h
  linarith

private theorem final_sparse {m n : ℝ} (hn : 0 < n)
    (h : (m ^ 2 / (10 ^ 9 * n ^ 2)) ^ 8 * m ≤ 200) : m ^ 17 ≤ 200 * (10 ^ 9) ^ 8 * n ^ 16 := by
  have h3 : (m ^ 2 / (10 ^ 9 * n ^ 2)) ^ 8 * m = m ^ 17 / ((10 ^ 9) ^ 8 * n ^ 16) := by
    rw [div_pow, mul_pow]; ring
  rw [h3, div_le_iff₀ (by positivity)] at h
  linarith

theorem chain_bound (P Q : Finset ℂ) (hQP : Q ⊆ P) (hch : Chain Q) {s : ℝ} (hs : 0 < s)
    (hsep : ∀ x ∈ Q, ∀ z ∈ Q, x ≠ z → s / 10 ^ 6 ≤ dist x z) (y : ℂ → ℂ)
    (hy : ∀ x ∈ Q, y x ∈ P ∧ dist x (y x) = s) (hD : (distances P).card + 1 ≤ P.card) {Mc : ℝ}
    (hM : ∀ e : ℂ, ∀ r : ℝ, 0 < r → ((P.filter fun p => dist p e = r).card : ℝ) ≤ Mc) :
    (Q.card : ℝ) ^ 17 ≤ 200 * (10 ^ 9) ^ 8 * (P.card : ℝ) ^ 16 ∨
      (Q.card : ℝ) ^ 21 ≤ 80 * (10 ^ 9) ^ 10 * (P.card : ℝ) ^ 20 * Mc := by
  rcases Nat.eq_zero_or_pos Q.card with h0 | hm
  · left; rw [h0, Nat.cast_zero, zero_pow (by norm_num)]; positivity
  set m := Q.card with hmdef
  set n := P.card with hndef
  have hmn : m ≤ n := card_le_card hQP
  set D0 := insert (0 : ℝ) (distances P) with hD0
  have hD0c : D0.card ≤ n := (card_insert_le _ _).trans hD
  have inD0 : ∀ a ∈ P, ∀ b ∈ P, dist a b ∈ D0 := by
    intro a ha b hb
    by_cases h : a = b
    · rw [h, dist_self]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (dist_mem_distances ha hb h)
  set w := 6 * 5000000 * n / m with hw
  have hw1 : m * w ≤ 6 * 5000000 * n := Nat.mul_div_le _ _
  have hw2 : 6 * 5000000 * n < m * (w + 1) := Nat.lt_mul_div_succ _ hm
  let win : ℝ → Finset ℝ := fun ρ => D0.filter fun δ => |δ - ρ| ≤ s
  let G : Finset (ℂ × ℂ) := (Q ×ˢ Q).filter fun p => (win (dist p.1 p.2)).card ≤ w
  have hbad : ∀ x ∈ Q, 2 * (Q.filter fun z => ¬ (win (dist x z)).card ≤ w).card ≤ m := by
    intro x hx
    set B := Q.filter fun z => ¬ (win (dist x z)).card ≤ w
    set J := B.image fun z => ⌊dist x z / s⌋
    have h1 : B.card ≤ 5000000 * J.card := by
      refine card_le_mul_card_image B _ fun j _ => ?_
      refine (card_le_card fun z hz => ?_).trans (hch.card_annulus hs hsep hx (j * s))
      obtain ⟨hz, hj⟩ := mem_filter.1 hz
      obtain ⟨g1, g2⟩ := Int.floor_eq_iff.1 hj
      rw [le_div_iff₀ hs] at g1; rw [div_lt_iff₀ hs] at g2
      exact mem_filter.2 ⟨(mem_filter.1 hz).1, g1, by linarith⟩
    have h2 : J.card * (w + 1) ≤ 3 * n := by
      calc J.card * (w + 1) ≤ ∑ j ∈ J, (D0.filter fun δ => ⌊δ / s⌋ - 1 ≤ j ∧ j ≤ ⌊δ / s⌋ + 1).card := by
            rw [← smul_eq_mul, ← sum_const]
            refine sum_le_sum fun j hj => ?_
            obtain ⟨z, hz, rfl⟩ := mem_image.1 hj
            have hz := (mem_filter.1 hz).2
            refine (Nat.succ_le_of_lt (not_le.1 hz)).trans (card_le_card fun δ hδ => ?_)
            obtain ⟨hδ, h3⟩ := mem_filter.1 hδ
            refine mem_filter.2 ⟨hδ, ?_⟩
            rw [abs_le] at h3
            have e1 : δ / s ≤ dist x z / s + 1 := by
              rw [← sub_le_iff_le_add', ← sub_div, div_le_one hs]; linarith
            have e2 : dist x z / s ≤ δ / s + 1 := by
              rw [← sub_le_iff_le_add', ← sub_div, div_le_one hs]; linarith
            have f1 := Int.floor_le_floor e1; have f2 := Int.floor_le_floor e2
            rw [Int.floor_add_one] at f1 f2
            constructor <;> omega
        _ = ∑ δ ∈ D0, (J.filter fun j => ⌊δ / s⌋ - 1 ≤ j ∧ j ≤ ⌊δ / s⌋ + 1).card := by
            simp only [card_filter]; rw [sum_comm]
        _ ≤ ∑ _δ ∈ D0, 3 := by
            refine sum_le_sum fun δ _ => ?_
            refine (card_le_card (t := Icc (⌊δ / s⌋ - 1) (⌊δ / s⌋ + 1)) fun j hj =>
              mem_Icc.2 (mem_filter.1 hj).2).trans ?_
            rw [Int.card_Icc]; omega
        _ ≤ 3 * n := by rw [sum_const, smul_eq_mul]; omega
    by_contra hc
    push Not at hc
    have h3 : m < 2 * 5000000 * J.card := by omega
    have h4 := Nat.mul_le_mul_right (w + 1) h3.le
    have h5 : 2 * 5000000 * J.card * (w + 1) = 2 * 5000000 * (J.card * (w + 1)) := by ring
    omega
  have hG : m ^ 2 ≤ 2 * G.card := by
    have h1 : G.card = ∑ x ∈ Q, (Q.filter fun z => (win (dist x z)).card ≤ w).card := by
      simp only [G, card_filter]; rw [sum_product]
    rw [h1, mul_sum, sq]
    nth_rw 1 [hmdef]
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    have h2 := hbad x hx
    have h3 := card_filter_add_card_filter_not (s := Q) (fun z => (win (dist x z)).card ≤ w)
    omega
  -- types
  let ty : ℂ × ℂ → ℝ × ℝ × Bool := fun p =>
    (dist p.1 p.2, dist (y p.1) p.2, decide (0 ≤ cr p.1 (y p.1) p.2))
  let T := G.image ty
  have hT : T.card ≤ 2 * w * n := by
    refine (card_le_mul_card_image_of_maps_to (f := fun t => t.1) (t := D0) ?_ (2 * w) ?_).trans
      (Nat.mul_le_mul_left _ hD0c)
    · intro t ht
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ht
      have := mem_product.1 (mem_filter.1 hp).1
      exact inD0 _ (hQP this.1) _ (hQP this.2)
    · intro ρ _
      rcases (T.filter fun t => t.1 = ρ).eq_empty_or_nonempty with he | ⟨t, ht⟩
      · rw [he]; simp
      have good : (win ρ).card ≤ w := by
        obtain ⟨ht', rfl⟩ := mem_filter.1 ht
        obtain ⟨p, hp, rfl⟩ := mem_image.1 ht'
        exact (mem_filter.1 hp).2
      have : (T.filter fun t => t.1 = ρ) ⊆ ({ρ} : Finset ℝ) ×ˢ (win ρ) ×ˢ (univ : Finset Bool) := by
        intro t ht
        obtain ⟨ht', rfl⟩ := mem_filter.1 ht
        obtain ⟨p, hp, rfl⟩ := mem_image.1 ht'
        have h1 := mem_product.1 (mem_filter.1 hp).1
        refine mem_product.2 ⟨mem_singleton_self _, mem_product.2 ⟨mem_filter.2
          ⟨inD0 _ (hy _ h1.1).1 _ (hQP h1.2), ?_⟩, mem_univ _⟩⟩
        have := abs_dist_sub_le (y p.1) p.1 p.2
        rw [dist_comm (y p.1) p.1, (hy _ h1.1).2] at this
        exact this
      have := card_le_card this
      rw [card_product, card_product, card_singleton, card_univ, Fintype.card_bool] at this
      omega
  set E := ∑ t ∈ T, (G.filter fun p => ty p = t).card ^ 2 with hE
  have hCS : G.card ^ 2 ≤ T.card * E := by
    have h1 : G.card = ∑ t ∈ T, (G.filter fun p => ty p = t).card := card_eq_sum_card_image ty G
    rw [h1]; exact sq_sum_le_card_mul_sum_sq
  have hynz : ∀ x ∈ Q, y x - x ≠ 0 := fun x hx h => by
    have := (hy x hx).2
    rw [dist_comm, Complex.dist_eq, h, norm_zero] at this; exact hs.ne this
  have cn : ∀ x ∈ Q, ∀ x' ∈ Q, ‖(carrier y x x').1‖ = 1 := by
    intro x hx x' hx'
    rw [carrier, norm_div, ← Complex.dist_eq, ← Complex.dist_eq, dist_comm, (hy x' hx').2, dist_comm,
      (hy x hx).2, div_self hs.ne']
  have c1 : ∀ x ∈ Q, ∀ x', act (carrier y x x') x = x' := by
    intro x _ x'; unfold act carrier; ring
  have c2 : ∀ x ∈ Q, ∀ x', act (carrier y x x') (y x) = y x' := by
    intro x hx x'
    have := hynz x hx
    unfold act carrier
    have e : (y x' - x') / (y x - x) * (y x - x) = y x' - x' := div_mul_cancel₀ _ this
    linear_combination e
  have hE2 : E ≤ ∑ p ∈ Q ×ˢ Q, (dom Q (carrier y p.1 p.2)).card := by
    have h1 : E = ((G ×ˢ G).filter fun q => ty q.1 = ty q.2).card := by
      rw [hE, card_eq_sum_card_fiberwise (f := fun q : (ℂ × ℂ) × (ℂ × ℂ) => ty q.1) (t := T)]
      · refine sum_congr rfl fun t _ => ?_
        rw [sq, ← card_product]
        congr 1; ext q; simp only [mem_product, mem_filter]
        constructor
        · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨⟨a, c⟩, b.trans d.symm⟩, b⟩
        · rintro ⟨⟨⟨a, c⟩, b⟩, d⟩; exact ⟨⟨a, d⟩, c, b.symm.trans d⟩
      · intro q hq
        exact mem_image_of_mem _ (mem_product.1 (mem_filter.1 hq).1).1
    rw [h1, ← card_sigma]
    have img : ∀ q ∈ (G ×ˢ G).filter fun q => ty q.1 = ty q.2,
        q.1.1 ∈ Q ∧ q.1.2 ∈ Q ∧ q.2.1 ∈ Q ∧ q.2.2 ∈ Q ∧ act (carrier y q.1.1 q.2.1) q.1.2 = q.2.2 := by
      rintro ⟨⟨x, z⟩, ⟨x', z'⟩⟩ hq
      obtain ⟨h2, h3⟩ := mem_filter.1 hq
      obtain ⟨h4, h5⟩ := mem_product.1 h2
      obtain ⟨hx, hz⟩ := mem_product.1 (mem_filter.1 h4).1
      obtain ⟨hx', hz'⟩ := mem_product.1 (mem_filter.1 h5).1
      refine ⟨hx, hz, hx', hz', ?_⟩
      simp only [ty, Prod.mk.injEq] at h3
      dsimp only at hx hz hx' hz' ⊢
      have i1 := cn x hx x' hx'
      have q1 := c1 x hx x'; have q2 := c2 x hx x'
      have hne : x' ≠ y x' := fun h => hynz x' hx' (sub_eq_zero.2 h.symm)
      refine eq_of_two_dist hne ?_ ?_ ?_
      · nth_rw 2 [← q1]; rw [act_dist i1, dist_comm, h3.1, dist_comm]
      · nth_rw 1 [← q2]; rw [act_dist i1, dist_comm, h3.2.1, dist_comm]
      · have e : cr x' (y x') (act (carrier y x x') z) = cr x (y x) z := by
          have := cr_act i1 x (y x) z; rwa [q1, q2] at this
        rw [e]
        have hpq := decide_eq_decide.1 h3.2.2
        by_cases h0 : 0 ≤ cr x (y x) z
        · exact mul_nonneg h0 (hpq.1 h0)
        · exact (mul_pos_of_neg_of_neg (not_le.1 h0) (not_le.1 fun h => h0 (hpq.2 h))).le
    refine card_le_card_of_injOn (fun q => (⟨(q.1.1, q.2.1), q.1.2⟩ : (_ : ℂ × ℂ) × ℂ)) ?_ ?_
    · intro q hq
      obtain ⟨a1, a2, a3, a4, a5⟩ := img q hq
      refine mem_coe.2 (mem_sigma.2 ⟨mem_product.2 ⟨a1, a3⟩, mem_filter.2 ⟨a2, ?_⟩⟩)
      dsimp only; rw [a5]; exact a4
    · intro q hq q' hq' he
      obtain ⟨-, -, -, -, a5⟩ := img q hq
      obtain ⟨-, -, -, -, b5⟩ := img q' hq'
      obtain ⟨⟨x, z⟩, ⟨x', z'⟩⟩ := q
      obtain ⟨⟨p, r⟩, ⟨p', r'⟩⟩ := q'
      simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at he a5 b5 ⊢
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      exact ⟨⟨rfl, rfl⟩, rfl, a5.symm.trans b5⟩
  -- pass to real numbers
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hm.trans_le hmn
  have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
  set b : ℝ := (m : ℝ) ^ 2 / (10 ^ 9 * n ^ 2) with hb
  obtain ⟨hb0, hb1⟩ : 0 < b ∧ b ≤ 1 := density_pos hmR hnR hmnR
  have hElow : 2 * b * m ^ 3 ≤ (E : ℝ) := by
    have h1 : (m : ℝ) ^ 4 ≤ 4 * (2 * w * n * E) := by
      have : m ^ 4 ≤ 4 * (2 * w * n * E) := by
        calc m ^ 4 = (m ^ 2) ^ 2 := by ring
          _ ≤ (2 * G.card) ^ 2 := Nat.pow_le_pow_left hG 2
          _ = 4 * G.card ^ 2 := by ring
          _ ≤ 4 * (2 * w * n * E) := Nat.mul_le_mul_left _ (hCS.trans (Nat.mul_le_mul_right _ hT))
      exact_mod_cast this
    have h2 : (m : ℝ) * w ≤ 6 * 5000000 * n := by exact_mod_cast hw1
    exact energy_lower hmR hnR (Nat.cast_nonneg _) h1 h2
  set H := ((Q ×ˢ Q).image fun p => carrier y p.1 p.2).filter fun g => b * m ≤ ((dom Q g).card : ℝ)
  have hHn : ∀ g ∈ H, ‖g.1‖ = 1 := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_filter.1 hg).1
    exact cn _ (mem_product.1 hp).1 _ (mem_product.1 hp).2
  have hHc : b * m ≤ (H.card : ℝ) := by
    set PP := (Q ×ˢ Q).filter fun p => b * m ≤ ((dom Q (carrier y p.1 p.2)).card : ℝ)
    have h1 : PP.card ≤ m * H.card := by
      refine card_le_mul_card_image_of_maps_to (f := fun p => carrier y p.1 p.2) ?_ m ?_
      · intro p hp
        obtain ⟨hp, h⟩ := mem_filter.1 hp
        exact mem_filter.2 ⟨mem_image_of_mem _ hp, h⟩
      · intro g _
        refine card_le_card_of_injOn (fun p => p.1) ?_ ?_
        · intro p hp; exact (mem_product.1 (mem_filter.1 (mem_filter.1 hp).1).1).1
        · intro p hp q hq he
          obtain ⟨hp, e1⟩ := mem_filter.1 hp; obtain ⟨hq, e2⟩ := mem_filter.1 hq
          have hp := (mem_product.1 (mem_filter.1 hp).1).1
          have hq := (mem_product.1 (mem_filter.1 hq).1).1
          refine Prod.ext he ?_
          rw [← c1 _ hp p.2, ← c1 _ hq q.2, e1, e2]; exact congrArg _ he
    have h2 : (∑ p ∈ Q ×ˢ Q, ((dom Q (carrier y p.1 p.2)).card : ℝ)) ≤ PP.card * m + m ^ 2 * (b * m) := by
      rw [← sum_filter_add_sum_filter_not _ (fun p => b * m ≤ ((dom Q (carrier y p.1 p.2)).card : ℝ))]
      refine add_le_add ?_ ?_
      · rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun p _ => ?_
        exact_mod_cast card_le_card (filter_subset _ _)
      · refine (sum_le_sum fun p hp => (not_le.1 (mem_filter.1 hp).2).le).trans ?_
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (mul_pos hb0 hmR).le
        have := card_le_card (filter_subset (fun p => ¬ b * m ≤ ((dom Q (carrier y p.1 p.2)).card : ℝ)) (Q ×ˢ Q))
        rw [card_product, ← sq] at this
        exact_mod_cast this
    have h3 : (E : ℝ) ≤ ∑ p ∈ Q ×ˢ Q, ((dom Q (carrier y p.1 p.2)).card : ℝ) := by exact_mod_cast hE2
    have h4 : (PP.card : ℝ) ≤ m * H.card := by exact_mod_cast h1
    have h5 : (PP.card : ℝ) * m ≤ m * H.card * m := mul_le_mul_of_nonneg_right h4 hmR.le
    have h6 : (m : ℝ) ^ 2 * (b * m) ≤ m ^ 2 * H.card := by
      have e1 : 2 * b * (m : ℝ) ^ 3 = 2 * (m ^ 2 * (b * m)) := by ring
      have e2 : (m : ℝ) * H.card * m = m ^ 2 * H.card := by ring
      linarith
    exact le_of_mul_le_mul_left h6 (pow_pos hmR 2)
  by_cases hbig : 200 < b ^ 8 * m
  · right
    obtain ⟨e, r, hr, h⟩ := rotation_step Q H hb0 hb1 hch.exposed.noThree hHn
      (fun g hg => (mem_filter.1 hg).2) hHc hbig
    have h1 : ((Q.filter fun p => dist p e = r).card : ℝ) ≤ Mc := by
      refine le_trans ?_ (hM e r hr)
      exact_mod_cast card_le_card (filter_subset_filter _ hQP)
    exact final_rich hnR (h.trans h1)
  · left
    exact final_sparse hnR (not_lt.1 hbig)

end

end Erdos132RareDistances
