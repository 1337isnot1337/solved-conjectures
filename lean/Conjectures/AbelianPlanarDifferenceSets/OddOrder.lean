import Conjectures.AbelianPlanarDifferenceSets.OffAxis
import Mathlib.Data.Nat.Factorization.Induction

/-!
# The numerical multiplier group has odd order

If the numerical multiplier group has noncyclic Sylow 3-subgroup, then it has odd order. An
involution fixes a subplane whose order is the square root of the plane order, and the sizes of the
fixed subgroups on the three axes contradict this. It follows that the order of the difference set
is not a square, and that its prime factors are one modulo three if the order is.
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

universe u

section Involution
variable {G : Type u} [AddCommGroup G]

theorem eq_zero_of_two [Finite G] (hodd : ¬ 2 ∣ Nat.card G) {x : G} (h : 2 • x = 0) : x = 0 := by
  have h1 : addOrderOf x ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h
  have h2 : addOrderOf x ∣ Nat.card G := addOrderOf_dvd_natCard x
  have h3 := Nat.dvd_gcd h1 h2
  rw [(Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd, Nat.dvd_one] at h3
  exact AddMonoid.addOrderOf_eq_one_iff.1 h3

/-- A scalar involution preserving a planar difference set of order `q ≥ 2` fixes a subgroup of
order `v d` with `q = d ^ 2`. -/
theorem involution_square [Finite G] {D : Finset G} {q k : ℕ} (hq : 2 ≤ q)
    (hD : IsPlanarDifferenceSet D q) (hk : Inv D k) (h2 : ∀ x : G, k ^ 2 • x = x)
    (hne : ∃ x : G, k • x ≠ x) : ∃ d, q = d ^ 2 ∧ Nat.card (Fix G k) = v d := by
  have hodd : ¬ 2 ∣ Nat.card G := by rw [hD.card_group]; exact v_odd q
  have hkk : ∀ x : G, k • k • x = x := fun x => by rw [← mul_smul, ← sq, h2]
  let V : AddSubgroup G :=
    { carrier := {x | k • x = -x}
      zero_mem' := by simp
      add_mem' := by
        intro x y (hx : k • x = -x) (hy : k • y = -y)
        change k • (x + y) = -(x + y)
        rw [smul_add, hx, hy]; abel
      neg_mem' := by
        intro x (hx : k • x = -x)
        change k • -x = - -x
        rw [smul_neg, hx] }
  have hV : ∀ x, x ∈ V ↔ k • x = -x := fun x => Iff.rfl
  have hUV : ∀ x : G, k • x = x → k • x = -x → x = 0 := by
    intro x h3 h4
    apply eq_zero_of_two hodd
    rw [two_smul]
    nth_rw 1 [← h3]
    rw [h4]; abel
  -- the group is the product of the two eigenspaces
  have hprod : Nat.card G = Nat.card (Fix G k) * Nat.card V := by
    rw [← Nat.card_prod]
    symm
    refine Nat.card_congr (Equiv.ofBijective
      (fun p : Fix G k × V => (p.1 : G) + p.2) ⟨?_, ?_⟩)
    · rintro ⟨⟨a, ha⟩, b, hb⟩ ⟨⟨a', ha'⟩, b', hb'⟩ (h : a + b = a' + b')
      have h3 : a - a' = b' - b := by rw [sub_eq_sub_iff_add_eq_add, h]; abel
      have h4 : a - a' = 0 := hUV _ ((Fix G k).sub_mem ha ha') (by
        rw [h3]; exact V.sub_mem hb' hb)
      have h5 : a = a' := sub_eq_zero.1 h4
      subst h5
      have h6 : b = b' := add_left_cancel h
      subst h6
      rfl
    · intro x
      have hc : (Nat.card G).Coprime 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd).symm
      obtain ⟨y, rfl⟩ := (nsmulCoprime hc).surjective x
      refine ⟨⟨⟨y + k • y, ?_⟩, y - k • y, ?_⟩, ?_⟩
      · rw [mem_Fix, smul_add, hkk, add_comm]
      · rw [hV, smul_sub, hkk, neg_sub]
      · change y + k • y + (y - k • y) = 2 • y
        rw [two_smul]; abel
  -- moved points correspond to nonzero elements of the second eigenspace
  have hinv : ∀ x ∈ D, k • x ∈ D := hk
  have hmoved : #(D.filter (fun x => k • x ≠ x)) + 1 = Nat.card V := by
    have : Fintype G := Fintype.ofFinite G
    have hVc : Nat.card V = #(univ.filter (fun x : G => x ∈ V)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hVc, ← card_erase_add_one (show (0 : G) ∈ univ.filter (fun x : G => x ∈ V) from
      mem_filter.2 ⟨mem_univ _, V.zero_mem⟩)]
    congr 1
    refine card_bij (fun x _ => x - k • x) ?_ ?_ ?_
    · intro x hx
      refine mem_erase.2 ⟨fun e => (mem_filter.1 hx).2 (sub_eq_zero.1 e).symm,
        mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      rw [hV, smul_sub, hkk, neg_sub]
    · intro x hx y hy e
      have h3 := mem_filter.1 hx
      have h4 := mem_filter.1 hy
      exact (hD.diff.eq h3.1 (hk x h3.1) h4.1 (hk y h4.1) (fun e => h3.2 e.symm) e).1
    · intro x hx
      obtain ⟨h3, h4⟩ := mem_erase.1 hx
      have h5 : k • x = -x := (mem_filter.1 h4).2
      obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, -⟩ := hD.diff x h3
      dsimp only at ha hb hab
      have hne' : a ≠ b := fun e => h3 (by rw [← hab, e, sub_self])
      have h6 := hD.diff.eq ha hb (hk b hb) (hk a ha) hne' (by
        rw [← smul_sub, ← neg_sub a b, smul_neg, hab, h5, neg_neg])
      refine ⟨a, mem_filter.2 ⟨ha, fun e => hne' ?_⟩, ?_⟩
      · rw [h6.2, e]
      · rw [← h6.2, hab]
  have hU := (hD.diff.res (closed_Fix hD.diff hk)).card
  rw [card_res] at hU
  have hsplit := card_filter_add_card_filter_not (s := D) (fun x => k • x = x)
  change Nat.card (Fix G k) + #(D.filter (fun x => k • x = x)) =
    #(D.filter (fun x => k • x = x)) ^ 2 + 1 at hU
  rw [hD.card_eq] at hsplit
  have hmoved0 : 0 < #(D.filter (fun x => k • x ≠ x)) := by
    rw [Nat.pos_iff_ne_zero, Ne, card_eq_zero, filter_eq_empty_iff]
    intro hcon
    push Not at hcon
    obtain ⟨x, hx⟩ := hne
    apply hx
    by_cases h0 : x = 0
    · rw [h0, smul_zero]
    obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, -⟩ := hD.diff x h0
    dsimp only at ha hb hab
    rw [← hab, smul_sub, hcon ha, hcon hb]
  rw [hD.card_group, ← hmoved] at hprod
  set e := #(D.filter (fun x => k • x = x)) with he
  set r := #(D.filter (fun x => k • x ≠ x)) with hr
  have hfin : (r : ℤ) * (q - ((e : ℤ) - 1) ^ 2) = 0 := by
    have a1 : ((Nat.card (Fix G k) : ℕ) : ℤ) = e ^ 2 - e + 1 := by
      have : ((Nat.card (Fix G k) : ℕ) : ℤ) + e = e ^ 2 + 1 := by exact_mod_cast hU
      linarith
    have a2 : (q : ℤ) = e + r - 1 := by
      have : (e : ℤ) + r = q + 1 := by exact_mod_cast hsplit
      linarith
    have a3 : ((v q : ℕ) : ℤ) = (e ^ 2 - e + 1) * (r + 1) := by
      rw [hprod]; push_cast; rw [a1]
    unfold v at a3
    push_cast at a3
    rw [a2] at a3 ⊢
    linear_combination a3
  have hq2 : (q : ℤ) = ((e : ℤ) - 1) ^ 2 := by
    rcases mul_eq_zero.1 hfin with h3 | h3
    · exact absurd (by exact_mod_cast h3) hmoved0.ne'
    · linarith
  have he1 : 1 ≤ e := by
    by_contra hcon
    have h3 : e = 0 := by omega
    rw [h3] at hq2
    norm_num at hq2
    omega
  refine ⟨e - 1, ?_, ?_⟩
  · have : (q : ℤ) = ((e - 1 : ℕ) : ℤ) ^ 2 := by rw [hq2]; push_cast [he1]; ring
    exact_mod_cast this
  · obtain ⟨d, hd⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
    rw [hd] at hU ⊢
    unfold v
    rw [Nat.add_sub_cancel]
    nlinarith

end Involution

section Arithmetic

/-- The square of the ratio of `v d` to the square root of `v (d ^ 2)`. -/
noncomputable def ratio (d : ℕ) : ℝ := ((d : ℝ) ^ 2 + d + 1) / ((d : ℝ) ^ 2 - d + 1)

theorem ratio_den (d : ℕ) : (0 : ℝ) < (d : ℝ) ^ 2 - d + 1 := by nlinarith [sq_nonneg ((d : ℝ) - 1)]

theorem ratio_lt {x y : ℕ} (hx : 2 ≤ x) (hxy : x < y) : ratio y < ratio x := by
  have h1 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have h2 : (x : ℝ) < y := by exact_mod_cast hxy
  unfold ratio
  rw [div_lt_div_iff₀ (ratio_den y) (ratio_den x)]
  have h3 : 0 < ((y : ℝ) - x) * (x * y - 1) := mul_pos (by linarith) (by nlinarith)
  linarith

theorem one_lt_ratio {x : ℕ} (hx : 1 ≤ x) : 1 < ratio x := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  unfold ratio
  rw [lt_div_iff₀ (ratio_den x)]
  linarith

theorem ratio_le {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) : ratio y ≤ ratio x := by
  rcases hxy.eq_or_lt with h | h
  · rw [h]
  · exact (ratio_lt hx h).le

/-- The sizes of the fixed subgroups of an involution are contradictory. -/
theorem involution_arith {n d g g₀ : ℕ} {m f u h : Fin 3 → ℕ} (hnd : n = d ^ 2)
    (hg : g = 1 ∨ g = 3) (hg₀ : g₀ = 1 ∨ g₀ = 3) (hgg : g₀ ∣ g)
    (hm : ∀ i, v (m i) = g * f i) (hn : v n = g * (f 0 * f 1 * f 2))
    (hu : ∀ i, u i = g₀ * h i) (hd : v d = g₀ * (h 0 * h 1 * h 2))
    (hm2 : ∀ i, 2 ≤ m i ∧ m i < n)
    (hc : ∀ i, u i = v (m i) ∨ ∃ e, m i = e ^ 2 ∧ u i = v e) : False := by
  have hd2 : 2 ≤ d := by
    have := hm2 0
    by_contra hcon
    have : d ≤ 1 := by omega
    interval_cases d <;> omega
  have hvn : ((v n : ℕ) : ℝ) = (v d : ℕ) * ((d : ℝ) ^ 2 - d + 1) := by
    rw [hnd]; unfold v; push_cast; ring
  have hvd : ((v d : ℕ) : ℝ) = (d : ℝ) ^ 2 + d + 1 := by unfold v; push_cast; ring
  have hg0 : (0 : ℝ) < g := by rcases hg with h | h <;> rw [h] <;> norm_num
  have hpos : ∀ x, (0 : ℝ) < (v x : ℕ) := fun x => by exact_mod_cast v_pos x
  set r : Fin 3 → ℝ := fun i => (u i : ℝ) ^ 2 / (v (m i) : ℕ) with hr
  have hprod : r 0 * r 1 * r 2 * g ^ 2 = g₀ ^ 4 * ratio d := by
    have e1 : r 0 * r 1 * r 2 = ((u 0 : ℝ) * u 1 * u 2) ^ 2 /
        ((v (m 0) : ℕ) * (v (m 1) : ℕ) * (v (m 2) : ℕ)) := by
      simp only [hr]; field_simp
    have e2 : (u 0 : ℝ) * u 1 * u 2 = g₀ ^ 2 * (v d : ℕ) := by
      rw [hu, hu, hu, hd]; push_cast; ring
    have e3 : ((v (m 0) : ℕ) : ℝ) * (v (m 1) : ℕ) * (v (m 2) : ℕ) = g ^ 2 * (v n : ℕ) := by
      rw [hm, hm, hm, hn]; push_cast; ring
    have e4 : ratio d = (v d : ℕ) / ((d : ℝ) ^ 2 - d + 1) := by rw [hvd]; rfl
    have h1 := (ratio_den d).ne'
    have h2 := (hpos d).ne'
    rw [e1, e2, e3, hvn, e4]
    field_simp
  have hcase : ∀ i, (u i = v (m i) ∧ r i = (v (m i) : ℕ)) ∨
      ∃ e, 2 ≤ e ∧ e < d ∧ u i = v e ∧ r i = ratio e := by
    intro i
    rcases hc i with h1 | ⟨e, h1, h2⟩
    · left
      refine ⟨h1, ?_⟩
      have := (hpos (m i)).ne'
      simp only [hr]
      rw [h1]; field_simp
    · right
      have h3 := hm2 i
      rw [h1] at h3
      have h4 : e < d := by
        rw [hnd] at h3
        exact lt_of_pow_lt_pow_left₀ 2 (by omega) h3.2
      have h5 : 2 ≤ e := by
        by_contra hcon
        have : e ≤ 1 := by omega
        interval_cases e <;> omega
      refine ⟨e, h5, h4, h2, ?_⟩
      have e1 : ((v e : ℕ) : ℝ) = (e : ℝ) ^ 2 + e + 1 := by unfold v; push_cast; ring
      have e2 : ((v (m i) : ℕ) : ℝ) = (v e : ℕ) * ((e : ℝ) ^ 2 - e + 1) := by
        rw [h1]; unfold v; push_cast; ring
      have h6 := (ratio_den e).ne'
      have h7 := (hpos e).ne'
      simp only [hr]
      rw [h2, e2]
      unfold ratio
      rw [← e1]
      field_simp
  have hone := one_lt_ratio (show 1 ≤ d by omega)
  rcases hg₀ with h1 | h1
  · have hgt : ∀ i, ratio d < r i := by
      intro i
      rcases hcase i with ⟨-, h2⟩ | ⟨e, h2, h3, -, h4⟩
      · rw [h2]
        have h3 := v_strictMono.monotone (hm2 i).1
        have h4 : ratio 2 = 7 / 3 := by unfold ratio; norm_num
        have h5 : (7 : ℝ) ≤ (v (m i) : ℕ) := by exact_mod_cast h3
        have h6 := ratio_le le_rfl hd2
        linarith
      · rw [h4]; exact ratio_lt h2 h3
    have a0 := hgt 0
    have a1 := hgt 1
    have a2 := hgt 2
    have a3 : ratio d * 1 < r 0 * r 1 := mul_lt_mul'' a0 (hone.trans a1) (by linarith) (by norm_num)
    have a4 : ratio d * 1 * 1 < r 0 * r 1 * r 2 :=
      mul_lt_mul'' a3 (hone.trans a2) (by linarith) (by norm_num)
    have a5 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := by rcases hg with h | h <;> rw [h] <;> norm_num
    rw [h1] at hprod
    norm_num at hprod
    nlinarith
  · have h2 : g = 3 := by
      rcases hg with h | h
      · rw [h, h1] at hgg; omega
      · exact h
    have hmod : ∀ {x y : ℕ}, 2 ≤ x → v x = 3 * y → 4 ≤ x := by
      intro x y h3 h4
      have := three_dvd_v.1 (Dvd.intro _ h4.symm)
      omega
    have hd4 : 4 ≤ d := hmod hd2 (by rw [hd, h1])
    have h4 : ratio 4 = 21 / 13 := by unfold ratio; norm_num
    rw [h1, h2] at hprod
    have hprod' : r 0 * r 1 * r 2 = 9 * ratio d := by norm_num at hprod; linarith
    have hb := ratio_le (by norm_num) hd4
    have hcase' : ∀ i, 21 ≤ r i ∨ (1 < r i ∧ r i ≤ 21 / 13) := by
      intro i
      rcases hcase i with ⟨-, h3⟩ | ⟨e, h3, -, h5, h6⟩
      · left
        have h7 : 4 ≤ m i := hmod (hm2 i).1 (by rw [hm, h2])
        have h8 := v_strictMono.monotone h7
        rw [h3]; exact_mod_cast h8
      · right
        have h7 : 4 ≤ e := hmod h3 (by rw [← h5, hu, h1])
        rw [h6, ← h4]
        exact ⟨one_lt_ratio (by omega), ratio_le (by norm_num) h7⟩
    have hgt : ∀ i, 1 < r i := fun i => by
      rcases hcase' i with h | h
      · linarith
      · exact h.1
    have a0 := hgt 0
    have a1 := hgt 1
    have a2 := hgt 2
    have a01 : 1 < r 0 * r 1 := by nlinarith
    rcases hcase' 2 with b2 | b2
    · nlinarith
    rcases hcase' 1 with b1 | b1
    · have : 21 < r 0 * r 1 := by nlinarith
      nlinarith
    rcases hcase' 0 with b0 | b0
    · have : 21 < r 0 * r 1 := by nlinarith
      nlinarith
    have c1 : r 0 * r 1 ≤ 21 / 13 * (21 / 13) :=
      mul_le_mul b0.2 b1.2 (by linarith) (by norm_num)
    have c2 : r 0 * r 1 * r 2 ≤ 21 / 13 * (21 / 13) * (21 / 13) :=
      mul_le_mul c1 b2.2 (by linarith) (by norm_num)
    norm_num at c2
    linarith

end Arithmetic

section Main
variable {G : Type u} [AddCommGroup G]

theorem card_fix_restrict (A : AddSubgroup G) (k : ℕ) :
    Nat.card (Fix A k) = Nat.card (Fix G k ⊓ A : AddSubgroup G) :=
  Nat.card_congr
    { toFun := fun x => ⟨x.1.1, mem_Fix.2 (by
        simpa using congrArg Subtype.val (mem_Fix.1 x.2)), x.1.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.2⟩, Subtype.ext (by simpa using mem_Fix.1 x.2.1)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- No scalar involution preserves a planar difference set with two independent scalars of order
three. -/
theorem no_involution [Finite G] {D : Finset G} {n t k : ℕ} (hD : IsPlanarDifferenceSet D n)
    (hn2 : 2 ≤ n) (h : Pair 3 D n t) (hk : Inv D k) (h2 : ∀ x : G, k ^ 2 • x = x) :
    ∀ x : G, k • x = x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨d, hnd, hUd⟩ := involution_square hn2 hD hk h2 hcon
  have hodd : ¬ 2 ∣ Nat.card G := by rw [hD.card_group]; exact v_odd n
  obtain ⟨f, m, h1, h3, h4, -, -, h5⟩ := axes_orders hD h
  obtain ⟨e, e1, e2, -⟩ := lattice_card (Fix G k) (Fix G k ⊓ Fix G n)
    (fun i : Fin 3 => Fix G k ⊓ axis G n t i) (fun i => inf_le_inf_left _ (fix_le_axis hD h i))
    (fun _ => inf_le_left) (fun i j hij x hx => ⟨hx.1.1, axis_inf h hij ⟨hx.1.2, hx.2.2⟩⟩)
    (fun p hp => by
      obtain ⟨i, hi⟩ := h.primary hodd Nat.prime_three hp
      cases i with
      | none => exact ⟨0, fun x hx hx' => ⟨hx, fix_le_axis hD h 0 (hi x hx')⟩⟩
      | some i => exact ⟨i, fun x hx hx' => ⟨hx, hi x hx'⟩⟩)
  rw [Fin.prod_univ_three] at e2
  have hdvd : Nat.card (Fix G k ⊓ Fix G n : AddSubgroup G) ∣ Nat.gcd 3 (v n) := by
    rw [← card_fix_order hD]; exact AddSubgroup.card_dvd_of_le inf_le_right
  refine involution_arith hnd (gcd_three n)
    ((Nat.dvd_prime Nat.prime_three).1 (hdvd.trans (Nat.gcd_dvd_left _ _))) hdvd h3 h4 e1
    (hUd.symm.trans e2) (fun i => ⟨(h5 i).1, by have := h5 i; nlinarith⟩) fun i => ?_
  have hE := res_planar hD.diff (closed_axis hD.diff h i) (by have := (h5 i).1; omega) (h1 i)
  rw [← card_fix_restrict, ← h1 i]
  by_cases h6 : ∀ x : axis G n t i, k • x = x
  · left
    have : Fix (axis G n t i) k = ⊤ := eq_top_iff.2 fun x _ => h6 x
    rw [this, AddSubgroup.card_top]
  · right
    push Not at h6
    obtain ⟨d', a1, a2⟩ := involution_square (h5 i).1 hE (hk.res _)
      (fun x => Subtype.ext (by simpa using h2 (x : G))) h6
    exact ⟨d', a1, a2⟩

/-- A multiplier group containing two independent elements of order three has odd order. -/
theorem odd_card_multiplierGroup [Finite G] {D : Finset G} {n : ℕ} (hn2 : 2 ≤ n)
    (hD : IsPlanarDifferenceSet D n) (hR : Rank2 3 D) : Odd (Nat.card (multiplierGroup D)) := by
  have := units_finite (G := G)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hD', hinv, hall⟩ := exists_normal hD (by omega)
  obtain ⟨s, t, hp⟩ := hR.pair hall
  obtain ⟨t, hp⟩ := hp.with_order hD' hn2 hinv
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' 2 h2
  have h3 : w ^ 2 = 1 := by rw [← hw]; exact pow_orderOf_eq_one w
  have h4 : ∀ x : G,
      ((w : (ZMod (AddMonoid.exponent G))ˣ) : ZMod (AddMonoid.exponent G)).val ^ 2 • x = x := by
    intro x
    rw [sq, mul_smul, ← val_mul_smul, ← Units.val_mul, ← Subgroup.coe_mul, ← sq, h3]
    exact val_one_smul x
  have h5 := no_involution hD' hn2 hp (hall w w.2) h4
  have h6 : w = 1 := by
    apply Subtype.ext
    apply Units.ext
    have := exponent_neZero (G := G)
    have h7 := smul_eq_iff (G := G)
      (a := ((w : (ZMod (AddMonoid.exponent G))ˣ) : ZMod (AddMonoid.exponent G)).val) (b := 1) |>.1
      (fun x => by rw [h5, one_smul])
    rw [ZMod.natCast_zmod_val] at h7
    simpa using h7
  rw [h6, orderOf_one] at hw
  omega

/-- All numerical multipliers fix the points killed by three. -/
theorem multiplier_fix_common [Finite G] {D : Finset G} {n : ℕ} (hn2 : 2 ≤ n)
    (hD : IsPlanarDifferenceSet D n) (hR : Rank2 3 D) {w : (ZMod (AddMonoid.exponent G))ˣ}
    (hw : w ∈ multiplierGroup D) {x : G} (hx : 3 • x = 0) :
    (w : ZMod (AddMonoid.exponent G)).val • x = x := by
  have := units_finite (G := G)
  have hodd := odd_card_multiplierGroup hn2 hD hR
  obtain ⟨r, hr⟩ := hodd
  set k := (w : ZMod (AddMonoid.exponent G)).val with hk
  have hpow : ∀ i : ℕ, ∀ y : G, k ^ i • y =
      ((w ^ i : (ZMod (AddMonoid.exponent G))ˣ) : ZMod (AddMonoid.exponent G)).val • y := by
    intro i
    induction i with
    | zero => intro y; simpa using (val_one_smul y).symm
    | succ i ih => intro y; rw [pow_succ, mul_smul, ih, pow_succ, Units.val_mul, val_mul_smul]
  have h1 : w ^ (2 * r + 1) = 1 := by
    have h2 : (⟨w, hw⟩ : multiplierGroup D) ^ (2 * r + 1) = 1 := by
      rw [← hr]; exact pow_card_eq_one'
    simpa using congrArg Subtype.val h2
  have h2 : k ^ (2 * r + 1) • x = x := by rw [hpow, h1]; exact val_one_smul x
  have h4 : addOrderOf x ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero hx
  have h5 : ∀ a b : ℕ, a % 3 = b % 3 → a • x = b • x := fun a b hab =>
    nsmul_eq_nsmul_iff_modEq.2 (Nat.ModEq.of_dvd h4 hab)
  have h6 : (k % 3 = 0 ∨ k % 3 = 1) ∨ k % 3 = 2 := by omega
  rcases h6 with (h6 | h6) | h6
  · have h7 : k ^ (2 * r + 1) % 3 = 0 % 3 := by rw [Nat.pow_mod, h6, zero_pow (by omega)]
    rw [h5 _ _ h7, zero_smul] at h2
    rw [← h2, smul_zero]
  · rw [h5 k 1 h6, one_smul]
  · have h7 : k ^ (2 * r + 1) % 3 = 2 % 3 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (k ^ 2), Nat.pow_mod k, h6]
      norm_num
    rw [h5 _ _ h7] at h2
    rw [h5 k 2 h6, h2]

/-- If three divides the order of the point group, every prime factor of the order of the
difference set is one modulo three. -/
theorem prime_mod_three [Finite G] {D : Finset G} {n p : ℕ} (hn2 : 2 ≤ n)
    (hD : IsPlanarDifferenceSet D n) (hR : Rank2 3 D) (hn : n % 3 = 1) (hp : p.Prime)
    (hpn : p ∣ n) : p % 3 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hc, hmem⟩ := prime_mem_multiplierGroup hD hp hpn
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := G) 3
    (hD.card_group ▸ three_dvd_v.2 hn)
  have h1 := multiplier_fix_common hn2 hD hR hmem (x := x)
    (by rw [← hx]; exact addOrderOf_nsmul_eq_zero x)
  rw [ZMod.coe_unitOfCoprime, val_natCast_smul] at h1
  have h2 : p • x = 1 • x := by rw [h1, one_smul]
  have h3 := nsmul_eq_nsmul_iff_modEq.1 h2
  rw [hx] at h3
  exact h3

/-- The order is not a square. -/
theorem not_square [Finite G] {D : Finset G} {n : ℕ} (hn2 : 2 ≤ n)
    (hD : IsPlanarDifferenceSet D n) (hR : Rank2 3 D) : ¬ ∃ m, n = m ^ 2 := by
  rintro ⟨m, rfl⟩
  have hm2 : 2 ≤ m := by
    by_contra hcon
    have : m ≤ 1 := by omega
    interval_cases m <;> omega
  obtain ⟨g, hD', hinv, hall⟩ := exists_normal hD (by omega)
  obtain ⟨s, t, hp⟩ := hR.pair hall
  obtain ⟨t, hp⟩ := hp.with_order hD' hn2 hinv
  have key : ∀ q : ℕ, q ∣ m → Inv (D.image (fun x => x + g)) q := by
    intro q
    induction q using Nat.recOnMul with
    | zero => intro h; rw [zero_dvd_iff] at h; omega
    | one => intro _; exact Inv.one _
    | prime p hp =>
      intro h
      obtain ⟨hc, hmem⟩ := prime_mem_multiplierGroup hD hp (h.trans (dvd_pow_self m (by norm_num)))
      exact inv_of_val (hall _ hmem)
    | mul a b iha ihb =>
      intro h
      exact (iha ((Dvd.intro _ rfl).trans h)).mul (ihb ((Dvd.intro_left _ rfl).trans h))
  have h1 := no_involution hD' hn2 hp ((key m dvd_rfl).pow 3) (fun x => by
    rw [← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul]
    exact cube_smul hD' x)
  have h2 : v (m ^ 2) = v m * (m * (m - 1) + 1) := by
    obtain ⟨y, rfl⟩ : ∃ y, m = y + 1 := ⟨m - 1, by omega⟩
    unfold v; rw [Nat.add_sub_cancel]; ring
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_prime_and_dvd (n := m * (m - 1) + 1)
    (by
      have : 0 < m * (m - 1) := Nat.mul_pos (by omega) (by omega)
      omega)
  have : Fact p.Prime := ⟨hp1⟩
  have hpG : p ∣ Nat.card G := by rw [hD.card_group, h2]; exact hp2.mul_left _
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := G) p hpG
  have h3 : (m ^ 3 + 1) • x = 0 := by
    have h4 : m ^ 3 + 1 = (m + 1) * (m * (m - 1) + 1) := by
      obtain ⟨y, rfl⟩ : ∃ y, m = y + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    have h5 : (m * (m - 1) + 1) • x = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.1 (by rw [hx]; exact hp2)
    rw [h4, mul_smul, h5, smul_zero]
  rw [add_smul, h1, one_smul, ← two_smul ℕ] at h3
  have h5 := eq_zero_of_two (by rw [hD.card_group]; exact v_odd _) h3
  rw [h5, addOrderOf_zero] at hx
  exact hp1.one_lt.ne hx

end Main

end AbelianPlanarDifferenceSets
