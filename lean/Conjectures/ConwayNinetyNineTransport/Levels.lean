import Conjectures.ConwayNinetyNineTransport.Basic

/-!
# Edge transport in a Conway 99-graph: degree levels

Reduction of a nontrivial union of transport classes to one exceptional degree pattern.
-/

namespace ConwayNinetyNineTransport

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- All the degree relations in one triangle. -/
theorem tri_all (h : G.IsSRGWith 99 14 1 2) (T : Transp G H) {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    deg H x - ind H x y - ind H x z = deg H y - ind H x y - ind H y z ∧
    deg H x - ind H x y - ind H x z = deg H z - ind H x z - ind H y z := by
  refine ⟨tri_eq h T hxy hxz hyz, ?_⟩
  have := tri_eq h T hxz hxy hyz.symm
  rw [ind_comm z y] at this
  linarith

theorem level_adj (h : G.IsSRGWith 99 14 1 2) (T : Transp G H) {x y : V} (hxy : G.Adj x y) :
    deg H x ≤ deg H y + 1 := by
  obtain ⟨h1, h2⟩ := mate_spec h hxy
  have := (tri_all h T hxy h1 h2).1
  have a1 := ind_cases (H := H) x (mate G x y)
  have a2 := ind_cases (H := H) y (mate G x y)
  omega

theorem level_two (h : G.IsSRGWith 99 14 1 2) (T : Transp G H) (x y : V) :
    deg H x ≤ deg H y + 2 := by
  by_cases e : x = y
  · subst e; omega
  by_cases hxy : G.Adj x y
  · have := level_adj h T hxy; omega
  · obtain ⟨z, w, -, hz⟩ := pair_exists h e hxy
    have hz0 := (hz z).2 (Or.inl rfl)
    have h1 := level_adj h T hz0.1
    have h2 := level_adj h T hz0.2.symm
    omega

omit [DecidableEq V] in
theorem deg_nonneg (x : V) : 0 ≤ deg H x := by rw [deg_eq]; positivity

omit [DecidableEq V] in
theorem deg_le (h : G.IsSRGWith 99 14 1 2) (T : Transp G H) (x : V) : deg H x ≤ 14 := by
  have := deg_nonneg (H := G \ H) x
  rw [T.deg_compl h] at this
  omega

omit [Fintype V] [DecidableEq V] in
theorem ind_mul (T : Transp G H) (x y : V) : ind G x y * ind H x y = ind H x y := by
  by_cases e : H.Adj x y
  · rw [ind_pos e, ind_pos (T.le e)]; rfl
  · rw [ind_neg e, mul_zero]

theorem higher_le (h : G.IsSRGWith 99 14 1 2) (T : Transp G H) (x : V) :
    ∑ y, ind G x y * (if deg H x < deg H y then 1 else 0) ≤ 14 - deg H x := by
  have := sum_le_of_pair h x (fun y => if deg H x < deg H y then 1 else 0)
    (fun y => 1 - ind H x y) (by
      intro y z hxy hxz hyz
      have t := tri_all h T hxy hxz hyz
      have a1 := ind_cases (H := H) x y
      have a2 := ind_cases (H := H) x z
      have a3 := ind_cases (H := H) y z
      split_ifs <;> omega)
  refine this.trans (le_of_eq ?_)
  simp_rw [mul_sub, mul_one, ind_mul T]
  rw [Finset.sum_sub_distrib, ← deg, ← deg, deg_G h]

theorem lower_le (h : G.IsSRGWith 99 14 1 2) (T : Transp G H) (x : V) :
    ∑ y, ind G x y * (if deg H y < deg H x then 1 else 0) ≤ deg H x := by
  have := higher_le h T.compl x
  simp only [T.deg_compl h, sub_lt_sub_iff_left] at this
  linarith

theorem sum_two_paths (h : G.IsSRGWith 99 14 1 2) {x z : V} (hne : x ≠ z)
    (hxz : ¬ G.Adj x z) : ∑ y, ind G x y * ind G y z = 2 := by
  have := congrFun (congrFun (adj_sq (R := ℤ) h) x) z
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.one_apply_ne hne] at this
  simpa [adj, allOne, ind_neg hxz] using this

omit [DecidableEq V] in
theorem sum_ind_nonneg {F K : V → ℤ} (hF : ∀ y, 0 ≤ F y) (hK : ∀ y, 0 ≤ K y) :
    0 ≤ ∑ y, F y * K y := Finset.sum_nonneg fun y _ => mul_nonneg (hF y) (hK y)

/-- Three levels force the single exceptional pattern. -/
theorem three_levels (h : G.IsSRGWith 99 14 1 2) (T : Transp G H) (m : ℤ) (hm : m ≤ 6)
    (hlo : ∀ x, m ≤ deg H x) (hhi : ∀ x, deg H x ≤ m + 2) (x y₀ : V) (hx : deg H x = m)
    (hy₀ : deg H y₀ = m + 2) :
    deg H x = 0 ∧ (∀ p, G.Adj x p → deg H p = 1) ∧
      ∀ v, v ≠ x → ¬ G.Adj x v → deg H v = 2 := by
  have hm0 : 0 ≤ m := hx ▸ deg_nonneg x
  set v : V → ℤ := fun y => if deg H y = m + 2 then 1 else 0 with hv
  set n := ∑ y, v y with hn
  have v01 : ∀ y, v y = 0 ∨ v y = 1 := fun y => by simp only [hv]; split_ifs <;> simp
  have npos : 0 < n := by
    have : v y₀ ≤ n := Finset.single_le_sum (f := v)
      (fun y _ => by rcases v01 y with e | e <;> omega) (Finset.mem_univ y₀)
    have e : v y₀ = 1 := by simp [hv, hy₀]
    omega
  set c : V → ℤ := fun y => ∑ z, ind G y z * v z with hc
  -- the number of minimum points
  set lowS := univ.filter fun y => deg H y = m with hlow
  set k := ∑ y, ind G x y * (if m < deg H y then 1 else 0) with hk
  have hk14 : k ≤ 14 - m := by have := higher_le h T x; rw [hx] at this; exact this
  have ha : m + 1 ≤ (lowS.card : ℤ) := by
    have e1 : (lowS.card : ℤ) = ∑ y, if deg H y = m then (1 : ℤ) else 0 := by
      rw [hlow, Finset.card_filter]; push_cast; rfl
    have e2 : ∑ y, (ind G x y * (1 - if m < deg H y then 1 else 0) + if y = x then 1 else 0) ≤
        ∑ y, if deg H y = m then (1 : ℤ) else 0 := by
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases e : y = x
      · subst e; simp [hx]
      · have := hlo y
        rcases ind_cases (H := G) x y with e3 | e3 <;> rw [e3] <;> split_ifs <;> omega
    rw [Finset.sum_add_distrib] at e2
    simp_rw [mul_sub, mul_one] at e2
    rw [Finset.sum_sub_distrib, ← deg, deg_G h, ← hk] at e2
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e2
    omega
  -- two-step paths from `x` to the maximum points
  have h2n : 2 * n = ∑ y, ind G x y * c y := by
    simp_rw [hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases e : deg H z = m + 2
    · have hne : x ≠ z := by rintro rfl; omega
      have hna : ¬ G.Adj x z := fun e' => by have := level_adj h T e'.symm; omega
      have := sum_two_paths h hne hna
      rw [← this, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by ring
    · have : v z = 0 := by simp [hv, e]
      simp [this]
  have hcy : ∀ y, ind G x y * c y ≤
      (12 - m) * (ind G x y * (if m < deg H y then 1 else 0)) + ind H x y := by
    intro y
    by_cases hxy : G.Adj x y
    · rw [ind_pos hxy, one_mul, one_mul]
      by_cases hd : m < deg H y
      · have hd' : deg H y = m + 1 := by have := level_adj h T hxy.symm; omega
        simp only [hd, ite_true, mul_one]
        have key := sum_le_of_pair h y v
          (fun z => 1 - ind H y z - (1 - ind H x y) * (if z = x then 1 else 0)) (by
            intro z z' h1 h2 h3
            have t := tri_all h T h1 h2 h3
            have a1 := ind_cases (H := H) y z
            have a2 := ind_cases (H := H) y z'
            have a3 := ind_cases (H := H) z z'
            by_cases e1 : z = x
            · subst e1
              have hz' : v z' = 0 := by
                have := level_adj h T h3.symm
                simp only [hv]; rw [ite_eq_right_iff]; intro; omega
              have hz : v z = 0 := by simp only [hv]; rw [ite_eq_right_iff]; intro; omega
              simp only [hz, hz', ite_true, h3.ne', ite_false, ind_comm z y]
              omega
            · by_cases e2 : z' = x
              · subst e2
                have hz' : v z = 0 := by
                  have := level_adj h T h3
                  simp only [hv]; rw [ite_eq_right_iff]; intro; omega
                have hz : v z' = 0 := by simp only [hv]; rw [ite_eq_right_iff]; intro; omega
                simp only [hz, hz', ite_true, e1, ite_false, ind_comm z' y]
                omega
              · simp only [e1, e2, ite_false, hv]
                split_ifs <;> omega)
        refine key.trans (le_of_eq ?_)
        have e : ∀ z, ind G y z * (1 - ind H y z - (1 - ind H x y) * (if z = x then 1 else 0)) =
            ind G y z - ind H y z - (if z = x then (1 - ind H x y) else 0) := by
          intro z
          by_cases e1 : z = x
          · subst e1
            simp only [ite_true, ind_pos hxy.symm]; ring
          · simp only [e1, ite_false, mul_zero, sub_zero, mul_sub, mul_one, ind_mul T]
        simp_rw [e]
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← deg, ← deg, deg_G h, hd']
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      · have hc0 : c y = 0 := by
          refine Finset.sum_eq_zero fun z _ => ?_
          by_cases e : G.Adj y z
          · have : v z = 0 := by
              have := level_adj h T e.symm
              simp only [hv]; rw [ite_eq_right_iff]; intro; omega
            rw [this, mul_zero]
          · rw [ind_neg e, zero_mul]
        have := ind_cases (H := H) x y
        rw [hc0]; simp only [hd, ite_false]; omega
    · have := ind_cases (H := H) x y
      rw [ind_neg hxy]; simp only [zero_mul, mul_zero]; omega
  have h2k : 2 * n ≤ (12 - m) * k + m := by
    rw [h2n]
    refine (Finset.sum_le_sum fun y _ => hcy y).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hk, ← deg, hx]
  -- Cauchy-Schwarz
  have hq : (12 - m) * n ≤ qA G v := by
    rw [hn, Finset.mul_sum, qA]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases e : deg H y = m + 2
    · have hvy : v y = 1 := by simp [hv, e]
      rw [hvy, one_mul, mul_one]
      have := lower_le h T y
      have e3 : ∑ z, ind G y z * v z = ∑ z, (ind G y z - ind G y z *
          (if deg H z < deg H y then 1 else 0)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        have := hhi z
        simp only [hv]
        split_ifs <;> omega
      rw [e3, Finset.sum_sub_distrib, ← deg, deg_G h]
      omega
    · have : v y = 0 := by simp [hv, e]
      simp [this]
  have hcs := cs_bound h v lowSᶜ (by
    intro y hy
    have hy' : deg H y = m := by simpa [hlow] using hy
    have h1 : v y = 0 := by simp only [hv]; rw [ite_eq_right_iff]; intro; omega
    rw [h1, mul_zero, sub_zero]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases e : G.Adj y z
    · have : v z = 0 := by
        have := level_adj h T e.symm
        simp only [hv]; rw [ite_eq_right_iff]; intro; omega
      rw [this, mul_zero]
    · rw [ind_neg e, zero_mul])
  have hns := norm_sq h v
  have hsq : ∑ y, v y ^ 2 = n :=
    Finset.sum_congr rfl fun y _ => by rcases v01 y with e | e <;> rw [e] <;> rfl
  rw [hsq, ← hn] at hcs hns
  have hX : 0 ≤ 21 * n - 7 * qA G v + 2 * n ^ 2 := by
    rw [← hns]; exact Finset.sum_nonneg fun y _ => sq_nonneg _
  have hcard : ((lowSᶜ).card : ℤ) ≤ 98 - m := by
    have := Finset.card_add_card_compl lowS
    rw [card_V h] at this
    omega
  have h3 : 121 * n ^ 2 ≤ (98 - m) * ((7 * m - 63) * n + 2 * n ^ 2) :=
    hcs.trans ((mul_le_mul_of_nonneg_right hcard hX).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by omega)))
  have h4 : 121 * n ≤ (98 - m) * (7 * m - 63 + 2 * n) := by
    refine le_of_mul_le_mul_right ?_ npos
    calc 121 * n * n = 121 * n ^ 2 := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  have h5 : (12 - m) * k ≤ (12 - m) * (14 - m) := mul_le_mul_of_nonneg_left hk14 (by omega)
  have hm00 : m = 0 := by
    interval_cases m <;> omega
  subst hm00
  have hkeq : k = 14 := by omega
  have hn83 : 83 ≤ n := by omega
  have hnb : ∀ p, G.Adj x p → deg H p = 1 := by
    have e0 : ∑ y, ind G x y * (1 - if 0 < deg H y then 1 else 0) = 0 := by
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, ← deg, deg_G h, ← hk, hkeq]; rfl
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by
      rcases ind_cases (H := G) x y with e | e <;> rw [e] <;> split_ifs <;> omega)] at e0
    intro p hp
    have e1 := e0 p (Finset.mem_univ p)
    rw [ind_pos hp] at e1
    have := level_adj h T hp.symm
    split_ifs at e1 <;> omega
  refine ⟨hx, hnb, ?_⟩
  -- the degree sum is 182
  set w : V → ℤ := fun y => 2 - ind G x y - (if y = x then 2 else 0) with hw
  have hwle : ∀ y, deg H y ≤ w y := by
    intro y
    by_cases e : y = x
    · subst e; simp only [hw, hx, ite_true, ind_self]; omega
    · by_cases e1 : G.Adj x y
      · simp only [hw, hnb y e1, ind_pos e1, e, ite_false]; omega
      · have := hhi y
        simp only [hw, ind_neg e1, e, ite_false]; omega
  have hwsum : ∑ y, w y = 182 := by
    simp only [hw]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← deg, deg_G h]
    simp [card_V h]
  have hge : 2 * n + 14 ≤ ∑ y, deg H y := by
    have : ∑ y, (2 * v y + ind G x y) ≤ ∑ y, deg H y := by
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases e1 : G.Adj x y
      · have := hnb y e1
        have hz : v y = 0 := by simp only [hv]; rw [ite_eq_right_iff]; intro; omega
        rw [hz, ind_pos e1, this]; norm_num
      · have := hlo y
        rw [ind_neg e1]; simp only [hv]; split_ifs <;> omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← deg, deg_G h] at this
    exact this
  have hle : ∑ y, deg H y ≤ 182 := hwsum ▸ Finset.sum_le_sum fun y _ => hwle y
  have hdiv := fourteen_dvd h T
  have heq : ∑ y, deg H y = ∑ y, w y := by rw [hwsum]; omega
  have := (Finset.sum_eq_sum_iff_of_le (fun y _ => hwle y)).1 heq
  intro y e1 e2
  rw [this y (Finset.mem_univ y)]
  simp [hw, e1, ind_neg e2]

/-! ### Two levels -/

/-- A lower vertex has at most one red neighbour across the cut. -/
theorem red_cross_unique (h : G.IsSRGWith 99 14 1 2) (T : Transp G H) (m : ℤ)
    (hl : ∀ x, deg H x = m ∨ deg H x = m + 1) {z y₀ y : V} (hz : deg H z = m)
    (hy₀ : deg H y₀ = m + 1) (hy : deg H y = m + 1) (r₀ : H.Adj z y₀) (r : H.Adj z y) :
    y = y₀ := by
  obtain ⟨hx1, hx2⟩ := mate_spec h (T.le r₀)
  set x := mate G z y₀
  have t := tri_all h T (T.le r₀) hx1 hx2
  have a2 := ind_cases (H := H) z x
  have a3 := ind_cases (H := H) y₀ x
  rw [ind_pos r₀] at t
  have b1 : ind H z x = 0 := by omega
  have b2 : ind H y₀ x = 1 := by omega
  have b3 : deg H x = m := by omega
  have hxy : x ≠ y := by rintro e; rw [e] at b3; omega
  by_cases ha : G.Adj x y
  · exact third_unique h hx1 (T.le r) ha (T.le r₀) hx2.symm
  exfalso
  obtain ⟨w, sq, hw⟩ := other_exists h hxy ha hx1.symm (T.le r).symm
  set L := lap (ZMod 2) H
  have hL : Loc G L := lap_loc T
  have two : ∀ a : ZMod 2, a + a = 0 := fun a => CharTwo.add_self_eq_zero a
  have hM : Loc G (L * L + L) := by
    intro p q hpq hna
    obtain ⟨s, t, hst, hs⟩ := pair_exists h hpq hna
    have h1 := (hs s).2 (Or.inl rfl)
    have h2 := (hs t).2 (Or.inr rfl)
    have sq' : IsSquare G p s q t := ⟨h1.1, h1.2.symm, h2.2, h2.1.symm, hpq, hst⟩
    rw [Matrix.add_apply, mul_nonedge hL hL hpq hna hst hs, hL p q hpq hna, add_zero]
    simp only [L, lap, h1.1.ne, h1.2.ne', h2.1.ne, h2.2.ne', ite_false]
    rw [T.ind_eq sq', T.ind_eq sq'.rot]
    rw [mul_comm, two]
  have hcomm : (L * L + L) * L = L * (L * L + L) := by noncomm_ring
  have e := congrFun (congrFun hcomm x) y
  rw [mul_nonedge hM hL hxy ha sq.yw hw, mul_nonedge hL hM hxy ha sq.yw hw] at e
  have l1 : L x z = 0 := by
    simp only [L, lap, hx1.ne', ite_false, ind_comm x z, b1]; simp
  have l2 : L w y = 0 := by
    have := T.ind_eq sq
    simp only [L, lap, sq.zw.ne', ite_false, ← this, ind_comm x z, b1]; simp
  have l3 : L z y = 1 := by
    simp only [L, lap, (T.le r).ne, ite_false, ind_pos r]; decide
  have m1 : (L * L + L) x z = 1 := by
    rw [Matrix.add_apply, mul_edge hL hL hx1.symm (z := y₀) (fun t =>
      ⟨fun ht => third_unique h hx1.symm ht.1 ht.2 hx2.symm (T.le r₀),
        by rintro rfl; exact ⟨hx2.symm, T.le r₀⟩⟩), l1]
    simp only [L, lap, hx2.ne', (T.le r₀).ne', ite_false, ind_comm x y₀, b2, ind_comm y₀ z,
      ind_pos r₀]
    simp
  have m2 : (L * L + L) w y = 0 := by
    obtain ⟨hs1, hs2⟩ := mate_spec h sq.zw.symm
    set s := mate G w y
    have t := tri_all h T sq.zw.symm hs1 hs2
    have hb : ind H w y = 0 := by rw [← T.ind_eq sq, ind_comm x z, b1]
    rw [Matrix.add_apply, mul_edge hL hL sq.zw.symm (z := s) (fun t =>
      ⟨fun ht => third_unique h sq.zw.symm ht.1 ht.2 hs1 hs2,
        by rintro rfl; exact ⟨hs1, hs2⟩⟩), l2]
    simp only [L, lap, hs1.ne, hs2.ne', ite_false, ind_comm s y]
    rcases ind_cases (H := H) w s with q1 | q1
    · rw [q1]; simp
    · rcases ind_cases (H := H) y s with q2 | q2
      · rw [q2]; simp
      · exfalso
        have := hl s
        omega
  rw [m1, l3, l2, l1, m2] at e
  simp at e

/-- The number of red neighbours across the cut at a lower vertex is the parity of its level. -/
theorem cross_eq (h : G.IsSRGWith 99 14 1 2) (T : Transp G H) (m : ℤ)
    (hl : ∀ x, deg H x = m ∨ deg H x = m + 1) {x : V} (hx : deg H x = m) :
    ∑ y, ind H x y * (if deg H y = m + 1 then 1 else 0) = m % 2 := by
  have h1 := even_of_mate h x (fun y => ind H x y * (if deg H y = m then 1 else 0)) (by
    intro y z hxy hxz hyz
    have t := tri_all h T hxy hxz hyz
    have a1 := ind_cases (H := H) x y
    have a2 := ind_cases (H := H) x z
    have a3 := ind_cases (H := H) y z
    have b1 := hl y
    have b2 := hl z
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rw [a1, a2] at t ⊢ <;>
      split_ifs <;> omega)
  simp_rw [← mul_assoc, ind_mul T] at h1
  have h2 : deg H x = ∑ y, ind H x y * (if deg H y = m then 1 else 0) +
      ∑ y, ind H x y * (if deg H y = m + 1 then 1 else 0) := by
    rw [← Finset.sum_add_distrib, deg]
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases hl y with e | e <;> simp [e]
  have h3 : ∑ y, ind H x y * (if deg H y = m + 1 then 1 else 0) =
      ((univ.filter fun y => H.Adj x y ∧ deg H y = m + 1).card : ℤ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases e1 : H.Adj x y <;> by_cases e2 : deg H y = m + 1 <;> simp [ind, e1, e2]
  have h4 : (univ.filter fun y => H.Adj x y ∧ deg H y = m + 1).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact red_cross_unique h T m hl hx hb.2 ha.2 hb.1 ha.1
  rw [h3] at h2 ⊢
  omega

theorem two_levels (h : G.IsSRGWith 99 14 1 2) (T : Transp G H) (m : ℤ) (hm0 : 0 ≤ m)
    (hm : m ≤ 6) (hl : ∀ x, deg H x = m ∨ deg H x = m + 1) (x₀ y₀ : V) (hx₀ : deg H x₀ = m)
    (hy₀ : deg H y₀ = m + 1) : False := by
  set u : V → ℤ := fun x => if deg H x = m then 1 else 0 with hu
  set u' : V → ℤ := fun x => if deg H x = m + 1 then 1 else 0 with hu'
  have huu : ∀ x, u x + u' x = 1 := fun x => by
    rcases hl x with e | e <;> simp [hu, hu', e]
  have u0 : ∀ x, 0 ≤ u x := fun x => by simp only [hu]; split_ifs <;> simp
  have u0' : ∀ x, 0 ≤ u' x := fun x => by simp only [hu']; split_ifs <;> simp
  set a := ∑ x, u x with ha
  set b := ∑ x, u' x with hb
  have hab : a + b = 99 := by
    rw [ha, hb, ← Finset.sum_add_distrib]; simp_rw [huu]; simp [card_V h]
  have ha1 : 1 ≤ a := by
    have := Finset.single_le_sum (f := u) (fun y _ => u0 y) (Finset.mem_univ x₀)
    have e : u x₀ = 1 := by simp [hu, hx₀]
    omega
  have hb1 : 1 ≤ b := by
    have := Finset.single_le_sum (f := u') (fun y _ => u0' y) (Finset.mem_univ y₀)
    have e : u' y₀ = 1 := by simp [hu', hy₀]
    omega
  set s := ∑ x, u x * ∑ y, ind G x y * u' y with hs
  have hq : qA G u = 14 * a - s := by
    rw [ha, hs, qA, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : ∑ y, ind G x y * u y + ∑ y, ind G x y * u' y = 14 := by
      rw [← Finset.sum_add_distrib]; simp_rw [← mul_add, huu, mul_one]; rw [← deg, deg_G h]
    linear_combination u x * this
  have hs1 : s ≤ (14 - m) * a := by
    rw [hs, ha, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rcases hl x with e | e
    · have h1 := higher_le h T x
      have : ∑ y, ind G x y * u' y = ∑ y, ind G x y * (if deg H x < deg H y then 1 else 0) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rcases hl y with e' | e' <;> simp [hu', e, e']
      rw [this]
      have : u x = 1 := by simp [hu, e]
      rw [this]; omega
    · have : u x = 0 := by simp [hu, e]
      simp [this]
  have hsw : ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      ∑ x, u x * ∑ y, ind K x y * u' y = ∑ y, u' y * ∑ x, ind K y x * u x := by
    intro K _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [ind_comm x y]; ring
  have hs2 : s ≤ (m + 1) * b := by
    rw [hs, hsw, hb, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rcases hl x with e | e
    · have : u' x = 0 := by simp [hu', e]
      simp [this]
    · have h1 := lower_le h T x
      have : ∑ y, ind G x y * u y = ∑ y, ind G x y * (if deg H y < deg H x then 1 else 0) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rcases hl y with e' | e' <;> simp [hu, e, e']
      rw [this]
      have : u' x = 1 := by simp [hu', e]
      rw [this]; omega
  have hs3 : s = (m % 2) * a + (1 - m % 2) * b := by
    have e1 : ∑ x, u x * ∑ y, ind H x y * u' y = (m % 2) * a := by
      rw [ha, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases hl x with e | e
      · rw [cross_eq h T m hl e]; ring
      · have : u x = 0 := by simp [hu, e]
        simp [this]
    have e2 : ∑ x, u x * ∑ y, ind (G \ H) x y * u' y = (1 - m % 2) * b := by
      rw [hsw, hb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases hl x with e | e
      · have : u' x = 0 := by simp [hu', e]
        simp [this]
      · have := cross_eq h T.compl (13 - m) (fun y => by
          rw [T.deg_compl h]; rcases hl y with e | e <;> omega) (x := x)
          (by rw [T.deg_compl h]; omega)
        have e3 : ∀ y, (if deg (G \ H) y = 13 - m + 1 then (1 : ℤ) else 0) = u y := by
          intro y
          rw [T.deg_compl h]
          simp only [hu]
          congr 1
          exact propext ⟨fun _ => by omega, fun _ => by omega⟩
        simp_rw [e3] at this
        rw [this, mul_comm]
        congr 1
        omega
    rw [← e1, ← e2, hs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [T.ind_compl]; ring
  have hcs := cs_bound h u univ (fun x hx => absurd (Finset.mem_univ x) hx)
  have hsq : ∑ y, u y ^ 2 = a :=
    Finset.sum_congr rfl fun y _ => by simp only [hu]; split_ifs <;> rfl
  rw [hsq, ← ha, hq, Finset.card_univ, card_V h] at hcs
  have h9 : a * b ≤ 9 * s := by
    have : b = 99 - a := by omega
    rw [this]; push_cast at hcs; nlinarith [hcs]
  have hdeg : ∑ x, deg H x = 99 * (m + 1) - a := by
    have : ∀ x, deg H x = (m + 1) - u x := fun x => by
      rcases hl x with e | e <;> simp [hu, e]
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← ha]
    simp [card_V h]
  have hd := fourteen_dvd h T
  rw [hdeg] at hd
  obtain hpar | hpar : m % 2 = 1 ∨ m % 2 = 0 := by omega
  · have hsa : s = a := by rw [hs3, hpar]; ring
    rw [hsa] at h9 hs2
    have hb9 : b ≤ 9 := by nlinarith
    nlinarith
  · have hsb : s = b := by rw [hs3, hpar]; ring
    rw [hsb] at h9 hs1
    have ha9 : a ≤ 9 := by nlinarith
    have ham : a = m + 1 := by omega
    rw [ham] at hs1 hab
    interval_cases m <;> omega

end ConwayNinetyNineTransport
