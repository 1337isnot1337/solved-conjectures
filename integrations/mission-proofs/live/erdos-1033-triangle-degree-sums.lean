import Mathlib
import Definitions.Def_Prove2MeButterflyCut

open scoped Classical
open Prove2MeButterflyCut

/-!
# Proof of `Prove2MeButterflyCut.sharp_cut_bound`

We prove `4 * G.edgeFinset.card ≤ n ^ 2` by:
1. Graph incidence reduction to a normalized degree sum bound `≤ 1 / 2`.
2. Direct discharging for `c ≤ 0` and weighted discharging for `c > 0`, giving the scalar bound
   `Q_y(a, c, L) ≤ 1 / 2` with `L = 1 + s / c ≥ 1`.
3. Regime A (`L ≥ 38 / 25`): completing the square reduces the bound to a cubic `R(L) ≥ 0`
   whose discriminant is `4 * P(y) = 0`, factored explicitly over `ℝ`.
4. Regime B (`1 ≤ L ≤ 38 / 25`): affine reparametrization and a 15-box trivariate Bernstein
   certificate over exact scaled integers (`ℤ`) verified by kernel reduction.
-/

section GraphHelpers

private lemma sum_deg_eq {n : ℕ} (G : SimpleGraph (Fin n)) (hn : (0 : ℝ) < n) :
    (∑ x : Fin n, deg G x) / n = (2 * (G.edgeFinset.card : ℝ)) / (n : ℝ) ^ 2 := by
  have hdeg : ∀ x : Fin n, (Finset.univ.filter (G.Adj x)).card = G.degree x := by
    intro x
    rw [SimpleGraph.degree]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  have hsum : ∑ x : Fin n, (Finset.univ.filter (G.Adj x)).card = 2 * G.edgeFinset.card := by
    simp_rw [hdeg]
    convert G.sum_degrees_eq_twice_card_edges
  have hsumR : ∑ x : Fin n, deg G x = (2 * (G.edgeFinset.card : ℝ)) / n := by
    simp only [deg, ← Finset.sum_div]
    congr 1
    rw [← Nat.cast_sum, hsum]
    push_cast
    rfl
  rw [hsumR, div_div, sq]

private lemma double_count_adj {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    ∑ v ∈ S, ((T.filter (G.Adj v)).card : ℝ) = ∑ w ∈ T, ((S.filter (G.Adj w)).card : ℝ) := by
  have hnat : ∑ v ∈ S, (T.filter (G.Adj v)).card = ∑ w ∈ T, (S.filter (G.Adj w)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
    simp [G.adj_comm]
  exact_mod_cast hnat

private lemma weighted_double_count {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Finset (Fin n))
    (f : Fin n → Fin n → ℝ) :
    ∑ v ∈ S, ∑ w ∈ T.filter (G.Adj v), f v w = ∑ w ∈ T, ∑ v ∈ S.filter (G.Adj w), f v w := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  simp [G.adj_comm]

private noncomputable def dSub {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (x : Fin n) : ℝ :=
  ((S.filter (G.Adj x)).card : ℝ) / n

private lemma deg_eq_dSub_add {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :
    deg G x = dSub G A x + dSub G (Finset.univ \ A) x := by
  have hpart : Finset.univ.filter (G.Adj x) =
      A.filter (G.Adj x) ∪ (Finset.univ \ A).filter (G.Adj x) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint (A.filter (G.Adj x)) ((Finset.univ \ A).filter (G.Adj x)) := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hvA hvB
    exact hvB.1.2 hvA.1
  rw [deg, dSub, dSub, hpart, Finset.card_union_of_disjoint hdisj, Nat.cast_add, add_div]

private lemma dSub_le_card_div {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (x : Fin n) (hn : (0 : ℝ) < n) :
    dSub G S x ≤ (S.card : ℝ) / n := by
  rw [dSub]
  apply div_le_div_of_nonneg_right _ (le_of_lt hn)
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

private lemma sum_deg_A_eq_sum_dSub_B {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) :
    ∑ x ∈ A, deg G x = ∑ v ∈ Finset.univ \ A, dSub G A v := by
  have hA : ∀ x ∈ A, deg G x = dSub G (Finset.univ \ A) x := by
    intro x hx
    rw [deg_eq_dSub_add G A x]
    have h0 : A.filter (G.Adj x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y hy
      exact hi x hx y hy
    simp [dSub, h0]
  calc ∑ x ∈ A, deg G x
      = ∑ x ∈ A, (((Finset.univ \ A).filter (G.Adj x)).card : ℝ) / n :=
        Finset.sum_congr rfl fun x hx => by rw [hA x hx, dSub]
    _ = (∑ x ∈ A, (((Finset.univ \ A).filter (G.Adj x)).card : ℝ)) / n := by
        rw [← Finset.sum_div]
    _ = (∑ v ∈ Finset.univ \ A, ((A.filter (G.Adj v)).card : ℝ)) / n := by
        rw [double_count_adj G A (Finset.univ \ A)]
    _ = ∑ v ∈ Finset.univ \ A, dSub G A v := by
        rw [Finset.sum_div]; rfl

end GraphHelpers

section Discharging

private lemma case_c_nonpos {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hn : (0 : ℝ) < n)
    (hi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (D y : ℝ)
    (hD : D = (∑ x ∈ A, deg G x) / A.card)
    (hA_pos : (0 : ℝ) < A.card)
    (hcut : ∀ x ∉ A, ∀ z ∉ A, G.Adj x z → deg G x + deg G z ≤ y - D)
    (hc : (y - D) / 2 - (A.card : ℝ) / n ≤ 0) :
    (∑ x : Fin n, deg G x) / n ≤ 1 / 2 := by
  set B : Finset (Fin n) := Finset.univ \ A
  set a : ℝ := (A.card : ℝ) / n
  set k : ℝ := (B.card : ℝ) / n
  have hAB_disj : Disjoint A B := disjoint_sdiff_self_right
  have hAB_union : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hak : a + k = 1 := by
    have hcard : A.card + B.card = n := by
      rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, Finset.card_univ, Fintype.card_fin]
    rw [show a + k = ((A.card + B.card : ℕ) : ℝ) / n by push_cast; ring, hcard, div_self (ne_of_gt hn)]
  set m : Fin n → ℝ := fun v => a - dSub G A v
  have hm_nonneg : ∀ v, 0 ≤ m v := fun v => sub_nonneg.mpr (dSub_le_card_div G A v hn)
  have hdeg_m : ∀ v, deg G v - a = dSub G B v - m v := by
    intro v
    rw [deg_eq_dSub_add G A v]
    simp only [m]
    ring
  have hsumA : (∑ x ∈ A, deg G x) / n = a * D := by
    rw [hD]
    have hA0 : (A.card : ℝ) ≠ 0 := ne_of_gt hA_pos
    simp only [a]
    field_simp [hA0, ne_of_gt hn]
  have hM : (∑ v ∈ B, m v) / n = a * (k - D) := by
    have h1 : ∑ v ∈ B, m v = (B.card : ℝ) * a - ∑ v ∈ B, dSub G A v := by
      simp only [m, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [h1, ← sum_deg_A_eq_sum_dSub_B G A hi, sub_div, hsumA]
    simp only [k]
    ring
  set Bpos : Finset (Fin n) := B.filter (fun v => a < deg G v)
  set Blt : Finset (Fin n) := B.filter (fun v => deg G v < a)
  have hsum_B_le : ∑ v ∈ B, (deg G v - a) ≤ ∑ v ∈ Bpos, (deg G v - a) := by
    have hsplit : ∑ v ∈ B, (deg G v - a) =
        ∑ v ∈ Bpos, (deg G v - a) + ∑ v ∈ B.filter (fun v => ¬ a < deg G v), (deg G v - a) := by
      rw [← Finset.sum_filter_add_sum_filter_not B (fun v => a < deg G v)]
    rw [hsplit]
    have hneg : ∑ v ∈ B.filter (fun v => ¬ a < deg G v), (deg G v - a) ≤ 0 := by
      refine Finset.sum_nonpos fun v hv => ?_
      simp only [Finset.mem_filter] at hv
      linarith
    linarith
  have hBpos_le : ∑ v ∈ Bpos, (deg G v - a) ≤ ∑ v ∈ Bpos, dSub G B v := by
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hdeg_m v]
    linarith [hm_nonneg v]
  have hBpos_adj : ∀ v ∈ Bpos, B.filter (G.Adj v) = Blt.filter (G.Adj v) := by
    intro v hv
    simp only [Bpos, Finset.mem_filter] at hv
    ext w
    simp only [Blt, Finset.mem_filter]
    constructor
    · intro ⟨hwB, hadj⟩
      have hv_notA : v ∉ A := (Finset.mem_sdiff.mp hv.1).2
      have hw_notA : w ∉ A := (Finset.mem_sdiff.mp hwB).2
      have hsum_deg := hcut v hv_notA w hw_notA hadj
      exact ⟨⟨hwB, by linarith⟩, hadj⟩
    · intro ⟨⟨hwB, _⟩, hadj⟩
      exact ⟨hwB, hadj⟩
  have hBpos_to_Blt : ∑ v ∈ Bpos, dSub G B v ≤ ∑ w ∈ Blt, dSub G B w := by
    have h1 : ∑ v ∈ Bpos, dSub G B v = ∑ v ∈ Bpos, dSub G Blt v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [dSub, hBpos_adj v hv]
    rw [h1]
    simp only [dSub, ← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hn)
    rw [double_count_adj G Bpos Blt]
    refine Finset.sum_le_sum fun w _ => ?_
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have hBlt_le_m : ∑ w ∈ Blt, dSub G B w ≤ ∑ w ∈ B, m w := by
    have h1 : ∑ w ∈ Blt, dSub G B w ≤ ∑ w ∈ Blt, m w := by
      refine Finset.sum_le_sum fun w hw => ?_
      simp only [Blt, Finset.mem_filter] at hw
      have := hdeg_m w
      linarith
    have h2 : ∑ w ∈ Blt, m w ≤ ∑ w ∈ B, m w :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ => hm_nonneg w
    linarith
  have hB_total : (∑ v ∈ B, deg G v) / n ≤ a * k + a * (k - D) := by
    have hsub : ∑ v ∈ B, (deg G v - a) ≤ ∑ w ∈ B, m w :=
      le_trans hsum_B_le (le_trans hBpos_le (le_trans hBpos_to_Blt hBlt_le_m))
    have hsub' : (∑ v ∈ B, (deg G v - a)) / n ≤ (∑ w ∈ B, m w) / n :=
      div_le_div_of_nonneg_right hsub (le_of_lt hn)
    rw [hM, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div] at hsub'
    have hka : (B.card : ℝ) * a / n = a * k := by simp only [k]; ring
    rw [hka] at hsub'
    linarith
  have htotal : (∑ x : Fin n, deg G x) / n = (∑ x ∈ A, deg G x) / n + (∑ v ∈ B, deg G v) / n := by
    rw [← hAB_union, Finset.sum_union hAB_disj, add_div]
  rw [htotal, hsumA]
  have hk : k = 1 - a := by linarith
  have h2 : a * D + (a * k + a * (k - D)) = 1 / 2 - 2 * (a - 1 / 2) ^ 2 := by rw [hk]; ring
  linarith [hB_total, sq_nonneg (a - 1 / 2)]

private lemma discharging_ineq {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hn : (0 : ℝ) < n) {D y c s : ℝ}
    (hcut : ∀ x ∉ A, ∀ z ∉ A, G.Adj x z → deg G x + deg G z ≤ y - D)
    (hc : 0 < c)
    (v0 : Fin n) (hv0B : v0 ∈ Finset.univ \ A)
    (hz_le : ∀ v ∈ Finset.univ \ A, deg G v - ((y - D) / 2) ≤ s)
    (hs0 : 0 ≤ s)
    (hs_att : 0 < s → deg G v0 - ((y - D) / 2) = s)
    (hc_def : c = (y - D) / 2 - (A.card : ℝ) / n) :
    (∑ v ∈ Finset.univ \ A, (deg G v - (y - D) / 2)) / n ≤
      (s / (c + s)) * ((∑ v ∈ Finset.univ \ A, ((A.card : ℝ) / n - dSub G A v)) / n) - 2 * s ^ 2 := by
  set B : Finset (Fin n) := Finset.univ \ A
  set a : ℝ := (A.card : ℝ) / n
  set t : ℝ := (y - D) / 2
  set z : Fin n → ℝ := fun v => deg G v - t
  set m : Fin n → ℝ := fun v => a - dSub G A v
  have hm_nonneg : ∀ v, 0 ≤ m v := fun v => sub_nonneg.mpr (dSub_le_card_div G A v hn)
  have hdB_eq : ∀ v, dSub G B v = c + z v + m v := by
    intro v
    have h1 := deg_eq_dSub_add G A v
    simp only [z, m, t, a, B] at *
    linarith
  by_cases hs : s = 0
  · rw [hs]
    have hnonpos : ∑ v ∈ B, z v ≤ 0 :=
      Finset.sum_nonpos fun v hv => by linarith [hz_le v hv]
    have hdiv : (∑ v ∈ B, z v) / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnonpos (le_of_lt hn)
    simpa [z, t] using hdiv
  · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    have hv0_eq : z v0 = s := hs_att hs_pos
    set Bpos : Finset (Fin n) := B.filter (fun v => 0 < z v)
    set Bneg : Finset (Fin n) := B.filter (fun v => z v < 0)
    set u : Fin n → ℝ := fun w => -z w
    set b : Fin n → ℝ := fun w => min (u w) s
    set W : ℝ := (∑ v ∈ Bpos, ∑ w ∈ Bneg.filter (G.Adj v), z v / (c + z v)) / (n : ℝ) ^ 2
    have hadj_z : ∀ v ∈ B, ∀ w ∈ B, G.Adj v w → z v + z w ≤ 0 := by
      intro v hv w hw hadj
      have h1 := hcut v (Finset.mem_sdiff.mp hv).2 w (Finset.mem_sdiff.mp hw).2 hadj
      simp only [z, t]
      linarith
    have hW_lower : (∑ v ∈ Bpos, z v) / n ≤ W := by
      have hstep : ∀ v ∈ Bpos, z v ≤ (∑ w ∈ Bneg.filter (G.Adj v), z v / (c + z v)) / n := by
        intro v hv
        simp only [Bpos, Finset.mem_filter] at hv
        have hfilt : Bneg.filter (G.Adj v) = B.filter (G.Adj v) := by
          ext w
          simp only [Bneg, Finset.mem_filter]
          constructor
          · intro ⟨⟨hwB, _⟩, hadj⟩; exact ⟨hwB, hadj⟩
          · intro ⟨hwB, hadj⟩
            exact ⟨⟨hwB, by linarith [hadj_z v hv.1 w hwB hadj]⟩, hadj⟩
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]
        have hdB_ge : c + z v ≤ dSub G B v := by linarith [hdB_eq v, hm_nonneg v]
        have hcz_pos : 0 < c + z v := by linarith
        have hfrac_nonneg : 0 ≤ z v / (c + z v) := div_nonneg (le_of_lt hv.2) (le_of_lt hcz_pos)
        calc z v = (c + z v) * (z v / (c + z v)) := by field_simp [ne_of_gt hcz_pos]
          _ ≤ dSub G B v * (z v / (c + z v)) := mul_le_mul_of_nonneg_right hdB_ge hfrac_nonneg
      have hsum := Finset.sum_le_sum hstep
      have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hn)
      rw [← Finset.sum_div, div_div, ← sq] at hdiv
      exact hdiv
    have hW_upper : W ≤ (∑ w ∈ Bneg, dSub G B w * (b w / (c + b w))) / n := by
      have hW_rw : W = (∑ w ∈ Bneg, ∑ v ∈ Bpos.filter (G.Adj w), z v / (c + z v)) / (n : ℝ) ^ 2 := by
        simp only [W]
        rw [weighted_double_count G Bpos Bneg (fun v _ => z v / (c + z v))]
      rw [hW_rw, sq, ← div_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt hn)
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun w hw => ?_
      simp only [Bneg, Finset.mem_filter] at hw
      have hu_pos : 0 < u w := by simp only [u]; linarith
      have hb_pos : 0 < b w := lt_min hu_pos hs_pos
      have hcb_pos : 0 < c + b w := by linarith
      have hinner : ∑ v ∈ Bpos.filter (G.Adj w), z v / (c + z v) ≤
          ((Bpos.filter (G.Adj w)).card : ℝ) * (b w / (c + b w)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun v hv => ?_
        simp only [Bpos, Finset.mem_filter] at hv
        have hzv_le_u : z v ≤ u w := by
          have := hadj_z v hv.1.1 w hw.1 ((G.adj_comm w v).mp hv.2)
          simp only [u]; linarith
        have hzv_le_b : z v ≤ b w := le_min hzv_le_u (hz_le v hv.1.1)
        have hcz_pos : 0 < c + z v := by linarith [hv.1.2]
        rw [div_le_div_iff₀ hcz_pos hcb_pos]
        nlinarith
      have hcard : ((Bpos.filter (G.Adj w)).card : ℝ) ≤ ((B.filter (G.Adj w)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      have hb_frac_nonneg : 0 ≤ b w / (c + b w) := div_nonneg (le_of_lt hb_pos) (le_of_lt hcb_pos)
      calc (∑ v ∈ Bpos.filter (G.Adj w), z v / (c + z v)) / n
          ≤ (((Bpos.filter (G.Adj w)).card : ℝ) * (b w / (c + b w))) / n :=
            div_le_div_of_nonneg_right hinner (le_of_lt hn)
        _ ≤ (((B.filter (G.Adj w)).card : ℝ) * (b w / (c + b w))) / n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hb_frac_nonneg) (le_of_lt hn)
        _ = dSub G B w * (b w / (c + b w)) := by simp only [dSub]; ring
    have hsplit : ∑ v ∈ B, z v = ∑ v ∈ Bpos, z v - ∑ w ∈ Bneg, u w := by
      have hpoint : ∀ v ∈ B, z v = (if 0 < z v then z v else 0) - (if z v < 0 then u v else 0) := by
        intro v _
        simp only [u]
        split_ifs <;> linarith
      rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    have hpoint_neg : ∀ w ∈ Bneg,
        dSub G B w * (b w / (c + b w)) - u w ≤
          (s / (c + s)) * m w - 2 * (b w) ^ 2 / (c + b w) := by
      intro w hw
      simp only [Bneg, Finset.mem_filter] at hw
      have hu_pos : 0 < u w := by simp only [u]; linarith
      have hb_pos : 0 < b w := lt_min hu_pos hs_pos
      have hcb_pos : 0 < c + b w := by linarith
      have hcs_pos : 0 < c + s := by linarith
      have hdB_w : dSub G B w = c - u w + m w := by
        have := hdB_eq w; simp only [u]; linarith
      have hid : (c - u w + m w) * (b w / (c + b w)) - u w =
          (b w / (c + b w)) * m w - 2 * (b w) ^ 2 / (c + b w) -
            (u w - b w) * (1 + b w / (c + b w)) := by
        field_simp [ne_of_gt hcb_pos]
        ring
      rw [hdB_w, hid]
      have hterm1 : (b w / (c + b w)) * m w ≤ (s / (c + s)) * m w := by
        apply mul_le_mul_of_nonneg_right _ (hm_nonneg w)
        rw [div_le_div_iff₀ hcb_pos hcs_pos]
        nlinarith [min_le_right (u w) s]
      have hterm3 : 0 ≤ (u w - b w) * (1 + b w / (c + b w)) := by
        apply mul_nonneg
        · linarith [min_le_left (u w) s]
        · have : 0 ≤ b w / (c + b w) := div_nonneg (le_of_lt hb_pos) (le_of_lt hcb_pos)
          linarith
      linarith
    have hsum_neg : (∑ w ∈ Bneg, (dSub G B w * (b w / (c + b w)) - u w)) / n ≤
        (s / (c + s)) * ((∑ w ∈ B, m w) / n) - 2 * s ^ 2 := by
      have h1 : ∑ w ∈ Bneg, (dSub G B w * (b w / (c + b w)) - u w) ≤
          ∑ w ∈ Bneg, ((s / (c + s)) * m w - 2 * (b w) ^ 2 / (c + b w)) :=
        Finset.sum_le_sum hpoint_neg
      have h2 : (∑ w ∈ Bneg, (dSub G B w * (b w / (c + b w)) - u w)) / n ≤
          (s / (c + s)) * ((∑ w ∈ Bneg, m w) / n) -
            (∑ w ∈ Bneg, 2 * (b w) ^ 2 / (c + b w)) / n := by
        calc (∑ w ∈ Bneg, (dSub G B w * (b w / (c + b w)) - u w)) / n
            ≤ (∑ w ∈ Bneg, ((s / (c + s)) * m w - 2 * (b w) ^ 2 / (c + b w))) / n :=
              div_le_div_of_nonneg_right h1 (le_of_lt hn)
          _ = (s / (c + s)) * ((∑ w ∈ Bneg, m w) / n) -
                (∑ w ∈ Bneg, 2 * (b w) ^ 2 / (c + b w)) / n := by
              rw [Finset.sum_sub_distrib, sub_div, ← Finset.mul_sum, mul_div_assoc]
      have hm_sub : (∑ w ∈ Bneg, m w) / n ≤ (∑ w ∈ B, m w) / n := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hn)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ => hm_nonneg w
      have hs_frac_nonneg : 0 ≤ s / (c + s) := div_nonneg hs0 (by linarith)
      have hm_bound : (s / (c + s)) * ((∑ w ∈ Bneg, m w) / n) ≤
          (s / (c + s)) * ((∑ w ∈ B, m w) / n) :=
        mul_le_mul_of_nonneg_left hm_sub hs_frac_nonneg
      set Nstar : Finset (Fin n) := B.filter (G.Adj v0)
      have hNstar_sub : Nstar ⊆ Bneg := by
        intro w hw
        simp only [Nstar, Bneg, Finset.mem_filter] at hw ⊢
        exact ⟨hw.1, by linarith [hadj_z v0 hv0B w hw.1 hw.2]⟩
      have hNstar_b : ∀ w ∈ Nstar, b w = s := by
        intro w hw
        simp only [Nstar, Finset.mem_filter] at hw
        have hu_ge : s ≤ u w := by
          have := hadj_z v0 hv0B w hw.1 hw.2
          simp only [u]; linarith
        exact min_eq_right hu_ge
      have hNstar_sum : 2 * s ^ 2 ≤ (∑ w ∈ Bneg, 2 * (b w) ^ 2 / (c + b w)) / n := by
        have hsub_sum : ∑ w ∈ Nstar, 2 * (b w) ^ 2 / (c + b w) ≤
            ∑ w ∈ Bneg, 2 * (b w) ^ 2 / (c + b w) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hNstar_sub fun w hw _ => ?_
          simp only [Bneg, Finset.mem_filter] at hw
          have hb_pos : 0 < b w := lt_min (by simp only [u]; linarith) hs_pos
          positivity
        have hN_eq : ∑ w ∈ Nstar, 2 * (b w) ^ 2 / (c + b w) =
            (Nstar.card : ℝ) * (2 * s ^ 2 / (c + s)) := by
          rw [Finset.sum_congr rfl fun w hw => by rw [hNstar_b w hw], Finset.sum_const, nsmul_eq_mul]
        have hcs_pos : 0 < c + s := by linarith
        have hdB_v0 : c + s ≤ dSub G B v0 := by linarith [hdB_eq v0, hm_nonneg v0]
        calc 2 * s ^ 2 = (c + s) * (2 * s ^ 2 / (c + s)) := by field_simp [ne_of_gt hcs_pos]
          _ ≤ dSub G B v0 * (2 * s ^ 2 / (c + s)) :=
            mul_le_mul_of_nonneg_right hdB_v0 (by positivity)
          _ = ((Nstar.card : ℝ) * (2 * s ^ 2 / (c + s))) / n := by
            simp only [dSub, Nstar]; ring
          _ = (∑ w ∈ Nstar, 2 * (b w) ^ 2 / (c + b w)) / n := by rw [hN_eq]
          _ ≤ (∑ w ∈ Bneg, 2 * (b w) ^ 2 / (c + b w)) / n :=
            div_le_div_of_nonneg_right hsub_sum (le_of_lt hn)
      linarith
    have hcomb : (∑ v ∈ B, z v) / n ≤ (∑ w ∈ Bneg, (dSub G B w * (b w / (c + b w)) - u w)) / n := by
      calc (∑ v ∈ B, z v) / n
          = (∑ v ∈ Bpos, z v) / n - (∑ w ∈ Bneg, u w) / n := by rw [hsplit, sub_div]
        _ ≤ (∑ w ∈ Bneg, dSub G B w * (b w / (c + b w))) / n - (∑ w ∈ Bneg, u w) / n :=
            sub_le_sub_right (le_trans hW_lower hW_upper) _
        _ = (∑ w ∈ Bneg, (dSub G B w * (b w / (c + b w)) - u w)) / n := by
            rw [← sub_div, ← Finset.sum_sub_distrib]
    exact le_trans hcomb hsum_neg

end Discharging

section RegimeA

private noncomputable def Qy (y a c L : ℝ) : ℝ :=
  2 * a * (1 - a) + (1 - a) * c - a * (1 + a + 2 * c - y) / L - 2 * (L - 1) ^ 2 * c ^ 2

private lemma cubic_nonneg_of_disc_zero {a b c d x0 x : ℝ}
    (ha : 0 < a)
    (hdisc : b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d -
      27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d = 0)
    (hx0 : 0 < a * x0 ^ 3 + b * x0 ^ 2 + c * x0 + d)
    (hx : x0 ≤ x) :
    0 ≤ a * x ^ 3 + b * x ^ 2 + c * x + d := by
  set p : ℝ := 3 * a * c - b ^ 2
  set q : ℝ := 2 * b ^ 3 - 9 * a * b * c + 27 * a ^ 2 * d
  have hpq : 4 * p ^ 3 + q ^ 2 = 0 := by
    have h1 : 4 * p ^ 3 + q ^ 2 = -27 * a ^ 2 *
        (b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d -
          27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d) := by
      simp only [p, q]; ring
    rw [h1, hdisc, mul_zero]
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hdep : ∀ z : ℝ, a * z ^ 3 + b * z ^ 2 + c * z + d =
      a * (z + b / (3 * a)) ^ 3 + (p / (3 * a)) * (z + b / (3 * a)) + q / (27 * a ^ 2) := by
    intro z
    simp only [p, q]
    field_simp [ha0]
    ring
  by_cases hp : p = 0
  · have hq : q = 0 := by
      rw [hp] at hpq
      exact sq_eq_zero_iff.mp (by linarith)
    have hfac : ∀ z : ℝ, a * z ^ 3 + b * z ^ 2 + c * z + d = a * (z + b / (3 * a)) ^ 3 := by
      intro z
      rw [hdep z, hp, hq]
      ring
    rw [hfac x0] at hx0
    rw [hfac x]
    have hlin : 0 < x0 + b / (3 * a) := by
      by_contra hle
      push Not at hle
      have : (x0 + b / (3 * a)) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (x0 + b / (3 * a))]
      nlinarith
    have hlin' : 0 < x + b / (3 * a) := by linarith
    positivity
  · set u : ℝ := -q / (6 * a * p)
    have h1 : -3 * a * u ^ 2 = p / (3 * a) := by
      have hdiff : -3 * a * u ^ 2 - p / (3 * a) = -(4 * p ^ 3 + q ^ 2) / (12 * a * p ^ 2) := by
        simp only [u]; field_simp [ha0, hp]; ring
      rw [hpq, neg_zero, zero_div] at hdiff
      linarith
    have h2 : 2 * a * u ^ 3 = q / (27 * a ^ 2) := by
      have hdiff : 2 * a * u ^ 3 - q / (27 * a ^ 2) =
          -q * (4 * p ^ 3 + q ^ 2) / (108 * a ^ 2 * p ^ 3) := by
        simp only [u]; field_simp [ha0, hp]; ring
      rw [hpq, mul_zero, zero_div] at hdiff
      linarith
    have hfac : ∀ z : ℝ, a * z ^ 3 + b * z ^ 2 + c * z + d =
        a * (z + b / (3 * a) + 2 * u) * (z + b / (3 * a) - u) ^ 2 := by
      intro z
      rw [hdep z, ← h1, ← h2]
      ring
    rw [hfac x0] at hx0
    rw [hfac x]
    have hlin : 0 < x0 + b / (3 * a) + 2 * u := by
      by_contra hle
      push Not at hle
      have : a * (x0 + b / (3 * a) + 2 * u) * (x0 + b / (3 * a) - u) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha) hle)
          (sq_nonneg _)
      linarith
    have hlin' : 0 < x + b / (3 * a) + 2 * u := by linarith
    positivity

private lemma delta_pos_of_ge {L : ℝ} (hL : 38 / 25 ≤ L) :
    0 < 4 * (2 + 1 / L) * (2 * (L - 1) ^ 2) - (1 + 2 / L) ^ 2 := by
  have hLpos : 0 < L := by linarith
  have hnum : 0 < 8 * L * (2 * L + 1) * (L - 1) ^ 2 - (L + 2) ^ 2 := by
    have hid : 8 * L * (2 * L + 1) * (L - 1) ^ 2 - (L + 2) ^ 2 =
        8 * L ^ 3 * (2 * L - 3) - (L - 2) ^ 2 := by ring
    rw [hid]
    by_cases h2 : L ≤ 2
    · have hL2 : (38 / 25 : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith
      have hL3 : (38 / 25 : ℝ) ^ 3 ≤ L ^ 3 := by nlinarith
      have hsq : (L - 2) ^ 2 ≤ (12 / 25 : ℝ) ^ 2 := by nlinarith
      nlinarith
    · push Not at h2
      have hL2 : 4 ≤ L ^ 2 := by nlinarith
      have hL3 : 2 * L ^ 2 ≤ L ^ 3 := by nlinarith
      have hsq : (L - 2) ^ 2 ≤ L ^ 2 := by nlinarith
      nlinarith
  have hrew : 4 * (2 + 1 / L) * (2 * (L - 1) ^ 2) - (1 + 2 / L) ^ 2 =
      (8 * L * (2 * L + 1) * (L - 1) ^ 2 - (L + 2) ^ 2) / L ^ 2 := by
    field_simp [ne_of_gt hLpos]
    ring
  rw [hrew]
  exact div_pos hnum (sq_pos_of_pos hLpos)

private lemma R_at_38_25_pos {y : ℝ} (hy1 : 1.46387722696 < y) (hy2 : y < 1.46387722697) :
    0 < 4 * ((38 / 25 : ℝ) - 1) ^ 2 * ((6 - 4 * y) * (38 / 25) - (y - 1) ^ 2) -
      (38 / 25 : ℝ) ^ 2 + 2 * y * (38 / 25) + 4 * (y - 2) := by
  have hsq : (y - 1) ^ 2 < (1.46387722697 - 1 : ℝ) ^ 2 := by nlinarith
  nlinarith

private lemma regime_A_bound {y a c L : ℝ} (hy : coefficient y) (hL : 38 / 25 ≤ L) :
    Qy y a c L ≤ 1 / 2 := by
  have hLpos : 0 < L := by linarith
  have hLne : L ≠ 0 := ne_of_gt hLpos
  set U : ℝ := 2 + 1 / L
  set V : ℝ := 1 + 2 / L
  set W : ℝ := 2 * (L - 1) ^ 2
  set J : ℝ := 2 + (y - 1) / L
  set Δ : ℝ := 4 * U * W - V ^ 2
  have hU : 0 < U := by simp only [U]; positivity
  have hΔ : 0 < Δ := delta_pos_of_ge hL
  have hQ_quad : Qy y a c L = J * a + c - U * a ^ 2 - V * a * c - W * c ^ 2 := by
    simp only [Qy, U, V, W, J]
    field_simp [hLne]
    ring
  have hsq_id : 1 / 2 - Qy y a c L =
      U * (a + (V * c - J) / (2 * U)) ^ 2 +
        (Δ / (4 * U)) * (c - (2 * U - V * J) / Δ) ^ 2 +
        (Δ - 2 * (W * J ^ 2 + U - V * J)) / (2 * Δ) := by
    rw [hQ_quad]
    have hU0 : U ≠ 0 := ne_of_gt hU
    have hΔ0 : Δ ≠ 0 := ne_of_gt hΔ
    field_simp [hU0, hΔ0]
    have hΔ_def : Δ = 4 * U * W - V ^ 2 := rfl
    rw [hΔ_def]
    ring
  set A0 : ℝ := 6 - 4 * y
  set B0 : ℝ := -(y - 1) ^ 2
  set a3 : ℝ := 4 * A0
  set a2 : ℝ := 4 * (B0 - 2 * A0) - 1
  set a1 : ℝ := 4 * (A0 - 2 * B0) + 2 * y
  set a0 : ℝ := 4 * B0 + 4 * (y - 2)
  have hR_eq : L ^ 2 * (Δ - 2 * (W * J ^ 2 + U - V * J)) =
      a3 * L ^ 3 + a2 * L ^ 2 + a1 * L + a0 := by
    simp only [Δ, U, V, W, J, a3, a2, a1, a0, A0, B0]
    field_simp [hLne]
    ring
  have ha3 : 0 < a3 := by
    simp only [a3, A0]
    linarith [hy.2.1]
  have hdisc : a2 ^ 2 * a1 ^ 2 - 4 * a3 * a1 ^ 3 - 4 * a2 ^ 3 * a0 -
      27 * a3 ^ 2 * a0 ^ 2 + 18 * a3 * a2 * a1 * a0 = 0 := by
    have hpoly : a2 ^ 2 * a1 ^ 2 - 4 * a3 * a1 ^ 3 - 4 * a2 ^ 3 * a0 -
        27 * a3 ^ 2 * a0 ^ 2 + 18 * a3 * a2 * a1 * a0 =
        4 * (384 * y ^ 7 + 1744 * y ^ 6 - 832 * y ^ 5 - 86712 * y ^ 4 +
          379016 * y ^ 3 - 697963 * y ^ 2 + 617212 * y - 215708) := by
      simp only [a3, a2, a1, a0, A0, B0]
      ring
    rw [hpoly, hy.2.2, mul_zero]
  have hR38 : 0 < a3 * (38 / 25 : ℝ) ^ 3 + a2 * (38 / 25) ^ 2 + a1 * (38 / 25) + a0 := by
    have hrew : a3 * (38 / 25 : ℝ) ^ 3 + a2 * (38 / 25) ^ 2 + a1 * (38 / 25) + a0 =
        4 * ((38 / 25 : ℝ) - 1) ^ 2 * ((6 - 4 * y) * (38 / 25) - (y - 1) ^ 2) -
          (38 / 25 : ℝ) ^ 2 + 2 * y * (38 / 25) + 4 * (y - 2) := by
      simp only [a3, a2, a1, a0, A0, B0]
      ring
    rw [hrew]
    exact R_at_38_25_pos hy.1 hy.2.1
  have hR_nonneg : 0 ≤ L ^ 2 * (Δ - 2 * (W * J ^ 2 + U - V * J)) := by
    rw [hR_eq]
    exact cubic_nonneg_of_disc_zero ha3 hdisc hR38 hL
  have hconst_nonneg : 0 ≤ Δ - 2 * (W * J ^ 2 + U - V * J) := by
    nlinarith [sq_pos_of_pos hLpos]
  have h1 : 0 ≤ U * (a + (V * c - J) / (2 * U)) ^ 2 := by positivity
  have h2 : 0 ≤ (Δ / (4 * U)) * (c - (2 * U - V * J) / Δ) ^ 2 := by positivity
  have h3 : 0 ≤ (Δ - 2 * (W * J ^ 2 + U - V * J)) / (2 * Δ) := by positivity
  linarith

end RegimeA

section RegimeB

private noncomputable def F_poly (c z r : ℝ) : ℝ :=
  let lo : ℝ := 18061 / 1000000
  let hi : ℝ := 18062 / 1000000
  let x : ℝ := lo + z * (c + 2 * hi - lo)
  let a : ℝ := 1 / 2 - x - c
  (1 + r) * (1 / 2 - 2 * a * (1 - a) - (1 - a) * c + 2 * r ^ 2 * c ^ 2) +
    a * (a + 2 * c - 1 / 2 + 2 * lo)

private noncomputable def bern2 (f : ℝ → ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => f 0
  | ⟨1, _⟩ => 2 * f (1 / 2) - (f 0 + f 1) / 2
  | ⟨2, _⟩ => f 1

private noncomputable def bern3 (f : ℝ → ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => f 0
  | ⟨1, _⟩ => (-5 * f 0 + 18 * f (1 / 3) - 9 * f (2 / 3) + 2 * f 1) / 6
  | ⟨2, _⟩ => (2 * f 0 - 9 * f (1 / 3) + 18 * f (2 / 3) - 5 * f 1) / 6
  | ⟨3, _⟩ => f 1

private def basis2 : Fin 3 → ℝ → ℝ
  | ⟨0, _⟩, s => (1 - s) ^ 2
  | ⟨1, _⟩, s => 2 * s * (1 - s)
  | ⟨2, _⟩, s => s ^ 2

private def basis3 : Fin 4 → ℝ → ℝ
  | ⟨0, _⟩, w => (1 - w) ^ 3
  | ⟨1, _⟩, w => 3 * w * (1 - w) ^ 2
  | ⟨2, _⟩, w => 3 * w ^ 2 * (1 - w)
  | ⟨3, _⟩, w => w ^ 3

private lemma basis2_nonneg (i : Fin 3) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ basis2 i s := by
  fin_cases i <;> simp only [basis2] <;> nlinarith [sq_nonneg s, sq_nonneg (1 - s)]

private lemma basis3_nonneg (k : Fin 4) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ basis3 k w := by
  fin_cases k <;> simp only [basis3]
  · have : 0 ≤ 1 - w := by linarith
    positivity
  · have : 0 ≤ 1 - w := by linarith
    positivity
  · have : 0 ≤ 1 - w := by linarith
    positivity
  · positivity

private lemma F_poly_bern_c (c0 dc z r s : ℝ) :
    F_poly (c0 + dc * s) z r =
      ∑ i : Fin 3, bern2 (fun s' => F_poly (c0 + dc * s') z r) i * basis2 i s := by
  simp only [Fin.sum_univ_three, bern2, basis2, F_poly]
  ring

private lemma F_poly_bern_z (c z0 dz r t : ℝ) :
    F_poly c (z0 + dz * t) r =
      ∑ j : Fin 3, bern2 (fun t' => F_poly c (z0 + dz * t') r) j * basis2 j t := by
  simp only [Fin.sum_univ_three, bern2, basis2, F_poly]
  ring

private lemma F_poly_bern_r (c z dr w : ℝ) :
    F_poly c z (dr * w) =
      ∑ k : Fin 4, bern3 (fun w' => F_poly c z (dr * w')) k * basis3 k w := by
  simp only [Fin.sum_univ_four, bern3, basis3, F_poly]
  ring

private lemma bern2_preserves_bern2 (g : ℝ → ℝ → ℝ)
    (hg : ∀ x t, g x t = ∑ j : Fin 3, bern2 (g x) j * basis2 j t) (i : Fin 3) (t : ℝ) :
    bern2 (fun x => g x t) i =
      ∑ j : Fin 3, bern2 (fun t' => bern2 (fun x => g x t') i) j * basis2 j t := by
  fin_cases i <;> simp only [bern2, Fin.sum_univ_three]
  · rw [hg 0 t]; simp only [Fin.sum_univ_three, bern2]
  · rw [hg 0 t, hg (1 / 2) t, hg 1 t]; simp only [Fin.sum_univ_three, bern2]; ring
  · rw [hg 1 t]; simp only [Fin.sum_univ_three, bern2]

private lemma bern2_preserves_bern3 (g : ℝ → ℝ → ℝ)
    (hg : ∀ x w, g x w = ∑ k : Fin 4, bern3 (g x) k * basis3 k w) (i : Fin 3) (w : ℝ) :
    bern2 (fun x => g x w) i =
      ∑ k : Fin 4, bern3 (fun w' => bern2 (fun x => g x w') i) k * basis3 k w := by
  fin_cases i <;> simp only [bern2, bern3, Fin.sum_univ_four]
  · rw [hg 0 w]; simp only [Fin.sum_univ_four, bern3]
  · rw [hg 0 w, hg (1 / 2) w, hg 1 w]; simp only [Fin.sum_univ_four, bern3]; ring
  · rw [hg 1 w]; simp only [Fin.sum_univ_four, bern3]

private noncomputable def boxPoly (l h u v : ℤ) (s t w : ℝ) : ℝ :=
  F_poly ((l : ℝ) / 256 + ((h - l : ℤ) : ℝ) / 256 * s)
    ((u : ℝ) / 4 + ((v - u : ℤ) : ℝ) / 4 * t)
    ((13 / 25 : ℝ) * w)

private noncomputable def boxCoeff (l h u v : ℤ) (i j : Fin 3) (k : Fin 4) : ℝ :=
  bern3 (fun w' => bern2 (fun t' => bern2 (fun s' => boxPoly l h u v s' t' w') i) j) k

private lemma boxPoly_eq_bern (l h u v : ℤ) (s t w : ℝ) :
    boxPoly l h u v s t w =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 4,
        boxCoeff l h u v i j k * basis2 i s * basis2 j t * basis3 k w := by
  have hs : boxPoly l h u v s t w =
      ∑ i : Fin 3, bern2 (fun s' => boxPoly l h u v s' t w) i * basis2 i s :=
    F_poly_bern_c _ _ _ _ s
  have ht : ∀ i : Fin 3, bern2 (fun s' => boxPoly l h u v s' t w) i =
      ∑ j : Fin 3, bern2 (fun t' => bern2 (fun s' => boxPoly l h u v s' t' w) i) j * basis2 j t :=
    fun i => bern2_preserves_bern2 (fun s' t' => boxPoly l h u v s' t' w)
      (fun s' t' => F_poly_bern_z _ _ _ _ t') i t
  have hw2 : ∀ (i j : Fin 3),
      bern2 (fun t' => bern2 (fun s' => boxPoly l h u v s' t' w) i) j =
        ∑ k : Fin 4, boxCoeff l h u v i j k * basis3 k w :=
    fun i j => bern2_preserves_bern3 (fun t' w' => bern2 (fun s' => boxPoly l h u v s' t' w') i)
      (fun t' w' => bern2_preserves_bern3 (fun s' w'' => boxPoly l h u v s' t' w'')
        (fun s' w'' => F_poly_bern_r _ _ _ w'') i w') j w
  rw [hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ht i, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hw2 i j, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private def F_int (l h u v : ℤ) (i j : Fin 3) (k : Fin 4) : ℤ :=
  let Cn : ℤ := 2 * l + (h - l) * (i.val : ℤ)
  let Zn : ℤ := 2 * u + (v - u) * (j.val : ℤ)
  let Rn : ℤ := 13 * (k.val : ℤ)
  let Mx : ℤ := 4096000000
  let Xn : ℤ := 4096 * 18061 + Zn * (1000000 * Cn + 512 * 18063)
  let An : ℤ := 2048000000 - Xn - 8000000 * Cn
  let T1 : ℤ := Mx * Mx - 4 * An * (Mx - An) - 2 * (Mx - An) * (8000000 * Cn)
  let T2 : ℤ := 5625 * T1 + 4 * Rn * Rn * (8000000 * Cn) * (8000000 * Cn)
  let T3 : ℤ := An * (An + 16000000 * Cn - 2048000000 + 8192 * 18061)
  (75 + Rn) * T2 + 843750 * T3

private def bern2_int (f : Fin 3 → ℤ) : Fin 3 → ℤ
  | ⟨0, _⟩ => 2 * f 0
  | ⟨1, _⟩ => 4 * f 1 - f 0 - f 2
  | ⟨2, _⟩ => 2 * f 2

private def bern3_int (f : Fin 4 → ℤ) : Fin 4 → ℤ
  | ⟨0, _⟩ => 6 * f 0
  | ⟨1, _⟩ => -5 * f 0 + 18 * f 1 - 9 * f 2 + 2 * f 3
  | ⟨2, _⟩ => 2 * f 0 - 9 * f 1 + 18 * f 2 - 5 * f 3
  | ⟨3, _⟩ => 6 * f 3

private def C_int (l h u v : ℤ) (i j : Fin 3) (k : Fin 4) : ℤ :=
  bern3_int (fun k' => bern2_int (fun j' => bern2_int (fun i' => F_int l h u v i' j' k') i) j) k

private lemma F_int_cast (l h u v : ℤ) (i j : Fin 3) (k : Fin 4) :
    (F_int l h u v i j k : ℝ) =
      (843750 * (4096000000 : ℝ) ^ 2) *
        boxPoly l h u v ((i.val : ℝ) / 2) ((j.val : ℝ) / 2) ((k.val : ℝ) / 3) := by
  simp only [F_int, boxPoly, F_poly]
  push_cast
  ring

private lemma bern2_int_cast (f : Fin 3 → ℤ) (g : ℝ → ℝ) (K : ℝ)
    (h0 : (f 0 : ℝ) = K * g 0)
    (h1 : (f 1 : ℝ) = K * g (1 / 2))
    (h2 : (f 2 : ℝ) = K * g 1) (i : Fin 3) :
    (bern2_int f i : ℝ) = (2 * K) * bern2 g i := by
  fin_cases i <;> simp only [bern2_int, bern2] <;> push_cast <;> simp only [h0, h1, h2] <;> ring

private lemma bern3_int_cast (f : Fin 4 → ℤ) (g : ℝ → ℝ) (K : ℝ)
    (h0 : (f 0 : ℝ) = K * g 0)
    (h1 : (f 1 : ℝ) = K * g (1 / 3))
    (h2 : (f 2 : ℝ) = K * g (2 / 3))
    (h3 : (f 3 : ℝ) = K * g 1) (k : Fin 4) :
    (bern3_int f k : ℝ) = (6 * K) * bern3 g k := by
  fin_cases k <;> simp only [bern3_int, bern3] <;> push_cast <;> simp only [h0, h1, h2, h3] <;> ring

private lemma C_int_cast (l h u v : ℤ) (i j : Fin 3) (k : Fin 4) :
    (C_int l h u v i j k : ℝ) =
      (24 * 843750 * (4096000000 : ℝ) ^ 2) * boxCoeff l h u v i j k := by
  set K0 : ℝ := 843750 * (4096000000 : ℝ) ^ 2
  have hf3_0 : ((0 : Fin 3).val : ℝ) / 2 = 0 := by norm_num
  have hf3_1 : ((1 : Fin 3).val : ℝ) / 2 = 1 / 2 := by norm_num
  have hf3_2 : ((2 : Fin 3).val : ℝ) / 2 = 1 := by norm_num
  have hf4_0 : ((0 : Fin 4).val : ℝ) / 3 = 0 := by norm_num
  have hf4_1 : ((1 : Fin 4).val : ℝ) / 3 = 1 / 3 := by norm_num
  have hf4_2 : ((2 : Fin 4).val : ℝ) / 3 = 2 / 3 := by norm_num
  have hf4_3 : ((3 : Fin 4).val : ℝ) / 3 = 1 := by norm_num
  have h1 : ∀ (j' : Fin 3) (k' : Fin 4),
      (bern2_int (fun i' => F_int l h u v i' j' k') i : ℝ) =
        (2 * K0) * bern2 (fun s' => boxPoly l h u v s' ((j'.val : ℝ) / 2) ((k'.val : ℝ) / 3)) i := by
    intro j' k'
    refine bern2_int_cast _ _ K0 ?_ ?_ ?_ i
    · simpa only [hf3_0] using F_int_cast l h u v 0 j' k'
    · simpa only [hf3_1] using F_int_cast l h u v 1 j' k'
    · simpa only [hf3_2] using F_int_cast l h u v 2 j' k'
  have h2 : ∀ (k' : Fin 4),
      (bern2_int (fun j' => bern2_int (fun i' => F_int l h u v i' j' k') i) j : ℝ) =
        (4 * K0) * bern2 (fun t' => bern2 (fun s' => boxPoly l h u v s' t' ((k'.val : ℝ) / 3)) i) j := by
    intro k'
    have := bern2_int_cast (fun j' => bern2_int (fun i' => F_int l h u v i' j' k') i)
      (fun t' => bern2 (fun s' => boxPoly l h u v s' t' ((k'.val : ℝ) / 3)) i) (2 * K0)
      (by simpa only [hf3_0] using h1 0 k')
      (by simpa only [hf3_1] using h1 1 k')
      (by simpa only [hf3_2] using h1 2 k') j
    linarith
  have h3 := bern3_int_cast
    (fun k' => bern2_int (fun j' => bern2_int (fun i' => F_int l h u v i' j' k') i) j)
    (fun w' => bern2 (fun t' => bern2 (fun s' => boxPoly l h u v s' t' w') i) j)
    (4 * K0)
    (by simpa only [hf4_0] using h2 0)
    (by simpa only [hf4_1] using h2 1)
    (by simpa only [hf4_2] using h2 2)
    (by simpa only [hf4_3] using h2 3) k
  simp only [C_int, boxCoeff, K0] at h3 ⊢
  linarith

private def intNonneg : ℤ → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

private lemma intNonneg_spec {z : ℤ} (h : intNonneg z = true) : (0 : ℤ) ≤ z := by
  cases z with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n => simp [intNonneg] at h

private def allFin3 (p : Fin 3 → Bool) : Bool :=
  p 0 && p 1 && p 2

private def allFin4 (p : Fin 4 → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3

private lemma allFin3_spec {p : Fin 3 → Bool} (h : allFin3 p = true) (i : Fin 3) : p i = true := by
  simp only [allFin3, Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1
  · exact h.1.2
  · exact h.2

private lemma allFin4_spec {p : Fin 4 → Bool} (h : allFin4 p = true) (k : Fin 4) : p k = true := by
  simp only [allFin4, Bool.and_eq_true] at h
  fin_cases k
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private def checkBox (l h u v : ℤ) : Bool :=
  allFin3 fun i => allFin3 fun j => allFin4 fun k => intNonneg (C_int l h u v i j k)

private lemma F_poly_nonneg_of_checkBox {l h u v : ℤ} (hlh : l < h) (huv : u < v)
    (hcheck : checkBox l h u v = true)
    {c z r : ℝ}
    (hc1 : (l : ℝ) / 256 ≤ c) (hc2 : c ≤ (h : ℝ) / 256)
    (hz1 : (u : ℝ) / 4 ≤ z) (hz2 : z ≤ (v : ℝ) / 4)
    (hr1 : 0 ≤ r) (hr2 : r ≤ 13 / 25) :
    0 ≤ F_poly c z r := by
  have hdl : (0 : ℝ) < ((h - l : ℤ) : ℝ) / 256 := by
    have : (0 : ℝ) < ((h - l : ℤ) : ℝ) := by exact_mod_cast sub_pos.mpr hlh
    linarith
  have hdu : (0 : ℝ) < ((v - u : ℤ) : ℝ) / 4 := by
    have : (0 : ℝ) < ((v - u : ℤ) : ℝ) := by exact_mod_cast sub_pos.mpr huv
    linarith
  set s : ℝ := (c - (l : ℝ) / 256) / (((h - l : ℤ) : ℝ) / 256)
  set t : ℝ := (z - (u : ℝ) / 4) / (((v - u : ℤ) : ℝ) / 4)
  set w : ℝ := r / (13 / 25 : ℝ)
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (le_of_lt hdl)
  have hs1 : s ≤ 1 := by
    rw [div_le_one hdl]
    push_cast
    linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hdu)
  have ht1 : t ≤ 1 := by
    rw [div_le_one hdu]
    push_cast
    linarith
  have hw0 : 0 ≤ w := div_nonneg hr1 (by norm_num)
  have hw1 : w ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
  have hc_eq : (l : ℝ) / 256 + ((h - l : ℤ) : ℝ) / 256 * s = c := by
    simp only [s]
    rw [mul_div_cancel₀ _ (ne_of_gt hdl)]
    ring
  have hz_eq : (u : ℝ) / 4 + ((v - u : ℤ) : ℝ) / 4 * t = z := by
    simp only [t]
    rw [mul_div_cancel₀ _ (ne_of_gt hdu)]
    ring
  have hr_eq : (13 / 25 : ℝ) * w = r := by
    simp only [w]; ring
  have hbox_eq : F_poly c z r = boxPoly l h u v s t w := by
    simp only [boxPoly, hc_eq, hz_eq, hr_eq]
  rw [hbox_eq, boxPoly_eq_bern]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  have hci : (0 : ℤ) ≤ C_int l h u v i j k :=
    intNonneg_spec (allFin4_spec (allFin3_spec (allFin3_spec hcheck i) j) k)
  have hciR : (0 : ℝ) ≤ (C_int l h u v i j k : ℝ) := by exact_mod_cast hci
  rw [C_int_cast] at hciR
  have hcoeff : 0 ≤ boxCoeff l h u v i j k := by nlinarith
  have hb1 : 0 ≤ basis2 i s := basis2_nonneg i hs0 hs1
  have hb2 : 0 ≤ basis2 j t := basis2_nonneg j ht0 ht1
  have hb3 : 0 ≤ basis3 k w := basis3_nonneg k hw0 hw1
  positivity

private lemma box_01 : checkBox 0 4 0 4 = true := by decide +kernel
private lemma box_02 : checkBox 4 8 0 2 = true := by decide +kernel
private lemma box_03 : checkBox 4 5 2 4 = true := by decide +kernel
private lemma box_04 : checkBox 5 6 2 4 = true := by decide +kernel
private lemma box_05 : checkBox 6 8 2 3 = true := by decide +kernel
private lemma box_06 : checkBox 6 8 3 4 = true := by decide +kernel
private lemma box_07 : checkBox 8 16 0 1 = true := by decide +kernel
private lemma box_08 : checkBox 8 12 1 2 = true := by decide +kernel
private lemma box_09 : checkBox 12 16 1 2 = true := by decide +kernel
private lemma box_10 : checkBox 8 16 2 4 = true := by decide +kernel
private lemma box_11 : checkBox 16 32 0 1 = true := by decide +kernel
private lemma box_12 : checkBox 16 32 1 2 = true := by decide +kernel
private lemma box_13 : checkBox 16 32 2 4 = true := by decide +kernel
private lemma box_14 : checkBox 32 64 0 4 = true := by decide +kernel
private lemma box_15 : checkBox 64 128 0 4 = true := by decide +kernel

private lemma F_poly_nonneg_on_domain {c z r : ℝ}
    (hc1 : 0 ≤ c) (hc2 : c ≤ 1 / 2)
    (hz1 : 0 ≤ z) (hz2 : z ≤ 1)
    (hr1 : 0 ≤ r) (hr2 : r ≤ 13 / 25) :
    0 ≤ F_poly c z r := by
  rcases le_or_gt c (4 / 256) with h4 | h4
  · exact F_poly_nonneg_of_checkBox (by norm_num) (by norm_num) box_01
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith) hr1 hr2
  rcases le_or_gt c (8 / 256) with h8 | h8
  · rcases le_or_gt z (2 / 4) with hz2' | hz2'
    · exact F_poly_nonneg_of_checkBox (by norm_num) (by norm_num) box_02
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith) hr1 hr2
    rcases le_or_gt c (5 / 256) with h5 | h5
    · exact F_poly_nonneg_of_checkBox (by norm_num) (by norm_num) box_03
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith) hr1 hr2
    rcases le_or_gt c (6 / 256) with h6 | h6
    · exact F_poly_nonneg_of_checkBox (by norm_num) (by norm_num) box_04
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith) hr1 hr2
    rcases le_or_gt z (3 / 4) with hz3' | hz3'
    · exact F_poly_nonneg_of_checkBox (by norm_num) (by norm_num) box_05
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith) hr1 hr2
    · exact F_poly_nonneg_of_checkBox (by norm_num) (by norm_num) box_06
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith) hr1 hr2
  rcases le_or_gt c (16 / 256) with h16 | h16
  · rcases le_or_gt z (1 / 4) with hz1' | hz1'
    · exact F_poly_nonneg_of_checkBox (by norm_num) (by norm_num) box_07
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith) hr1 hr2
    rcases le_or_gt z (2 / 4) with hz2' | hz2'
    · rcases le_or_gt c (12 / 256) with h12 | h12
      · exact F_poly_nonneg_of_checkBox (by norm_num) (by norm_num) box_08
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith) hr1 hr2
      · exact F_poly_nonneg_of_checkBox (by norm_num) (by norm_num) box_09
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith) hr1 hr2
    · exact F_poly_nonneg_of_checkBox (by norm_num) (by norm_num) box_10
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith) hr1 hr2
  rcases le_or_gt c (32 / 256) with h32 | h32
  · rcases le_or_gt z (1 / 4) with hz1' | hz1'
    · exact F_poly_nonneg_of_checkBox (by norm_num) (by norm_num) box_11
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith) hr1 hr2
    rcases le_or_gt z (2 / 4) with hz2' | hz2'
    · exact F_poly_nonneg_of_checkBox (by norm_num) (by norm_num) box_12
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith) hr1 hr2
    · exact F_poly_nonneg_of_checkBox (by norm_num) (by norm_num) box_13
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith) hr1 hr2
  rcases le_or_gt c (64 / 256) with h64 | h64
  · exact F_poly_nonneg_of_checkBox (by norm_num) (by norm_num) box_14
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith) hr1 hr2
  · exact F_poly_nonneg_of_checkBox (by norm_num) (by norm_num) box_15
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith) hr1 hr2

private lemma regime_B_bound {y a c L : ℝ} (hy : coefficient y)
    (ha : 0 < a) (hc : 0 < c) (hL1 : 1 ≤ L) (hL2 : L ≤ 38 / 25)
    (hD_ge : 1 / 2 ≤ y - 2 * a - 2 * c) (hM_ge : 0 ≤ 1 + a + 2 * c - y) :
    Qy y a c L ≤ 1 / 2 := by
  set lo : ℝ := 18061 / 1000000
  set hi : ℝ := 18062 / 1000000
  set r : ℝ := L - 1
  set x : ℝ := 1 / 2 - a - c
  have hlo : lo < (3 / 2 - y) / 2 := by simp only [lo]; linarith [hy.2.1]
  have hhi : (3 / 2 - y) / 2 < hi := by simp only [hi]; linarith [hy.1]
  have hx1 : lo ≤ x := by simp only [x]; linarith
  have hx2 : x ≤ c + 2 * hi := by simp only [x]; linarith
  have hc2 : c ≤ 1 / 2 := by simp only [x, lo] at hx1; linarith
  have hden : 0 < c + 2 * hi - lo := by simp only [lo, hi]; linarith
  set z : ℝ := (x - lo) / (c + 2 * hi - lo)
  have hz1 : 0 ≤ z := div_nonneg (by linarith) (le_of_lt hden)
  have hz2 : z ≤ 1 := by rw [div_le_one hden]; linarith
  have hr1 : 0 ≤ r := by simp only [r]; linarith
  have hr2 : r ≤ 13 / 25 := by simp only [r]; linarith
  have hF : 0 ≤ F_poly c z r := F_poly_nonneg_on_domain (le_of_lt hc) hc2 hz1 hz2 hr1 hr2
  have hx_eq : lo + z * (c + 2 * hi - lo) = x := by
    simp only [z]; field_simp [ne_of_gt hden]; ring
  have ha_eq : 1 / 2 - x - c = a := by simp only [x]; ring
  have hLpos : 0 < L := by linarith
  have hF_eq : F_poly c z r = L * (1 / 2 - Qy (3 / 2 - 2 * lo) a c L) := by
    simp only [F_poly]
    change (1 + r) * (1 / 2 - 2 * (1 / 2 - (lo + z * (c + 2 * hi - lo)) - c) *
        (1 - (1 / 2 - (lo + z * (c + 2 * hi - lo)) - c)) -
        (1 - (1 / 2 - (lo + z * (c + 2 * hi - lo)) - c)) * c + 2 * r ^ 2 * c ^ 2) +
      (1 / 2 - (lo + z * (c + 2 * hi - lo)) - c) *
        ((1 / 2 - (lo + z * (c + 2 * hi - lo)) - c) + 2 * c - 1 / 2 + 2 * lo) =
      L * (1 / 2 - Qy (3 / 2 - 2 * lo) a c L)
    rw [hx_eq, ha_eq]
    simp only [Qy, r]
    field_simp [ne_of_gt hLpos]
    ring
  have hQ_lo : Qy (3 / 2 - 2 * lo) a c L ≤ 1 / 2 := by
    rw [hF_eq] at hF
    nlinarith
  have hQ_mono : Qy y a c L ≤ Qy (3 / 2 - 2 * lo) a c L := by
    simp only [Qy]
    have h1 : y ≤ 3 / 2 - 2 * lo := by linarith
    have h2 : a * (1 + a + 2 * c - (3 / 2 - 2 * lo)) / L ≤ a * (1 + a + 2 * c - y) / L := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hLpos)
      nlinarith
    linarith
  linarith

end RegimeB

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (ha : A.Nonempty) (hi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (D y : ℝ) (hy : coefficient y)
    (hD : D = (∑ x ∈ A, deg G x) / A.card) (hlarge : 1 / 2 ≤ D)
    (hcut : ∀ x ∉ A, ∀ z ∉ A, G.Adj x z → deg G x + deg G z ≤ y - D) :
    4 * G.edgeFinset.card ≤ n ^ 2 := by
  obtain ⟨x0, hx0⟩ := ha
  have hn_nat : 0 < n := lt_of_le_of_lt (Nat.zero_le _) x0.isLt
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn_nat
  have hA_ne : A.Nonempty := ⟨x0, hx0⟩
  have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA_ne.card_pos
  suffices hmain : (∑ x : Fin n, deg G x) / n ≤ 1 / 2 by
    rw [sum_deg_eq G hn] at hmain
    have hsq : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn
    have hreal : (4 * G.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ hsq] at hmain
      linarith
    exact_mod_cast hreal
  set B : Finset (Fin n) := Finset.univ \ A
  set a : ℝ := (A.card : ℝ) / n
  set k : ℝ := (B.card : ℝ) / n
  set t : ℝ := (y - D) / 2
  set c : ℝ := t - a
  by_cases hc : c ≤ 0
  · exact case_c_nonpos G A hn hi D y hD hA_pos hcut hc
  · push Not at hc
    have hAB_disj : Disjoint A B := disjoint_sdiff_self_right
    have hAB_union : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
    have hak : a + k = 1 := by
      have hcard : A.card + B.card = n := by
        rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, Finset.card_univ, Fintype.card_fin]
      rw [show a + k = ((A.card + B.card : ℕ) : ℝ) / n by push_cast; ring, hcard,
        div_self (ne_of_gt hn)]
    have ha_pos : 0 < a := div_pos hA_pos hn
    have hsumA : (∑ x ∈ A, deg G x) / n = a * D := by
      rw [hD]
      simp only [a]
      field_simp [ne_of_gt hA_pos, ne_of_gt hn]
    have hD_le_k : D ≤ k := by
      rw [hD, div_le_iff₀ hA_pos]
      have hle : ∑ x ∈ A, deg G x ≤ ∑ _x ∈ A, k := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [deg_eq_dSub_add G A x]
        have h0 : A.filter (G.Adj x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w hw
          exact hi x hx w hw
        have hdA0 : dSub G A x = 0 := by simp [dSub, h0]
        rw [hdA0, zero_add]
        exact dSub_le_card_div G B x hn
      simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hle
    have hB_nonempty : B.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hB0
      have hk0 : k = 0 := by simp [k, hB0]
      linarith
    obtain ⟨v0, hv0B, hv0max⟩ := Finset.exists_max_image B (fun v => deg G v - t) hB_nonempty
    set s : ℝ := max 0 (deg G v0 - t)
    have hs0 : 0 ≤ s := le_max_left _ _
    have hz_le : ∀ v ∈ B, deg G v - t ≤ s := fun v hv => le_trans (hv0max v hv) (le_max_right _ _)
    have hs_att : 0 < s → deg G v0 - t = s := by
      intro hs_pos
      have : 0 < deg G v0 - t := by
        by_contra hle
        push Not at hle
        have : s = 0 := max_eq_left hle
        linarith
      exact (max_eq_right (le_of_lt this)).symm
    have hdisch := discharging_ineq G A hn hcut hc v0 hv0B hz_le hs0 hs_att rfl
    have hM_eq : (∑ v ∈ B, (a - dSub G A v)) / n = a * (k - D) := by
      have h1 : ∑ v ∈ B, (a - dSub G A v) = (B.card : ℝ) * a - ∑ v ∈ B, dSub G A v := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [h1, ← sum_deg_A_eq_sum_dSub_B G A hi, sub_div, hsumA]
      simp only [k]
      ring
    set L : ℝ := 1 + s / c
    have hL1 : 1 ≤ L := by simp only [L]; linarith [div_nonneg hs0 (le_of_lt hc)]
    have hLpos : 0 < L := by linarith
    have htotal : (∑ x : Fin n, deg G x) / n ≤ Qy y a c L := by
      have hsplit : (∑ x : Fin n, deg G x) / n =
          (∑ x ∈ A, deg G x) / n + (∑ v ∈ B, deg G v) / n := by
        rw [← hAB_union, Finset.sum_union hAB_disj, add_div]
      have hB_rew : (∑ v ∈ B, deg G v) / n = k * t + (∑ v ∈ B, (deg G v - t)) / n := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div]
        simp only [k]
        ring
      rw [hsplit, hsumA, hB_rew]
      rw [hM_eq] at hdisch
      have hQ_id : a * D + k * t + (s / (c + s)) * (a * (k - D)) - 2 * s ^ 2 = Qy y a c L := by
        have hD_eq : D = y - 2 * a - 2 * c := by simp only [c, t]; linarith
        have hk_eq : k = 1 - a := by linarith
        have ht_eq : t = a + c := by simp only [c]; ring
        have hs_eq : s = (L - 1) * c := by simp only [L]; field_simp [ne_of_gt hc]; ring
        rw [hD_eq, hk_eq, ht_eq, hs_eq]
        simp only [Qy]
        have hcs : c + (L - 1) * c ≠ 0 := by nlinarith
        field_simp [ne_of_gt hLpos, hcs]
        ring
      linarith
    have hQ_le : Qy y a c L ≤ 1 / 2 := by
      by_cases hL : 38 / 25 ≤ L
      · exact regime_A_bound hy hL
      · push Not at hL
        have hD_ge : 1 / 2 ≤ y - 2 * a - 2 * c := by simp only [c, t]; linarith
        have hM_ge : 0 ≤ 1 + a + 2 * c - y := by simp only [c, t]; linarith
        exact regime_B_bound hy ha_pos hc hL1 (le_of_lt hL) hD_ge hM_ge
    exact le_trans htotal hQ_le
