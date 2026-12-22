import Conjectures.ConwayNinetyNineTransport.Unordered

/-!
# Edge transport in a Conway 99-graph: ordered edges

A choice of one direction on every edge cannot be parallel along opposite sides of every
four-cycle. Consequently the 1386 darts form one class under parallel transport.
-/

namespace ConwayNinetyNineTransport

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An orientation of the edges which is parallel on every four-cycle. -/
structure Orient (G : SimpleGraph V) (O : V → V → Prop) : Prop where
  le : ∀ {x y}, O x y → G.Adj x y
  total : ∀ {x y}, G.Adj x y → O x y ∨ O y x
  asymm : ∀ {x y}, O x y → ¬ O y x
  move : ∀ {x y z w}, IsSquare G x y z w → O x y → O w z

variable {O : V → V → Prop} [DecidableRel O]

/-- Indicator of an oriented edge. -/
def oi (O : V → V → Prop) [DecidableRel O] (x y : V) : ℤ := if O x y then 1 else 0

omit [Fintype V] [DecidableEq V] in
theorem oi_pos {x y : V} (e : O x y) : oi O x y = 1 := by simp [oi, e]
omit [Fintype V] [DecidableEq V] in
theorem oi_neg {x y : V} (e : ¬ O x y) : oi O x y = 0 := by simp [oi, e]
omit [Fintype V] [DecidableEq V] in
theorem oi_cases (x y : V) : oi O x y = 0 ∨ oi O x y = 1 := by
  unfold oi; split_ifs <;> simp
omit [Fintype V] [DecidableEq V] in
theorem oi_nonneg (x y : V) : 0 ≤ oi O x y := by
  rcases oi_cases (O := O) x y with e | e <;> omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel O] in
theorem Orient.iff (D : Orient G O) {x y z w : V} (s : IsSquare G x y z w) : O x y ↔ O w z :=
  ⟨D.move s, D.move s.flip⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Orient.oi_eq (D : Orient G O) {x y z w : V} (s : IsSquare G x y z w) :
    oi O x y = oi O w z := by simp [oi, D.iff s]

omit [Fintype V] [DecidableEq V] in
theorem Orient.oi_add (D : Orient G O) (x y : V) : oi O x y + oi O y x = ind G x y := by
  by_cases h1 : G.Adj x y
  · rcases D.total h1 with e | e
    · rw [oi_pos e, oi_neg (D.asymm e), ind_pos h1]; rfl
    · rw [oi_pos e, oi_neg (D.asymm e), ind_pos h1]; rfl
  · rw [oi_neg (fun e => h1 (D.le e)), oi_neg (fun e => h1 (D.le e).symm), ind_neg h1]; rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Orient.oi_self (D : Orient G O) (x : V) : oi O x x = 0 :=
  oi_neg fun e => (D.le e).ne rfl

/-- Out-degree. -/
def od (O : V → V → Prop) [DecidableRel O] (x : V) : ℤ := ∑ t, oi O x t

theorem Orient.out_card_le (h : G.IsSRGWith 99 14 1 2) (D : Orient G O) {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    (univ.filter fun u => O x u ∧ u ≠ y ∧ u ≠ z).card ≤
      (univ.filter fun v => O y v ∧ v ≠ x ∧ v ≠ z).card := by
  apply Finset.card_le_card_of_forall_subsingleton (fun u v => G.Adj u v)
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    have hxu := D.le hu.1
    have hyu : ¬ G.Adj y u := fun e => hu.2.2 (third_unique h hxy hxu e hxz hyz)
    obtain ⟨v, sq, -⟩ := other_exists h (Ne.symm hu.2.1) hyu hxy.symm hxu.symm
    refine ⟨v, ?_, sq.zw⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨D.move sq.rot hu.1, sq.yw.symm, ?_⟩
    rintro rfl
    exact hu.2.1 (third_unique h hxz hxu sq.zw.symm hxy hyz.symm)
  · intro v hv u hu u' hu'
    simp only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv hu hu'
    have hyv := D.le hv.1
    rcases common_le_two h (Ne.symm hv.2.1) hxy hyv.symm (D.le hu.1.1) hu.2.symm
      (D.le hu'.1.1) hu'.2.symm with e | e | e
    · exact absurd e.symm hu.1.2.1
    · exact absurd e.symm hu'.1.2.1
    · exact e

theorem out_card {x y z : V} (hyz : y ≠ z) :
    ((univ.filter fun u => O x u ∧ u ≠ y ∧ u ≠ z).card : ℤ) =
      od O x - oi O x y - oi O x z := by
  rw [Finset.card_filter]
  push_cast
  have e : ∀ u, (if O x u ∧ u ≠ y ∧ u ≠ z then (1 : ℤ) else 0) =
      oi O x u - (if u = y then oi O x y else 0) - (if u = z then oi O x z else 0) := by
    intro u
    by_cases h1 : u = y
    · subst h1; simp [hyz]
    · by_cases h2 : u = z
      · subst h2; simp [h1]
      · simp [h1, h2, oi]
  simp_rw [e]
  simp [Finset.sum_sub_distrib, od]

theorem Orient.tri (h : G.IsSRGWith 99 14 1 2) (D : Orient G O) {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    od O x - oi O x y - oi O x z = od O y - oi O y x - oi O y z := by
  rw [← out_card hyz.ne, ← out_card hxz.ne]
  exact_mod_cast le_antisymm (D.out_card_le h hxy hxz hyz) (D.out_card_le h hxy.symm hyz hxz)

omit [DecidableEq V] in
theorem sum_eq_of_pair (h : G.IsSRGWith 99 14 1 2) (x : V) (F K : V → ℤ)
    (hp : ∀ y z, G.Adj x y → G.Adj x z → G.Adj y z → F y + F z = K y + K z) :
    ∑ y, ind G x y * F y = ∑ y, ind G x y * K y :=
  le_antisymm (sum_le_of_pair h x F K fun y z a b c => (hp y z a b c).le)
    (sum_le_of_pair h x K F fun y z a b c => (hp y z a b c).ge)

omit [Fintype V] [DecidableEq V] in
theorem Orient.ind_oi (D : Orient G O) (x y : V) : ind G x y * oi O x y = oi O x y := by
  by_cases e : O x y
  · rw [ind_pos (D.le e), one_mul]
  · rw [oi_neg e, mul_zero]

/-- Every out-degree is seven. -/
theorem Orient.od_eq (h : G.IsSRGWith 99 14 1 2) (D : Orient G O) (x : V) : od O x = 7 := by
  have hA : ∀ x, ∑ y, ind G x y * (od O y - 7) = 11 * (od O x - 7) := by
    intro x
    have h1 := sum_eq_of_pair h x (fun y => 2 * (od O x - od O y)) (fun y => 6 * oi O x y - 3) (by
      intro y z hxy hxz hyz
      have t1 := D.tri h hxy hxz hyz
      have t2 := D.tri h hxz hxy hyz.symm
      have a1 := D.oi_add x y
      have a2 := D.oi_add x z
      have a3 := D.oi_add y z
      rw [ind_pos hxy] at a1
      rw [ind_pos hxz] at a2
      rw [ind_pos hyz] at a3
      linarith)
    have h2 : ∑ y, ind G x y * (6 * oi O x y - 3) = 6 * od O x - 42 := by
      have : ∀ y, ind G x y * (6 * oi O x y - 3) = 6 * oi O x y - 3 * ind G x y := fun y => by
        linear_combination 6 * D.ind_oi x y
      simp_rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← deg, deg_G h, od]; norm_num
    have h3 : ∑ y, ind G x y * (2 * (od O x - od O y)) =
        28 * od O x - 2 * ∑ y, ind G x y * od O y := by
      have : ∀ y, ind G x y * (2 * (od O x - od O y)) =
          2 * od O x * ind G x y - 2 * (ind G x y * od O y) := fun y => by ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← deg, deg_G h]; ring
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← deg, deg_G h]
    linarith
  have hsum : ∑ x, (od O x - 7) = 0 := by
    have h1 : ∑ x, od O x + ∑ x, od O x = 99 * 14 := by
      have h2 : ∑ x, od O x = ∑ x, ∑ y, oi O y x := by simp only [od]; rw [Finset.sum_comm]
      calc _ = ∑ x, od O x + ∑ x, ∑ y, oi O y x := by rw [← h2]
        _ = ∑ x, deg G x := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [od, ← Finset.sum_add_distrib, deg]
          exact Finset.sum_congr rfl fun y _ => D.oi_add x y
        _ = _ := by simp_rw [deg_G h]; simp [card_V h]
    rw [Finset.sum_sub_distrib]; simp [card_V h]; omega
  have h1 := norm_sq h (fun x => od O x - 7)
  have h2 : qA G (fun x => od O x - 7) = 11 * ∑ x, (od O x - 7) ^ 2 := by
    rw [qA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hA]; ring
  simp_rw [h2, hA, hsum] at h1
  have h3 : ∑ x, (11 * (od O x - 7) - 3 * (od O x - 7)) ^ 2 = 64 * ∑ x, (od O x - 7) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [h3] at h1
  have h4 : ∑ x, (od O x - 7) ^ 2 = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _] at h4
  have := pow_eq_zero_iff (two_ne_zero) |>.1 (h4 x (Finset.mem_univ x))
  omega

theorem Orient.id_eq (h : G.IsSRGWith 99 14 1 2) (D : Orient G O) (x : V) :
    ∑ t, oi O t x = 7 := by
  have h1 : od O x + ∑ t, oi O t x = 14 := by
    rw [od, ← Finset.sum_add_distrib, ← deg_G h x, deg]
    exact Finset.sum_congr rfl fun t _ => D.oi_add x t
  rw [D.od_eq h] at h1; omega

/-- Every triangle is cyclic. -/
theorem Orient.cyc (h : G.IsSRGWith 99 14 1 2) (D : Orient G O) {x y z : V} (hxy : O x y)
    (hxz : G.Adj x z) (hyz : G.Adj y z) : O y z ∧ O z x := by
  have a := D.le hxy
  have t1 := D.tri h a hxz hyz
  have t2 := D.tri h hxz a hyz.symm
  have a1 := D.oi_add x y
  have a2 := D.oi_add x z
  have a3 := D.oi_add y z
  rw [ind_pos a] at a1
  rw [ind_pos hxz] at a2
  rw [ind_pos hyz] at a3
  rw [D.od_eq h, D.od_eq h] at t1 t2
  have e := oi_pos hxy
  have c1 := oi_cases (O := O) y z
  have c2 := oi_cases (O := O) z x
  constructor
  · by_contra hc; rw [oi_neg hc] at *; omega
  · by_contra hc; rw [oi_neg hc] at *; omega

/-! ### Three-step walks -/

/-- Directed adjacency matrix. -/
def dm (O : V → V → Prop) [DecidableRel O] : Matrix V V ℤ := fun x y => oi O x y

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Orient.dm_loc (D : Orient G O) : Loc G (dm O) := fun _ _ _ h2 =>
  oi_neg fun e => h2 (D.le e)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Orient.dmt_loc (D : Orient G O) : Loc G (dm O)ᵀ := fun _ _ _ h2 =>
  oi_neg fun e => h2 (D.le e).symm

omit [Fintype V] [DecidableEq V] in
theorem Orient.dm_add (D : Orient G O) : dm O + (dm O)ᵀ = adj ℤ G := by
  ext x y; simp only [Matrix.add_apply, Matrix.transpose_apply, dm, D.oi_add, adj, Int.cast_id]

theorem Orient.bb_edge (h : G.IsSRGWith 99 14 1 2) (D : Orient G O) {x y : V}
    (hxy : G.Adj x y) : (dm O * dm O) x y = oi O y x := by
  obtain ⟨z, hz⟩ := third_exists h hxy
  have hz0 := (hz z).2 rfl
  rw [mul_edge D.dm_loc D.dm_loc hxy hz]
  simp only [dm, D.oi_self, zero_mul, mul_zero, zero_add]
  rcases D.total hxy with e | e
  · obtain ⟨-, e2⟩ := D.cyc h e hz0.1 hz0.2
    rw [oi_neg (D.asymm e2), oi_neg (D.asymm e), zero_mul]
  · obtain ⟨e1, e2⟩ := D.cyc h e hz0.2 hz0.1
    rw [oi_pos e, oi_pos e1, oi_pos e2, one_mul]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Orient.bb_diag (D : Orient G O) (x : V) : (dm O * dm O) x x = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases e : O x t
  · simp [dm, oi_neg (D.asymm e)]
  · simp [dm, oi_neg e]

theorem Orient.bb_nonedge (h : G.IsSRGWith 99 14 1 2) (D : Orient G O) {x y : V}
    (hne : x ≠ y) (hxy : ¬ G.Adj x y) : (dm O * dm O) x y = 0 ∨
      ((dm O * dm O) x y = 2 ∧ ∀ t, G.Adj x t → G.Adj y t → O x t ∧ O t y) := by
  obtain ⟨z, w, hzw, hz⟩ := pair_exists h hne hxy
  have h1 := (hz z).2 (Or.inl rfl)
  have h2 := (hz w).2 (Or.inr rfl)
  have sq : IsSquare G x z y w := ⟨h1.1, h1.2.symm, h2.2, h2.1.symm, hne, hzw⟩
  rw [mul_nonedge D.dm_loc D.dm_loc hne hxy hzw hz]
  simp only [dm]
  by_cases e1 : O x z
  · by_cases e2 : O x w
    · right
      have e3 := (D.iff sq).1 e1
      have e4 := (D.iff sq.rot).2 e2
      rw [oi_pos e1, oi_pos e2, oi_pos e3, oi_pos e4]
      refine ⟨rfl, fun t t1 t2 => ?_⟩
      rcases (hz t).1 ⟨t1, t2⟩ with rfl | rfl
      · exact ⟨e1, e4⟩
      · exact ⟨e2, e3⟩
    · left
      rw [oi_neg e2, oi_neg (fun e => e2 ((D.iff sq.rot).1 e))]; simp
  · left
    rw [oi_neg e1, oi_neg (fun e => e1 ((D.iff sq).2 e))]; simp

theorem Orient.bt_edge (h : G.IsSRGWith 99 14 1 2) (D : Orient G O) {x y : V}
    (hxy : G.Adj x y) : (dm O * (dm O)ᵀ) x y = 0 ∧ ((dm O)ᵀ * dm O) x y = 0 := by
  obtain ⟨z, hz⟩ := third_exists h hxy
  have hz0 := (hz z).2 rfl
  rw [mul_edge D.dm_loc D.dmt_loc hxy hz, mul_edge D.dmt_loc D.dm_loc hxy hz]
  simp only [dm, Matrix.transpose_apply, D.oi_self, zero_mul, mul_zero, zero_add]
  rcases D.total hxy with e | e
  · obtain ⟨e1, e2⟩ := D.cyc h e hz0.1 hz0.2
    rw [oi_neg (D.asymm e2), oi_neg (D.asymm e1)]; simp
  · obtain ⟨e1, e2⟩ := D.cyc h e hz0.2 hz0.1
    rw [oi_neg (D.asymm e2), oi_neg (D.asymm e1)]; simp

theorem Orient.bt_diag (h : G.IsSRGWith 99 14 1 2) (D : Orient G O) (x : V) :
    (dm O * (dm O)ᵀ) x x = 7 ∧ ((dm O)ᵀ * dm O) x x = 7 := by
  have e : ∀ a b, oi O a b * oi O a b = oi O a b := fun a b => by
    rcases oi_cases (O := O) a b with e | e <;> rw [e] <;> rfl
  constructor
  · rw [Matrix.mul_apply, ← D.od_eq h x, od]
    exact Finset.sum_congr rfl fun t _ => e x t
  · rw [Matrix.mul_apply, ← D.id_eq h x]
    exact Finset.sum_congr rfl fun t _ => e t x

theorem Orient.bt_comm (h : G.IsSRGWith 99 14 1 2) (D : Orient G O) :
    (dm O)ᵀ * dm O = dm O * (dm O)ᵀ := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; rw [(D.bt_diag h x).1, (D.bt_diag h x).2]
  by_cases ha : G.Adj x y
  · rw [(D.bt_edge h ha).1, (D.bt_edge h ha).2]
  obtain ⟨z, w, hzw, hz⟩ := pair_exists h hxy ha
  have h1 := (hz z).2 (Or.inl rfl)
  have h2 := (hz w).2 (Or.inr rfl)
  have sq : IsSquare G x z y w := ⟨h1.1, h1.2.symm, h2.2, h2.1.symm, hxy, hzw⟩
  rw [mul_nonedge D.dm_loc D.dmt_loc hxy ha hzw hz, mul_nonedge D.dmt_loc D.dm_loc hxy ha hzw hz]
  simp only [dm, Matrix.transpose_apply]
  rw [D.oi_eq sq, D.oi_eq sq.rot, ← D.oi_eq sq.rot.rot, ← D.oi_eq sq.rot.rot.rot]
  ring

omit [DecidableEq V] in
theorem entry_nonneg {P Q : Matrix V V ℤ} (hP : ∀ x y, 0 ≤ P x y) (hQ : ∀ x y, 0 ≤ Q x y)
    (x y : V) : 0 ≤ (P * Q) x y :=
  Finset.sum_nonneg fun t _ => mul_nonneg (hP x t) (hQ t y)

omit [Fintype V] [DecidableEq V] in
theorem dm_nonneg (x y : V) : 0 ≤ dm O x y := oi_nonneg x y
omit [Fintype V] [DecidableEq V] in
theorem dmt_nonneg (x y : V) : 0 ≤ (dm O)ᵀ x y := oi_nonneg y x

/-- Two directed paths of length two if there are exactly two. -/
theorem bb_two {x y : V} (e : (dm O * dm O) x y = 2) :
    ∃ s t, s ≠ t ∧ (O x s ∧ O s y) ∧ (O x t ∧ O t y) := by
  have h1 : (dm O * dm O) x y = ((univ.filter fun s => O x s ∧ O s y).card : ℤ) := by
    rw [Finset.card_filter, Matrix.mul_apply]; push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases a : O x s <;> by_cases b : O s y <;> simp [dm, oi, a, b]
  rw [h1] at e
  obtain ⟨s, t, hst, hs⟩ := Finset.card_eq_two.1 (by exact_mod_cast e)
  have a1 : s ∈ univ.filter fun s => O x s ∧ O s y := by rw [hs]; simp
  have a2 : t ∈ univ.filter fun s => O x s ∧ O s y := by rw [hs]; simp
  simp only [mem_filter, mem_univ, true_and] at a1 a2
  exact ⟨s, t, hst, a1, a2⟩

omit [DecidableEq V] in
theorem bb_ne_zero {x y s : V} (h1 : O x s) (h2 : O s y) : (dm O * dm O) x y ≠ 0 := by
  have : dm O x s * dm O s y ≤ (dm O * dm O) x y :=
    Finset.single_le_sum (f := fun s => dm O x s * dm O s y)
      (fun t _ => mul_nonneg (dm_nonneg _ _) (dm_nonneg _ _)) (Finset.mem_univ s)
  rw [show dm O x s = 1 from oi_pos h1, show dm O s y = 1 from oi_pos h2] at this
  omega

/-- The number of directed three-step walks is zero or at least six, when all relevant
two-step counts are zero or two. -/
theorem Orient.three_walks (h : G.IsSRGWith 99 14 1 2) (D : Orient G O) {x y : V}
    (hxy : ¬ G.Adj x y)
    (h1 : ∀ p, O x p → (dm O * dm O) p y = 0 ∨ (dm O * dm O) p y = 2)
    (h2 : ∀ q, O q y → (dm O * dm O) x q = 0 ∨ (dm O * dm O) x q = 2) :
    (dm O * (dm O * dm O)) x y = 0 ∨ 6 ≤ (dm O * (dm O * dm O)) x y := by
  by_cases hz : ∀ p, O x p → (dm O * dm O) p y = 0
  · left
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases e : O x p
    · rw [hz p e, mul_zero]
    · simp [dm, oi_neg e]
  right
  push Not at hz
  obtain ⟨p₁, hp₁, hn⟩ := hz
  obtain ⟨q₁, q₂, hq, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ := bb_two ((h1 p₁ hp₁).resolve_left hn)
  have other : ∀ q, O p₁ q → O q y → ∃ p, p ≠ p₁ ∧ O x p ∧ O p q := by
    intro q c1 c2
    obtain ⟨s, t, hst, hs, ht⟩ := bb_two ((h2 q c2).resolve_left (bb_ne_zero hp₁ c1))
    by_cases e : s = p₁
    · exact ⟨t, fun e' => hst (e.trans e'.symm), ht⟩
    · exact ⟨s, e, hs⟩
  obtain ⟨p₂, n2, c1, c2⟩ := other q₁ a1 a2
  obtain ⟨p₃, n3, d1, d2⟩ := other q₂ b1 b2
  have n23 : p₂ ≠ p₃ := by
    rintro rfl
    rcases common_le_two h n2 (D.le c1).symm (D.le hp₁).symm (D.le c2) (D.le a1) (D.le d2)
      (D.le b1) with e | e | e
    · exact hxy (e ▸ D.le a2)
    · exact hxy (e ▸ D.le b2)
    · exact hq e
  have v1 := (h1 p₁ hp₁).resolve_left hn
  have v2 := (h1 p₂ c1).resolve_left (bb_ne_zero c2 a2)
  have v3 := (h1 p₃ d1).resolve_left (bb_ne_zero d2 b2)
  have hle : ∑ p ∈ ({p₁, p₂, p₃} : Finset V), dm O x p * (dm O * dm O) p y ≤
      (dm O * (dm O * dm O)) x y := by
    rw [Matrix.mul_apply (M := dm O) (N := dm O * dm O)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ =>
      mul_nonneg (dm_nonneg _ _) (entry_nonneg dm_nonneg dm_nonneg _ _)
  rw [Finset.sum_insert (by simp [n2.symm, n3.symm]), Finset.sum_insert (by simp [n23]),
    Finset.sum_singleton, v1, v2, v3] at hle
  simp only [dm, oi_pos hp₁, oi_pos c1, oi_pos d1] at hle
  exact hle

/-- Row `x` of `B` against `A²`. -/
theorem mul_AA (h : G.IsSRGWith 99 14 1 2) (P : Matrix V V ℤ) (x y : V) :
    (P * (adj ℤ G * adj ℤ G)) x y =
      12 * P x y + 2 * ∑ t, P x t - (P * adj ℤ G) x y := by
  rw [adj_sq h, mul_sub, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  congr 2
  simp [Matrix.mul_apply, allOne]

/-- At a pair joined by two directed two-step paths there are at least six directed
three-step walks. -/
theorem Orient.six_le (h : G.IsSRGWith 99 14 1 2) (D : Orient G O) {x y : V}
    (hne : x ≠ y) (hxy : ¬ G.Adj x y) (h2 : (dm O * dm O) x y = 2) :
    6 ≤ (dm O * (dm O * dm O)) x y := by
  set B := dm O with hB
  have hcom : ∀ t, G.Adj x t → G.Adj y t → O x t ∧ O t y := by
    rcases D.bb_nonedge h hne hxy with e | e
    · rw [← hB, h2] at e; omega
    · exact e.2
  obtain ⟨z, w, hzw, hz⟩ := pair_exists h hne hxy
  have z0 := (hz z).2 (Or.inl rfl)
  have w0 := (hz w).2 (Or.inr rfl)
  have z1 := hcom z z0.1 z0.2
  have w1 := hcom w w0.1 w0.2
  have hc : Bᵀ * B = B * Bᵀ := D.bt_comm h
  have hA : B + Bᵀ = adj ℤ G := D.dm_add
  have ea : (B * (B * B)) x y = 0 ∨ 6 ≤ (B * (B * B)) x y := by
    apply D.three_walks h hxy
    · intro p hp
      have hpy : p ≠ y := fun e => hxy (e ▸ D.le hp)
      by_cases e : G.Adj p y
      · left
        rw [D.bb_edge h e, oi_neg (D.asymm (hcom p (D.le hp) e.symm).2)]
      · exact (D.bb_nonedge h hpy e).imp_right And.left
    · intro q hq
      have hqx : x ≠ q := fun e => hxy (e ▸ D.le hq)
      by_cases e : G.Adj x q
      · left
        rw [D.bb_edge h e, oi_neg (D.asymm (hcom q e (D.le hq).symm).1)]
      · exact (D.bb_nonedge h hqx e).imp_right And.left
  have ed : (B * (B * B)) y x = 0 ∨ 6 ≤ (B * (B * B)) y x := by
    apply D.three_walks h (fun e => hxy e.symm)
    · intro p hp
      have hpx : p ≠ x := fun e => hxy (e ▸ D.le hp).symm
      have e : ¬ G.Adj p x := fun e => D.asymm (hcom p e.symm (D.le hp)).2 hp
      exact (D.bb_nonedge h hpx e).imp_right And.left
    · intro q hq
      have hqy : y ≠ q := fun e => hxy (e ▸ D.le hq).symm
      have e : ¬ G.Adj y q := fun e => D.asymm (hcom q (D.le hq).symm e).1 hq
      exact (D.bb_nonedge h hqy e).imp_right And.left
  have ed' : (Bᵀ * (Bᵀ * Bᵀ)) x y = (B * (B * B)) y x := by
    rw [← Matrix.transpose_apply (B * (B * B)), Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.mul_assoc]
  -- the two linear relations
  have r1 : (B * (B * B)) x y + 2 * (B * (B * Bᵀ)) x y + (B * (Bᵀ * Bᵀ)) x y = 12 := by
    have e := mul_AA h B x y
    have e1 : B * (adj ℤ G * adj ℤ G) =
        B * (B * B) + (2 : ℤ) • (B * (B * Bᵀ)) + B * (Bᵀ * Bᵀ) := by
      rw [← hA]; simp only [add_mul, mul_add, hc]; module
    have e2 : (B * adj ℤ G) x y = 2 := by
      rw [mul_nonedge D.dm_loc adj_loc hne hxy hzw hz]
      simp [dm, adj, oi_pos z1.1, oi_pos w1.1, ind_pos z0.2.symm, ind_pos w0.2.symm]
    have e3 : B x y = 0 := D.dm_loc x y hne hxy
    have e4 : ∑ t, B x t = 7 := D.od_eq h x
    rw [e1, e2, e3, e4] at e
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e
    omega
  have r2 : (B * (B * Bᵀ)) x y + 2 * (B * (Bᵀ * Bᵀ)) x y + (Bᵀ * (Bᵀ * Bᵀ)) x y = 14 := by
    have e := mul_AA h Bᵀ x y
    have e1 : Bᵀ * (adj ℤ G * adj ℤ G) =
        B * (B * Bᵀ) + (2 : ℤ) • (B * (Bᵀ * Bᵀ)) + Bᵀ * (Bᵀ * Bᵀ) := by
      have k1 : Bᵀ * (B * B) = B * (B * Bᵀ) := by
        rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, hc]
      have k2 : Bᵀ * (B * Bᵀ) = B * (Bᵀ * Bᵀ) := by
        rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc]
      rw [← hA]; simp only [add_mul, mul_add, hc, k1, k2]; module
    have e2 : (Bᵀ * adj ℤ G) x y = 0 := by
      rw [mul_nonedge D.dmt_loc adj_loc hne hxy hzw hz]
      simp [dm, oi_neg (D.asymm z1.1), oi_neg (D.asymm w1.1)]
    have e3 : Bᵀ x y = 0 := D.dmt_loc x y hne hxy
    have e4 : ∑ t, Bᵀ x t = 7 := D.id_eq h x
    rw [e1, e2, e3, e4] at e
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e
    omega
  have r3 : 1 ≤ (B * (Bᵀ * Bᵀ)) x y := by
    have e1 : (Bᵀ * Bᵀ) z y = 1 := by
      rw [← Matrix.transpose_mul, Matrix.transpose_apply, D.bb_edge h z0.2, oi_pos z1.2]
    have e2 : B x z * (Bᵀ * Bᵀ) z y ≤ (B * (Bᵀ * Bᵀ)) x y := by
      rw [Matrix.mul_apply (M := B) (N := Bᵀ * Bᵀ)]
      exact Finset.single_le_sum (f := fun s => B x s * (Bᵀ * Bᵀ) s y)
        (fun t _ => mul_nonneg (dm_nonneg _ _) (entry_nonneg dmt_nonneg dmt_nonneg _ _))
        (Finset.mem_univ z)
    have e3 : B x z = 1 := oi_pos z1.1
    rw [e1, e3] at e2; omega
  have r4 : 0 ≤ (B * (B * Bᵀ)) x y :=
    entry_nonneg dm_nonneg (entry_nonneg dm_nonneg dmt_nonneg) x y
  rw [ed'] at r2
  omega

/-- At a nonadjacent pair the middle terms of the three-step expansion are at most eight. -/
theorem Orient.ua_le (h : G.IsSRGWith 99 14 1 2) (D : Orient G O) {x y : V}
    (hne : x ≠ y) (hxy : ¬ G.Adj x y) : (dm O * (dm O)ᵀ * adj ℤ G) x y ≤ 8 := by
  set B := dm O with hB
  have hc : Bᵀ * B = B * Bᵀ := D.bt_comm h
  have hA : B + Bᵀ = adj ℤ G := D.dm_add
  have e1 : B * Bᵀ * adj ℤ G = B * (B * Bᵀ) + B * (Bᵀ * Bᵀ) := by
    rw [← hA, mul_add, Matrix.mul_assoc, hc, Matrix.mul_assoc]
  have e2 : adj ℤ G * (adj ℤ G * adj ℤ G) = B * (B * B) + (3 : ℤ) • (B * (B * Bᵀ)) +
      (3 : ℤ) • (B * (Bᵀ * Bᵀ)) + Bᵀ * (Bᵀ * Bᵀ) := by
    have k1 : Bᵀ * (B * B) = B * (B * Bᵀ) := by
      rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, hc]
    have k2 : Bᵀ * (B * Bᵀ) = B * (Bᵀ * Bᵀ) := by
      rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc]
    rw [← hA]
    simp only [add_mul, mul_add, hc, k1, k2]; module
  have e3 : (adj ℤ G * (adj ℤ G * adj ℤ G)) x y = 26 := by
    rw [mul_AA h, adj_sq h]
    have : ∑ t, adj ℤ G x t = 14 := deg_G h x
    rw [this]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne hne, adj, ind_neg hxy, allOne]
    norm_num
  have p1 : 0 ≤ (B * (B * B)) x y := entry_nonneg dm_nonneg (entry_nonneg dm_nonneg dm_nonneg) x y
  have p2 : 0 ≤ (Bᵀ * (Bᵀ * Bᵀ)) x y :=
    entry_nonneg dmt_nonneg (entry_nonneg dmt_nonneg dmt_nonneg) x y
  rw [e2] at e3
  rw [e1]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e3 ⊢
  omega

omit [DecidableEq V] in
theorem trace_transpose_mul' (P Q : Matrix V V ℤ) :
    (Pᵀ * Q).trace = ∑ x, ∑ y, P x y * Q x y := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- No orientation is parallel on every four-cycle. -/
theorem Orient.false (h : G.IsSRGWith 99 14 1 2) (D : Orient G O) : False := by
  set B := dm O with hB
  have hc : Bᵀ * B = B * Bᵀ := D.bt_comm h
  have hA : B + Bᵀ = adj ℤ G := D.dm_add
  have rowB : ∀ x, ∑ t, B x t = 7 := D.od_eq h
  have colB : ∀ x, ∑ t, B t x = 7 := D.id_eq h
  have sB : ∑ x, ∑ y, B x y = 99 * 7 := by simp_rw [rowB]; simp [card_V h]
  have sBB : ∑ x, ∑ y, (B * B) x y = 99 * 49 := by
    have : ∀ x, ∑ y, (B * B) x y = 49 := by
      intro x
      simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, rowB, ← Finset.sum_mul, rowB]; norm_num
    simp_rw [this]; simp [card_V h]
  have sU : ∑ x, ∑ y, (B * Bᵀ) x y = 99 * 49 := by
    have : ∀ x, ∑ y, (B * Bᵀ) x y = 49 := by
      intro x
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, colB, ← Finset.sum_mul, rowB]; norm_num
    simp_rw [this]; simp [card_V h]
  -- lower bound
  have low : 6 * (99 * 42) ≤ ((B * B - Bᵀ)ᵀ * (B * (B * B))).trace := by
    rw [trace_transpose_mul']
    have : ∑ x, ∑ y, 6 * (B * B - Bᵀ) x y = 6 * (99 * 42) := by
      simp_rw [← Finset.mul_sum, Matrix.sub_apply, Finset.sum_sub_distrib]
      rw [sBB]
      have : ∑ x, ∑ y, Bᵀ x y = 99 * 7 := by
        simp_rw [Matrix.transpose_apply, colB]; simp [card_V h]
      rw [this]; norm_num
    rw [← this]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    rw [Matrix.sub_apply]
    by_cases hxy : x = y
    · subst hxy
      have : Bᵀ x x = 0 := D.oi_self x
      rw [D.bb_diag, this]; simp
    by_cases ha : G.Adj x y
    · have : Bᵀ x y = oi O y x := rfl
      rw [D.bb_edge h ha, this]; simp
    have : Bᵀ x y = 0 := D.dmt_loc x y hxy ha
    rw [this]
    rcases D.bb_nonedge h hxy ha with e | e
    · rw [e]; simp
    · have := D.six_le h hxy ha e.1
      rw [← hB] at this
      rw [e.1]; omega
  -- no closed directed four-step walks
  have t4 : (B * (B * (B * B))).trace = 0 := by
    have : B * (B * (B * B)) = (B * B) * (B * B) := by rw [Matrix.mul_assoc]
    rw [this]
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy; rw [D.bb_diag, zero_mul]
    by_cases ha : G.Adj x y
    · rw [D.bb_edge h ha, D.bb_edge h ha.symm]
      by_cases e : O x y
      · rw [oi_neg (D.asymm e), zero_mul]
      · rw [oi_neg e, mul_zero]
    rcases D.bb_nonedge h hxy ha with e | e
    · rw [e, zero_mul]
    rcases D.bb_nonedge h (Ne.symm hxy) (fun e => ha e.symm) with e' | e'
    · rw [e', mul_zero]
    obtain ⟨z, w, -, hz⟩ := pair_exists h hxy ha
    have z0 := (hz z).2 (Or.inl rfl)
    exact absurd (e.2 z z0.1 z0.2).1 (fun q => D.asymm q (e'.2 z z0.2 z0.1).2)
  obtain ⟨U, hU⟩ : ∃ U, U = B * Bᵀ := ⟨_, rfl⟩
  rw [← hU] at sU
  have uE : ∀ {x y}, G.Adj x y → U x y = 0 := fun e => by rw [hU]; exact (D.bt_edge h e).1
  have uD : ∀ x, U x x = 7 := fun x => by rw [hU]; exact (D.bt_diag h x).1
  have hUt : Uᵀ = U := by rw [hU, Matrix.transpose_mul, Matrix.transpose_transpose]
  have e1 : (B * B - Bᵀ)ᵀ * (B * (B * B)) = U * U * B - B * (B * (B * B)) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, sub_mul]
    congr 1
    calc Bᵀ * Bᵀ * (B * (B * B)) = Bᵀ * (Bᵀ * B) * (B * B) := by noncomm_ring
      _ = Bᵀ * B * (Bᵀ * B) * B := by
        conv_lhs => rw [hc]
        noncomm_ring
      _ = _ := by rw [hc, hU]
  have e2 : (U * U * B).trace = (U * U * Bᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul, hUt,
      Matrix.trace_mul_comm]
  have e3 : 2 * (U * U * B).trace = (Uᵀ * (U * adj ℤ G)).trace := by
    rw [hUt, ← Matrix.mul_assoc, ← hA, mul_add, Matrix.trace_add, ← e2]; ring
  have up : (Uᵀ * (U * adj ℤ G)).trace ≤ 8 * (99 * 42) := by
    rw [trace_transpose_mul']
    have : ∑ x, ∑ y, 8 * (U x y - if x = y then 7 else 0) = 8 * (99 * 42) := by
      simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [sU]; simp [card_V h]
    rw [← this]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy
      have e : (U * adj ℤ G) x x = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases e : G.Adj x t
        · rw [uE e, zero_mul]
        · simp [adj, ind_neg (fun q : G.Adj t x => e q.symm)]
      rw [e, uD x]; simp
    by_cases ha : G.Adj x y
    · rw [uE ha]; simp [hxy]
    have e4 := D.ua_le h hxy ha
    rw [← hB, ← hU] at e4
    have e5 : 0 ≤ U x y := by
      rw [hU]; exact entry_nonneg dm_nonneg dmt_nonneg x y
    simp only [hxy, ite_false, sub_zero]
    rw [mul_comm 8]
    exact mul_le_mul_of_nonneg_left e4 e5
  rw [e1, Matrix.trace_sub, t4] at low
  linarith

/-! ### Connectivity of darts -/

/-- Reversal of all darts preserves parallel transport. -/
def revHom (G : SimpleGraph V) : dartTransport G →g dartTransport G where
  toFun d := d.symm
  map_rel' := by
    rintro d d' ⟨x, y, z, w, s, h1, h2⟩
    exact ⟨y, x, w, z, s.flip.rot.rot, by simp [h1], by simp [h2]⟩

/-- All ordered edges of a Conway 99-graph communicate under parallel transport across
four-cycles. -/
theorem dartTransport_connected (h : G.IsSRGWith 99 14 1 2) : (dartTransport G).Connected := by
  classical
  obtain ⟨a⟩ : Nonempty V := by rw [← Fintype.card_pos_iff, card_V h]; norm_num
  obtain ⟨b, hab⟩ : ∃ b, G.Adj a b := by
    have : 0 < G.degree a := by rw [h.regular a]; norm_num
    exact (G.degree_pos_iff_exists_adj a).1 this
  let d₀ : G.Dart := ⟨(a, b), hab⟩
  let O : V → V → Prop := fun x y => ∃ d : G.Dart, d.toProd = (x, y) ∧
    (dartTransport G).Reachable d₀ d
  have hle : ∀ {x y}, O x y → G.Adj x y := by
    rintro x y ⟨d, h1, -⟩
    have := d.adj; rw [h1] at this; exact this
  have hmove : ∀ {x y z w}, IsSquare G x y z w → O x y → O w z := by
    rintro x y z w s ⟨d, h1, h2⟩
    refine ⟨⟨(w, z), s.zw.symm⟩, rfl, h2.trans (SimpleGraph.Adj.reachable ?_)⟩
    exact ⟨x, y, z, w, s, h1, rfl⟩
  let K : SimpleGraph V :=
    { Adj := fun x y => O x y ∨ O y x
      symm := ⟨fun _ _ e => e.symm⟩
      loopless := ⟨fun x e => by rcases e with e | e <;> exact (hle e).ne rfl⟩ }
  have T : Transp G K := by
    refine ⟨?_, ?_⟩
    · rintro x y (e | e)
      · exact hle e
      · exact (hle e).symm
    · rintro x y z w s (e | e)
      · exact Or.inl (hmove s e)
      · exact Or.inr (hmove s.flip.rot.rot e)
  have htot : ∀ {x y}, G.Adj x y → O x y ∨ O y x := by
    rcases all_or_none h T with q | q
    · exact fun {x y} e => q x y e
    · exact absurd (Or.inl ⟨d₀, rfl, SimpleGraph.Reachable.refl _⟩) (q a b)
  have hrev : ∀ {d d' : G.Dart}, (dartTransport G).Reachable d d' →
      (dartTransport G).Reachable d.symm d'.symm := fun e => e.map (revHom G)
  have hO : ∀ {d : G.Dart}, O d.fst d.snd → (dartTransport G).Reachable d₀ d := by
    rintro d ⟨d', h1, h2⟩
    have : d' = d := SimpleGraph.Dart.ext _ _ h1
    rwa [this] at h2
  by_cases hs : ∃ x y, O x y ∧ O y x
  · obtain ⟨x, y, h1, h2⟩ := hs
    let d : G.Dart := ⟨(x, y), hle h1⟩
    have r1 : (dartTransport G).Reachable d₀ d := hO h1
    have r2 : (dartTransport G).Reachable d₀ d.symm := hO (d := d.symm) h2
    have r3 : (dartTransport G).Reachable d₀ d₀.symm := by
      have := hrev r2
      rw [SimpleGraph.Dart.symm_symm] at this
      exact r1.trans this.symm
    have key : ∀ d, (dartTransport G).Reachable d₀ d := by
      intro d
      rcases htot d.adj with e | e
      · exact hO e
      · have := hrev (hO (d := d.symm) e)
        rw [SimpleGraph.Dart.symm_symm] at this
        exact r3.trans this
    have : Nonempty G.Dart := ⟨d₀⟩
    exact ⟨fun e e' => (key e).symm.trans (key e')⟩
  · exfalso
    refine Orient.false (O := O) h ⟨hle, htot, ?_, hmove⟩
    intro x y e1 e2
    exact hs ⟨x, y, e1, e2⟩

omit [DecidableEq V] in
/-- A Conway 99-graph has 1386 ordered edges. -/
theorem card_darts (h : G.IsSRGWith 99 14 1 2) : Fintype.card G.Dart = 1386 := by
  rw [G.dart_card_eq_twice_card_edges, card_edges h]

/-- A relation on ordered edges which is preserved by parallel transport and holds once holds
everywhere. -/
theorem dart_closed (h : G.IsSRGWith 99 14 1 2) {P : V → V → Prop}
    (hP : ∀ {x y z w}, IsSquare G x y z w → P x y → P w z) {a b : V} (hab : G.Adj a b)
    (h0 : P a b) {x y : V} (hxy : G.Adj x y) : P x y := by
  have key : ∀ {d d' : G.Dart}, (dartTransport G).Reachable d d' → P d.fst d.snd →
      P d'.fst d'.snd := by
    rintro d d' ⟨p⟩
    induction p with
    | nil => exact id
    | cons hadj _ ih =>
      intro hd
      refine ih ?_
      obtain ⟨x, y, z, w, s, h1, h2⟩ := hadj
      have e1 := congrArg Prod.fst h1
      have e2 := congrArg Prod.snd h1
      have e3 := congrArg Prod.fst h2
      have e4 := congrArg Prod.snd h2
      simp only at e1 e2 e3 e4
      rw [e1, e2] at hd
      rw [e3, e4]
      exact hP s hd
  exact key ((dartTransport_connected h).preconnected ⟨(a, b), hab⟩ ⟨(x, y), hxy⟩) h0

end ConwayNinetyNineTransport
