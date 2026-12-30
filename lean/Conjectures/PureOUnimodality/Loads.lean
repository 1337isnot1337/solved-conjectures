import Conjectures.PureOUnimodality.Charge

/-!
# Loads of the seven types of cubics

The second case of the proof of inequality (1) in Section 3 of the written proof: every cubic divides
at least two of the quartics.
-/

namespace PureOUnimodality

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] [Fintype V] {K : Finset V} {Z Q : Finset (Multiset V)}

theorem load_le {m : Multiset V} (c : ℚ) (e : V → ℚ)
    (h : ∀ v ∈ Xs Q m, 1 / (tw K Q (v ::ₘ m) : ℚ) ≤ c + if v ∈ m then e v else 0) :
    load K Z Q m ≤ ∑ v ∈ m.toFinset, (part K Z Q m v + if v ∈ Xs Q m then e v else 0) +
      (Xs Q m).card * c := by
  have h1 := sum_le_sum h
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter] at h1
  have h2 : (Xs Q m).filter (· ∈ m) = m.toFinset.filter (· ∈ Xs Q m) := by
    ext v
    simp only [mem_filter, Multiset.mem_toFinset]
    tauto
  rw [h2, sum_filter] at h1
  rw [load, sum_add_distrib]
  linarith

section
variable (hZ : ∀ m ∈ sh Q, oc K m = 0 → sh {m} ⊆ Z)
include hZ

theorem part_le_erase {m : Multiset V} (hm : m ∈ Tc K Q) {v : V} (hv : v ∈ m) :
    part K Z Q m v ≤ (gam K (m.erase v) : ℚ) / (insert v (Xs Q m)).card := by
  have h := part_le_insert (K := K) (Z := Z) (Q := Q) (u := m.erase v) (v := v) hZ
    (by rwa [Multiset.cons_erase hv])
  rwa [Multiset.cons_erase hv] at h

theorem part_le_card {m : Multiset V} (hm : m ∈ Tc K Q) {v : V} (hv : v ∈ m)
    (h0 : 0 < (Xs Q m).card) : part K Z Q m v ≤ (gam K (m.erase v) : ℚ) / (Xs Q m).card :=
  (part_le_erase hZ hm hv).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by exact_mod_cast h0) (by exact_mod_cast card_le_card (subset_insert _ _)))

/-- The bound with a sharper estimate when `v` is not in `Xs Q m`. -/
theorem part_le_succ {m : Multiset V} (hm : m ∈ Tc K Q) {v : V} (hv : v ∈ m) (h : v ∉ Xs Q m) :
    part K Z Q m v ≤ (gam K (m.erase v) : ℚ) / ((Xs Q m).card + 1) := by
  have := part_le_erase hZ hm hv
  rw [card_insert_of_notMem h] at this
  exact_mod_cast this
end

theorem gam_pair (p q : V) : gam K ({p, q} : Multiset V) =
    if p = q then (if p ∈ K then 2 else 5) else
      if p ∈ K then (if q ∈ K then 0 else 6) else if q ∈ K then 6 else 3 := by
  have h1 : oc K ({p, q} : Multiset V) = (if q ∈ K then 0 else 1) + if p ∈ K then 0 else 1 := by
    rw [Multiset.insert_eq_cons, oc_cons, ← Multiset.cons_zero, oc_cons]
    simp [oc]
  have h2 : (({p, q} : Multiset V).toFinset.card = 1) ↔ p = q := by
    have : ({p, q} : Multiset V).toFinset = {p, q} := by ext; simp
    rw [this]
    constructor
    · intro h
      by_contra hne
      rw [card_pair hne] at h
      omega
    · rintro rfl; simp
  unfold gam
  simp only [h1, h2]
  by_cases hp : p ∈ K <;> by_cases hq : q ∈ K <;> by_cases hpq : p = q <;> simp_all

theorem oc_triple (p q r : V) : oc K ({p, q, r} : Multiset V) =
    (if r ∈ K then 0 else 1) + (if q ∈ K then 0 else 1) + if p ∈ K then 0 else 1 := by
  rw [Multiset.insert_eq_cons, oc_cons, Multiset.insert_eq_cons, oc_cons, ← Multiset.cons_zero,
    oc_cons]
  simp [oc]

theorem erase_1 (p q r : V) : ({p, q, r} : Multiset V).erase p = {q, r} := by
  rw [Multiset.insert_eq_cons, Multiset.erase_cons_head]

theorem erase_2 (p q r : V) : ({p, q, r} : Multiset V).erase q = {p, r} := by
  rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_swap,
    Multiset.erase_cons_head, Multiset.insert_eq_cons]

theorem erase_3 (p q r : V) : ({p, q, r} : Multiset V).erase r = {p, q} := by
  rw [Multiset.pair_comm q r, erase_2]

section types
variable (hZ : ∀ m ∈ sh Q, oc K m = 0 → sh {m} ⊆ Z) {n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ 12)
include hZ hn2 hn

theorem load_yzt {y z t : V} (hy : y ∉ K) (hz : z ∉ K) (ht : t ∉ K) (hyz : y ≠ z) (hyt : y ≠ t)
    (hzt : z ≠ t) (hm : ({y, z, t} : Multiset V) ∈ Tc K Q) (hX : (Xs Q {y, z, t}).card = n) :
    load K Z Q {y, z, t} ≤ 7 := by
  have hc : ({y, z, t} : Multiset V).toFinset = {y, z, t} := by ext; simp
  have h0 := load_le (K := K) (Z := Z) (Q := Q) (m := {y, z, t}) (1 / 3) (fun _ => 0) fun v hv => by
    refine (share_le hm hv (k := 3) (by norm_num) ?_).trans (by simp)
    rw [oc_triple, hc, card_eq_three.2 ⟨y, z, t, hyz, hyt, hzt, rfl⟩]
    simp only [hy, hz, ht, ite_false]
    split_ifs <;> omega
  have p1 := part_le_card hZ hm (v := y) (by simp) (by omega)
  have p2 := part_le_card hZ hm (v := z) (by simp) (by omega)
  have p3 := part_le_card hZ hm (v := t) (by simp) (by omega)
  rw [erase_1, gam_pair, hX] at p1
  rw [erase_2, gam_pair, hX] at p2
  rw [erase_3, gam_pair, hX] at p3
  simp only [hy, hz, ht, hyz, hyt, hzt, ite_false] at p1 p2 p3
  rw [hc, sum_insert (by simp [hyz, hyt]), sum_insert (by simp [hzt]), sum_singleton, hX] at h0
  simp only [ite_self] at h0
  interval_cases n <;> norm_num [-Multiset.insert_eq_cons] at p1 p2 p3 h0 <;> linarith

theorem load_yyz {y z : V} (hy : y ∉ K) (hz : z ∉ K) (hyz : y ≠ z)
    (hm : ({y, y, z} : Multiset V) ∈ Tc K Q) (hX : (Xs Q {y, y, z}).card = n) :
    load K Z Q {y, y, z} ≤ 5 := by
  have hc : ({y, y, z} : Multiset V).toFinset = {y, z} := by ext; simp
  have h0 := load_le (K := K) (Z := Z) (Q := Q) (m := {y, y, z}) (1 / 3) (fun _ => 1 / 6)
      fun v hv => by
    by_cases hvm : v ∈ ({y, y, z} : Multiset V)
    · refine (share_le hm hv (k := 2) (by norm_num) ?_).trans (by rw [ite_eq_left hvm]; norm_num)
      rw [oc_triple, hc, card_pair hyz]
      simp only [hy, hz, ite_false]
      split_ifs <;> omega
    · refine (share_le hm hv (k := 3) (by norm_num) ?_).trans (by rw [ite_eq_right hvm]; norm_num)
      rw [oc_triple, hc, card_pair hyz, ite_eq_right hvm]
      simp only [hy, hz, ite_false]
      split_ifs <;> omega
  have p1 := part_le_card hZ hm (v := y) (by simp) (by omega)
  have p2 := part_le_card hZ hm (v := z) (by simp) (by omega)
  rw [erase_1, gam_pair, hX] at p1
  rw [erase_3, gam_pair, hX] at p2
  simp only [hy, hz, hyz, ite_false, ite_true] at p1 p2
  rw [hc, sum_pair hyz, hX] at h0
  have q1 : (if y ∈ Xs Q {y, y, z} then (1 / 6 : ℚ) else 0) ≤ 1 / 6 := by split_ifs <;> norm_num
  have q2 : (if z ∈ Xs Q {y, y, z} then (1 / 6 : ℚ) else 0) ≤ 1 / 6 := by split_ifs <;> norm_num
  interval_cases n <;> norm_num [-Multiset.insert_eq_cons] at p1 p2 h0 q1 q2 <;> linarith

theorem load_yyy {y : V} (hy : y ∉ K) (hm : ({y, y, y} : Multiset V) ∈ Tc K Q)
    (hX : (Xs Q {y, y, y}).card = n) : load K Z Q {y, y, y} ≤ 7 := by
  have hc : ({y, y, y} : Multiset V).toFinset = {y} := by ext; simp
  have h0 := load_le (K := K) (Z := Z) (Q := Q) (m := {y, y, y}) (1 / 2) (fun _ => 1 / 2)
      fun v hv => by
    by_cases hvm : v ∈ ({y, y, y} : Multiset V)
    · refine (share_le hm hv (k := 1) (by norm_num) ?_).trans (by rw [ite_eq_left hvm]; norm_num)
      rw [oc_triple, hc, card_singleton]
      simp only [hy, ite_false]
      split_ifs <;> omega
    · refine (share_le hm hv (k := 2) (by norm_num) ?_).trans (by rw [ite_eq_right hvm]; norm_num)
      rw [oc_triple, hc, card_singleton, ite_eq_right hvm]
      simp only [hy, ite_false]
      split_ifs <;> omega
  have p1 := part_le_card hZ hm (v := y) (by simp) (by omega)
  rw [erase_1, gam_pair, hX] at p1
  simp only [hy, ite_false, ite_true] at p1
  rw [hc, sum_singleton, hX] at h0
  have q1 : (if y ∈ Xs Q {y, y, y} then (1 / 2 : ℚ) else 0) ≤ 1 / 2 := by split_ifs <;> norm_num
  interval_cases n <;> norm_num [-Multiset.insert_eq_cons] at p1 h0 q1 <;> linarith

theorem load_ayy {a y : V} (ha : a ∈ K) (hy : y ∉ K)
    (hm : ({a, y, y} : Multiset V) ∈ Tc K Q) (hX : (Xs Q {a, y, y}).card = n) :
    load K Z Q {a, y, y} ≤ 13 / 2 ∧
      (a ∉ Xs Q {a, y, y} → n = 2 → load K Z Q {a, y, y} ≤ 11 / 2) := by
  have hay : a ≠ y := fun h => hy (h ▸ ha)
  have hc : ({a, y, y} : Multiset V).toFinset = {a, y} := by ext; simp
  have h0 := load_le (K := K) (Z := Z) (Q := Q) (m := {a, y, y}) (1 / 3) (fun _ => 1 / 6)
      fun v hv => by
    by_cases hvm : v ∈ ({a, y, y} : Multiset V)
    · refine (share_le hm hv (k := 2) (by norm_num) ?_).trans (by rw [ite_eq_left hvm]; norm_num)
      rw [oc_triple, hc, card_pair hay]
      simp only [hy, ha, ite_false, ite_true]
      split_ifs <;> omega
    · refine (share_le hm hv (k := 3) (by norm_num) ?_).trans (by rw [ite_eq_right hvm]; norm_num)
      rw [oc_triple, hc, card_pair hay, ite_eq_right hvm]
      simp only [hy, ha, ite_false, ite_true]
      split_ifs <;> omega
  have p1 := part_le_card hZ hm (v := a) (by simp) (by omega)
  have p2 := part_le_card hZ hm (v := y) (by simp) (by omega)
  have p1' := part_le_succ hZ hm (v := a) (by simp)
  rw [erase_1, gam_pair, hX] at p1 p1'
  rw [erase_2, gam_pair, hX] at p2
  simp only [hy, ha, hay, ite_false, ite_true] at p1 p2 p1'
  rw [hc, sum_pair hay, hX] at h0
  have q1 : (if a ∈ Xs Q {a, y, y} then (1 / 6 : ℚ) else 0) ≤ 1 / 6 := by split_ifs <;> norm_num
  have q2 : (if y ∈ Xs Q {a, y, y} then (1 / 6 : ℚ) else 0) ≤ 1 / 6 := by split_ifs <;> norm_num
  constructor
  · interval_cases n <;> norm_num [-Multiset.insert_eq_cons] at p1 p2 h0 q1 q2 <;> linarith
  · rintro haX rfl
    have p1' := p1' haX
    rw [ite_eq_right haX] at h0
    norm_num [-Multiset.insert_eq_cons] at p1' p2 h0 q2
    linarith

theorem load_yab {y a b : V} (hy : y ∉ K) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b)
    (hm : ({y, a, b} : Multiset V) ∈ Tc K Q) (hX : (Xs Q {y, a, b}).card = n) :
    load K Z Q {y, a, b} ≤ 7 := by
  have hya : y ≠ a := fun h => hy (h ▸ ha)
  have hyb : y ≠ b := fun h => hy (h ▸ hb)
  have hc : ({y, a, b} : Multiset V).toFinset = {y, a, b} := by ext; simp
  have h0 := load_le (K := K) (Z := Z) (Q := Q) (m := {y, a, b}) (1 / 3)
      (fun v => if v = y then 0 else 1 / 6) fun v hv => by
    have hcc : ({y, a, b} : Finset V).card = 3 := card_eq_three.2 ⟨y, a, b, hya, hyb, hab, rfl⟩
    by_cases hvy : v = y
    · subst hvy
      refine (share_le hm hv (k := 3) (by norm_num) ?_).trans (by simp)
      rw [oc_triple, hc, hcc]
      simp [hy, ha, hb]
    · by_cases hvm : v ∈ ({y, a, b} : Multiset V)
      · refine (share_le hm hv (k := 2) (by norm_num) ?_).trans
          (by rw [ite_eq_left hvm, ite_eq_right hvy]; norm_num)
        rw [oc_triple, hc, hcc]
        simp only [hy, ha, hb, ite_false, ite_true]
        split_ifs <;> omega
      · refine (share_le hm hv (k := 3) (by norm_num) ?_).trans
          (by rw [ite_eq_right hvm]; norm_num)
        rw [oc_triple, hc, hcc, ite_eq_right hvm]
        simp only [hy, ha, hb, ite_false, ite_true]
        split_ifs <;> omega
  have p1 := part_le_card hZ hm (v := y) (by simp) (by omega)
  have p2 := part_le_card hZ hm (v := a) (by simp) (by omega)
  have p3 := part_le_card hZ hm (v := b) (by simp) (by omega)
  rw [erase_1, gam_pair, hX] at p1
  rw [erase_2, gam_pair, hX] at p2
  rw [erase_3, gam_pair, hX] at p3
  simp only [hy, ha, hb, hya, hyb, hab, ite_false, ite_true] at p1 p2 p3
  rw [hc, sum_insert (by simp [hya, hyb]), sum_insert (by simp [hab]), sum_singleton, hX] at h0
  simp only [hya.symm, hyb.symm, ite_true, ite_false, ite_self] at h0
  have q1 : (if a ∈ Xs Q {y, a, b} then (1 / 6 : ℚ) else 0) ≤ 1 / 6 := by split_ifs <;> norm_num
  have q2 : (if b ∈ Xs Q {y, a, b} then (1 / 6 : ℚ) else 0) ≤ 1 / 6 := by split_ifs <;> norm_num
  interval_cases n <;> norm_num [-Multiset.insert_eq_cons] at p1 p2 p3 h0 q1 q2 <;> linarith

theorem load_yaa {y a : V} (hK : (Kᶜ).card = 7) (hy : y ∉ K) (ha : a ∈ K)
    (hm : ({y, a, a} : Multiset V) ∈ Tc K Q) (hX : (Xs Q {y, a, a}).card = n) :
    load K Z Q {y, a, a} ≤ 7 := by
  have hya : y ≠ a := fun h => hy (h ▸ ha)
  have hc : ({y, a, a} : Multiset V).toFinset = {y, a} := by ext; simp
  have p2 := part_le_card hZ hm (v := a) (by simp) (by omega)
  rw [erase_2, gam_pair, hX] at p2
  simp only [hy, ha, hya, ite_false, ite_true] at p2
  by_cases hN : ({a, a} : Multiset V) ∈ Nq K Z Q
  · -- all variables of `Xs` are outer
    have hout : ∀ v ∈ Xs Q {y, a, a}, v ∉ K := fun v hv hvK => by
      have h1 : y ::ₘ v ::ₘ {a, a} ∈ Q := by
        rw [Multiset.cons_swap]; exact mem_Xs.1 hv
      have h2 := (mem_filter.1 (cons_mem_Tc hZ hN h1)).2
      apply h2
      rw [oc_eq_zero]
      simp [hvK, ha]
    have hn7 : n ≤ 7 := by
      rw [← hX, ← hK]
      exact card_le_card fun v hv => mem_compl.2 (hout v hv)
    have h0 := load_le (K := K) (Z := Z) (Q := Q) (m := {y, a, a}) (1 / 3) (fun _ => 1 / 6)
        fun v hv => by
      have hvK := hout v hv
      by_cases hvm : v ∈ ({y, a, a} : Multiset V)
      · refine (share_le hm hv (k := 2) (by norm_num) ?_).trans (by rw [ite_eq_left hvm]; norm_num)
        rw [oc_triple, hc, card_pair hya]
        simp only [hy, ha, hvK, ite_false, ite_true]
        split_ifs <;> omega
      · refine (share_le hm hv (k := 3) (by norm_num) ?_).trans
          (by rw [ite_eq_right hvm]; norm_num)
        rw [oc_triple, hc, card_pair hya, ite_eq_right hvm]
        simp [hy, ha, hvK]
    have p1 := part_le_card hZ hm (v := y) (by simp) (by omega)
    rw [erase_1, gam_pair, hX] at p1
    simp only [ha, ite_true] at p1
    rw [hc, sum_pair hya, hX] at h0
    have q1 : (if y ∈ Xs Q {y, a, a} then (1 / 6 : ℚ) else 0) ≤ 1 / 6 := by split_ifs <;> norm_num
    have q2 : (if a ∈ Xs Q {y, a, a} then (1 / 6 : ℚ) else 0) ≤ 1 / 6 := by split_ifs <;> norm_num
    interval_cases n <;> norm_num [-Multiset.insert_eq_cons] at p1 p2 h0 q1 q2 <;> linarith
  · have h0 := load_le (K := K) (Z := Z) (Q := Q) (m := {y, a, a}) (1 / 2)
        (fun v => if v = y then 0 else 1 / 2) fun v hv => by
      by_cases hvy : v = y
      · subst hvy
        refine (share_le hm hv (k := 2) (by norm_num) ?_).trans (by simp)
        rw [oc_triple, hc, card_pair hya]
        simp [hy, ha]
      · by_cases hvm : v ∈ ({y, a, a} : Multiset V)
        · refine (share_le hm hv (k := 1) (by norm_num) ?_).trans
            (by rw [ite_eq_left hvm, ite_eq_right hvy]; norm_num)
          rw [oc_triple, hc, card_pair hya]
          split_ifs <;> omega
        · refine (share_le hm hv (k := 2) (by norm_num) ?_).trans
            (by rw [ite_eq_right hvm]; norm_num)
          rw [oc_triple, hc, card_pair hya, ite_eq_right hvm]
          split_ifs <;> omega
    have p1 : part K Z Q {y, a, a} y = 0 := by rw [part, erase_1, ite_eq_right hN]
    rw [hc, sum_pair hya, hX, p1] at h0
    simp only [hya.symm, ite_true, ite_false, ite_self] at h0
    have q1 : (if a ∈ Xs Q {y, a, a} then (1 / 2 : ℚ) else 0) ≤ 1 / 2 := by split_ifs <;> norm_num
    interval_cases n <;> norm_num [-Multiset.insert_eq_cons] at p2 h0 q1 <;> linarith

/-- The general bound for the last type. -/
theorem load_ayz_le {a y z : V} (ha : a ∈ K) (hy : y ∉ K) (hz : z ∉ K) (hyz : y ≠ z)
    (hm : ({a, y, z} : Multiset V) ∈ Tc K Q) (hX : (Xs Q {a, y, z}).card = n) :
    load K Z Q {a, y, z} ≤ part K Z Q {a, y, z} a + part K Z Q {a, y, z} y +
      part K Z Q {a, y, z} z + n / 4 + (if a ∈ Xs Q {a, y, z} then 1 / 12 else 0) +
      (if y ∈ Xs Q {a, y, z} then 1 / 12 else 0) + (if z ∈ Xs Q {a, y, z} then 1 / 12 else 0) := by
  have hay : a ≠ y := fun h => hy (h ▸ ha)
  have haz : a ≠ z := fun h => hz (h ▸ ha)
  have hc : ({a, y, z} : Multiset V).toFinset = {a, y, z} := by ext; simp
  have h0 := load_le (K := K) (Z := Z) (Q := Q) (m := {a, y, z}) (1 / 4) (fun _ => 1 / 12)
      fun v hv => by
    have hcc : ({a, y, z} : Finset V).card = 3 := card_eq_three.2 ⟨a, y, z, hay, haz, hyz, rfl⟩
    by_cases hvm : v ∈ ({a, y, z} : Multiset V)
    · refine (share_le hm hv (k := 3) (by norm_num) ?_).trans (by rw [ite_eq_left hvm]; norm_num)
      rw [oc_triple, hc, hcc]
      simp only [hy, ha, hz, ite_false, ite_true]
      split_ifs <;> omega
    · refine (share_le hm hv (k := 4) (by norm_num) ?_).trans (by rw [ite_eq_right hvm]; norm_num)
      rw [oc_triple, hc, hcc, ite_eq_right hvm]
      simp only [hy, ha, hz, ite_false, ite_true]
      split_ifs <;> omega
  rw [hc, sum_insert (by simp [hay, haz]), sum_insert (by simp [hyz]), sum_singleton, hX] at h0
  linarith

/-- For the last type, the load exceeds `7` only if `Xs` consists of two of the three variables. -/
theorem load_ayz {a y z : V} (ha : a ∈ K) (hy : y ∉ K) (hz : z ∉ K) (hyz : y ≠ z)
    (hm : ({a, y, z} : Multiset V) ∈ Tc K Q) (hX : (Xs Q {a, y, z}).card = n) :
    load K Z Q {a, y, z} ≤ 7 ∨ load K Z Q {a, y, z} ≤ 23 / 3 ∧ n = 2 ∧
      (Xs Q {a, y, z} = {y, z} ∨ Xs Q {a, y, z} = {a, y} ∨ Xs Q {a, y, z} = {a, z}) := by
  have hay : a ≠ y := fun h => hy (h ▸ ha)
  have haz : a ≠ z := fun h => hz (h ▸ ha)
  have h0 := load_ayz_le hZ hn2 hn ha hy hz hyz hm hX
  have p1 := part_le_card hZ hm (v := a) (by simp) (by omega)
  have p2 := part_le_card hZ hm (v := y) (by simp) (by omega)
  have p3 := part_le_card hZ hm (v := z) (by simp) (by omega)
  have p1' := part_le_succ hZ hm (v := a) (by simp)
  have p2' := part_le_succ hZ hm (v := y) (by simp)
  have p3' := part_le_succ hZ hm (v := z) (by simp)
  rw [erase_1, gam_pair, hX] at p1 p1'
  rw [erase_2, gam_pair, hX] at p2 p2'
  rw [erase_3, gam_pair, hX] at p3 p3'
  simp only [hy, ha, hz, hay, haz, hyz, ite_false, ite_true] at p1 p2 p3 p1' p2' p3'
  rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | h3
  · have key : ∀ p q : V, p ≠ q → p ∈ Xs Q {a, y, z} → q ∈ Xs Q {a, y, z} →
        Xs Q {a, y, z} = {p, q} := fun p q hpq hp hq =>
      (eq_of_subset_of_card_le (insert_subset hp (singleton_subset_iff.2 hq))
        (by rw [hX, card_pair hpq])).symm
    by_cases h1 : a ∈ Xs Q {a, y, z} <;> by_cases h2 : y ∈ Xs Q {a, y, z} <;>
      by_cases h3 : z ∈ Xs Q {a, y, z}
    · exfalso
      have := key a y hay h1 h2
      rw [this] at h3
      simp [haz.symm, hyz.symm] at h3
    · right
      have p3' := p3' h3
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3] at h0
      refine ⟨?_, rfl, Or.inr (Or.inl (key a y hay h1 h2))⟩
      norm_num [-Multiset.insert_eq_cons] at p1 p2 p3' h0
      linarith
    · right
      have p2' := p2' h2
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h3] at h0
      refine ⟨?_, rfl, Or.inr (Or.inr (key a z haz h1 h3))⟩
      norm_num [-Multiset.insert_eq_cons] at p1 p2' p3 h0
      linarith
    · left
      have p2' := p2' h2
      have p3' := p3' h3
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3] at h0
      norm_num [-Multiset.insert_eq_cons] at p1 p2' p3' h0
      linarith
    · right
      have p1' := p1' h1
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3] at h0
      refine ⟨?_, rfl, Or.inl (key y z hyz h2 h3)⟩
      norm_num [-Multiset.insert_eq_cons] at p1' p2 p3 h0
      linarith
    · left
      have p1' := p1' h1
      have p3' := p3' h3
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3] at h0
      norm_num [-Multiset.insert_eq_cons] at p1' p2 p3' h0
      linarith
    · left
      have p1' := p1' h1
      have p2' := p2' h2
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at h0
      norm_num [-Multiset.insert_eq_cons] at p1' p2' p3 h0
      linarith
    · left
      have p1' := p1' h1
      have p2' := p2' h2
      have p3' := p3' h3
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at h0
      norm_num [-Multiset.insert_eq_cons] at p1' p2' p3' h0
      linarith
  · left
    have q1 : (if a ∈ Xs Q {a, y, z} then (1 / 12 : ℚ) else 0) ≤ 1 / 12 := by
      split_ifs <;> norm_num
    have q2 : (if y ∈ Xs Q {a, y, z} then (1 / 12 : ℚ) else 0) ≤ 1 / 12 := by
      split_ifs <;> norm_num
    have q3 : (if z ∈ Xs Q {a, y, z} then (1 / 12 : ℚ) else 0) ≤ 1 / 12 := by
      split_ifs <;> norm_num
    interval_cases n <;> norm_num [-Multiset.insert_eq_cons] at p1 p2 p3 h0 q1 q2 q3 <;> linarith

end types

end PureOUnimodality
