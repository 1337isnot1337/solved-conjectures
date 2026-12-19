import Conjectures.DaviesKangOccupancy.Perturb
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Davies–Kang occupancy: the variance estimates

The derivative of the occupancy under scaling is the variance, and the variance lower bound.
-/

open Finset Filter Topology
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace DaviesKangOccupancy

universe u

variable {V : Type u} [Fintype V]

/-! ### scaling -/

theorem S_scale (G : SimpleGraph V) (x : V → ℝ) (P : Finset V → Prop) (f : Finset V → ℝ)
    (t : ℝ) :
    S G (fun v => t * x v) P f = ∑ I, (if Indep G I ∧ P I then wt x I * f I else 0) * t ^ I.card := by
  rw [S_def]
  apply sum_congr rfl
  intro I _
  split_ifs
  · rw [wt, wt, prod_mul_distrib, prod_const]; ring
  · ring

theorem hasDerivAt_S_scale (G : SimpleGraph V) (x : V → ℝ) (P : Finset V → Prop)
    (f : Finset V → ℝ) :
    HasDerivAt (fun t => S G (fun v => t * x v) P f) (S G x P (fun I => f I * I.card)) 1 := by
  simp_rw [S_scale]
  have : S G x P (fun I => f I * I.card) =
      ∑ I, (if Indep G I ∧ P I then wt x I * f I else 0) * ((I.card : ℕ) * (1 : ℝ) ^ (I.card - 1)) := by
    rw [S_def]
    apply sum_congr rfl
    intro I _
    split_ifs <;> simp; ring
  rw [this]
  apply HasDerivAt.fun_sum
  intro I _
  exact (hasDerivAt_pow I.card 1).const_mul _

theorem sN_scale (G : SimpleGraph V) (x : V → ℝ) (t : ℝ) (v : V) :
    sN G (fun v => t * x v) v = t * sN G x v := by
  rw [sN, sN, mul_sum]

theorem hasDerivAt_occ_scale {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    HasDerivAt (fun t => occ G (fun v => t * x v)) (var G x) 1 := by
  have hZ := Z_pos (G := G) hx
  have h1 := hasDerivAt_S_scale G x (fun _ => True) (fun I => (I.card : ℝ))
  have h2 := hasDerivAt_S_scale G x (fun _ => True) (fun _ => (1 : ℝ))
  have hZ1 : S G (fun v => 1 * x v) (fun _ => True) (fun _ => 1) = Z G x := by
    simp only [one_mul]; rfl
  have hY1 : S G (fun v => 1 * x v) (fun _ => True) (fun I => (I.card : ℝ)) = Y G x := by
    simp only [one_mul]; rfl
  have := h1.div h2 (by rw [hZ1]; exact hZ.ne')
  rw [hZ1, hY1] at this
  convert this using 1
  · funext t; rfl
  unfold var
  have e1 : S G x (fun _ => True) (fun I => (I.card : ℝ) * I.card) = Y2 G x := by
    rw [Y2]; apply S_congr (fun _ _ => Iff.rfl); intro I _ _; ring
  have e2 : S G x (fun _ => True) (fun I => (1 : ℝ) * I.card) = Y G x := by
    rw [Y]; apply S_congr (fun _ _ => Iff.rfl); intro I _ _; ring
  rw [e1, e2]
  field_simp

theorem hasDerivAt_bnd_scale {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    HasDerivAt (fun t => bnd G (fun v => t * x v)) (∑ v, x v / (1 + sN G x v) ^ 2) 1 := by
  have e : (fun t => bnd G (fun v => t * x v)) = fun t => ∑ v, t * x v / (1 + t * sN G x v) := by
    funext t; rw [bnd]; simp_rw [sN_scale]
  rw [e]
  apply HasDerivAt.fun_sum
  intro v _
  have hs := sN_nonneg (G := G) hx v
  have hd : HasDerivAt (fun t => 1 + t * sN G x v) (sN G x v) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).mul_const (sN G x v)).const_add 1
  have hn : HasDerivAt (fun t => t * x v) (x v) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (x v)
  have := hn.div hd (by simp; linarith)
  convert this using 1
  field_simp
  ring

/-- one-sided first-order condition at the right endpoint. -/
theorem deriv_nonpos_of_left_min {φ : ℝ → ℝ} {D : ℝ} (hd : HasDerivAt φ D 1) (h1 : φ 1 = 0)
    {ε : ℝ} (hε : 0 < ε) (hpos : ∀ t, 1 - ε < t → t < 1 → 0 ≤ φ t) : D ≤ 0 := by
  have ht := hd.tendsto_slope_zero_left
  apply le_of_tendsto ht
  have : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Set.Ioo (-ε) 0 :=
    Ioo_mem_nhdsLT (by linarith)
  filter_upwards [this] with t ht
  rw [h1, sub_zero, smul_eq_mul]
  have h0 := hpos (1 + t) (by linarith [ht.1]) (by linarith [ht.2])
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 ht.2.le) h0


/-! ### the variance lower bound -/

/-- `Z_{ij}`: weight of sets avoiding both closed neighbourhoods. -/
def Zij (G : SimpleGraph V) (x : V → ℝ) (i j : V) : ℝ :=
  S G x (fun J => Disjoint J (nb G i) ∧ Disjoint J (nb G j)) (fun _ => 1)

theorem Zij_comm (G : SimpleGraph V) (x : V → ℝ) (i j : V) : Zij G x i j = Zij G x j i :=
  S_congr (fun _ _ => and_comm) (fun _ _ _ => rfl)

theorem Zij_self (G : SimpleGraph V) (x : V → ℝ) (i : V) : Zij G x i i = Zv G x i :=
  S_congr (fun _ _ => and_self_iff) (fun _ _ _ => rfl)

theorem S_mem_mem (G : SimpleGraph V) (x : V → ℝ) (i j : V) :
    S G x (fun I => i ∈ I ∧ j ∈ I) (fun _ => 1) =
      if i = j then x i * Zv G x i else if G.Adj i j then 0 else x i * x j * Zij G x i j := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, ← S_mem]
    exact S_congr (fun _ _ => and_self_iff) (fun _ _ _ => rfl)
  · rw [if_neg hij]
    by_cases ha : G.Adj i j
    · rw [if_pos ha]
      exact S_false (fun I hI h => hI i h.1 j h.2 ha)
    · rw [if_neg ha, S_two_insert G x _ ha hij]
      rfl

theorem S_mem_disj (G : SimpleGraph V) (x : V → ℝ) (i j : V) :
    S G x (fun I => i ∈ I ∧ Disjoint I (nb G j)) (fun _ => 1) =
      if i ∈ nb G j then 0 else x i * Zij G x i j := by
  by_cases h : i ∈ nb G j
  · rw [if_pos h]
    exact S_false (fun I _ hI => disjoint_left.1 hI.2 hI.1 h)
  · rw [if_neg h]
    have e : S G x (fun I => i ∈ I ∧ Disjoint I (nb G j)) (fun _ => 1) =
        S G x (fun I => Disjoint I (nb G j) ∧ i ∈ I) (fun _ => 1) :=
      S_congr (fun _ _ => and_comm) (fun _ _ _ => rfl)
    rw [e, S_insert]
    congr 1
    apply S_congr (fun J _ => ?_) (fun _ _ _ => rfl)
    rw [disjoint_insert_left]
    tauto

/-- the single-site residual `Y_i`. -/
def Yi (G : SimpleGraph V) (x : V → ℝ) (i : V) (I : Finset V) : ℝ :=
  (if i ∈ I then 1 else 0) - x i * (if Disjoint I (nb G i) then 1 else 0)

/-- covariance matrix of the residuals (times `Z`). -/
def Cm (G : SimpleGraph V) (x : V → ℝ) (i j : V) : ℝ :=
  if i = j then x i * (1 + x i) * Zv G x i else if G.Adj i j then x i * x j * Zij G x i j else 0

theorem S_Yi_Yi (G : SimpleGraph V) (x : V → ℝ) (i j : V) :
    S G x (fun _ => True) (fun I => Yi G x i I * Yi G x j I) = Cm G x i j := by
  have e : S G x (fun _ => True) (fun I => Yi G x i I * Yi G x j I) =
      S G x (fun I => i ∈ I ∧ j ∈ I) (fun _ => 1) -
        x j * S G x (fun I => i ∈ I ∧ Disjoint I (nb G j)) (fun _ => 1) -
        x i * S G x (fun I => j ∈ I ∧ Disjoint I (nb G i)) (fun _ => 1) +
        x i * x j * Zij G x i j := by
    simp only [Zij, S_def, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro I _
    simp only [Yi]
    by_cases h1 : Indep G I <;> by_cases h2 : i ∈ I <;> by_cases h3 : j ∈ I <;>
      by_cases h4 : Disjoint I (nb G j) <;> by_cases h5 : Disjoint I (nb G i) <;>
      simp [h1, h2, h3, h4, h5] <;> ring
  rw [e, S_mem_mem, S_mem_disj, S_mem_disj, Cm]
  by_cases hij : i = j
  · subst hij
    simp [self_mem_nb, Zij_self]; ring
  · have hji : j ≠ i := Ne.symm hij
    by_cases ha : G.Adj i j
    · have h1 : i ∈ nb G j := mem_nb.2 (Or.inr ha.symm)
      have h2 : j ∈ nb G i := mem_nb.2 (Or.inr ha)
      simp [hij, ha, h1, h2]
    · have h1 : i ∉ nb G j := by
        rw [mem_nb]; rintro (h | h)
        · exact hij h
        · exact ha h.symm
      have h2 : j ∉ nb G i := by
        rw [mem_nb]; rintro (h | h)
        · exact hji h
        · exact ha h
      simp [hij, ha, h1, h2, Zij_comm G x j i]
      ring

theorem S_Yi (G : SimpleGraph V) (x : V → ℝ) (i : V) :
    S G x (fun _ => True) (fun I => Yi G x i I) = 0 := by
  have e : S G x (fun _ => True) (fun I => Yi G x i I) =
      S G x (fun I => i ∈ I) (fun _ => 1) - x i * Zv G x i := by
    simp only [Zv, S_def, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro I _
    simp only [Yi]
    by_cases h1 : Indep G I <;> by_cases h2 : i ∈ I <;> by_cases h5 : Disjoint I (nb G i) <;>
      simp [h1, h2, h5] <;> ring
  rw [e, S_mem]; ring

theorem S_card_Yi (G : SimpleGraph V) (x : V → ℝ) (i : V) :
    S G x (fun _ => True) (fun I => (I.card : ℝ) * Yi G x i I) = x i * Zv G x i := by
  have e : S G x (fun _ => True) (fun I => (I.card : ℝ) * Yi G x i I) =
      S G x (fun I => True ∧ i ∈ I) (fun I => (I.card : ℝ)) -
        x i * S G x (fun J => Disjoint J (nb G i)) (fun I => (I.card : ℝ)) := by
    simp only [S_def, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro I _
    simp only [Yi]
    by_cases h1 : Indep G I <;> by_cases h2 : i ∈ I <;> by_cases h5 : Disjoint I (nb G i) <;>
      simp [h1, h2, h5] <;> ring
  rw [e, S_insert]
  have e2 : S G x (fun J => Disjoint J (nb G i) ∧ True) (fun J => ((insert i J).card : ℝ)) =
      S G x (fun J => Disjoint J (nb G i)) (fun J => (J.card : ℝ) + 1) := by
    apply S_congr (fun _ _ => by simp)
    intro J _ hJ
    have : i ∉ J := fun h => disjoint_left.1 hJ.1 h (self_mem_nb G i)
    rw [card_insert_of_notMem this]; push_cast; ring
  rw [e2, S_add, Zv]
  ring

/-- the row sum bound: `(1+x_i) Z_i + Σ_{j~i} x_j Z_{ij} ≤ Z`. -/
theorem row_le (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (i : V) :
    (1 + x i) * Zv G x i + ∑ j, (if G.Adj i j then x j * Zij G x i j else 0) ≤ Z G x := by
  have hQ : ∀ j, S G x (fun I => I ∩ nb G i = {j}) (fun _ => 1) =
      if j = i then x i * Zv G x i else if G.Adj i j then x j * Zij G x i j else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, ← S_mem]
      apply S_congr (fun I hI => ?_) (fun _ _ _ => rfl)
      constructor
      · intro h
        have : j ∈ I ∩ nb G j := by rw [h]; exact mem_singleton_self j
        exact (mem_inter.1 this).1
      · intro h
        ext u
        simp only [mem_inter, mem_singleton]
        constructor
        · rintro ⟨hu, hnb⟩
          rcases mem_nb.1 hnb with h' | h'
          · exact h'
          · exact absurd h' (hI j h u hu)
        · rintro rfl; exact ⟨h, self_mem_nb G u⟩
    · rw [if_neg hji]
      by_cases ha : G.Adj i j
      · rw [if_pos ha]
        have hjnb : j ∈ nb G i := mem_nb.2 (Or.inr ha)
        have e : S G x (fun I => I ∩ nb G i = {j}) (fun _ => 1) =
            S G x (fun I => I ∩ nb G i = {j} ∧ j ∈ I) (fun _ => 1) := by
          apply S_congr (fun I _ => ?_) (fun _ _ _ => rfl)
          constructor
          · intro h
            refine ⟨h, ?_⟩
            have : j ∈ I ∩ nb G i := by rw [h]; exact mem_singleton_self j
            exact (mem_inter.1 this).1
          · exact fun h => h.1
        rw [e, S_insert]
        congr 1
        rw [Zij_comm]
        apply S_congr (fun J _ => ?_) (fun _ _ _ => rfl)
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rw [disjoint_left]
          intro u hu hunb
          have : u ∈ insert j J ∩ nb G i := mem_inter.2 ⟨mem_insert_of_mem hu, hunb⟩
          rw [h2, mem_singleton] at this
          subst this
          exact disjoint_left.1 h1 hu (self_mem_nb G u)
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          ext u
          simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hu | hu, hunb⟩
            · exact hu
            · exact absurd hunb (disjoint_left.1 h2 hu)
          · rintro rfl; exact ⟨Or.inl rfl, hjnb⟩
      · rw [if_neg ha]
        apply S_false
        intro I _ h
        have : j ∈ I ∩ nb G i := by rw [h]; exact mem_singleton_self j
        rcases mem_nb.1 (mem_inter.1 this).2 with h' | h'
        · exact hji h'
        · exact ha h'
  have hsum : (1 + x i) * Zv G x i + ∑ j, (if G.Adj i j then x j * Zij G x i j else 0) =
      Zv G x i + ∑ j, S G x (fun I => I ∩ nb G i = {j}) (fun _ => 1) := by
    rw [sum_congr rfl (fun j _ => hQ j)]
    have : ∀ j, (if j = i then x i * Zv G x i else if G.Adj i j then x j * Zij G x i j else 0) =
        (if j = i then x i * Zv G x i else 0) + (if G.Adj i j then x j * Zij G x i j else 0) := by
      intro j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    rw [sum_congr rfl (fun j _ => this j), sum_add_distrib, sum_ite_eq']
    simp; ring
  rw [hsum, Z, Zv]
  simp only [S_def]
  rw [sum_comm, ← sum_add_distrib]
  apply sum_le_sum
  intro I _
  by_cases hI : Indep G I
  · have hw := wt_nonneg hx I
    simp only [hI, true_and, and_true, if_true, mul_one]
    by_cases hex : ∃ j₀, I ∩ nb G i = {j₀}
    · obtain ⟨j₀, hj₀⟩ := hex
      have : ∀ j, (I ∩ nb G i = {j}) ↔ j₀ = j := by
        intro j; rw [hj₀, singleton_inj]
      simp only [this, sum_ite_eq, mem_univ, if_true]
      have hnd : ¬ Disjoint I (nb G i) := by
        rw [disjoint_iff_inter_eq_empty, hj₀]; exact singleton_ne_empty j₀
      simp [hnd]
    · push Not at hex
      simp only [hex, if_false, sum_const_zero, add_zero]
      split_ifs <;> linarith
  · simp [hI]

/-- **Variance lower bound** with the edge correction. -/
theorem var_lower (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    Z G x * (∑ i, x i * vac G x i ^ 2) +
      (1 / 2) * ∑ i, ∑ j, (if G.Adj i j then
        x i * x j * Zij G x i j * (vac G x i - vac G x j) ^ 2 else 0) ≤ Z G x * var G x := by
  have hZ := Z_pos (G := G) hx
  set a := vac G x with ha
  set m := Y G x / Z G x with hm
  -- nonnegativity of the square
  have h0 : 0 ≤ S G x (fun _ => True)
      (fun I => ((I.card : ℝ) - m - ∑ i, a i * Yi G x i I) ^ 2) :=
    S_nonneg hx (fun I _ _ => sq_nonneg _)
  have eq1 : S G x (fun _ => True)
      (fun I => ((I.card : ℝ) - m - ∑ i, a i * Yi G x i I) ^ 2) =
      S G x (fun _ => True) (fun I => (I.card : ℝ) ^ 2) - 2 * m * Y G x + m ^ 2 * Z G x
        - 2 * ∑ i, a i * (x i * Zv G x i - m * 0) + ∑ i, ∑ j, a i * a j * Cm G x i j := by
    have pt : ∀ I : Finset V, ((I.card : ℝ) - m - ∑ i, a i * Yi G x i I) ^ 2 =
        (I.card : ℝ) ^ 2 + (-(2 * m)) * (I.card : ℝ) + m ^ 2 * 1
          + ∑ i, (-(2 * a i)) * ((I.card : ℝ) * Yi G x i I - m * Yi G x i I)
          + ∑ i, ∑ j, (a i * a j) * (Yi G x i I * Yi G x j I) := by
      intro I
      have : (∑ i, a i * Yi G x i I) ^ 2 = ∑ i, ∑ j, (a i * a j) * (Yi G x i I * Yi G x j I) := by
        rw [sq, sum_mul_sum]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
      have h2 : ∑ i, (-(2 * a i)) * ((I.card : ℝ) * Yi G x i I - m * Yi G x i I) =
          -2 * ((I.card : ℝ) - m) * ∑ i, a i * Yi G x i I := by
        rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      rw [this.symm.trans rfl] at *
      rw [h2, ← this]
      ring
    rw [S_congr (fun _ _ => Iff.rfl) (fun I _ _ => pt I)]
    rw [S_add, S_add, S_add, S_add, S_const_mul, S_const_mul, S_sum, S_sum]
    simp_rw [S_sum, S_const_mul, S_sub, S_const_mul, S_card_Yi, S_Yi, S_Yi_Yi]
    rw [← Y, ← Z]
    have h4 : ∑ i, -(2 * a i) * (x i * Zv G x i - m * 0) =
        -(2 * ∑ i, a i * (x i * Zv G x i - m * 0)) := by
      rw [mul_sum, ← sum_neg_distrib]; apply sum_congr rfl; intro i _; ring
    rw [h4]; ring
  have hvar : S G x (fun _ => True) (fun I => (I.card : ℝ) ^ 2) - 2 * m * Y G x + m ^ 2 * Z G x
      = Z G x * var G x := by
    have hZ' := hZ.ne'
    rw [var, ← Y2, hm]; field_simp; ring
  -- the quadratic form
  have hquad : ∑ i, ∑ j, a i * a j * Cm G x i j =
      ∑ i, a i ^ 2 * (x i * ((1 + x i) * Zv G x i +
        ∑ j, (if G.Adj i j then x j * Zij G x i j else 0))) -
      (1 / 2) * ∑ i, ∑ j, (if G.Adj i j then
        x i * x j * Zij G x i j * (a i - a j) ^ 2 else 0) := by
    have e1 : ∀ i j, a i * a j * Cm G x i j =
        (if i = j then a i ^ 2 * (x i * (1 + x i) * Zv G x i) else 0) +
        (if G.Adj i j then (a i ^ 2 + a j ^ 2) / 2 * (x i * x j * Zij G x i j) else 0) -
        (1 / 2) * (if G.Adj i j then x i * x j * Zij G x i j * (a i - a j) ^ 2 else 0) := by
      intro i j
      rw [Cm]
      by_cases h : i = j
      · subst h; rw [if_pos rfl, if_pos rfl, if_neg (G.irrefl), if_neg (G.irrefl)]; ring
      · by_cases ha' : G.Adj i j
        · simp [h, ha']; ring
        · simp [h, ha']
    simp_rw [e1, sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
    simp_rw [← mul_sum]
    have sym : ∑ i, ∑ j, (if G.Adj i j then (a i ^ 2 + a j ^ 2) / 2 * (x i * x j * Zij G x i j)
        else 0) = ∑ i, ∑ j, (if G.Adj i j then a i ^ 2 * (x i * x j * Zij G x i j) else 0) := by
      have s1 : ∑ i, ∑ j, (if G.Adj i j then a j ^ 2 * (x i * x j * Zij G x i j) else 0) =
          ∑ i, ∑ j, (if G.Adj i j then a i ^ 2 * (x i * x j * Zij G x i j) else 0) := by
        rw [sum_comm]
        apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
        by_cases h : G.Adj i j
        · rw [if_pos h, if_pos h.symm, Zij_comm G x i j]; ring
        · have : ¬ G.Adj j i := fun h' => h h'.symm
          simp [h, this]
      have s2 : ∑ i, ∑ j, (if G.Adj i j then (a i ^ 2 + a j ^ 2) / 2 * (x i * x j * Zij G x i j)
          else 0) = (1 / 2) * (∑ i, ∑ j, (if G.Adj i j then a i ^ 2 * (x i * x j * Zij G x i j)
          else 0) + ∑ i, ∑ j, (if G.Adj i j then a j ^ 2 * (x i * x j * Zij G x i j) else 0)) := by
        rw [← sum_add_distrib, mul_sum]
        apply sum_congr rfl; intro i _
        rw [← sum_add_distrib, mul_sum]
        apply sum_congr rfl; intro j _
        split_ifs <;> ring
      rw [s2, s1]; ring
    rw [sym, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [mul_add, mul_sum]
    congr 1
    · ring
    · apply sum_congr rfl; intro j _; split_ifs <;> ring
  -- combine
  have hrow : ∀ i, a i ^ 2 * (x i * ((1 + x i) * Zv G x i +
      ∑ j, (if G.Adj i j then x j * Zij G x i j else 0))) ≤ a i ^ 2 * (x i * Z G x) := by
    intro i
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (row_le G hx i) (hx i)
  have hlin : ∑ i, a i * (x i * Zv G x i - m * 0) = Z G x * ∑ i, x i * a i ^ 2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [ha, vac]; field_simp; ring
  have hsumrow := sum_le_sum (fun i (_ : i ∈ univ) => hrow i)
  have hrow2 : ∑ i, a i ^ 2 * (x i * Z G x) = Z G x * ∑ i, x i * a i ^ 2 := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  rw [eq1, hvar, hquad, hlin] at h0
  linarith

end DaviesKangOccupancy
