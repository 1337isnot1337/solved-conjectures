import Conjectures.SpanningCubeDesign
import Conjectures.SpanningCubeColumns

/-! # Choosing a level for every word

Independent columns are attached to the sample indices. A window fails when
its columns have too few common neighbors. Failures are rare enough to raise
the level of nearby words past them, and the resulting level is still zero for
almost all words. It does not depend on the columns of level zero.

This follows Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026), Section 6.
-/

noncomputable section
open scoped Classical
open Finset Real

namespace SpanningCube

variable {n D L : ℕ}

/-- The index sets from `exists_design`. -/
structure Design (n D L : ℕ) (I : Type) [Fintype I] where
  lev : I → ℕ
  F : ℕ → W n → Finset I
  l : W n → ℕ
  lev_le : ∀ a, lev a ≤ L
  l_le : ∀ y, l y ≤ L
  l_lip : ∀ y z, hammingDist y z ≤ 2 → l y ≤ l z + 1
  l_count : ∀ i, (#{y | i < l y} : ℝ) ≤ xi D i * 2 ^ n
  lev_F : ∀ i y, ∀ a ∈ F i y, lev a = i
  F_card : ∀ i ≤ L, ∀ y, l y ≤ i → 4 * (D : ℝ) ^ 4 * D ^ i ≤ #(F i y)
  ball_card : ∀ i s y, (#{a | ∃ z, hammingDist y z ≤ 2 * s ∧ a ∈ win F i z} : ℝ) ≤
    (D : ℝ) ^ 7 * D ^ i * D ^ s
  use_card : ∀ i a, (#{y | a ∈ win F i y} : ℝ) ≤ (25 / 26) ^ n * 2 ^ n

/-- The column sets from `exists_columns`. -/
structure Columns (R : W n → W n → Prop) (D L : ℕ) where
  S : ℕ → Finset (W n)
  zero : S 0 = univ
  mono : ∀ i j, i ≤ j → S j ⊆ S i
  card : ∀ i ≤ L, exp (-(10 * i)) * 2 ^ n ≤ #(S i)
  thin : ∀ i, 2 ≤ i → i ≤ L → ∀ s : ℕ, s ≤ D ^ (7 + i) →
    E (law fun _ : Fin s => unif univ)
      (fun v => ind (∀ k, v k ∈ S (i - 1)) * ind (Thin R (D ^ i) Set.univ v)) ≤
      exp (-((D : ℝ) ^ 10 * i * D ^ i))

lemma thin_congr {R : W n → W n → Prop} {t : ℝ} {K K' : Type*} {J : Set K} {J' : Set K'}
    {v : K → W n} {v' : K' → W n} (h : ∀ a, (∀ k ∈ J, R a (v k)) ↔ ∀ k ∈ J', R a (v' k)) :
    Thin R t J v ↔ Thin R t J' v' := by
  refine iff_of_eq (congrArg (fun s : ℕ => (s : ℝ) < exp (-t) * 2 ^ n) (le_antisymm
    (card_le_card fun a ha => ?_) (card_le_card fun a ha => ?_)))
  · exact mem_filter.mpr ⟨mem_univ _, (h a).mp (mem_filter.mp ha).2⟩
  · exact mem_filter.mpr ⟨mem_univ _, (h a).mpr (mem_filter.mp ha).2⟩

namespace Design
variable {I : Type} [Fintype I] (X : Design n D L I)

/-- The window of a word at a level. -/
def J (i : ℕ) (y : W n) : Finset I := win X.F i y

lemma mem_J {i j : ℕ} {y z : W n} (h : hammingDist y z ≤ 2) (h1 : j ≤ i + 1) (h2 : i ≤ j + 1)
    {a : I} (ha : a ∈ X.F j z) : a ∈ X.J i y :=
  mem_filter.mpr ⟨mem_univ _, j, z, h, h1, h2, ha⟩

lemma F_sub (i : ℕ) (y : W n) : X.F i y ⊆ X.J i y :=
  fun _ ha => X.mem_J (by simp) (by omega) (by omega) ha

lemma J_lev {i : ℕ} {y : W n} {a : I} (ha : a ∈ X.J i y) : X.lev a ≤ i + 1 ∧ i ≤ X.lev a + 1 := by
  obtain ⟨j, z, _, h1, h2, h3⟩ := (mem_filter.mp ha).2
  rw [X.lev_F j z a h3]; exact ⟨h1, h2⟩

lemma J_card (i : ℕ) (y : W n) : #(X.J i y) ≤ D ^ (7 + i) := by
  have a := X.ball_card i 0 y
  have b : X.J i y ⊆ ({a | ∃ z, hammingDist y z ≤ 2 * 0 ∧ a ∈ win X.F i z} : Finset I) :=
    fun a ha => mem_filter.mpr ⟨mem_univ _, y, by simp, ha⟩
  have := (Nat.cast_le (α := ℝ).mpr (card_le_card b)).trans a
  rw [pow_zero, mul_one, ← pow_add] at this
  exact_mod_cast this

/-- A window whose columns have too few common neighbors. -/
def Fails (R : W n → W n → Prop) (V : I → W n) (i : ℕ) (z : W n) : Prop :=
  2 ≤ i ∧ Thin R (D ^ i) (X.J i z : Set I) V

/-- The level assigned to a word. -/
def height (R : W n → W n → Prop) (V : I → W n) (y : W n) : ℕ :=
  max (X.l y) ((range (L + 1)).sup fun i => univ.sup fun z =>
    if X.Fails R V i z then i + 1 - (hammingDist y z + 1) / 2 else 0)

variable (R : W n → W n → Prop) (V : I → W n)

lemma le_height {j : ℕ} (hj : 1 ≤ j) (y : W n) : j ≤ X.height R V y ↔
    j ≤ X.l y ∨ ∃ i z, i ≤ L ∧ X.Fails R V i z ∧ j + (hammingDist y z + 1) / 2 ≤ i + 1 := by
  have hj' : ⊥ < j := hj
  rw [height, le_max_iff, Finset.le_sup_iff hj']
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, hi, h⟩
    obtain ⟨z, _, h⟩ := (Finset.le_sup_iff hj').mp h
    split_ifs at h with hf
    · exact ⟨i, z, by simpa [Nat.lt_succ_iff] using hi, hf, by omega⟩
    · omega
  · rintro ⟨i, z, hi, hf, h⟩
    refine ⟨i, mem_range.mpr (by omega), (Finset.le_sup_iff hj').mpr ⟨z, mem_univ _, ?_⟩⟩
    rw [ite_eq_left hf]; omega

lemma l_le_height (y : W n) : X.l y ≤ X.height R V y := le_max_left _ _

lemma height_lip {y z : W n} (h : hammingDist y z ≤ 2) :
    X.height R V y ≤ X.height R V z + 1 := by
  by_contra hn
  have h1 : 1 ≤ X.height R V z + 1 := by omega
  have := (X.le_height R V (j := X.height R V z + 2) (by omega) y).mp (by omega)
  have : X.height R V z + 1 ≤ X.height R V z := by
    refine (X.le_height R V h1 z).mpr (this.imp (fun a => ?_) ?_)
    · have := X.l_lip y z h; omega
    · rintro ⟨i, w, hi, hf, a⟩
      refine ⟨i, w, hi, hf, ?_⟩
      have := hammingDist_triangle z y w
      rw [hammingDist_comm z y] at this
      omega
  omega

lemma fails_congr {V' : I → W n} (h : ∀ a, 1 ≤ X.lev a → V a = V' a) (i : ℕ) (z : W n) :
    X.Fails R V i z ↔ X.Fails R V' i z := by
  refine and_congr_right fun hi => thin_congr fun a => forall₂_congr fun k hk => ?_
  rw [h k (by have := X.J_lev (mem_coe.mp hk); omega)]

/-- The level is unchanged when the columns of level zero are replaced. -/
lemma height_congr {V' : I → W n} (h : ∀ a, 1 ≤ X.lev a → V a = V' a) :
    X.height R V = X.height R V' := by
  funext y
  simp only [height, X.fails_congr R V h]

/-- All levels are rarely affected by failures. -/
def Calm : Prop := ∀ i, 2 ≤ i → i ≤ L →
  (#{y | ∃ z, hammingDist y z ≤ 2 * i ∧ X.Fails R V i z} : ℝ) ≤ xi D i * 2 ^ n

lemma calm_congr {V' : I → W n} (h : ∀ a, 1 ≤ X.lev a → V a = V' a) (hC : X.Calm R V) :
    X.Calm R V' := by
  intro i h2 hi
  simpa only [X.fails_congr R V h] using hC i h2 hi

variable {R V}

lemma not_fails_top (hC : X.Calm R V) (top : xi D L * 2 ^ n < 1) (z : W n) :
    ¬X.Fails R V L z := by
  intro hf
  have a := hC L hf.1 le_rfl
  have : 0 < #{y | ∃ z, hammingDist y z ≤ 2 * L ∧ X.Fails R V L z} :=
    card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, z, by simp, hf⟩⟩
  have : (1 : ℝ) ≤ #{y | ∃ z, hammingDist y z ≤ 2 * L ∧ X.Fails R V L z} := by exact_mod_cast this
  linarith

lemma height_le (hC : X.Calm R V) (top : xi D L * 2 ^ n < 1) (y : W n) :
    X.height R V y ≤ L := by
  by_contra hn
  rcases (X.le_height R V (j := L + 1) (by omega) y).mp (by omega) with h | ⟨i, z, hi, hf, h⟩
  · have := X.l_le y; omega
  · obtain rfl : i = L := by omega
    exact X.not_fails_top hC top z hf

lemma height_not_fails (hC : X.Calm R V) (top : xi D L * 2 ^ n < 1) (y : W n) :
    ¬X.Fails R V (X.height R V y) y := by
  intro hf
  have := (X.le_height R V (j := X.height R V y + 1) (by omega) y).mpr
    (Or.inr ⟨_, y, X.height_le hC top y, hf, by simp⟩)
  omega

lemma height_count (hD : 10 ^ 24 ≤ D) (hC : X.Calm R V) {j : ℕ} (hj : 1 ≤ j) :
    (#{y | j ≤ X.height R V y} : ℝ) ≤ tau D j * 2 ^ n := by
  have D1 : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast hD
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  let B (i : ℕ) : Finset (W n) := {y | ∃ z, hammingDist y z ≤ 2 * i ∧ X.Fails R V i z}
  let T : Finset ℕ := {i ∈ range (L + 1) | j ≤ i + 1}
  have hB (i) (hi : i ∈ T) : (#(B i) : ℝ) ≤ xi D i * 2 ^ n := by
    have hi := mem_range.mp (mem_filter.mp hi).1
    by_cases h2 : 2 ≤ i
    · exact hC i h2 (by omega)
    · have : B i = ∅ := by
        ext y; simp only [B, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        rintro ⟨z, _, h, _⟩; exact h2 h
      rw [this]; simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (exp_pos _).le m0.le
  have two (i) (hi : j ≤ i + 1) : 2 * xi D i ≤ tau D j * tau D i := by
    have e2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    refine (mul_le_mul_of_nonneg_right e2 (exp_pos _).le).trans ?_
    simp only [tau]
    rw [← exp_add, ← exp_add]
    refine exp_le_exp.mpr ?_
    have a : (D : ℝ) ^ j ≤ D * D ^ i := by
      rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith) hi
    have b : (1 : ℝ) ≤ D ^ i := one_le_pow₀ (by linarith)
    have c : 300 * (D : ℝ) * D ^ i ≤ D ^ 2 * D ^ i := by gcongr; nlinarith
    have d : (1 : ℝ) * D ^ i ≤ D * D ^ i := by gcongr; linarith
    nlinarith
  by_cases hjL : j - 1 ≤ L
  swap
  · have : ({y | j ≤ X.height R V y} : Finset (W n)) = ∅ := by
      ext y
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, X.le_height R V hj]
      rintro (h | ⟨i, z, hi, _, h⟩)
      · have := X.l_le y; omega
      · omega
    rw [this]; simp only [card_empty, Nat.cast_zero]
    exact mul_nonneg (exp_pos _).le m0.le
  have sub : ({y | j ≤ X.height R V y} : Finset (W n)) ⊆
      ({y | j - 1 < X.l y} : Finset (W n)) ∪ T.biUnion B := by
    intro y hy
    rcases (X.le_height R V hj y).mp (mem_filter.mp hy).2 with h | ⟨i, z, hi, hf, h⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega),
        by omega⟩, mem_filter.mpr ⟨mem_univ _, z, by omega, hf⟩⟩)
  have hjT : j - 1 ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
  have c1 : (#{y | j ≤ X.height R V y} : ℝ) ≤ #{y | j - 1 < X.l y} + ∑ i ∈ T, (#(B i) : ℝ) := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
      (add_le_add_right card_biUnion_le _))
  have pos (i) : 0 ≤ xi D i * (2 : ℝ) ^ n := mul_nonneg (exp_pos _).le m0.le
  calc
    _ ≤ xi D (j - 1) * 2 ^ n + ∑ i ∈ T, xi D i * 2 ^ n :=
      c1.trans (add_le_add (X.l_count _) (sum_le_sum hB))
    _ ≤ ∑ i ∈ T, xi D i * 2 ^ n + ∑ i ∈ T, xi D i * 2 ^ n := by
      gcongr
      exact single_le_sum (f := fun i => xi D i * (2 : ℝ) ^ n) (fun i _ => pos i) hjT
    _ = (∑ i ∈ T, 2 * xi D i) * 2 ^ n := by rw [← mul_sum, ← sum_mul]; ring
    _ ≤ (∑ i ∈ T, tau D j * tau D i) * 2 ^ n := by
      refine mul_le_mul_of_nonneg_right (sum_le_sum fun i hi => ?_) m0.le
      exact two i (mem_filter.mp hi).2
    _ ≤ tau D j * 2 ^ n := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (exp_pos _).le ?_) m0.le
      have a : ∑ i ∈ T, tau D i ≤ ∑ i ∈ range (L + 1), tau D i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (exp_pos _).le
      linarith [tau_sum (D := D) (by omega) (L + 1)]

lemma zero_count (hD : 10 ^ 24 ≤ D) (hC : X.Calm R V) :
    99 / 100 * 2 ^ n ≤ (#{y | X.height R V y = 0} : ℝ) := by
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have a : (#{y | 1 ≤ X.height R V y} : ℝ) ≤ tau D 1 * 2 ^ n := X.height_count hD hC le_rfl
  have b : tau D 1 ≤ 1 / 100 := (single_le_sum (f := tau D) (fun i _ => (exp_pos _).le)
    (mem_range.mpr (by norm_num : 1 < 2))).trans (tau_sum (by omega) 2)
  have cu : ((#(univ : Finset (W n)) : ℕ) : ℝ) = 2 ^ n := by simp
  have c : (2 : ℝ) ^ n ≤ #{y | X.height R V y = 0} + #{y | 1 ≤ X.height R V y} := by
    rw [← cu]
    refine le_trans (Nat.cast_le.mpr (card_le_card (t := ({y | X.height R V y = 0} : Finset (W n)) ∪
      ({y | 1 ≤ X.height R V y} : Finset (W n))) fun y _ => ?_)) (by exact_mod_cast card_union_le _ _)
    simp only [mem_union, mem_filter, mem_univ, true_and]; omega
  have := mul_le_mul_of_nonneg_right b m0.le
  linarith

omit [Fintype I] in
private lemma small_subsets (U : Finset I) (M : ℕ) :
    #{A ∈ U.powerset | #A ≤ M} ≤ (#U + 1) ^ M := by
  have sub : {A ∈ U.powerset | #A ≤ M} ⊆ (range (M + 1)).biUnion fun k => powersetCard k U := by
    intro A hA
    obtain ⟨h1, h2⟩ := mem_filter.mp hA
    exact mem_biUnion.mpr ⟨#A, mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨mem_powerset.mp h1, rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  rw [add_pow]
  refine sum_le_sum fun k hk => ?_
  rw [card_powersetCard, one_pow, mul_one]
  exact (Nat.choose_le_pow _ _).trans
    (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by simpa [Nat.lt_succ_iff] using hk)))

private lemma count_bound (hD : 10 ^ 24 ≤ D) {i : ℕ} (h2 : 2 ≤ i) :
    ((D : ℝ) ^ (7 + 2 * i) + 1) ^ D ^ (7 + i) *
      (exp (10 * (i + 1) * ((D : ℝ) ^ 7 * D ^ i)) * exp (-((D : ℝ) ^ 10 * i * D ^ i))) ≤
      xi D i * tau D i := by
  have D1 : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast hD
  have i2 : (2 : ℝ) ≤ i := by exact_mod_cast h2
  have a : (D : ℝ) ^ (7 + 2 * i) + 1 ≤ exp (D * (8 + 2 * i)) := by
    calc
      _ ≤ (D : ℝ) ^ (7 + 2 * i) + (D : ℝ) ^ (7 + 2 * i) := by
        gcongr; exact one_le_pow₀ (by linarith)
      _ = 2 * (D : ℝ) ^ (7 + 2 * i) := by ring
      _ ≤ D * (D : ℝ) ^ (7 + 2 * i) := by gcongr; linarith
      _ = (D : ℝ) ^ (8 + 2 * i) := by rw [← pow_succ']; congr 1; ring
      _ ≤ exp D ^ (8 + 2 * i) := by gcongr; linarith [add_one_le_exp (D : ℝ)]
      _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have b := pow_le_pow_left₀ (by positivity) a (D ^ (7 + i))
  rw [← exp_nat_mul] at b
  refine (mul_le_mul_of_nonneg_right b (by positivity)).trans ?_
  rw [xi, tau, ← exp_add, ← exp_add, ← exp_add]
  refine exp_le_exp.mpr ?_
  push_cast
  rw [pow_add]
  have t0 : (0 : ℝ) < D ^ i := by positivity
  set t := (D : ℝ) ^ i
  have p1 : (1 : ℝ) ≤ D ^ 6 := one_le_pow₀ (by linarith)
  have p2 : (D : ℝ) ^ 2 ≤ D ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have p3 : (D : ℝ) ^ 7 ≤ D ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have p4 : (100 : ℝ) ≤ D ^ 8 := by
    calc (100 : ℝ) ≤ D := by linarith
      _ ≤ _ := le_self_pow₀ (by linarith) (by norm_num)
  have p5 : 100 * (D : ℝ) ^ 8 ≤ D ^ 10 := by
    have : (100 : ℝ) ≤ D ^ 2 := by nlinarith
    calc 100 * (D : ℝ) ^ 8 ≤ D ^ 2 * D ^ 8 := by gcongr
      _ = _ := by ring
  have key : (D : ℝ) ^ 8 * (8 + 2 * i) + 10 * (i + 1) * D ^ 7 + D ^ 2 + 100 ≤ D ^ 10 * i := by
    have q1 : (D : ℝ) ^ 8 * (8 + 2 * i) ≤ D ^ 8 * (6 * i) := by gcongr; linarith
    have q2 : 10 * ((i : ℝ) + 1) * D ^ 7 ≤ 10 * (i + i) * D ^ 8 := by gcongr; linarith
    have q3 : (D : ℝ) ^ 8 * 1 ≤ D ^ 8 * i := by gcongr; linarith
    have q4 : 100 * (D : ℝ) ^ 8 * i ≤ D ^ 10 * i := by gcongr
    have q5 : 0 ≤ (D : ℝ) ^ 8 * i := by positivity
    linarith
  have := mul_le_mul_of_nonneg_right key t0.le
  nlinarith

/-- Failures are rare for the sampled columns. -/
theorem calm_prob (hD : 10 ^ 24 ≤ D) (c : Columns R D L) :
    Pr (law fun a => unif (c.S (X.lev a))) (fun V => ¬X.Calm R V) ≤ 1 / 100 := by
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have hw : Weight (law fun a => unif (c.S (X.lev a))) := law_weight fun a => unif_weight (by
    have : (0 : ℝ) < #(c.S (X.lev a)) :=
      (mul_pos (exp_pos _) m0).trans_le (c.card _ (X.lev_le a))
    exact card_pos.mp (by exact_mod_cast this))
  let B (i : ℕ) (V : I → W n) : Finset (W n) :=
    {y | ∃ z, hammingDist y z ≤ 2 * i ∧ X.Fails R V i z}
  have each (i : ℕ) (h2 : 2 ≤ i) (hi : i ≤ L) (y : W n) :
      Pr (law fun a => unif (c.S (X.lev a))) (fun V => y ∈ B i V) ≤ xi D i * tau D i := by
    let U : Finset I := {a | ∃ z, hammingDist y z ≤ 2 * i ∧ a ∈ win X.F i z}
    let 𝒥 : Finset (Finset I) := {A ∈ U.powerset | #A ≤ D ^ (7 + i) ∧ ∃ z, A = X.J i z}
    have c1 : (#𝒥 : ℝ) ≤ ((D : ℝ) ^ (7 + 2 * i) + 1) ^ D ^ (7 + i) := by
      have h1 : #𝒥 ≤ (#U + 1) ^ D ^ (7 + i) := (card_le_card fun A hA => by
        have := mem_filter.mp hA
        exact mem_filter.mpr ⟨this.1, this.2.1⟩).trans (small_subsets U _)
      have h2 : (#U : ℝ) ≤ (D : ℝ) ^ (7 + 2 * i) := (X.ball_card i i y).trans_eq (by
        rw [← pow_add, ← pow_add]; congr 1; ring)
      calc (#𝒥 : ℝ) ≤ ((#U : ℝ) + 1) ^ D ^ (7 + i) := by exact_mod_cast h1
        _ ≤ _ := by gcongr
    refine le_trans (Pr_mono hw (B := fun V => ∃ A ∈ 𝒥, Thin R (D ^ i) (A : Set I) V)
      fun V _ hV => ?_) ((Pr_exists hw _ _).trans ?_)
    · obtain ⟨z, hz, _, ht⟩ := (mem_filter.mp hV).2
      refine ⟨X.J i z, mem_filter.mpr ⟨mem_powerset.mpr fun a ha =>
        mem_filter.mpr ⟨mem_univ _, z, hz, ha⟩, X.J_card i z, z, rfl⟩, ht⟩
    · refine (sum_le_card_nsmul _ _ (exp (10 * (i + 1) * ((D : ℝ) ^ 7 * D ^ i)) *
        exp (-((D : ℝ) ^ 10 * i * D ^ i))) fun A hA => ?_).trans ?_
      · obtain ⟨_, hc, z, rfl⟩ := mem_filter.mp hA
        exact window_thin R c.mono c.card c.thin X.lev X.lev_le _ h2 hi hc fun a ha => X.J_lev ha
      · rw [nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right c1 (by positivity)).trans (count_bound hD h2)
  have lvl (i : ℕ) (_ : i ∈ range (L + 1)) : Pr (law fun a => unif (c.S (X.lev a)))
      (fun V => 2 ≤ i ∧ i ≤ L ∧ xi D i * 2 ^ n < #(B i V)) ≤ tau D i := by
    by_cases h : 2 ≤ i ∧ i ≤ L
    swap
    · refine (Pr_mono hw (B := fun _ => False) fun V _ hV => h ⟨hV.1, hV.2.1⟩).trans ?_
      rw [Pr]; simp only [ind_neg not_false]
      rw [E_const hw]; exact (exp_pos _).le
    refine (Pr_mono hw (B := fun V => xi D i * 2 ^ n ≤ (#(B i V) : ℝ)) fun V _ hV =>
      hV.2.2.le).trans (markov' hw (fun _ => Nat.cast_nonneg _) (mul_pos (exp_pos _) m0) ?_)
    have e (V : I → W n) : (#(B i V) : ℝ) = ∑ y, ind (y ∈ B i V) := by
      rw [sum_ind]; simp
    simp only [e]
    rw [E_sum]
    refine (sum_le_card_nsmul _ _ _ fun y _ => each i h.1 h.2 y).trans_eq ?_
    rw [nsmul_eq_mul]; simp; ring
  refine (Pr_mono hw (B := fun V => ∃ i ∈ range (L + 1), 2 ≤ i ∧ i ≤ L ∧
    xi D i * 2 ^ n < #(B i V)) fun V _ hV => ?_).trans ((Pr_exists hw _ _).trans
      ((sum_le_sum lvl).trans (tau_sum (by omega) _)))
  simp only [Calm, not_forall, not_le] at hV
  obtain ⟨i, h2, hi, h⟩ := hV
  exact ⟨i, mem_range.mpr (by omega), h2, hi, h⟩

end Design
end SpanningCube
