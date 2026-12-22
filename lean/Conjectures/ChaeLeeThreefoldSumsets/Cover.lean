import Conjectures.ChaeLeeThreefoldSumsets.Numeric

/-!
Fold sums, translates covering every point many times, and averaging over a common shift.
-/

namespace ChaeLeeThreefoldSumsets

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Sums of exactly `j` elements of `A`, repetitions allowed. -/
def foldSum (j : ℕ) (A : Finset G) : Finset G :=
  univ.filter fun x => ∃ a : Fin j → G, (∀ i, a i ∈ A) ∧ ∑ i, a i = x

lemma mem_foldSum {j : ℕ} {A : Finset G} {x : G} :
    x ∈ foldSum j A ↔ ∃ a : Fin j → G, (∀ i, a i ∈ A) ∧ ∑ i, a i = x := by simp [foldSum]

lemma foldSum_of_fintype {ι : Type*} [Fintype ι] {j : ℕ} (hj : Fintype.card ι = j) (A : Finset G)
    (a : ι → G) (ha : ∀ i, a i ∈ A) : ∑ i, a i ∈ foldSum j A := by
  refine mem_foldSum.2 ⟨fun i => a ((Fintype.equivFinOfCardEq hj).symm i), fun i => ha _, ?_⟩
  exact Equiv.sum_comp (Fintype.equivFinOfCardEq hj).symm a

lemma foldSum_of_finset {ι : Type*} (I : Finset ι) (A : Finset G)
    (a : ι → G) (ha : ∀ i ∈ I, a i ∈ A) : ∑ i ∈ I, a i ∈ foldSum I.card A := by
  rw [← Finset.sum_coe_sort I a]
  exact foldSum_of_fintype (by simp) A (fun i : I => a i) (fun i => ha i i.2)

lemma foldSum_of_mult (A : Finset G) (m : G → ℕ) {j : ℕ} (hj : ∑ v, m v = j) (hA : supp m ⊆ A) :
    ∑ v, m v • v ∈ foldSum j A := by
  have := foldSum_of_fintype (ι := Σ v : G, Fin (m v)) (j := j) (by simp [hj]) A (fun p => p.1)
    (fun p => hA (mem_supp.2 (by have := p.2.pos; omega)))
  rw [Fintype.sum_sigma] at this
  simpa using this

lemma foldSum_add {i j : ℕ} {A : Finset G} {x y : G} (hx : x ∈ foldSum i A) (hy : y ∈ foldSum j A) :
    x + y ∈ foldSum (i + j) A := by
  obtain ⟨a, ha, rfl⟩ := mem_foldSum.1 hx
  obtain ⟨b, hb, rfl⟩ := mem_foldSum.1 hy
  have := foldSum_of_fintype (ι := Fin i ⊕ Fin j) (j := i + j) (by simp) A (Sum.elim a b)
    (by rintro (i | i) <;> simp [ha, hb])
  simpa using this

lemma foldSum_mono {j : ℕ} {A A' : Finset G} (h : A ⊆ A') : foldSum j A ⊆ foldSum j A' := by
  intro x hx
  obtain ⟨a, ha, h'⟩ := mem_foldSum.1 hx
  exact mem_foldSum.2 ⟨a, fun i => h (ha i), h'⟩

lemma subset_foldSum_one (A : Finset G) : A ⊆ foldSum 1 A := fun x hx =>
  mem_foldSum.2 ⟨fun _ => x, fun _ => hx, by simp⟩

/-- Multiplicities of a tuple on a set of indices. -/
lemma mult_props {ι : Type*} (I : Finset ι) (a : ι → G) (A : Finset G) (ha : ∀ i ∈ I, a i ∈ A) :
    ∃ m : G → ℕ, supp m ⊆ A ∧ ∑ v, m v = I.card ∧ ∑ v, m v • v = ∑ i ∈ I, a i := by
  refine ⟨fun v => (I.filter fun i => a i = v).card, ?_, ?_, ?_⟩
  · intro v hv
    rw [mem_supp, ← Nat.pos_iff_ne_zero, Finset.card_pos] at hv
    obtain ⟨i, hi⟩ := hv
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    exact h2 ▸ ha i h1
  · exact (Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ _)).symm
  · rw [← Finset.sum_fiberwise_of_maps_to (g := a) (t := univ) (fun i _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => v) (fun i hi => (Finset.mem_filter.1 hi).2)]
    simp

/-- The union of the translates of `P₀` by elements of `X`. -/
def translates (X P₀ : Finset G) : Finset G := (X ×ˢ P₀).image fun p => p.1 + p.2

lemma mem_translates {X P₀ : Finset G} {c : G} :
    c ∈ translates X P₀ ↔ ∃ x ∈ X, ∃ p ∈ P₀, x + p = c := by
  simp [translates, and_assoc]

lemma translates_card_le (X P₀ : Finset G) : (translates X P₀).card ≤ X.card * P₀.card := by
  unfold translates; exact Finset.card_image_le.trans (by rw [Finset.card_product])

lemma translates_card_eq (X P₀ : Finset G)
    (h : ∀ x ∈ X, ∀ p ∈ P₀, ∀ x' ∈ X, ∀ p' ∈ P₀, x + p = x' + p' → x = x' ∧ p = p') :
    (translates X P₀).card = X.card * P₀.card := by
  unfold translates
  rw [Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨x, p⟩ hx ⟨x', p'⟩ hx' he
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hx hx'
  obtain ⟨h1, h2⟩ := h x hx.1 p hx.2 x' hx'.1 p' hx'.2 he
  rw [h1, h2]

lemma foldSum_translates_card (X P₀ : Finset G) (j : ℕ) :
    (foldSum j (translates X P₀)).card ≤ X.card ^ j * (foldSum j P₀).card := by
  have : foldSum j (translates X P₀) ⊆
      ((Fintype.piFinset fun _ : Fin j => X) ×ˢ foldSum j P₀).image fun p => ∑ i, p.1 i + p.2 := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_foldSum.1 hx
    have h : ∀ i, ∃ x ∈ X, ∃ p ∈ P₀, x + p = a i := fun i => mem_translates.1 (ha i)
    choose u hu p hp he using h
    refine Finset.mem_image.2 ⟨(u, ∑ i, p i), Finset.mem_product.2
      ⟨Fintype.mem_piFinset.2 hu, mem_foldSum.2 ⟨p, hp, rfl⟩⟩, ?_⟩
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => he i
  refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Fintype.card_piFinset]; simp

/-- Number of points of `P` that can serve `g`. -/
def served (Y P : Finset G) (g : G) : Finset G := P.filter fun c => g - c ∈ Y

/-- Penalty for a point served `c` times. -/
def pen (Q c : ℕ) : ℝ := if c < Q then (1 / 2) ^ c else 0

lemma pen_nonneg (Q c : ℕ) : 0 ≤ pen Q c := by unfold pen; split_ifs <;> positivity

lemma pen_anti (Q : ℕ) {c c' : ℕ} (h : c ≤ c') : pen Q c' ≤ pen Q c := by
  unfold pen; split_ifs with h1 h2
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  · omega
  · positivity
  · rfl

lemma pen_succ (Q : ℕ) {c c' : ℕ} (h : c < c') : pen Q c' ≤ pen Q c / 2 := by
  refine (pen_anti Q (Nat.succ_le_of_lt h)).trans ?_
  unfold pen; split_ifs with h1 h2
  · rw [Nat.succ_eq_add_one, pow_succ]; linarith
  · omega
  · positivity
  · simp

lemma cover_step (P₀ Y X : Finset G) (Q : ℕ) {δ : ℝ}
    (hd : δ * Fintype.card G ≤ (translates P₀ Y).card)
    (hs : (Q : ℝ) * P₀.card ≤ δ / 2 * Fintype.card G) :
    ∃ x, ∑ g, pen Q (served Y (translates (insert x X) P₀) g).card ≤
      (1 - δ / 4) * ∑ g, pen Q (served Y (translates X P₀) g).card := by
  by_contra hcon
  push Not at hcon
  set n : ℝ := (Fintype.card G : ℝ) with hn
  have hnp : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have h1 : ∑ _x : G, (1 - δ / 4) * ∑ g, pen Q (served Y (translates X P₀) g).card <
      ∑ x, ∑ g, pen Q (served Y (translates (insert x X) P₀) g).card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => hcon x
  rw [Finset.sum_comm (s := univ) (t := univ), Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← hn, Finset.mul_sum, Finset.mul_sum] at h1
  refine absurd h1 (not_lt.2 (Finset.sum_le_sum fun g _ => ?_))
  set c := (served Y (translates X P₀) g).card with hc
  have hsub : ∀ x, served Y (translates X P₀) g ⊆ served Y (translates (insert x X) P₀) g := by
    intro x v hv
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hv
    obtain ⟨y, hy, p, hp, he⟩ := mem_translates.1 h2
    exact Finset.mem_filter.2 ⟨mem_translates.2 ⟨y, Finset.mem_insert_of_mem hy, p, hp, he⟩, h3⟩
  by_cases hcQ : c < Q
  swap
  · have h0 : pen Q c = 0 := by simp [pen, hcQ]
    rw [h0, mul_zero, mul_zero]
    refine Finset.sum_nonpos fun x _ => ?_
    exact (pen_anti Q (Finset.card_le_card (hsub x))).trans h0.le
  -- shifts bringing a fresh serving point
  set N : Finset G := univ.filter fun x => c < (served Y (translates (insert x X) P₀) g).card with hN
  have hNc : (translates P₀ Y).card ≤ N.card + Q * P₀.card := by
    have hsub2 : (translates P₀ Y).image (fun s => g - s) ⊆
        N ∪ ((served Y (translates X P₀) g) ×ˢ P₀).image (fun q => q.1 - q.2) := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨p, hp, y, hy, rfl⟩ := mem_translates.1 hs
      by_cases hold : (g - (p + y)) + p ∈ served Y (translates X P₀) g
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(_, p),
          Finset.mem_product.2 ⟨hold, hp⟩, ?_⟩)
        simp
      · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        refine Finset.card_lt_card ⟨hsub _, fun h => hold (h ?_)⟩
        refine Finset.mem_filter.2 ⟨mem_translates.2 ⟨_, Finset.mem_insert_self _ _, p, hp, rfl⟩, ?_⟩
        convert hy using 1; abel
    have h2 := Finset.card_le_card hsub2
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)] at h2
    refine h2.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]; exact Nat.mul_le_mul_right _ hcQ.le
  have hNr : δ / 2 * n ≤ N.card := by
    have : ((translates P₀ Y).card : ℝ) ≤ N.card + Q * P₀.card := by exact_mod_cast hNc
    linarith
  have hp0 := pen_nonneg Q c
  calc ∑ x, pen Q (served Y (translates (insert x X) P₀) g).card
      ≤ ∑ x, (pen Q c - if x ∈ N then pen Q c / 2 else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with h
        · have := pen_succ Q (Finset.mem_filter.1 h).2; linarith
        · rw [sub_zero]; exact pen_anti Q (Finset.card_le_card (hsub x))
    _ = n * pen Q c - N.card * (pen Q c / 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]; simp [hn]
    _ ≤ n * ((1 - δ / 4) * pen Q c) := by
        have := mul_le_mul_of_nonneg_right hNr (by linarith : 0 ≤ pen Q c / 2)
        linarith

/-- Few translates serve every point many times. -/
lemma cover_many (P₀ Y : Finset G) (Q N : ℕ) {δ : ℝ} (hδ : δ ≤ 1)
    (hd : δ * Fintype.card G ≤ (translates P₀ Y).card)
    (hs : (Q : ℝ) * P₀.card ≤ δ / 2 * Fintype.card G)
    (hN : (1 - δ / 4) ^ N * Fintype.card G < (1 / 2) ^ Q) :
    ∃ X : Finset G, X.card ≤ N ∧ ∀ g, Q ≤ (served Y (translates X P₀) g).card := by
  have key : ∀ N : ℕ, ∃ X : Finset G, X.card ≤ N ∧
      ∑ g, pen Q (served Y (translates X P₀) g).card ≤ (1 - δ / 4) ^ N * Fintype.card G := by
    intro N
    induction N with
    | zero =>
      refine ⟨∅, by simp, ?_⟩
      rw [pow_zero, one_mul]
      calc _ ≤ ∑ _g : G, (1:ℝ) := Finset.sum_le_sum fun g _ =>
            (pen_anti Q (Nat.zero_le _)).trans (by unfold pen; split_ifs <;> norm_num)
        _ = _ := by simp
    | succ N ih =>
      obtain ⟨X, h1, h2⟩ := ih
      obtain ⟨x, hx⟩ := cover_step P₀ Y X Q hd hs
      refine ⟨insert x X, (Finset.card_insert_le _ _).trans (by omega), hx.trans ?_⟩
      rw [pow_succ, mul_comm (_ ^ N), mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (by linarith)
  obtain ⟨X, h1, h2⟩ := key N
  refine ⟨X, h1, fun g => ?_⟩
  by_contra hg; push Not at hg
  have h3 : pen Q (served Y (translates X P₀) g).card ≤
      ∑ g, pen Q (served Y (translates X P₀) g).card :=
    Finset.single_le_sum (f := fun g => pen Q (served Y (translates X P₀) g).card)
      (fun _ _ => pen_nonneg _ _) (Finset.mem_univ g)
  have h4 : (1 / 2 : ℝ) ^ Q ≤ pen Q (served Y (translates X P₀) g).card := by
    unfold pen; rw [ite_eq_left hg]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hg.le
  linarith

/-- Greedy choice of conflict-free elements. -/
lemma greedy {β : Type*} (R : β → β → Prop) (hR : ∀ a b, R a b → R b a) (hRr : ∀ a, R a a)
    (V M : ℕ) (S : Finset β) (hV : ∀ a ∈ S, (S.filter (R a)).card ≤ V) (hVp : 1 ≤ V) (hS : M * V ≤ S.card) :
    ∃ S' ⊆ S, S'.card = M ∧ ∀ a ∈ S', ∀ b ∈ S', a ≠ b → ¬ R a b := by
  induction M generalizing S with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ M ih =>
    have hpos : 0 < S.card := by rw [Nat.succ_mul] at hS; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.1 hpos
    obtain ⟨S', h1, h2, h3⟩ := ih (S.filter fun b => ¬ R a b) (fun b hb => by
      refine le_trans (Finset.card_le_card ?_) (hV b (Finset.mem_filter.1 hb).1)
      exact Finset.filter_subset_filter _ (Finset.filter_subset _ _)) (by
      have h4 := Finset.card_filter_add_card_filter_not (s := S) (R a)
      have h5 := hV a ha
      rw [Nat.succ_mul] at hS; omega)
    have haS' : a ∉ S' := fun h => (Finset.mem_filter.1 (h1 h)).2 (hRr a)
    refine ⟨insert a S', Finset.insert_subset ha (h1.trans (Finset.filter_subset _ _)), by
      rw [Finset.card_insert_of_notMem haS', h2], fun b hb c hc hne => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb <;> rcases Finset.mem_insert.1 hc with rfl | hc
    · exact absurd rfl hne
    · exact (Finset.mem_filter.1 (h1 hc)).2
    · exact fun h => (Finset.mem_filter.1 (h1 (by assumption))).2 (hR _ _ h)
    · exact h3 b hb c hc hne

/-- Averaging a hit count over all shifts. -/
lemma shift_average {β : Type*} (S : Finset β) (φ : β → G) (T : Finset G) :
    ∑ z : G, (S.filter fun s => φ s - z ∈ T).card = S.card * T.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ s : β, ∑ z : G, (if φ s - z ∈ T then 1 else 0) = T.card := by
    intro s
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun z _ => φ s - z) (fun z hz => (Finset.mem_filter.1 hz).2)
      (fun a _ b _ h => by simpa using h) (fun t ht => ⟨φ s - t, by simp [ht], by simp⟩)
  simp [this]

end

end ChaeLeeThreefoldSumsets
