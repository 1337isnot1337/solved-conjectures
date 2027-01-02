import Conjectures.SudakovDegenerateRamsey.SparseCut
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators

/-!
# Dependent random choice and the preparation of one group of layers

A working set is replaced by the common neighbourhood of a few random vertices of a set `B`. The
new working set is still large and contains few tuples with a small common neighbourhood in `B`.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph

open scoped Classical

noncomputable section

variable {V : Type*}

/-- For every `r ≤ D`, at most `η M^r` of the `r`-tuples from `U` have fewer than `t |B|` common
neighbours in `B`. -/
def Few (K : SimpleGraph V) (B U : Finset V) (D : ℕ) (t η M : ℝ) : Prop :=
  ∀ r ≤ D, (#{y ∈ Fintype.piFinset (fun _ : Fin r => U) |
    (#(com K (univ.image y) B) : ℝ) < t * #B} : ℝ) ≤ η * M ^ r

lemma Few.mono {K : SimpleGraph V} {B U U' : Finset V} {D : ℕ} {t η M : ℝ}
    (h : Few K B U D t η M) (hU : U' ⊆ U) : Few K B U' D t η M := fun r hr =>
  le_trans (by
    exact_mod_cast card_le_card (filter_subset_filter _ (Fintype.piFinset_subset _ _ fun _ => hU)))
    (h r hr)

lemma card_adj_all (K : SimpleGraph V) (B T : Finset V) (b : ℕ) :
    #{ω ∈ Fintype.piFinset (fun _ : Fin b => B) | ∀ i, ∀ t ∈ T, K.Adj t (ω i)} =
      #(com K T B) ^ b := by
  have : {ω ∈ Fintype.piFinset (fun _ : Fin b => B) | ∀ i, ∀ t ∈ T, K.Adj t (ω i)} =
      Fintype.piFinset fun _ : Fin b => com K T B := by
    ext ω; simp only [mem_filter, Fintype.mem_piFinset, mem_com]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [this, Fintype.card_piFinset]; simp

/-- **Dependent random choice.** -/
lemma restrict (K : SimpleGraph V) {B Y : Finset V} {M ρ t η : ℝ} {b D : ℕ} (hb : 1 ≤ b)
    (hB : B.Nonempty) (hY : Y.Nonempty) (hM : (#Y : ℝ) ≤ M) (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (hη : 0 < η)
    (hdens : ρ * #B * #Y ≤ ∑ y ∈ Y, (#(nb K y B) : ℝ))
    (hnum : (D + 1) * t ^ b < η * (ρ ^ b / 2)) :
    ∃ U ⊆ Y, ρ ^ b / 2 * #Y ≤ #U ∧ Few K B U D t η M := by
  have hBpos : (0 : ℝ) < #B := by exact_mod_cast card_pos.mpr hB
  have hYpos : (0 : ℝ) < #Y := by exact_mod_cast card_pos.mpr hY
  have hMpos : 0 < M := hYpos.trans_le hM
  set Ω := Fintype.piFinset fun _ : Fin b => B
  have hΩ : (#Ω : ℝ) = #B ^ b := by simp [Ω, Fintype.card_piFinset]
  let U : (Fin b → V) → Finset V := fun ω => com K (univ.image ω) Y
  let bad : ℕ → (Fin b → V) → ℝ := fun r ω => #{y ∈ Fintype.piFinset (fun _ : Fin r => U ω) |
    (#(com K (univ.image y) B) : ℝ) < t * #B}
  have h1 : #B ^ b * ρ ^ b * #Y ≤ ∑ ω ∈ Ω, (#(U ω) : ℝ) := by
    have h2 : ∑ ω ∈ Ω, (#(U ω) : ℝ) = ∑ y ∈ Y, (#(nb K y B) : ℝ) ^ b := by
      have : ∑ ω ∈ Ω, #(U ω) = ∑ y ∈ Y, #(nb K y B) ^ b := by
        simp only [U, com, card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        have h3 := card_adj_all K B {y} b
        have h4 : com K {y} B = nb K y B := by ext; simp
        rw [h4] at h3
        rw [← h3, card_filter]
        refine sum_congr rfl fun ω _ => ?_
        congr 1
        simp [K.adj_comm]
      exact_mod_cast this
    rw [h2]
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have h3 := pow_sum_div_card_le_sum_pow (s := Y) (f := fun y => (#(nb K y B) : ℝ))
      (fun _ _ => by positivity) b'
    refine le_trans ?_ h3
    rw [le_div_iff₀ (by positivity)]
    calc _ = (ρ * #B * #Y) ^ (b' + 1) := by ring
      _ ≤ _ := by gcongr
  have h2 : ∀ r, ∑ ω ∈ Ω, bad r ω ≤ #B ^ b * t ^ b * M ^ r := by
    intro r
    set T := {y ∈ Fintype.piFinset (fun _ : Fin r => Y) |
      (#(com K (univ.image y) B) : ℝ) < t * #B}
    have h3 : ∑ ω ∈ Ω, bad r ω = ∑ y ∈ T, (#(com K (univ.image y) B) : ℝ) ^ b := by
      have h4 : ∀ ω, bad r ω = (#{y ∈ T | ∀ i, ∀ t ∈ univ.image y, K.Adj t (ω i)} : ℝ) := by
        intro ω
        simp only [bad]
        congr 2
        ext y
        simp only [T, U, mem_filter, Fintype.mem_piFinset, mem_com, mem_image, mem_univ, true_and,
          forall_exists_index, forall_apply_eq_imp_iff]
        constructor
        · rintro ⟨h, h'⟩; exact ⟨⟨fun i => (h i).1, h'⟩, fun i j => ((h j).2 i).symm⟩
        · rintro ⟨⟨h, h'⟩, h''⟩; exact ⟨fun i => ⟨h i, fun j => (h'' j i).symm⟩, h'⟩
      simp only [h4, card_filter]
      rw [← Nat.cast_sum, sum_comm]
      push_cast
      refine sum_congr rfl fun y _ => ?_
      have := card_adj_all K B (univ.image y) b
      rw [card_filter] at this
      exact_mod_cast this
    rw [h3]
    calc _ ≤ ∑ y ∈ T, (t * #B) ^ b := sum_le_sum fun y hy => by
            have := (mem_filter.mp hy).2; gcongr
      _ = #T * (t * #B) ^ b := by rw [sum_const, nsmul_eq_mul]
      _ ≤ M ^ r * (t * #B) ^ b := by
          have : (#T : ℝ) ≤ #Y ^ r := by
            have h5 := card_filter_le (Fintype.piFinset (fun _ : Fin r => Y))
              (fun y => (#(com K (univ.image y) B) : ℝ) < t * #B)
            rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin] at h5
            exact_mod_cast h5
          have h6 : (#Y : ℝ) ^ r ≤ M ^ r := by gcongr
          gcongr; exact this.trans h6
      _ = _ := by ring
  have hex : ∃ ω ∈ Ω, 0 < #(U ω) / #Y - ρ ^ b / 2 - ∑ r ∈ range (D + 1), bad r ω / (η * M ^ r) := by
    by_contra hcon
    push Not at hcon
    have h3 := sum_nonpos hcon
    rw [sum_sub_distrib, sum_sub_distrib, sum_comm, ← sum_div, sum_const, nsmul_eq_mul, hΩ] at h3
    have h4 : (#B : ℝ) ^ b * ρ ^ b ≤ (∑ ω ∈ Ω, (#(U ω) : ℝ)) / #Y := by
      rw [le_div_iff₀ hYpos]; exact h1
    have h5 : ∑ r ∈ range (D + 1), ∑ ω ∈ Ω, bad r ω / (η * M ^ r) ≤
        (D + 1) * (#B ^ b * t ^ b / η) := by
      have : ∀ r ∈ range (D + 1), ∑ ω ∈ Ω, bad r ω / (η * M ^ r) ≤ #B ^ b * t ^ b / η := by
        intro r _
        rw [← sum_div, div_le_div_iff₀ (by positivity) hη]
        calc _ ≤ (#B ^ b * t ^ b * M ^ r) * η := by gcongr; exact h2 r
          _ = _ := by ring
      refine (sum_le_sum this).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]; push_cast; rfl
    have h6 : (D + 1) * (#B ^ b * t ^ b / η) < #B ^ b * (ρ ^ b / 2) := by
      calc _ = #B ^ b * ((D + 1) * t ^ b / η) := by ring
        _ < _ := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          rw [div_lt_iff₀ hη]; linarith
    linarith
  obtain ⟨ω, _, hω⟩ := hex
  have hnn : ∀ r ∈ range (D + 1), 0 ≤ bad r ω / (η * M ^ r) := fun r _ => by
    simp only [bad]; positivity
  refine ⟨U ω, com_subset _ _ _, ?_, fun r hr => ?_⟩
  · have h3 := sum_nonneg hnn
    have h4 : ρ ^ b / 2 ≤ #(U ω) / #Y := by linarith
    rwa [le_div_iff₀ hYpos] at h4
  · have h3 := single_le_sum hnn (mem_range.mpr (Nat.lt_succ_of_le hr))
    have h4 : (#(U ω) : ℝ) / #Y ≤ 1 := by
      rw [div_le_one hYpos]; exact_mod_cast card_le_card (com_subset _ _ _)
    have h5 : 0 ≤ ρ ^ b / 2 := by positivity
    have h6 : bad r ω / (η * M ^ r) ≤ 1 := by linarith
    rw [div_le_one (by positivity)] at h6
    exact h6

lemma exists_split {Y : Finset V} (h : 2 ≤ #Y) : ∃ B Y', B ⊆ Y ∧ Y' ⊆ Y ∧ Disjoint B Y' ∧
    (#Y : ℝ) / 4 ≤ #B ∧ (#Y : ℝ) / 2 ≤ #Y' := by
  obtain ⟨B, hB, hc⟩ := exists_subset_card_eq (Nat.div_le_self #Y 2)
  refine ⟨B, Y \ B, hB, sdiff_subset, disjoint_sdiff, ?_, ?_⟩
  · have : #Y ≤ 4 * #B := by omega
    have : (#Y : ℝ) ≤ 4 * #B := by exact_mod_cast this
    linarith
  · have : #Y ≤ 2 * #(Y \ B) := by rw [card_sdiff_of_subset hB]; omega
    have : (#Y : ℝ) ≤ 2 * #(Y \ B) := by exact_mod_cast this
    linarith

/-- One layer, prepared for the denser colour. No density is assumed. -/
lemma step_one (G : SimpleGraph V) {Y : Finset V} {M t η : ℝ} {b D : ℕ} (hb : 1 ≤ b)
    (h2 : 2 ≤ #Y) (hM : (#Y : ℝ) ≤ M) (ht : 0 ≤ t) (hη : 0 < η)
    (hnum : (D + 1) * t ^ b < η * ((1 / 2) ^ b / 2)) :
    ∃ B U, B ⊆ Y ∧ U ⊆ Y ∧ Disjoint B U ∧ (#Y : ℝ) / 4 ≤ #B ∧
      (1 / 2 : ℝ) ^ b / 4 * #Y ≤ #U ∧ ∃ c, Few (hue G c) B U D t η M := by
  obtain ⟨B, Y', hB, hY', hd, h3, h4⟩ := exists_split h2
  have hYpos : (0 : ℝ) < #Y := by exact_mod_cast (show 0 < #Y by omega)
  have hsum : ∑ y ∈ Y', (#(nb (hue G true) y B) : ℝ) + ∑ y ∈ Y', (#(nb (hue G false) y B) : ℝ)
      ≥ #B * #Y' := by
    rw [← sum_add_distrib, mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun y hy => ?_
    have : B ⊆ nb (hue G true) y B ∪ nb (hue G false) y B := by
      intro x hx
      have hyx : y ≠ x := fun e => disjoint_left.mp hd hx (e ▸ hy)
      by_cases h : (hue G true).Adj y x
      · exact mem_union_left _ (mem_nb.mpr ⟨hx, h⟩)
      · exact mem_union_right _ (mem_nb.mpr ⟨hx, hue_cover G true hyx h⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  have hc : ∃ c, 1 / 2 * #B * #Y' ≤ ∑ y ∈ Y', (#(nb (hue G c) y B) : ℝ) := by
    by_contra hcon
    push Not at hcon
    have h5 := hcon true
    have h6 := hcon false
    linarith
  obtain ⟨c, hc⟩ := hc
  have hBne : B.Nonempty := card_pos.mp (by
    have : (0 : ℝ) < #B := by linarith
    exact_mod_cast this)
  have hYne : Y'.Nonempty := card_pos.mp (by
    have : (0 : ℝ) < #Y' := by linarith
    exact_mod_cast this)
  obtain ⟨U, hU, h5, h6⟩ := restrict (hue G c) hb hBne hYne
    (le_trans (by exact_mod_cast card_le_card hY') hM) (by norm_num) ht hη hc hnum
  refine ⟨B, U, hB, hU.trans hY', disjoint_of_subset_right hU hd, h3, le_trans ?_ h5, c, h6⟩
  have : (0 : ℝ) ≤ (1 / 2) ^ b / 2 := by positivity
  nlinarith

/-- One layer, prepared for both colours inside a set that is dense in both colours. -/
lemma step_both (G : SimpleGraph V) {S Y : Finset V} {ε p t η : ℝ} {b D : ℕ} (hb : 1 ≤ b)
    (hS : ∀ c, Dense (hue G c) ε p S) (hYS : Y ⊆ S) (h2 : 2 ≤ #Y)
    (hp : 0 < p) (ht : 0 ≤ t) (hη : 0 < η)
    (hε : ε * #S ≤ p ^ b / 4 * #Y) (hp1 : p ≤ 1)
    (hnum : (D + 1) * t ^ b < η * (p ^ b / 2)) :
    ∃ B U, B ⊆ Y ∧ U ⊆ Y ∧ Disjoint B U ∧ (#Y : ℝ) / 4 ≤ #B ∧ (p ^ b / 4) ^ 2 * #Y ≤ #U ∧
      ∀ c, Few (hue G c) B U D t η #S := by
  obtain ⟨B, Y', hB, hY', hd, h3, h4⟩ := exists_split h2
  have hYpos : (0 : ℝ) < #Y := by exact_mod_cast (show 0 < #Y by omega)
  have hpb : 0 < p ^ b := by positivity
  have hpb1 : p ^ b ≤ 1 := pow_le_one₀ hp.le hp1
  have hdens : ∀ c, ∀ Z ⊆ Y', p ^ b / 4 * #Y ≤ #Z →
      p * #B * #Z ≤ ∑ y ∈ Z, (#(nb (hue G c) y B) : ℝ) := by
    intro c Z hZ hZc
    have := hS c Z (hZ.trans (hY'.trans hYS)) B (hB.trans hYS)
      (disjoint_of_subset_left hZ hd.symm) (hε.trans hZc) (hε.trans (by nlinarith))
    linarith
  have hBne : B.Nonempty := card_pos.mp (by
    have : (0 : ℝ) < #B := by linarith
    exact_mod_cast this)
  have hne : ∀ Z : Finset V, p ^ b / 4 * #Y ≤ #Z → Z.Nonempty := fun Z hZ => card_pos.mp (by
    have : (0 : ℝ) < #Z := lt_of_lt_of_le (by positivity) hZ
    exact_mod_cast this)
  have hM : ∀ Z ⊆ Y', (#Z : ℝ) ≤ #S := fun Z hZ => by
    exact_mod_cast card_le_card (hZ.trans (hY'.trans hYS))
  have hY'c : p ^ b / 4 * #Y ≤ #Y' := by nlinarith
  obtain ⟨U₁, hU₁, h5, h6⟩ := restrict (hue G true) hb hBne (hne _ hY'c) (hM _ Subset.rfl) hp.le ht
    hη (hdens _ _ Subset.rfl hY'c) hnum
  have hU₁c : p ^ b / 4 * #Y ≤ #U₁ := by nlinarith
  obtain ⟨U, hU, h7, h8⟩ := restrict (hue G false) hb hBne (hne _ hU₁c) (hM _ hU₁) hp.le ht
    hη (hdens _ _ hU₁ hU₁c) hnum
  refine ⟨B, U, hB, hU.trans (hU₁.trans hY'), disjoint_of_subset_right (hU.trans hU₁) hd, h3,
    ?_, fun c => ?_⟩
  · refine le_trans ?_ h7
    have h9 := mul_le_mul_of_nonneg_left hU₁c (show 0 ≤ p ^ b / 2 by positivity)
    nlinarith [mul_pos (mul_pos hpb hpb) hYpos]
  · cases c
    · exact h8
    · exact h6.mono hU

/-- Repeating a step `g` times inside the set `S`. -/
lemma chain {S : Finset V} {P : Finset V → Finset V → Prop} {l m₀ : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (hstep : ∀ Y ⊆ S, m₀ ≤ #Y → ∃ B U, B ⊆ Y ∧ U ⊆ Y ∧ Disjoint B U ∧ l * #Y ≤ #B ∧ l * #Y ≤ #U ∧
      P B U) (g : ℕ) (hg : m₀ ≤ l ^ g * #S) :
    ∃ (B U : ℕ → Finset V) (F : Finset V), F ⊆ S ∧ l ^ g * #S ≤ #F ∧
      (∀ i < g, B i ⊆ S ∧ U i ⊆ S ∧ Disjoint (B i) (U i) ∧ l ^ g * #S ≤ #(B i) ∧ P (B i) (U i) ∧
        F ⊆ U i) ∧ ∀ i j, i < j → j < g → B j ⊆ U i := by
  have key : ∀ k ≤ g, ∃ (B U : ℕ → Finset V) (F : Finset V), F ⊆ S ∧ l ^ k * #S ≤ #F ∧
      (∀ i < k, B i ⊆ S ∧ U i ⊆ S ∧ Disjoint (B i) (U i) ∧ l ^ g * #S ≤ #(B i) ∧ P (B i) (U i) ∧
        F ⊆ U i) ∧ ∀ i j, i < j → j < k → B j ⊆ U i := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ => ∅, fun _ => ∅, S, Subset.rfl, by simp, fun i hi => absurd hi (by omega),
        fun i j _ hj => absurd hj (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨B, U, F, h1, h2, h3, h4⟩ := ih (by omega)
      have hpow : ∀ i ≤ g, l ^ g * #S ≤ l ^ i * (#S : ℝ) := fun i hi =>
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hl.le hl1 hi) (by positivity)
      obtain ⟨B', U', g1, g2, g3, g4, g5, g6⟩ := hstep F h1 (hg.trans ((hpow k (by omega)).trans h2))
      have h5 : l ^ (k + 1) * #S ≤ l * #F := by
        rw [pow_succ]; have := mul_le_mul_of_nonneg_left h2 hl.le; linarith
      refine ⟨Function.update B k B', Function.update U k U', U', g2.trans h1, h5.trans g5,
        fun i hi => ?_, fun i j hij hj => ?_⟩
      · by_cases hik : i = k
        · subst hik
          simp only [Function.update_self]
          exact ⟨g1.trans h1, g2.trans h1, g3, (hpow _ hk).trans (h5.trans g4), g6, Subset.rfl⟩
        · simp only [Function.update_of_ne hik]
          obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h3 i (by omega)
          exact ⟨a1, a2, a3, a4, a5, g2.trans a6⟩
      · rw [Function.update_of_ne (show i ≠ k by omega)]
        by_cases hjk : j = k
        · subst hjk; rw [Function.update_self]; exact g1.trans (h3 i hij).2.2.2.2.2
        · rw [Function.update_of_ne hjk]; exact h4 i j hij (by omega)
  exact key g le_rfl

end

end SudakovDegenerateRamsey
