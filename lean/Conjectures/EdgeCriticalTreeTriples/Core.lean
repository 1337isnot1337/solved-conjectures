import Conjectures.EdgeCriticalTreeTriples.Bounded

/-!
# A bounded exceptional set for triple systems
-/

namespace EdgeCriticalTreeTriples

open Finset

universe u

variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α} {M t : ℕ}

/-- A triple off `W` cannot contain two vertices of `Y`. -/
theorem no_two_good (hT : T.IsTree) (ht : 1 ≤ t) (hτ : T.vertexCoverNum = (t + 1 : ℕ))
    (hσ : crosscutNum T = (t + 1 : ℕ)) {e : Sym2 α} (he : IsCriticalEdge T e) (hM : Big α M)
    {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} (hfree : ExpansionFree T H)
    {W Y : Finset V} (hWt : #W = t) (hY : Dominated H M W Y (2 * Fintype.card α + 4)) {x z y : V}
    (h : {x, z, y} ∈ H) (hx : x ∉ W) (hz : z ∈ Y) (hy : y ∈ Y) : False := by
  classical
  have hzW := hY.notMem z hz
  have hyW := hY.notMem y hy
  rcases critical_cases hT ht hτ hσ he with ⟨D, hr⟩ | ⟨I, a, b, hI, hIt, ha, hb, hab, haI, hcov⟩
  · obtain ⟨e, he, -⟩ := TreeData.exists_order D.u
    have h1 := D.heads_card e he
    obtain ⟨x₁, hx₁⟩ := card_pos.1 (lt_of_lt_of_eq hr h1.symm)
    have hx₁' : x₁ ∈ D.heads e := hx₁
    refine hfree.2 (D.of_offCover (a := z) (b := x) hM hWt hY (TreeData.mem_heads.1 hx₁').1
      (TreeData.mate_ne hx₁') hfree.1 (by rwa [Finset.insert_comm]) hzW hx hyW (hY.heavy y hy) ?_)
    rw [filter_true_of_mem fun w hw => hY.heavy z hz w hw, hWt]
    have h2 := D.dg_mate_card_le ⟨(TreeData.mem_heads.1 hx₁').1, TreeData.mate_ne hx₁'⟩
    have h3 := D.dg_pos (D.mate_notMem x₁ (TreeData.mem_heads.1 hx₁').1)
    have h4 := D.card_eq
    omega
  · exact hfree.2 (of_offCover_leaf hM hI hIt ha hb hab haI hcov hWt hY hfree.1 h hx hzW hyW
      (hY.heavy y hy))

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of partners of `y` completed by all of `W`. -/
def ldeg (H : Finset (Finset V)) (W : Finset V) (y : V) : ℕ := #{z | (y, z) ∈ full H W}

lemma ldeg_le_codeg {H : Finset (Finset V)} {W : Finset V} {w : V} (hw : w ∈ W) (y : V) :
    ldeg H W y ≤ codeg H y w := by
  refine card_le_card fun z hz => ?_
  simp only [mem_filter, mem_univ, true_and] at hz ⊢
  rw [Finset.pair_comm]; exact mem_full.1 hz w hw

lemma ldeg_eq_zero {H : Finset (Finset V)} (hH : IsTripleSystem H) {W : Finset V} {y : V}
    (hy : y ∈ W) : ldeg H W y = 0 := by
  rw [ldeg, card_eq_zero, filter_eq_empty_iff]
  exact fun z _ h => (full_notMem hH h).1 hy

/-- The set of vertices with more than `s` such partners is dominated by `W`, if few vertices are
left out. -/
lemma dominated_of_ldeg {H : Finset (Finset V)} (hH : IsTripleSystem H) {W : Finset V}
    (M d : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hd : (d + M + #{y | ¬ s < (ldeg H W y : ℝ)} : ℝ) ≤ s) (hn : s ≤ Fintype.card V) :
    Dominated H M W {y | s < (ldeg H W y : ℝ)} d := by
  set Y : Finset V := {y | s < (ldeg H W y : ℝ)}
  set E : Finset V := {y | ¬ s < (ldeg H W y : ℝ)}
  have hYs : ∀ y ∈ Y, s < (ldeg H W y : ℝ) := fun y hy => (mem_filter.1 hy).2
  have hYE : ∀ y, y ∉ Y → y ∈ E := fun y hy => mem_filter.2 ⟨mem_univ _, fun h =>
    hy (mem_filter.2 ⟨mem_univ _, h⟩)⟩
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hE0 : (0 : ℝ) ≤ #E := by positivity
  have hdegY : ∀ y ∈ Y, d ≤ #{z ∈ Y | (y, z) ∈ full H W} := by
    intro y hy
    have h1 : ldeg H W y ≤ #{z ∈ Y | (y, z) ∈ full H W} + #E := by
      refine (card_le_card fun z hz => ?_).trans (card_union_le _ _)
      by_cases h : z ∈ Y
      · exact mem_union_left _ (mem_filter.2 ⟨h, (mem_filter.1 hz).2⟩)
      · exact mem_union_right _ (hYE z h)
    have h1' : (ldeg H W y : ℝ) ≤ #{z ∈ Y | (y, z) ∈ full H W} + #E := by exact_mod_cast h1
    have h2 := hYs y hy
    have : (d : ℝ) ≤ #{z ∈ Y | (y, z) ∈ full H W} := by linarith
    exact_mod_cast this
  refine ⟨fun y hy h => ?_, fun y hy w hw => ?_, hdegY, ?_⟩
  · have := hYs y hy
    rw [ldeg_eq_zero hH h, Nat.cast_zero] at this; linarith
  · have h1 : (ldeg H W y : ℝ) ≤ codeg H y w := by exact_mod_cast ldeg_le_codeg hw y
    have h2 := hYs y hy
    have : (M : ℝ) ≤ codeg H y w := by linarith
    exact_mod_cast this
  · have h1 : (#Y + #E : ℝ) = Fintype.card V := by
      exact_mod_cast card_filter_add_card_filter_not (s := (univ : Finset V)) _
    have : (d : ℝ) ≤ #Y := by linarith
    exact_mod_cast this

lemma card_full_eq (H : Finset (Finset V)) (W : Finset V) : #(full H W) = ∑ y, ldeg H W y := by
  unfold ldeg
  rw [← card_filter_prod fun y z => (y, z) ∈ full H W]
  congr 1; ext; simp

/-- The elementary conclusion that a linear cost bounds the number of exceptional vertices. -/
lemma bounded_of_cost {n b h m C C₂ ε β : ℝ} (hn : 0 < n) (hb : 0 ≤ b)
    (hbn : b ≤ β * n) (hβ : 4 * (C * β) ≤ ε) (hC : 0 ≤ C) (h1 : m - C₂ * n ≤ h)
    (h2 : h ≤ m - ε / 2 * b * n + C * (n + b ^ 2)) : ε * b ≤ 4 * (C + C₂) := by
  have h3 : C * b ^ 2 ≤ ε / 4 * b * n := by
    calc C * b ^ 2 = C * b * b := by ring
      _ ≤ C * b * (β * n) := by gcongr
      _ = (C * β) * (b * n) := by ring
      _ ≤ (ε / 4) * (b * n) := by gcongr; linarith
      _ = _ := by ring
  have h4 : n * (ε * b) ≤ n * (4 * (C + C₂)) := by linarith
  exact le_of_mul_le_mul_left h4 hn

end

/-- **Triple systems within a linear term of the cover construction have a bounded exceptional
set.** -/
theorem triple_core (hT : T.IsTree) (ht : 1 ≤ t) (hτ : T.vertexCoverNum = (t + 1 : ℕ))
    (hσ : crosscutNum T = (t + 1 : ℕ)) {e : Sym2 α} (he : IsCriticalEdge T e) (hM : Big α M)
    (C₂ : ℝ) :
    ∃ b₀ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ H : Finset (Finset V), ExpansionFree T H →
      t / 2 * (Fintype.card V : ℝ) ^ 2 - C₂ * Fintype.card V ≤ #H →
      ∃ W Y : Finset V, #W = t ∧ Dominated H M W Y (2 * Fintype.card α + 4) ∧
        #(W ∪ Y)ᶜ ≤ b₀ ∧ (∀ y ∈ Y, 99 / 100 * (Fintype.card V : ℝ) < ldeg H W y) ∧
        ∀ x ∈ (W ∪ Y)ᶜ, (ldeg H W x : ℝ) ≤ 99 / 100 * Fintype.card V := by
  classical
  obtain ⟨ε₁, hε₁, C, hC⟩ := exceptional_cost.{u} hT ht hτ hσ he hM (c := 1) (ε := 1 / 100) le_rfl
    (by norm_num) (by norm_num)
  let β : ℝ := 1 / (400 * (C + 1))
  have hβ : 0 < β := by positivity
  have hβ1 : β ≤ 1 / 400 := by
    have : (0 : ℝ) ≤ C := by positivity
    simp only [β]
    gcongr; linarith
  have hβC : 4 * (C * β) ≤ 1 / 100 := by
    simp only [β]
    rw [mul_one_div, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨δ, hδ, n₁, hn₁⟩ := exists_dominating_set.{u} hT ht hτ hσ (β / 100) (by positivity)
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (2 * C₂ / δ)
  let d := 2 * Fintype.card α + 4
  refine ⟨⌈400 * (C + C₂)⌉₊, n₁ + n₂ + 2 * (d + M) + 1, fun V _ _ hn H hfree hlow => ?_⟩
  obtain ⟨-, h2⟩ := hn₁ V (by omega) H hfree
  set n := Fintype.card V
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨W, hW, hfull⟩ := h2 (by
    have h3 : (n₂ : ℝ) ≤ n := by exact_mod_cast (by omega : n₂ ≤ n)
    have h4 := (div_le_iff₀ hδ).1 (hn₂.trans h3)
    nlinarith)
  let Y : Finset V := {y | 99 / 100 * (n : ℝ) < ldeg H W y}
  set E : Finset V := {y | ¬ 99 / 100 * (n : ℝ) < ldeg H W y}
  have hE : (#E : ℝ) ≤ β * n := by
    rw [card_full_eq] at hfull
    have h3 : ((∑ y, ldeg H W y : ℕ) : ℝ) ≤ ∑ y : V, ((n : ℝ) - if y ∈ E then (1 / 100 * n : ℝ) else 0) := by
      push_cast
      refine sum_le_sum fun y _ => ?_
      split_ifs with hy
      · have := (mem_filter.1 hy).2; linarith
      · rw [sub_zero]; exact_mod_cast card_le_univ _
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_mem, univ_inter, sum_const,
      nsmul_eq_mul] at h3
    have h4 := hfull.trans h3
    change _ * (n : ℝ) ^ 2 ≤ n * n - #E * (1 / 100 * n) at h4
    have h5 : (n : ℝ) * #E ≤ n * (β * n) := by linarith
    exact le_of_mul_le_mul_left h5 hnpos
  have hdom : Dominated H M W Y d := by
    refine dominated_of_ldeg hfree.1 M d _ (by positivity) ?_ ?_
    · have h3 : (2 * (d + M) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * (d + M) ≤ n)
      change (d + M + #E : ℝ) ≤ _
      nlinarith
    · change 99 / 100 * (n : ℝ) ≤ n; linarith
  have hBE : (W ∪ Y)ᶜ ⊆ E := by
    intro x hx
    simp only [mem_compl, mem_union, not_or] at hx
    exact mem_filter.2 ⟨mem_univ _, fun h => hx.2 (mem_filter.2 ⟨mem_univ _, h⟩)⟩
  have hb : (#(W ∪ Y)ᶜ : ℝ) ≤ β * n := le_trans (by exact_mod_cast card_le_card hBE) hE
  have hP : Position H M W Y d 1 (1 / 100) ε₁ := by
    refine ⟨hdom, ?_, fun x _ => ?_, fun x hx => ?_⟩
    · have h3 : ∑ w ∈ W, ∑ y ∈ Y, #{y' ∈ Y | {y, y', w} ∈ H} ≤ #W * (#Y * #Y) := by
        calc _ ≤ ∑ w ∈ W, ∑ y ∈ Y, #Y :=
              sum_le_sum fun _ _ => sum_le_sum fun _ _ => card_le_card (filter_subset _ _)
          _ = _ := by simp
      have h3' : ((∑ w ∈ W, ∑ y ∈ Y, #{y' ∈ Y | {y, y', w} ∈ H} : ℕ) : ℝ) ≤
        #W * (#Y * #Y) := by exact_mod_cast h3
      linarith
    · have h3 : (#{y ∈ Y | (x, y) ∈ oShadow H} : ℝ) ≤ n := by exact_mod_cast card_le_univ _
      change _ ≤ _ * (n : ℝ)
      nlinarith
    · have h3 := (mem_filter.1 (hBE hx)).2
      have h4 : #{y ∈ Y | (x, y) ∈ full H W} ≤ ldeg H W x :=
        card_le_card (filter_subset_filter _ (subset_univ _))
      have h4' : (#{y ∈ Y | (x, y) ∈ full H W} : ℝ) ≤ ldeg H W x := by exact_mod_cast h4
      change _ ≤ _ * (n : ℝ)
      linarith
  have h3 := hC V H hfree W Y hW hP
  have h4 := bounded_of_cost (m := t / 2 * (n : ℝ) ^ 2) hnpos (by positivity) hb hβC
    (by positivity) hlow (h3.trans (le_of_eq (by ring)))
  refine ⟨W, Y, hW, hdom, ?_, fun y hy => (mem_filter.1 hy).2,
    fun x hx => not_lt.1 (mem_filter.1 (hBE hx)).2⟩
  have h5 : (#(W ∪ Y)ᶜ : ℝ) ≤ 400 * (C + C₂) := by linarith
  exact_mod_cast h5.trans (Nat.le_ceil _)

end EdgeCriticalTreeTriples
