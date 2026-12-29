import Conjectures.EdgeCriticalTreeTriples.Shadow

/-!
# Stability for triple systems
-/

namespace EdgeCriticalTreeTriples

open Finset

universe u

section counting
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} {W : Finset V}

/-- The ordered pairs that form a triple of `H` with every member of `W`. -/
def full (H : Finset (Finset V)) (W : Finset V) : Finset (V × V) :=
  {q | ∀ w ∈ W, {q.1, q.2, w} ∈ H}

lemma mem_full {x y : V} : (x, y) ∈ full H W ↔ ∀ w ∈ W, {x, y, w} ∈ H := by simp [full]

lemma full_notMem {x y : V} (hH : IsTripleSystem H) (h : (x, y) ∈ full H W) : x ∉ W ∧ y ∉ W := by
  replace h := mem_full.1 h
  constructor
  · intro hx; have := triple_ne hH (h x hx); exact this.2.1 rfl
  · intro hy; have := triple_ne hH (h y hy); exact this.2.2 rfl

/-- Half of the pairs completed by `w` are distinct triples at `w`. -/
lemma card_full_le (hH : IsTripleSystem H) {w : V} (hw : w ∈ W) :
    #(full H W) ≤ 2 * #((full H W).image fun q => ({q.1, q.2, w} : Finset V)) := by
  refine card_le_mul_card_image (β := Finset V) _ _ fun h hh => ?_
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 hh
  refine (card_le_card (t := {(x, y), (y, x)}) ?_).trans card_le_two
  rintro ⟨x', y'⟩ hq
  obtain ⟨hq, he⟩ := mem_filter.1 hq
  simp only at he
  have n1 := triple_ne hH (mem_full.1 hxy w hw)
  have n2 := triple_ne hH (mem_full.1 hq w hw)
  have h1 : x' ∈ ({x, y, w} : Finset V) := he ▸ by simp
  have h2 : y' ∈ ({x, y, w} : Finset V) := he ▸ by simp
  simp only [mem_insert, mem_singleton] at h1 h2
  simp only [mem_insert, mem_singleton, Prod.mk.injEq]
  rcases h1 with rfl | rfl | rfl
  · rcases h2 with rfl | rfl | rfl
    · exact absurd rfl n2.1
    · exact .inl ⟨rfl, rfl⟩
    · exact absurd rfl n2.2.2
  · rcases h2 with rfl | rfl | rfl
    · exact .inr ⟨rfl, rfl⟩
    · exact absurd rfl n2.1
    · exact absurd rfl n2.2.2
  · exact absurd rfl n2.2.1

lemma card_full_le_degree (hH : IsTripleSystem H) {w : V} (hw : w ∈ W) :
    #(full H W) ≤ 2 * #{h ∈ H | w ∈ h} := by
  refine (card_full_le hH hw).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro h hh
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 hh
  exact mem_filter.2 ⟨mem_full.1 hxy w hw, by simp⟩

/-- The triples avoiding `W` and those given by the pairs completed by all of `W` are distinct. -/
lemma card_avoid_le (hH : IsTripleSystem H) :
    #W * #(full H W) + 2 * #{h ∈ H | Disjoint h W} ≤ 2 * #H := by
  let I : V → Finset (Finset V) := fun w => (full H W).image fun q => ({q.1, q.2, w} : Finset V)
  have hI : ∀ w ∈ W, ∀ h ∈ I w, h ∈ H ∧ h ∩ W = {w} := by
    intro w hw h hh
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 hh
    refine ⟨mem_full.1 hxy w hw, ?_⟩
    have := full_notMem hH hxy
    ext v
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩
      · exact absurd h this.1
      · exact absurd h this.2
      · rfl
    · rintro rfl; exact ⟨by simp, hw⟩
  have h1 : #(W.biUnion I) = ∑ w ∈ W, #(I w) := by
    refine card_biUnion fun w hw w' hw' hne => ?_
    rw [Function.onFun, disjoint_left]
    intro h hh hh'
    have := (hI w hw h hh).2.symm.trans (hI w' hw' h hh').2
    exact hne (singleton_injective this)
  have h2 : Disjoint (W.biUnion I) {h ∈ H | Disjoint h W} := by
    rw [disjoint_left]
    intro h hh hh'
    obtain ⟨w, hw, hh⟩ := mem_biUnion.1 hh
    have := (hI w hw h hh).2
    rw [disjoint_iff_inter_eq_empty.1 (mem_filter.1 hh').2] at this
    exact (singleton_ne_empty w) this.symm
  have h3 : #(W.biUnion I ∪ {h ∈ H | Disjoint h W}) ≤ #H := by
    refine card_le_card (union_subset (fun h hh => ?_) (filter_subset _ _))
    obtain ⟨w, hw, hh⟩ := mem_biUnion.1 hh
    exact (hI w hw h hh).1
  rw [card_union_of_disjoint h2, h1] at h3
  have h4 : #W * #(full H W) ≤ 2 * ∑ w ∈ W, #(I w) := by
    rw [mul_sum, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun w hw => card_full_le hH hw
  omega

/-- A vertex lies in at most `n²/2` triples. -/
lemma two_mul_degree_le (hH : IsTripleSystem H) (w : V) :
    2 * #{h ∈ H | w ∈ h} ≤ Fintype.card V ^ 2 := by
  have h1 : #{h ∈ H | w ∈ h} ≤ #((univ : Finset V).erase w |>.powersetCard 2) := by
    refine card_le_card_of_injOn (fun h => h.erase w) ?_ ?_
    · intro h hh
      obtain ⟨hh, hw⟩ := mem_filter.1 hh
      refine mem_powersetCard.2 ⟨erase_subset_erase _ (subset_univ _), ?_⟩
      rw [card_erase_of_mem hw, hH h hh]
    · intro h hh h' hh' he
      rw [← insert_erase (mem_filter.1 hh).2, ← insert_erase (mem_filter.1 hh').2]
      exact congrArg _ he
  rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Nat.choose_two_right] at h1
  have h2 := Nat.div_mul_le_self ((Fintype.card V - 1) * (Fintype.card V - 1 - 1)) 2
  have h3 : (Fintype.card V - 1) * (Fintype.card V - 1 - 1) ≤ Fintype.card V ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  omega

end counting

section stab
variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α} {t : ℕ}

/-- **Structure of near-extremal triple systems.** Almost every pair is completed to a triple by
every member of one `t`-set. -/
theorem exists_dominating_set (hT : T.IsTree) (ht : 1 ≤ t)
    (hτ : T.vertexCoverNum = (t + 1 : ℕ)) (hσ : crosscutNum T = (t + 1 : ℕ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ H : Finset (Finset V), ExpansionFree T H →
      (2 * #H : ℝ) ≤ (t + ε) * (Fintype.card V : ℝ) ^ 2 ∧
      ((t - δ) * (Fintype.card V : ℝ) ^ 2 ≤ 2 * #H → ∃ W : Finset V, #W = t ∧
        (1 - ε) * (Fintype.card V : ℝ) ^ 2 ≤ #(full H W)) := by
  classical
  wlog hε1 : ε < 1 generalizing ε
  · obtain ⟨δ, hδ, n₀, h⟩ := this (1 / 2) (by norm_num) (by norm_num)
    refine ⟨δ, hδ, n₀, fun V _ _ hn H hfree => ?_⟩
    obtain ⟨h1, h2⟩ := h V hn H hfree
    have hn2 : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by positivity
    refine ⟨by nlinarith, fun hH => ?_⟩
    obtain ⟨W, hW, h3⟩ := h2 hH
    exact ⟨W, hW, by nlinarith⟩
  obtain ⟨D⟩ := exists_treeData hT ht hτ hσ
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨δ, hδ, n₀, hn₀⟩ := D.shadow_structure.{u} hT (ε / 8) (by positivity)
  refine ⟨min δ (ε / 8), by positivity, n₀ + 1, fun V _ _ hn H hfree => ?_⟩
  obtain ⟨h1, h2⟩ := hn₀ V (by omega) H hfree
  set n := Fintype.card V
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hS : (#(oShadow H) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : #(oShadow H) ≤ n ^ 2 := (card_le_univ _).trans (by rw [Fintype.card_prod, sq])
    exact_mod_cast this
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  refine ⟨by nlinarith, fun hH => ?_⟩
  have m1 := min_le_left δ (ε / 8)
  have m2 := min_le_right δ (ε / 8)
  obtain ⟨Λ, hΛ⟩ := h2 (by nlinarith)
  have hS' : (1 - ε / 4) * (n : ℝ) ^ 2 ≤ #(oShadow H) := by
    have a : (t : ℝ) * ((1 - ε / 4) * (n : ℝ) ^ 2) ≤ t * #(oShadow H) := by nlinarith
    exact le_of_mul_le_mul_left a (by linarith)
  set good := {q ∈ oShadow H | Labelled H t Λ q}
  have hgood : (1 - 3 * ε / 8) * (n : ℝ) ^ 2 ≤ #good := by
    have : (#good : ℝ) + #{q ∈ oShadow H | ¬ Labelled H t Λ q} = #(oShadow H) := by
      exact_mod_cast card_filter_add_card_filter_not (Labelled H t Λ)
    linarith
  -- the most popular label
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : V, (1 - 3 * ε / 8) * n ≤ #{y | (x₀, y) ∈ good} := by
    by_contra! hcon
    have h3 : (#good : ℝ) = ∑ x, (#{y | (x, y) ∈ good} : ℝ) := by
      have := card_filter_prod fun x y : V => (x, y) ∈ good
      rw [show ({p : V × V | (p.1, p.2) ∈ good} : Finset _) = good by ext; simp] at this
      exact_mod_cast this
    have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    have h4 : ∑ x : V, (#{y | (x, y) ∈ good} : ℝ) < ∑ x : V, (1 - 3 * ε / 8) * n :=
      sum_lt_sum_of_nonempty univ_nonempty fun x _ => hcon x
    rw [sum_const, card_univ, nsmul_eq_mul] at h4
    nlinarith
  have hne : ({y | (x₀, y) ∈ good} : Finset V).Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #{y | (x₀, y) ∈ good} := lt_of_lt_of_le (by nlinarith) hx₀
    exact_mod_cast this
  have hW : #(Λ x₀) = t := by
    obtain ⟨y, hy⟩ := hne
    simp only [good, mem_filter, mem_univ, true_and] at hy
    exact hy.2.2.1
  refine ⟨Λ x₀, hW, ?_⟩
  set N : Finset V := {y | (x₀, y) ∈ good}
  have hN : ∀ y ∈ N, Λ y = Λ x₀ := by
    intro y hy
    simp only [N, good, mem_filter, mem_univ, true_and] at hy
    exact hy.2.1.symm
  have hsub : good ⊆ full H (Λ x₀) ∪ Nᶜ ×ˢ univ := by
    rintro ⟨x, y⟩ h
    by_cases hx : x ∈ N
    · refine mem_union_left _ (mem_full.2 fun w hw => ?_)
      rw [← hN x hx] at hw
      exact (mem_filter.1 h).2.2.2 w hw
    · exact mem_union_right _ (by simp [hx])
  have h6 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_product, card_univ] at h6
  have h7 : (#good : ℝ) ≤ #(full H (Λ x₀)) + #Nᶜ * n := by exact_mod_cast h6
  have h8 : (#Nᶜ : ℝ) + #N = n := by exact_mod_cast card_compl_add_card N
  nlinarith

/-- **Stability for triple systems.** A `T³`-free system with at least `(t/2 - δ) n²` triples has
a set `W` of `t` vertices that meets all but `ε n²` triples, and every member of `W` has degree
within `ε n²` of `n²/2`. -/
theorem triple_stability (hT : T.IsTree) (ht : 1 ≤ t)
    (hτ : T.vertexCoverNum = (t + 1 : ℕ)) (hσ : crosscutNum T = (t + 1 : ℕ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ H : Finset (Finset V), ExpansionFree T H →
      (t / 2 - δ) * (Fintype.card V : ℝ) ^ 2 ≤ #H → ∃ W : Finset V, #W = t ∧
        (#{h ∈ H | Disjoint h W} : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
        ∀ w ∈ W, |(#{h ∈ H | w ∈ h} : ℝ) - (Fintype.card V : ℝ) ^ 2 / 2| ≤
          ε * (Fintype.card V : ℝ) ^ 2 := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hε' : 0 < ε / (t + 1) := by positivity
  obtain ⟨δ, hδ, n₀, h⟩ := exists_dominating_set.{u} hT ht hτ hσ (ε / (t + 1)) hε'
  refine ⟨δ / 2, by positivity, n₀, fun V _ _ hn H hfree hH => ?_⟩
  obtain ⟨h1, h2⟩ := h V hn H hfree
  obtain ⟨W, hW, h3⟩ := h2 (by linarith)
  set N := (Fintype.card V : ℝ) ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  have he : ε / (t + 1) * (t + 1) = ε := by field_simp
  have he1 : ε / (t + 1) ≤ ε := by nlinarith
  refine ⟨W, hW, ?_, fun w hw => ?_⟩
  · have h4 := card_avoid_le (W := W) hfree.1
    rw [hW] at h4
    have h4' : (t * #(full H W) + 2 * #{h ∈ H | Disjoint h W} : ℝ) ≤ 2 * #H := by
      exact_mod_cast h4
    have h5 : t * ((1 - ε / (t + 1)) * N) ≤ t * #(full H W) := by gcongr
    have h6 : ε / (t + 1) * (t + 1) * N = ε * N := by rw [he]
    nlinarith
  · have h4 := card_full_le_degree hfree.1 hw
    have h5 := two_mul_degree_le hfree.1 w
    have h4' : (#(full H W) : ℝ) ≤ 2 * #{h ∈ H | w ∈ h} := by exact_mod_cast h4
    have h5' : (2 * #{h ∈ H | w ∈ h} : ℝ) ≤ N := by rw [hN]; exact_mod_cast h5
    have h6 := mul_le_mul_of_nonneg_right he1 hN0
    have h7 : 0 ≤ ε * N := by positivity
    rw [abs_le]
    constructor <;> linarith

end stab

end EdgeCriticalTreeTriples
