import Conjectures.EdgeCriticalTreeTriples.Core
import Conjectures.EdgeCriticalTreeTriples.GraphStability

/-!
# A bounded exceptional set for graphs with many triangles
-/

namespace EdgeCriticalTreeTriples

open Finset

universe u

section
variable {V : Type*} [Fintype V] [DecidableEq V] {F : Finset (V × V)} {A P Q : Finset V} {γ : ℝ}

/-- Two sets on different sides without pairs of `F` have a small product of sizes. -/
lemma few_across (h : (1 / 2 - γ ^ 2) * (Fintype.card V : ℝ) ^ 2 ≤ #(F ∩ cross A))
    (hP : P ⊆ A) (hQ : Disjoint Q A) (hno : ∀ p ∈ P, ∀ q ∈ Q, (p, q) ∉ F) :
    (#P * #Q : ℝ) ≤ γ ^ 2 * (Fintype.card V : ℝ) ^ 2 := by
  have h1 : #(P ×ˢ Q) + #(F ∩ cross A) ≤ #(cross A) := by
    rw [← card_union_of_disjoint]
    · refine card_le_card (union_subset ?_ inter_subset_right)
      rintro ⟨p, q⟩ h
      obtain ⟨hp, hq⟩ := mem_product.1 h
      rw [mem_cross]
      have := hP hp; have := disjoint_left.1 hQ hq; tauto
    · rw [disjoint_left]
      rintro ⟨p, q⟩ h h'
      obtain ⟨hp, hq⟩ := mem_product.1 h
      exact hno p hp q hq (mem_inter.1 h').1
  rw [card_cross, card_product] at h1
  have h2 : (#A + #Aᶜ : ℝ) = Fintype.card V := by exact_mod_cast card_add_card_compl A
  have h3 : (#P * #Q + #(F ∩ cross A) : ℝ) ≤ 2 * (#A * #Aᶜ) := by exact_mod_cast h1
  rw [← h2] at h ⊢
  nlinarith [sq_nonneg ((#A : ℝ) - #Aᶜ)]

/-- Both sides have about half of the vertices. -/
lemma sides_le (hγ : 0 < γ)
    (h : (1 / 2 - γ ^ 2) * (Fintype.card V : ℝ) ^ 2 ≤ #(F ∩ cross A)) :
    (#A : ℝ) ≤ (1 / 2 + γ) * Fintype.card V ∧ (#Aᶜ : ℝ) ≤ (1 / 2 + γ) * Fintype.card V := by
  have h1 := card_le_card (inter_subset_right (s₁ := F) (s₂ := cross A))
  rw [card_cross] at h1
  have h2 : (#A + #Aᶜ : ℝ) = Fintype.card V := by exact_mod_cast card_add_card_compl A
  have h3 : (#(F ∩ cross A) : ℝ) ≤ 2 * (#A * #Aᶜ) := by exact_mod_cast h1
  have hn : (0 : ℝ) ≤ Fintype.card V := by positivity
  have h4 : ((#A : ℝ) - #Aᶜ) ^ 2 ≤ (2 * γ * Fintype.card V) ^ 2 := by
    have : (0 : ℝ) ≤ γ ^ 2 * (Fintype.card V : ℝ) ^ 2 := by positivity
    rw [← h2] at h this ⊢
    nlinarith
  have h5 := abs_le_of_sq_le_sq' h4 (by positivity)
  constructor <;> linarith [h5.1, h5.2]

/-- Two such sets together have at most about half of the vertices. -/
lemma add_le_half (hγ : 0 < γ)
    (h : (1 / 2 - γ ^ 2) * (Fintype.card V : ℝ) ^ 2 ≤ #(F ∩ cross A))
    (hP : P ⊆ A) (hQ : Disjoint Q A) (hno : ∀ p ∈ P, ∀ q ∈ Q, (p, q) ∉ F) :
    (#P + #Q : ℝ) ≤ (1 / 2 + 2 * γ) * Fintype.card V := by
  have h1 := few_across h hP hQ hno
  obtain ⟨h2, h3⟩ := sides_le hγ h
  have h4 : (#P : ℝ) ≤ #A := by exact_mod_cast card_le_card hP
  have h5 : (#Q : ℝ) ≤ #Aᶜ := by
    exact_mod_cast card_le_card fun q hq => mem_compl.2 (disjoint_left.1 hQ hq)
  by_contra! hcon
  have hn : (0 : ℝ) ≤ γ * Fintype.card V := by positivity
  have h6 : γ * Fintype.card V < #P := by linarith
  have h7 : γ * Fintype.card V < #Q := by linarith
  have h8 : (γ * Fintype.card V) * (γ * Fintype.card V) < #P * #Q :=
    mul_lt_mul'' h6 h7 hn hn
  nlinarith

/-- Few vertices have small degree in a nearly complete bipartite `F`. -/
lemma card_low_le (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 1000)
    (hfull : (1 / 2 - γ ^ 2) * (Fintype.card V : ℝ) ^ 2 ≤ #(F ∩ cross A)) :
    (#{y | ¬ 49 / 100 * (Fintype.card V : ℝ) < #{z | (y, z) ∈ F}} : ℝ) ≤
      200 * γ * Fintype.card V := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
  · have h1 : #{y | ¬ 49 / 100 * (Fintype.card V : ℝ) < #{z | (y, z) ∈ F}} ≤ Fintype.card V :=
      card_le_univ _
    rw [Nat.le_zero.1 (h1.trans h0.le)]; simp only [Nat.cast_zero]; positivity
  obtain ⟨hs1, hs2⟩ := sides_le hγ hfull
  set n := Fintype.card V
  have hnpos : (0 : ℝ) < n := by exact_mod_cast h0
  have hγγ : γ ^ 2 ≤ γ / 1000 := by nlinarith
  have hAA : (#A + #Aᶜ : ℝ) = n := by exact_mod_cast card_add_card_compl A
  set E : Finset V := {y | ¬ 49 / 100 * (n : ℝ) < #{z | (y, z) ∈ F}}
  -- few vertices have small degree
  let opp : V → ℕ := fun y => if y ∈ A then #Aᶜ else #A
  have hopp : ∀ y, #{z | (y, z) ∈ F ∩ cross A} ≤ opp y := by
    intro y
    simp only [opp]
    split_ifs with hy <;> refine card_le_card fun z hz => ?_
    · have := mem_cross.1 (mem_inter.1 (mem_filter.1 hz).2).2
      rw [mem_compl]; tauto
    · have := mem_cross.1 (mem_inter.1 (mem_filter.1 hz).2).2
      tauto
  have hoppsum : (∑ y, opp y : ℕ) = 2 * (#A * #Aᶜ) := by
    simp only [opp]
    rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, filter_mem_eq_inter, univ_inter]
    have : ({x | x ∉ A} : Finset V) = Aᶜ := by ext; simp
    rw [this]; ring
  have hopp1 : ∀ y, (499 / 1000 : ℝ) * n ≤ opp y := by
    intro y
    have : γ * n ≤ 1 / 1000 * n := by gcongr
    simp only [opp]
    split_ifs <;> linarith
  have h3 : #(F ∩ cross A) = ∑ y, #{z | (y, z) ∈ F ∩ cross A} := by
    rw [← card_filter_prod fun y z => (y, z) ∈ F ∩ cross A]
    congr 1; ext; simp
  have h4 : (#(F ∩ cross A) : ℝ) ≤
      ∑ y : V, ((opp y : ℝ) - if y ∈ E then (9 / 1000 * n : ℝ) else 0) := by
    rw [h3, Nat.cast_sum]
    refine sum_le_sum fun y _ => ?_
    split_ifs with hy
    · have h5 := not_lt.1 (mem_filter.1 hy).2
      have h6 : #{z | (y, z) ∈ F ∩ cross A} ≤ #{z | (y, z) ∈ F} :=
        card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, (mem_inter.1 (mem_filter.1 hz).2).1⟩
      have h6' : (#{z | (y, z) ∈ F ∩ cross A} : ℝ) ≤ #{z | (y, z) ∈ F} := by exact_mod_cast h6
      have := hopp1 y
      linarith
    · rw [sub_zero]; exact_mod_cast hopp y
  rw [sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at h4
  have h5 : (∑ y, (opp y : ℝ)) ≤ (n : ℝ) ^ 2 / 2 := by
    have : (∑ y, (opp y : ℝ)) = 2 * (#A * #Aᶜ) := by exact_mod_cast hoppsum
    rw [this, ← hAA]; nlinarith [sq_nonneg ((#A : ℝ) - #Aᶜ)]
  have h6 : γ ^ 2 * (n : ℝ) ^ 2 ≤ γ / 1000 * (n : ℝ) ^ 2 := by gcongr
  have h8 : (n : ℝ) * #E ≤ n * (200 * γ * n) := by
    have : 0 ≤ γ * (n : ℝ) ^ 2 := by positivity
    linarith
  exact le_of_mul_le_mul_left h8 hnpos

variable {G : SimpleGraph V} [DecidableRel G.Adj] {Y : Finset V}

omit [Fintype V] in
lemma card_adj_split (A : Finset V) {x : V} : #{y ∈ Y | G.Adj x y} =
    #{y ∈ Y | G.Adj x y ∧ y ∈ A} + #{y ∈ Y | G.Adj x y ∧ y ∉ A} := by
  have h := card_filter_add_card_filter_not (s := {y ∈ Y | G.Adj x y}) fun y => y ∈ A
  rw [filter_filter, filter_filter] at h
  exact h.symm

/-- The size of an independent neighbourhood. -/
lemma card_nbrs_le (hγ : 0 < γ)
    (hfull : (1 / 2 - γ ^ 2) * (Fintype.card V : ℝ) ^ 2 ≤ #(F ∩ cross A))
    (hfadj : ∀ x y, (x, y) ∈ F → G.Adj x y) {x : V}
    (hind : ∀ y ∈ Y, ∀ y' ∈ Y, G.Adj x y → G.Adj x y' → ¬ G.Adj y y') :
    (#{y ∈ Y | G.Adj x y ∧ y ∈ A} * #{y ∈ Y | G.Adj x y ∧ y ∉ A} : ℝ) ≤
        γ ^ 2 * (Fintype.card V : ℝ) ^ 2 ∧
      (#{y ∈ Y | G.Adj x y} : ℝ) ≤ (1 / 2 + 2 * γ) * Fintype.card V := by
  have p1 : ({y ∈ Y | G.Adj x y ∧ y ∈ A} : Finset V) ⊆ A := fun y hy => (mem_filter.1 hy).2.2
  have p2 : Disjoint ({y ∈ Y | G.Adj x y ∧ y ∉ A} : Finset V) A :=
    disjoint_left.2 fun y hy => (mem_filter.1 hy).2.2
  have p3 : ∀ p ∈ ({y ∈ Y | G.Adj x y ∧ y ∈ A} : Finset V),
      ∀ q ∈ ({y ∈ Y | G.Adj x y ∧ y ∉ A} : Finset V), (p, q) ∉ F := by
    intro p hp q hq h
    obtain ⟨hp, hp', -⟩ := mem_filter.1 hp
    obtain ⟨hq, hq', -⟩ := mem_filter.1 hq
    exact hind p hp q hq hp' hq' (hfadj p q h)
  refine ⟨few_across hfull p1 p2 p3, ?_⟩
  have h3 := add_le_half hγ hfull p1 p2 p3
  rw [card_adj_split A]; push_cast; exact h3

/-- A set of vertices of large degree without triangles splits into two independent sets. -/
lemma exists_sides (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 1000) (hnpos : (0 : ℝ) < Fintype.card V)
    (hfull : (1 / 2 - γ ^ 2) * (Fintype.card V : ℝ) ^ 2 ≤ #(F ∩ cross A))
    (hfadj : ∀ x y, (x, y) ∈ F → G.Adj x y)
    (hind : ∀ x ∈ Y, ∀ y ∈ Y, ∀ y' ∈ Y, G.Adj x y → G.Adj x y' → ¬ G.Adj y y')
    (hYne : Y.Nonempty)
    (hdeg : ∀ y ∈ Y, (48 / 100 : ℝ) * Fintype.card V ≤ #{z ∈ Y | G.Adj y z}) :
    ∃ A₁ A₂ : Finset V, A₁ ∪ A₂ = Y ∧ Disjoint A₁ A₂ ∧ (∀ x ∈ A₁, ∀ y ∈ A₁, ¬ G.Adj x y) ∧
      (∀ x ∈ A₂, ∀ y ∈ A₂, ¬ G.Adj x y) ∧
      (Fintype.card V : ℝ) / 4 ≤ #A₁ ∧ (Fintype.card V : ℝ) / 4 ≤ #A₂ := by
  classical
  obtain ⟨hs1, hs2⟩ := sides_le hγ hfull
  have hcapA := fun x (hx : x ∈ Y) => card_nbrs_le (Y := Y) hγ hfull hfadj (hind x hx)
  set n := Fintype.card V
  -- the two sides
  let A₁ : Finset V := {y ∈ Y | (#{z ∈ Y | G.Adj y z ∧ z ∈ A} : ℝ) ≤ γ * n}
  let A₂ : Finset V := {y ∈ Y | ¬ (#{z ∈ Y | G.Adj y z ∧ z ∈ A} : ℝ) ≤ γ * n}
  have hY12 : A₁ ∪ A₂ = Y := filter_union_filter_not_eq _ _
  have hdis : Disjoint A₁ A₂ := disjoint_filter_filter_not _ _ _
  have hdegY : ∀ y ∈ Y, (48 / 100 : ℝ) * n ≤
      #{z ∈ Y | G.Adj y z ∧ z ∈ A} + #{z ∈ Y | G.Adj y z ∧ z ∉ A} := by
    intro y hy
    have := hdeg y hy
    rw [card_adj_split A] at this; exact_mod_cast this
  have hγn : γ * n ≤ 1 / 1000 * n := by gcongr
  have hd1 : ∀ y ∈ A₁, (47 / 100 : ℝ) * n ≤ #{z ∈ Y | G.Adj y z ∧ z ∉ A} := by
    intro y hy
    obtain ⟨hy, h1⟩ := mem_filter.1 hy
    have := hdegY y hy; linarith
  have hd2 : ∀ y ∈ A₂, (47 / 100 : ℝ) * n ≤ #{z ∈ Y | G.Adj y z ∧ z ∈ A} := by
    intro y hy
    obtain ⟨hy, h1⟩ := mem_filter.1 hy
    have h2 := (hcapA y hy).1
    have h3 : (#{z ∈ Y | G.Adj y z ∧ z ∉ A} : ℝ) ≤ γ * n := by
      by_contra! hcon
      have h4 : (γ * n) * (γ * n) < #{z ∈ Y | G.Adj y z ∧ z ∈ A} *
        #{z ∈ Y | G.Adj y z ∧ z ∉ A} := mul_lt_mul'' (not_le.1 h1) hcon (by positivity)
          (by positivity)
      nlinarith
    have := hdegY y hy; linarith
  -- two adjacent vertices on one side would have a common neighbour in `Y`
  have hcommon : ∀ (R S₁ S₂ : Finset V), S₁ ⊆ R → S₂ ⊆ R → (#R : ℝ) ≤ (1 / 2 + γ) * n →
      (47 / 100 : ℝ) * n ≤ #S₁ → (47 / 100 : ℝ) * n ≤ #S₂ → ∃ z, z ∈ S₁ ∧ z ∈ S₂ := by
    intro R S₁ S₂ h1 h2 h3 h4 h5
    have h6 := card_union_add_card_inter S₁ S₂
    have h7 := card_le_card (union_subset h1 h2)
    have h8 : (#S₁ + #S₂ : ℝ) ≤ #R + #(S₁ ∩ S₂) := by exact_mod_cast (by omega)
    have h9 : (0 : ℝ) < #(S₁ ∩ S₂) := by linarith
    obtain ⟨z, hz⟩ := card_pos.1 (by exact_mod_cast h9 : 0 < #(S₁ ∩ S₂))
    exact ⟨z, mem_inter.1 hz⟩
  have hi1 : ∀ x ∈ A₁, ∀ y ∈ A₁, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨z, hz, hz'⟩ := hcommon Aᶜ _ _ (fun z hz => mem_compl.2 (mem_filter.1 hz).2.2)
      (fun z hz => mem_compl.2 (mem_filter.1 hz).2.2) hs2 (hd1 x hx) (hd1 y hy)
    exact hind x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 z (mem_filter.1 hz).1
      hxy (mem_filter.1 hz).2.1 (mem_filter.1 hz').2.1
  have hi2 : ∀ x ∈ A₂, ∀ y ∈ A₂, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨z, hz, hz'⟩ := hcommon A _ _ (fun z hz => (mem_filter.1 hz).2.2)
      (fun z hz => (mem_filter.1 hz).2.2) hs1 (hd2 x hx) (hd2 y hy)
    exact hind x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 z (mem_filter.1 hz).1
      hxy (mem_filter.1 hz).2.1 (mem_filter.1 hz').2.1
  -- each side is large
  have hbig1 : ∀ y ∈ A₁, (n : ℝ) / 4 ≤ #A₂ := by
    intro y hy
    have h1 : #{z ∈ Y | G.Adj y z ∧ z ∉ A} ≤ #A₂ := by
      refine card_le_card fun z hz => ?_
      obtain ⟨hz, hyz, -⟩ := mem_filter.1 hz
      rw [← hY12] at hz
      exact (mem_union.1 hz).resolve_left fun h => hi1 y hy z h hyz
    have h1' : (#{z ∈ Y | G.Adj y z ∧ z ∉ A} : ℝ) ≤ #A₂ := by exact_mod_cast h1
    have := hd1 y hy; linarith
  have hbig2 : ∀ y ∈ A₂, (n : ℝ) / 4 ≤ #A₁ := by
    intro y hy
    have h1 : #{z ∈ Y | G.Adj y z ∧ z ∈ A} ≤ #A₁ := by
      refine card_le_card fun z hz => ?_
      obtain ⟨hz, hyz, -⟩ := mem_filter.1 hz
      rw [← hY12] at hz
      exact (mem_union.1 hz).resolve_right fun h => hi2 y hy z h hyz
    have h1' : (#{z ∈ Y | G.Adj y z ∧ z ∈ A} : ℝ) ≤ #A₁ := by exact_mod_cast h1
    have := hd2 y hy; linarith
  have hex : ∀ S : Finset V, (n : ℝ) / 4 ≤ #S → S.Nonempty := by
    intro S hS
    have : (0 : ℝ) < #S := by linarith
    exact card_pos.1 (by exact_mod_cast this)
  have hboth : (n : ℝ) / 4 ≤ #A₁ ∧ (n : ℝ) / 4 ≤ #A₂ := by
    obtain ⟨y, hy⟩ := hYne
    rw [← hY12] at hy
    rcases mem_union.1 hy with hy | hy
    · have h1 := hbig1 y hy
      obtain ⟨z, hz⟩ := hex _ h1
      exact ⟨hbig2 z hz, h1⟩
    · have h1 := hbig2 y hy
      obtain ⟨z, hz⟩ := hex _ h1
      exact ⟨h1, hbig1 z hz⟩
  exact ⟨A₁, A₂, hY12, hdis, hi1, hi2, hboth⟩

end

variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α} {M t : ℕ}

set_option maxHeartbeats 1000000 in
/-- **Graphs whose number of triangles is within a linear term of the cover construction have a
bounded exceptional set**, and the other vertices off `W` induce a bipartite graph. -/
theorem graph_core (hT : T.IsTree) (ht : 1 ≤ t) (hτ : T.vertexCoverNum = (t + 1 : ℕ))
    (hσ : crosscutNum T = (t + 1 : ℕ)) {e : Sym2 α} (he : IsCriticalEdge T e) (hM : Big α M)
    (C₂ : ℝ) :
    ∃ b₀ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], ExpansionFree T (G.cliqueFinset 3) →
      t / 4 * (Fintype.card V : ℝ) ^ 2 - C₂ * Fintype.card V ≤ #(G.cliqueFinset 3) →
      ∃ W A₁ A₂ : Finset V, #W = t ∧ Disjoint A₁ A₂ ∧
        Dominated (G.cliqueFinset 3) M W (A₁ ∪ A₂) (2 * Fintype.card α + 4) ∧
        #(W ∪ (A₁ ∪ A₂))ᶜ ≤ b₀ ∧ (∀ x ∈ A₁, ∀ y ∈ A₁, ¬ G.Adj x y) ∧
        (∀ x ∈ A₂, ∀ y ∈ A₂, ¬ G.Adj x y) ∧
        (Fintype.card V : ℝ) / 4 ≤ #A₁ ∧ (Fintype.card V : ℝ) / 4 ≤ #A₂ := by
  classical
  obtain ⟨ε₁, hε₁, C, hC⟩ := exceptional_cost.{u} hT ht hτ hσ he hM (c := 1 / 2) (ε := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num)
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
  let γ : ℝ := min (min (1 / 1000) (β / 200)) (ε₁ / 2)
  have hγ : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 / 1000 := (min_le_left _ _).trans (min_le_left _ _)
  have hγ2 : γ ≤ β / 200 := (min_le_left _ _).trans (min_le_right _ _)
  have hγ3 : γ ≤ ε₁ / 2 := min_le_right _ _
  have hγγ : γ ^ 2 ≤ γ / 1000 := by nlinarith
  obtain ⟨δ, hδ, n₁, hn₁⟩ := exists_dominating_set_graph.{u} hT ht hτ hσ (γ ^ 2) (by positivity)
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (2 * C₂ / δ)
  let d := 2 * Fintype.card α + 4
  refine ⟨⌈400 * (C + C₂)⌉₊, n₁ + n₂ + 4 * (d + M) + 1, fun V _ _ hn G _ hfree hlow => ?_⟩
  obtain ⟨-, -, h2⟩ := hn₁ V (by omega) G hfree
  set n := Fintype.card V
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set H := G.cliqueFinset 3 with hH
  obtain ⟨W, A, hW, -, hfull⟩ := h2 (by
    have h3 : (n₂ : ℝ) ≤ n := by exact_mod_cast (by omega : n₂ ≤ n)
    have h4 := (div_le_iff₀ hδ).1 (hn₂.trans h3)
    nlinarith)
  obtain ⟨hs1, hs2⟩ := sides_le hγ hfull
  have hAA : (#A + #Aᶜ : ℝ) = n := by exact_mod_cast card_add_card_compl A
  let Y : Finset V := {y | 49 / 100 * (n : ℝ) < ldeg H W y}
  set E : Finset V := {y | ¬ 49 / 100 * (n : ℝ) < ldeg H W y} with hEdef
  have hE : (#E : ℝ) ≤ β * n := by
    have h3 := card_low_le hγ hγ1 hfull
    refine h3.trans ?_
    gcongr; linarith
  have hE' : (#E : ℝ) ≤ 1 / 400 * n := hE.trans (by gcongr)
  have hdom : Dominated H M W Y d := by
    refine dominated_of_ldeg hfree.1 M d _ (by positivity) ?_ ?_
    · have h3 : (4 * (d + M) : ℝ) ≤ n := by exact_mod_cast (by omega : 4 * (d + M) ≤ n)
      change (d + M + #E : ℝ) ≤ _
      linarith
    · change 49 / 100 * (n : ℝ) ≤ n; linarith
  have hBE : (W ∪ Y)ᶜ ⊆ E := by
    intro x hx
    simp only [mem_compl, mem_union, not_or] at hx
    exact mem_filter.2 ⟨mem_univ _, fun h => hx.2 (mem_filter.2 ⟨mem_univ _, h⟩)⟩
  have hb : (#(W ∪ Y)ᶜ : ℝ) ≤ β * n := le_trans (by exact_mod_cast card_le_card hBE) hE
  obtain ⟨w₀, hw₀⟩ : W.Nonempty := card_pos.1 (by omega)
  have hfadj : ∀ x y, (x, y) ∈ full H W → G.Adj x y := fun x y h =>
    (mem_triangles.1 (mem_full.1 h w₀ hw₀)).1
  -- the neighbours in `Y` of a vertex off `W` are independent
  have hind : ∀ x ∉ W, ∀ y ∈ Y, ∀ y' ∈ Y, G.Adj x y → G.Adj x y' → ¬ G.Adj y y' :=
    fun x hx y hy y' hy' h1 h2 h3 =>
      no_two_good hT ht hτ hσ he hM hfree hW hdom (mem_triangles.2 ⟨h1, h2, h3⟩) hx hy hy'
  have hcapA := fun x (hx : x ∉ W) => card_nbrs_le (Y := Y) hγ hfull hfadj (hind x hx)
  have hdegY : ∀ y ∈ Y, (48 / 100 : ℝ) * n ≤ #{z ∈ Y | G.Adj y z} := by
    intro y hy
    have h1 : ldeg H W y ≤ #{z ∈ Y | G.Adj y z} + #E := by
      refine (card_le_card fun z hz => ?_).trans (card_union_le _ _)
      have hz' := hfadj y z (mem_filter.1 hz).2
      by_cases hzY : z ∈ Y
      · exact mem_union_left _ (mem_filter.2 ⟨hzY, hz'⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, fun h =>
          hzY (mem_filter.2 ⟨mem_univ _, h⟩)⟩)
    have h1' : (ldeg H W y : ℝ) ≤ #{z ∈ Y | G.Adj y z} + #E := by exact_mod_cast h1
    have h2 := (mem_filter.1 hy).2
    linarith
  obtain ⟨A₁, A₂, hY12, hdis, hi1, hi2, hboth⟩ := exists_sides hγ hγ1 hnpos hfull hfadj
    (fun x hx => hind x (hdom.notMem x hx)) (card_pos.1 (lt_of_lt_of_le (by simp [d]) hdom.card))
    hdegY
  have hP : Position H M W Y d (1 / 2) (1 / 100) ε₁ := by
    refine ⟨hdom, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have h3 : ∀ w ∈ W, ∑ y ∈ Y, #{y' ∈ Y | {y, y', w} ∈ H} ≤ 2 * (#A₁ * #A₂) := by
        intro w _
        have q1 : ∑ y ∈ A₁, #{y' ∈ Y | {y, y', w} ∈ H} ≤ #A₁ * #A₂ := by
          rw [← smul_eq_mul]
          refine sum_le_card_nsmul _ _ _ fun y hy => card_le_card fun z hz => ?_
          obtain ⟨hz, hh⟩ := mem_filter.1 hz
          rw [← hY12] at hz
          exact (mem_union.1 hz).resolve_left fun h => hi1 y hy z h (mem_triangles.1 hh).1
        have q2 : ∑ y ∈ A₂, #{y' ∈ Y | {y, y', w} ∈ H} ≤ #A₂ * #A₁ := by
          rw [← smul_eq_mul]
          refine sum_le_card_nsmul _ _ _ fun y hy => card_le_card fun z hz => ?_
          obtain ⟨hz, hh⟩ := mem_filter.1 hz
          rw [← hY12] at hz
          exact (mem_union.1 hz).resolve_right fun h => hi2 y hy z h (mem_triangles.1 hh).1
        have q3 := sum_union (f := fun y => #{y' ∈ Y | {y, y', w} ∈ H}) hdis
        rw [hY12] at q3
        rw [q3]; linarith
      have h4 := sum_le_card_nsmul W _ _ h3
      rw [smul_eq_mul] at h4
      have h4' : ((∑ w ∈ W, ∑ y ∈ Y, #{y' ∈ Y | {y, y', w} ∈ H} : ℕ) : ℝ) ≤
        #W * (2 * (#A₁ * #A₂)) := by exact_mod_cast h4
      have h5 : (#A₁ + #A₂ : ℝ) = #Y := by
        rw [← hY12]; exact_mod_cast (card_union_of_disjoint hdis).symm
      refine h4'.trans ?_
      have h6 : (2 * (#A₁ * #A₂) : ℝ) ≤ 1 / 2 * (#A₁ + #A₂) ^ 2 := by
        nlinarith [sq_nonneg ((#A₁ : ℝ) - #A₂)]
      rw [← h5]
      calc _ ≤ (#W : ℝ) * (1 / 2 * (#A₁ + #A₂) ^ 2) := by gcongr
        _ = _ := by ring
    · have hxW : x ∉ W := fun h => mem_compl.1 hx (mem_union_left _ h)
      have h3 : #{y ∈ Y | (x, y) ∈ oShadow H} ≤ #{y ∈ Y | G.Adj x y} := by
        refine card_le_card fun y hy => ?_
        obtain ⟨hy, h⟩ := mem_filter.1 hy
        exact mem_filter.2 ⟨hy, mem_arcs.1 (oShadow_triangles_subset h)⟩
      have h3' : (#{y ∈ Y | (x, y) ∈ oShadow H} : ℝ) ≤ #{y ∈ Y | G.Adj x y} := by
        exact_mod_cast h3
      refine (h3'.trans (hcapA x hxW).2).trans ?_
      change _ ≤ _ * (n : ℝ)
      gcongr; linarith
    · have h3 := not_lt.1 (mem_filter.1 (hBE hx)).2
      have h4 : #{y ∈ Y | (x, y) ∈ full H W} ≤ ldeg H W x :=
        card_le_card (filter_subset_filter _ (subset_univ _))
      have h4' : (#{y ∈ Y | (x, y) ∈ full H W} : ℝ) ≤ ldeg H W x := by exact_mod_cast h4
      change _ ≤ _ * (n : ℝ)
      linarith
  have h3 := hC V H hfree W Y hW hP
  have h4 := bounded_of_cost (m := t / 4 * (n : ℝ) ^ 2) hnpos (by positivity) hb hβC
    (by positivity) hlow (h3.trans (le_of_eq (by ring)))
  refine ⟨W, A₁, A₂, hW, hdis, by rw [hY12]; exact hdom, ?_, hi1, hi2, hboth.1, hboth.2⟩
  rw [hY12]
  have h5 : (#(W ∪ Y)ᶜ : ℝ) ≤ 400 * (C + C₂) := by linarith
  exact_mod_cast h5.trans (Nat.le_ceil _)

end EdgeCriticalTreeTriples
