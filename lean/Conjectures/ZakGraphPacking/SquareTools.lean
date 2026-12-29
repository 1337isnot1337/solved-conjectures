import Conjectures.ZakGraphPacking.Extension
import Conjectures.ZakGraphPacking.Mixed

/-!
# Tools for the square theorem

Deleting paired vertices, the partial packing that matches the neighbours of a vertex of `H` to
an independent set of nonneighbours of a vertex of `G`, and the completions used when only one
graph has an almost universal vertex.
-/

open Finset

namespace ZakGraphPacking

open SimpleGraph
open scoped Classical

universe u v

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {α β : Type*} [Fintype α] [Fintype β]
variable {G : SimpleGraph α} {H : SimpleGraph β} {P : Finset (α × β)}

/-! ## Deleting vertices -/

/-- The subgraph on the vertices of `S`. -/
def sub {α : Type*} (G : SimpleGraph α) (S : Finset α) : SimpleGraph {x // x ∈ S} :=
  G.comap Subtype.val

lemma degree_sub (S : Finset α) (x : {x // x ∈ S}) : (sub G S).degree x = dIn G S x.1 := by
  rw [← card_neighborFinset_eq_degree]
  refine card_bij (fun y _ => y.1) (fun y hy => ?_) (fun _ _ _ _ e => Subtype.ext e)
    fun y hy => ?_
  · rw [mem_neighborFinset] at hy
    exact mem_filter.mpr ⟨y.2, hy⟩
  · obtain ⟨h1, h2⟩ := mem_filter.mp hy
    exact ⟨⟨y, h1⟩, by rw [mem_neighborFinset]; exact h2, rfl⟩

lemma two_mul_edges_sub (S : Finset α) :
    2 * (sub G S).edgeFinset.card = ∑ x ∈ S, dIn G S x := by
  rw [← (sub G S).sum_degrees_eq_twice_card_edges, ← sum_coe_sort S fun x => dIn G S x]
  exact sum_congr rfl fun x _ => degree_sub S x

lemma edges_sub_le {v : α} (hv : v ∉ freeL P) :
    (sub G (freeL P)).edgeFinset.card + G.degree v ≤ G.edgeFinset.card := by
  have h1 := two_mul_edges_sub (G := G) (freeL P)
  rw [← card_arcsL] at h1
  have h2 := arcsL_le (G := G) (P := P) (C := {v}) (by simpa using hv) (by simp)
  rw [sum_singleton] at h2
  omega

/-- The graph `G` without its edges at the vertices of `C`. -/
def del {α : Type*} (G : SimpleGraph α) (C : Finset α) : SimpleGraph α where
  Adj x y := G.Adj x y ∧ x ∉ C ∧ y ∉ C
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

lemma two_mul_edges_del (C : Finset α) :
    2 * (del G C).edgeFinset.card + 2 * ∑ a ∈ C, G.degree a =
      2 * G.edgeFinset.card + ∑ a ∈ C, dIn G C a := by
  have h1 := sum_degree_le (G := G) C
  have h2 : 2 * (del G C).edgeFinset.card =
      ∑ x ∈ univ.filter (· ∉ C), dIn G (univ.filter (· ∉ C)) x := by
    rw [← (del G C).sum_degrees_eq_twice_card_edges, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [← card_neighborFinset_eq_degree]
    split_ifs with hx
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro y hy
      rw [mem_neighborFinset] at hy
      exact hy.2.1 hx
    · unfold dIn
      congr 1; ext y
      rw [mem_neighborFinset]
      simp only [del, mem_filter, mem_univ, true_and]
      tauto
  omega

lemma edges_del_single (v : α) :
    (del G {v}).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  have h := two_mul_edges_del (G := G) {v}
  rw [sum_singleton, sum_singleton, dIn_eq_zero (by simp)] at h
  omega

lemma IsPP.del (h : IsPP G H P) (C : Finset α) (D : Finset β) :
    IsPP (del G C) (del H D) P :=
  ⟨h.fst_inj, h.snd_inj, fun p hp q hq h1 h2 => h.no_clash p hp q hq h1.1 h2.1⟩

/-! ## Completions -/

/-- Completion by the second extension fact. -/
lemma complete_second {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) (k : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ (α : Type u) (β : Type v) [Fintype α] [Fintype β]
      (G : SimpleGraph α) (H : SimpleGraph β) (n : ℕ) (P : Finset (α × β)),
      N ≤ n → Fintype.card α = n → Fintype.card β = n → IsPP G H P → P.card ≤ k →
      (∀ x ∈ freeL P, (G.degree x : ℝ) ≤ (1 - 2 * γ) * n) →
      (∀ y ∈ freeR P, (H.degree y : ℝ) ≤ (1 - 2 * γ) * n) →
      ((sub G (freeL P)).edgeFinset.card : ℝ) ≤ (1 - 2 * γ) * n →
      2 * (sub H (freeR P)).edgeFinset.card ≤ 5 * n →
      ∀ (Y : Finset α) (F : Finset β), (Y.card : ℝ) ≤ η * n → (F.card : ℝ) ≤ (1 - 2 * γ) * n →
      (∀ p ∈ P, ∀ x ∈ freeL P, ∀ y ∈ freeR P, G.Adj p.1 x → H.Adj p.2 y → x ∈ Y ∧ y ∈ F) →
      Packs G H := by
  obtain ⟨η, η0, N, hN⟩ := second_extension.{u, v} h0 h1
  obtain ⟨N1, hN1⟩ := exists_nat_ge (k / γ)
  refine ⟨η / 2, by positivity, N + N1 + 6 * k + 1, ?_⟩
  intro α β _ _ G H n P hn cα cβ hP cP dG dH eG eH Y F cY cF hYF
  have cL := hP.card_freeL
  have cR := hP.card_freeR
  have b1 : (k : ℝ) ≤ γ * n := by
    have h2 : (k / γ : ℝ) ≤ n := hN1.trans (by exact_mod_cast (by omega : N1 ≤ n))
    rw [div_le_iff₀ h0] at h2; linarith
  have b2 : (P.card : ℝ) ≤ k := by exact_mod_cast cP
  have b3 : (((freeL P).card : ℕ) : ℝ) + P.card = n := by exact_mod_cast cL.trans cα
  have b4 : (n : ℝ) ≤ 2 * (freeL P).card := by exact_mod_cast (by omega : n ≤ 2 * (freeL P).card)
  have b5 : (1 - 2 * γ) * n ≤ (1 - γ) * (freeL P).card := by
    have h2 : ((freeL P).card : ℝ) = n - P.card := by linarith
    rw [h2]
    have h3 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    nlinarith
  have dle : ∀ {α : Type _} [Fintype α] {G : SimpleGraph α} (S : Finset α) (x : {x // x ∈ S}),
      (sub G S).degree x ≤ G.degree x.1 := fun S x => by
    rw [degree_sub]; exact dIn_le_degree _ _
  have eG3 : (sub G (freeL P)).edgeFinset.card ≤ 3 * (freeL P).card := by
    have h2 := eG.trans b5
    have h3 : (0 : ℝ) ≤ (freeL P).card := Nat.cast_nonneg _
    have h4 : ((sub G (freeL P)).edgeFinset.card : ℝ) ≤ 3 * (freeL P).card := by nlinarith
    exact_mod_cast h4
  obtain ⟨f, f1, f2⟩ := hN {x // x ∈ freeL P} {y // y ∈ freeR P} (sub G (freeL P))
    (sub H (freeR P)) (freeL P).card (by omega) (Fintype.card_coe _)
    (by rw [Fintype.card_coe]; omega) eG3 (by omega)
    (fun x => (Nat.cast_le.mpr (dle _ x)).trans ((dG x.1 x.2).trans b5))
    (fun x => (Nat.cast_le.mpr (by
      rw [degree_sub]; exact dIn_le_degree _ _)).trans ((dH x.1 x.2).trans b5))
    (eG.trans b5) (univ.filter fun x => x.1 ∈ Y) (univ.filter fun x => x.1 ∈ F) (by
      have h2 : (univ.filter fun x : {x // x ∈ freeL P} => x.1 ∈ Y).card ≤ Y.card :=
        card_le_card_of_injOn Subtype.val (fun x hx => (mem_filter.mp hx).2)
          fun _ _ _ _ e => Subtype.ext e
      have h3 : ((univ.filter fun x : {x // x ∈ freeL P} => x.1 ∈ Y).card : ℝ) ≤ Y.card := by
        exact_mod_cast h2
      nlinarith) (by
      have h2 : (univ.filter fun x : {x // x ∈ freeR P} => x.1 ∈ F).card ≤ F.card :=
        card_le_card_of_injOn Subtype.val (fun x hx => (mem_filter.mp hx).2)
          fun _ _ _ _ e => Subtype.ext e
      have h3 : ((univ.filter fun x : {x // x ∈ freeR P} => x.1 ∈ F).card : ℝ) ≤ F.card := by
        exact_mod_cast h2
      linarith)
  refine glue hP f (fun x y hxy => f1 x y hxy) fun p hp x hx hy => ?_
  obtain ⟨a1, a2⟩ := hYF p hp x.1 x.2 (f x).1 (f x).2 hx hy
  exact f2 x (mem_filter.mpr ⟨mem_univ _, a1⟩) (mem_filter.mpr ⟨mem_univ _, a2⟩)

/-- An isolated vertex of `H` against an almost universal vertex `v` of `G`. -/
lemma pack_isolated_large : ∃ N : ℕ, ∀ (α : Type u) (β : Type v) [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) (n : ℕ) (v : α) (x : β),
    N ≤ n → Fintype.card α = n → Fintype.card β = n → (∀ w, ¬ H.Adj x w) →
    (∀ a, G.degree a + 4 ≤ n) → (∀ a, H.degree a + 4 ≤ n) →
    G.edgeFinset.card + H.edgeFinset.card + 5 ≤ 2 * n + G.degree v → Packs G H := by
  obtain ⟨N, hN⟩ := bollobas_eldridge_large.{u, v}
  refine ⟨N + 1, fun α β _ _ G H n v x hn cα cβ hx dG dH he => ?_⟩
  have hP : IsPP G H {(v, x)} := ⟨by simp, by simp, by simp⟩
  have cL := hP.card_freeL
  have cR := hP.card_freeR
  rw [card_singleton] at cL cR
  have e1 := edges_sub_le (G := G) (P := {(v, x)}) (v := v) (by simp [mem_freeL])
  have e2 : (sub H (freeR {(v, x)})).edgeFinset.card ≤ H.edgeFinset.card := by
    have h1 := two_mul_edges_sub (G := H) (freeR {(v, x)})
    have h2 := arcsR_le (H := H) (P := {(v, x)}) (C := ∅) (by simp) (by simp)
    rw [sum_empty, card_arcsR, card_arcsL, freeL_flip] at h2
    omega
  obtain ⟨f, hf⟩ := hN {a // a ∈ freeL {(v, x)}} {b // b ∈ freeR {(v, x)}} (sub G _) (sub H _)
    (freeL {(v, x)}).card (by omega) (Fintype.card_coe _) (by rw [Fintype.card_coe]; omega) (by
      have a1 : (sub G (freeL {(v, x)})).maxDegree ≤ n - 4 :=
        maxDegree_le_of_forall_degree_le _ _ fun a => by
          have h1 := dG a.1
          have h2 := dIn_le_degree (G := G) (freeL {(v, x)}) a.1
          rw [degree_sub]; omega
      have a2 : (sub H (freeR {(v, x)})).maxDegree ≤ n - 4 :=
        maxDegree_le_of_forall_degree_le _ _ fun a => by
          have h1 := dH a.1
          have h2 := dIn_le_degree (G := H) (freeR {(v, x)}) a.1
          rw [degree_sub]; omega
      have := dG v
      omega) (by omega)
  refine glue hP f hf fun p hp a _ => ?_
  rw [mem_singleton] at hp
  rw [hp]; exact hx _

/-- The neighbours of `x` are matched to an independent set of nonneighbours of `v`. -/
lemma star_map {v : α} {x : β} {I : Finset α} (hI : I ⊆ nonN G v) (hc : I.card = H.degree x)
    (hi : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) :
    ∃ P : Finset (α × β), IsPP G H P ∧ P.card ≤ H.degree x + 1 ∧ (v, x) ∈ P ∧
      (∀ p ∈ P, p = (v, x) ∨ (p.1 ∈ I ∧ H.Adj x p.2)) ∧ ∀ y, H.Adj x y → ∃ a, (a, y) ∈ P := by
  let e : H.neighborFinset x ≃ I := equivOfCardEq (by rw [card_neighborFinset_eq_degree, hc])
  set P := insert (v, x) (univ.image fun y : H.neighborFinset x => ((e y).1, y.1)) with hP
  have hm : ∀ p ∈ P, p = (v, x) ∨ ∃ y : H.neighborFinset x, p = ((e y).1, y.1) := fun p hp => by
    rcases mem_insert.mp hp with h | h
    · exact Or.inl h
    · obtain ⟨y, -, hy⟩ := mem_image.mp h
      exact Or.inr ⟨y, hy.symm⟩
  have a1 : ∀ y : H.neighborFinset x, H.Adj x y.1 := fun y => (mem_neighborFinset _ _ _).mp y.2
  have a2 : ∀ y, (e y).1 ≠ v ∧ ¬ G.Adj v (e y).1 := fun y => mem_nonN.mp (hI (e y).2)
  refine ⟨P, ⟨?_, ?_, ?_⟩, ?_, mem_insert_self _ _, fun p hp => ?_, fun y hy => ?_⟩
  · intro p hp q hq h
    rcases hm p hp with rfl | ⟨y, rfl⟩ <;> rcases hm q hq with rfl | ⟨y', rfl⟩
    · rfl
    · exact absurd h.symm (a2 y').1
    · exact absurd h (a2 y).1
    · rw [e.injective (Subtype.ext h)]
  · intro p hp q hq h
    rcases hm p hp with rfl | ⟨y, rfl⟩ <;> rcases hm q hq with rfl | ⟨y', rfl⟩
    · rfl
    · exact absurd h (a1 y').ne
    · exact absurd h (a1 y).ne'
    · rw [Subtype.ext h]
  · intro p hp q hq h
    rcases hm p hp with rfl | ⟨y, rfl⟩ <;> rcases hm q hq with rfl | ⟨y', rfl⟩
    · exact absurd h G.irrefl
    · exact absurd h (a2 y').2
    · exact absurd h.symm (a2 y).2
    · exact absurd h (hi _ (e y).2 _ (e y').2)
  · refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) 1)
    rw [card_univ, Fintype.card_coe, card_neighborFinset_eq_degree]
  · rcases hm p hp with rfl | ⟨y, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨(e y).2, a1 y⟩
  · exact ⟨(e ⟨y, (mem_neighborFinset _ _ _).mpr hy⟩).1, mem_insert_of_mem
      (mem_image.mpr ⟨⟨y, (mem_neighborFinset _ _ _).mpr hy⟩, mem_univ _, rfl⟩)⟩

/-! ## Counting -/

/-- A graph without isolated vertices has many leaves whose neighbour has degree at most `K`,
unless it has many edges or many vertices of degree above `K`. -/
lemma low_leaves (h1 : ∀ x, 1 ≤ H.degree x) (K : ℕ) :
    Fintype.card β ≤ H.edgeFinset.card + (univ.filter fun x => K < H.degree x).card +
      (univ.filter fun x => H.degree x = 1 ∧ ∃ y, H.Adj x y ∧ H.degree y ≤ K).card := by
  set A := univ.filter fun x => K < H.degree x with hA
  set W := univ.filter fun x => H.degree x = 1 ∧ ∃ y, H.Adj x y ∧ H.degree y ≤ K
  have h2 := two_mul_edges H A
  have h3 : ∀ x ∈ univ.filter (· ∉ A), 2 ≤ 2 * (A.filter fun a => H.Adj x a).card +
      ((univ.filter (· ∉ A)).filter fun y => H.Adj x y).card + if x ∈ W then 2 else 0 := by
    intro x _
    split_ifs with hw
    · omega
    · by_cases h4 : (A.filter fun a => H.Adj x a).card = 0
      · have h5 := degree_eq_dIn (G := H) A x
        have h7 : ∀ y, H.Adj x y → y ∉ A := fun y hy hyA =>
          absurd (card_eq_zero.mp h4) (nonempty_iff_ne_empty.mp ⟨y, mem_filter.mpr ⟨hyA, hy⟩⟩)
        have h6 : H.degree x ≠ 1 := fun h6 => by
          obtain ⟨y, hy⟩ := (H.degree_pos_iff_exists_adj x).mp (by omega)
          refine hw (mem_filter.mpr ⟨mem_univ _, h6, y, hy, ?_⟩)
          by_contra h8
          exact h7 y hy (mem_filter.mpr ⟨mem_univ _, by omega⟩)
        have := h1 x
        unfold dIn at h5
        omega
      · omega
  have h4 := sum_le_sum h3
  rw [sum_const, sum_add_distrib, sum_add_distrib, ← mul_sum, smul_eq_mul, ← sum_filter,
    sum_const, smul_eq_mul] at h4
  have h5 : ((univ.filter (· ∉ A)).filter (· ∈ W)).card ≤ W.card :=
    card_le_card fun x hx => (mem_filter.mp hx).2
  have h6 := card_filter_add_card_filter_not (s := (univ : Finset β)) (· ∈ A)
  have h7 : (univ.filter (· ∈ A)) = A := by ext; simp
  rw [h7, card_univ] at h6
  unfold cross at h2
  omega

lemma card_high_mul_le (K : ℕ) :
    (univ.filter fun x => K < H.degree x).card * K ≤ 2 * H.edgeFinset.card := by
  rw [← H.sum_degrees_eq_twice_card_edges, ← smul_eq_mul]
  exact (card_nsmul_le_sum _ _ _ fun x hx => (mem_filter.mp hx).2.le).trans
    (sum_le_sum_of_subset (subset_univ _))

/-- A vertex of bounded degree whose neighbours have few neighbours in total. -/
lemma exists_bounded {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ K : ℕ, ∃ N : ℕ, ∀ (β : Type v) [Fintype β] (H : SimpleGraph β) (n : ℕ), N ≤ n →
      Fintype.card β = n → (H.edgeFinset.card : ℝ) ≤ (2 - ε) * n →
      (∀ y, (H.degree y : ℝ) ≤ (1 - b) * n) →
      ∃ x, H.degree x ≤ K ∧
        (((H.neighborFinset x).biUnion fun y => H.neighborFinset y).card : ℝ) ≤ (1 - b / 2) * n := by
  obtain ⟨K, hK⟩ := exists_nat_gt (20 / ε)
  have K0 : (0 : ℝ) < K := lt_trans (by positivity) hK
  obtain ⟨N, hN⟩ := exists_nat_gt ((8 / (b / (2 * K))) / (ε / 2))
  refine ⟨K, N, fun β _ H n hn cβ he hd => ?_⟩
  set l := b / (2 * K) with hl
  have l0 : 0 < l := by positivity
  have hn' : (8 / l) / (ε / 2) < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have n0 : (0 : ℝ) < n := lt_trans (by positivity) hn'
  rw [div_lt_iff₀ (by positivity)] at hn'
  rw [div_lt_iff₀ hε] at hK
  set A := univ.filter fun x => l * n < H.degree x with hA
  set B := univ.filter fun x => K < H.degree x with hB
  have cA : (A.card : ℝ) ≤ 4 / l := by
    have h1 : A.card • (l * n) ≤ ∑ x, (H.degree x : ℝ) :=
      (card_nsmul_le_sum _ _ _ fun x hx => (mem_filter.mp hx).2.le).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _)
    have h2 : (∑ x, (H.degree x : ℝ)) = 2 * H.edgeFinset.card := by
      exact_mod_cast H.sum_degrees_eq_twice_card_edges
    rw [h2, nsmul_eq_mul] at h1
    rw [le_div_iff₀ l0]
    have h3 : (A.card * l) * n ≤ 4 * n := by nlinarith
    exact le_of_mul_le_mul_right h3 n0
  have cB : (B.card : ℝ) ≤ ε / 5 * n := by
    have h1 : (B.card * K : ℝ) ≤ 2 * H.edgeFinset.card := by exact_mod_cast card_high_mul_le K
    have h2 : (B.card * 20 : ℝ) ≤ (B.card * K) * ε := by
      have : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
      nlinarith
    nlinarith
  obtain ⟨x, hxA, hxB, hx⟩ : ∃ x, x ∉ A ∧ x ∉ B ∧ (A.filter fun a => H.Adj x a).card ≤ 1 := by
    by_contra hc
    push Not at hc
    have h1 := two_mul_edges H A
    have h2 : (univ.filter (· ∉ A)).card * 2 ≤ cross H A + B.card * 2 := by
      have h3 : ∀ x ∈ univ.filter (· ∉ A), 2 ≤ (A.filter fun a => H.Adj x a).card +
          if x ∈ B then 2 else 0 := fun x hx => by
        split_ifs with h
        · omega
        · have := hc x (mem_filter.mp hx).2 h; omega
      have h4 := sum_le_sum h3
      rw [sum_const, sum_add_distrib, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul] at h4
      have h5 : ((univ.filter (· ∉ A)).filter (· ∈ B)).card ≤ B.card :=
        card_le_card fun x hx => (mem_filter.mp hx).2
      unfold cross
      omega
    have h6 := card_filter_add_card_filter_not (s := (univ : Finset β)) (· ∈ A)
    have h7 : (univ.filter (· ∈ A)) = A := by ext; simp
    rw [h7, card_univ, cβ] at h6
    have h8 : 2 * n ≤ H.edgeFinset.card + 2 * A.card + 2 * B.card := by omega
    have h9 : (2 * n : ℝ) ≤ H.edgeFinset.card + 2 * A.card + 2 * B.card := by exact_mod_cast h8
    have : 8 / l = 2 * (4 / l) := by ring
    nlinarith
  have hdx : H.degree x ≤ K := by
    by_contra h; exact hxB (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  refine ⟨x, hdx, ?_⟩
  have hKl : K * (l * n) = b / 2 * n := by rw [hl]; field_simp
  have h1 : ((H.neighborFinset x).biUnion fun y => H.neighborFinset y).card ≤
      ∑ y ∈ H.neighborFinset x, H.degree y :=
    card_biUnion_le.trans (sum_le_sum fun y _ => (card_neighborFinset_eq_degree _ _).le)
  have h2 : (((H.neighborFinset x).biUnion fun y => H.neighborFinset y).card : ℝ) ≤
      ∑ y ∈ H.neighborFinset x, (H.degree y : ℝ) := by exact_mod_cast h1
  refine h2.trans ?_
  have h3 : ∀ y ∈ H.neighborFinset x, (H.degree y : ℝ) ≤
      l * n + if y ∈ A then (1 - b) * n else 0 := fun y _ => by
    split_ifs with h
    · have := hd y; have : 0 < l * n := by positivity
      linarith
    · rw [hA, mem_filter, not_and, not_lt] at h
      linarith [h (mem_univ _)]
  refine (sum_le_sum h3).trans ?_
  rw [sum_add_distrib, sum_const, card_neighborFinset_eq_degree, ← sum_filter, sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  have h4 : ((H.neighborFinset x).filter (· ∈ A)).card ≤ 1 := by
    refine le_trans (card_le_card fun y hy => ?_) hx
    obtain ⟨a1, a2⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨a2, by simpa using a1⟩
  have h5 : (((H.neighborFinset x).filter (· ∈ A)).card : ℝ) ≤ 1 := by exact_mod_cast h4
  have h6 : (H.degree x : ℝ) ≤ K := by exact_mod_cast hdx
  have h7 : (H.degree x : ℝ) * (l * n) ≤ K * (l * n) := by gcongr
  have h8 : 0 ≤ (1 - b) * n := by nlinarith
  nlinarith

/-- Few nonneighbours of `v` have large degree. -/
lemma card_low_ge {v : α} {n s : ℕ} (cα : Fintype.card α = n) (hv : G.degree v + s = n)
    (n0 : 0 < n) {μ : ℝ} (hμ : 0 < μ) (he : ∑ x ∈ nonN G v, G.degree x ≤ 2 * n) :
    (s : ℝ) - 1 ≤ ((nonN G v).filter fun z => (G.degree z : ℝ) ≤ μ * n).card + 2 / μ := by
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have h1 := card_filter_add_card_filter_not (s := nonN G v) fun z => (G.degree z : ℝ) ≤ μ * n
  have h2 := card_nonN G v
  have h3 : ((nonN G v).filter fun z => ¬ (G.degree z : ℝ) ≤ μ * n).card • (μ * n) ≤
      ∑ x ∈ nonN G v, (G.degree x : ℝ) :=
    (card_nsmul_le_sum _ _ _ fun x hx => (not_le.mp (mem_filter.mp hx).2).le).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _)
  have h4 : (∑ x ∈ nonN G v, (G.degree x : ℝ)) ≤ 2 * n := by exact_mod_cast he
  rw [nsmul_eq_mul] at h3
  have h5 : (((nonN G v).filter fun z => ¬ (G.degree z : ℝ) ≤ μ * n).card : ℝ) ≤ 2 / μ := by
    rw [le_div_iff₀ hμ]
    refine le_of_mul_le_mul_right (a := (n : ℝ)) ?_ n0'
    linarith
  have h6 : ((nonN G v).filter fun z => (G.degree z : ℝ) ≤ μ * n).card +
      ((nonN G v).filter fun z => ¬ (G.degree z : ℝ) ≤ μ * n).card + 1 = s := by omega
  have h7 := congrArg (Nat.cast (R := ℝ)) h6
  push_cast at h7
  linarith

end

end ZakGraphPacking
