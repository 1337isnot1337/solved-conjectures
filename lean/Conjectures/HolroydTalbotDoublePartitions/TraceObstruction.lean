import Conjectures.HolroydTalbotDoublePartitions.Graph

/-!
# Near-maximum families without an independent trace

In a graph with one edge there are intersecting families of independent `r`-sets which no
independent set can witness, although their size is very close to that of a maximum star.
-/

set_option linter.unusedSectionVars false

namespace HolroydTalbotDoublePartitions

open Finset

section General

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- An independent set meets every pairwise intersection of the family, a member paired with
itself included. -/
def HasIndepTrace (G : SimpleGraph V) (F : Finset (Finset V)) : Prop :=
  ∃ O : Finset V, G.IsIndepSet (O : Set V) ∧ ∀ A ∈ F, ∀ B ∈ F, (A ∩ B ∩ O).Nonempty

/-- **At most three members always have an independent trace.** -/
theorem hasIndepTrace_of_card_le_three {F : Finset (Finset V)} (hc : F.card ≤ 3)
    (hF : ∀ A ∈ F, G.IsIndepSet (A : Set V)) (hint : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) :
    HasIndepTrace G F := by
  have key : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, (∀ D ∈ F, D = A ∨ D = B ∨ D = C) →
      HasIndepTrace G F := by
    intro A hA B hB C hC hcov
    obtain ⟨a, ha⟩ := hint A hA B hB
    obtain ⟨b, hb⟩ := hint A hA C hC
    obtain ⟨c, hc⟩ := hint B hB C hC
    rw [mem_inter] at ha hb hc
    have h : ∀ D ∈ F, ∀ x ∈ D, ∀ y ∈ D, ¬ G.Adj x y := fun D hD x hx y hy h =>
      hF D hD (mem_coe.2 hx) (mem_coe.2 hy) h.ne h
    refine ⟨{a, b, c}, ?_, ?_⟩
    · intro x hx y hy _
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact G.irrefl
      · exact h A hA _ ha.1 _ hb.1
      · exact h B hB _ ha.2 _ hc.1
      · exact h A hA _ hb.1 _ ha.1
      · exact G.irrefl
      · exact h C hC _ hb.2 _ hc.2
      · exact h B hB _ hc.1 _ ha.2
      · exact h C hC _ hc.2 _ hb.2
      · exact G.irrefl
    · intro D hD E hE
      rcases hcov D hD with rfl | rfl | rfl <;> rcases hcov E hE with rfl | rfl | rfl
      · exact ⟨a, by simp [ha.1]⟩
      · exact ⟨a, by simp [ha.1, ha.2]⟩
      · exact ⟨b, by simp [hb.1, hb.2]⟩
      · exact ⟨a, by simp [ha.1, ha.2]⟩
      · exact ⟨a, by simp [ha.2]⟩
      · exact ⟨c, by simp [hc.1, hc.2]⟩
      · exact ⟨b, by simp [hb.1, hb.2]⟩
      · exact ⟨c, by simp [hc.1, hc.2]⟩
      · exact ⟨b, by simp [hb.2]⟩
  have hcases : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 ∨ F.card = 3 := by omega
  rcases hcases with h | h | h | h
  · rw [card_eq_zero.1 h]
    exact ⟨∅, by simp [SimpleGraph.IsIndepSet], by simp⟩
  · obtain ⟨A, rfl⟩ := card_eq_one.1 h
    exact key A (by simp) A (by simp) A (by simp) (by simp)
  · obtain ⟨A, B, -, rfl⟩ := card_eq_two.1 h
    refine key A (by simp) B (by simp) B (by simp) (by simp)
  · obtain ⟨A, B, C, -, -, -, rfl⟩ := card_eq_three.1 h
    exact key A (by simp) B (by simp) C (by simp) (by simp)

/-- The only edge of `G` joins `u` and `v`. -/
def OneEdge (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ ∀ a b, G.Adj a b ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u)

variable {u v z : V} (hG : OneEdge G u v)

include hG in
theorem oneEdge_indep {A : Finset V} : G.IsIndepSet (A : Set V) ↔ ¬ (u ∈ A ∧ v ∈ A) := by
  constructor
  · rintro h ⟨h1, h2⟩
    exact h (mem_coe.2 h1) (mem_coe.2 h2) hG.1 ((hG.2 u v).2 (Or.inl ⟨rfl, rfl⟩))
  · intro h a ha b hb _ hab
    rcases (hG.2 a b).1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h ⟨ha, hb⟩
    · exact h ⟨hb, ha⟩

include hG in
/-- **Exact four-member certificate.** In a graph with the single edge `uv`, an intersecting family
of independent sets has no independent trace exactly when it has four distinct members `A, B, C, D`
with `A ∩ B = {u}` and `C ∩ D = {v}`. -/
theorem oneEdge_no_trace_iff {F : Finset (Finset V)}
    (hF : ∀ A ∈ F, G.IsIndepSet (A : Set V)) (hint : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) :
    ¬ HasIndepTrace G F ↔
      ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, ∃ D ∈ F, ({A, B, C, D} : Finset (Finset V)).card = 4 ∧
        A ∩ B = {u} ∧ C ∩ D = {v} := by
  have back : ∀ F' : Finset (Finset V), ∀ A ∈ F', ∀ B ∈ F', ∀ C ∈ F', ∀ D ∈ F',
      A ∩ B = {u} → C ∩ D = {v} → ¬ HasIndepTrace G F' := by
    rintro F' A hA B hB C hC D hD h1 h2 ⟨O, hO, h⟩
    obtain ⟨x, hx⟩ := h A hA B hB
    obtain ⟨y, hy⟩ := h C hC D hD
    rw [h1, mem_inter, mem_singleton] at hx
    rw [h2, mem_inter, mem_singleton] at hy
    exact (oneEdge_indep hG).1 hO ⟨hx.1 ▸ hx.2, hy.1 ▸ hy.2⟩
  constructor
  · intro h
    have key : ∀ w, G.IsIndepSet ((univ.erase w : Finset V) : Set V) →
        ∃ A ∈ F, ∃ B ∈ F, A ∩ B = {w} := by
      intro w hw
      by_contra hcon
      push Not at hcon
      refine h ⟨univ.erase w, hw, fun A hA B hB => ?_⟩
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      refine hcon A hA B hB (eq_singleton_iff_nonempty_unique_mem.2 ⟨hint A hA B hB, ?_⟩)
      intro x hx
      by_contra hxw
      have : x ∈ A ∩ B ∩ univ.erase w := mem_inter.2 ⟨hx, mem_erase.2 ⟨hxw, mem_univ _⟩⟩
      rw [hne] at this
      exact notMem_empty _ this
    obtain ⟨A, hA, B, hB, h1⟩ := key u ((oneEdge_indep hG).2 (by simp))
    obtain ⟨C, hC, D, hD, h2⟩ := key v ((oneEdge_indep hG).2 (by simp))
    refine ⟨A, hA, B, hB, C, hC, D, hD, le_antisymm card_le_four ?_, h1, h2⟩
    -- three members would have a trace
    by_contra hcard
    have hsub : ({A, B, C, D} : Finset (Finset V)) ⊆ F := by
      simp [insert_subset_iff, hA, hB, hC, hD]
    exact back {A, B, C, D} A (by simp) B (by simp) C (by simp) D (by simp) h1 h2
      (hasIndepTrace_of_card_le_three (by omega) (fun X hX => hF X (hsub hX))
        fun X hX Y hY => hint X (hsub hX) Y (hsub hY))
  · rintro ⟨A, hA, B, hB, C, hC, D, hD, -, h1, h2⟩
    exact back F A hA B hB C hC D hD h1 h2

variable (hzu : z ≠ u) (hzv : z ≠ v) {r : ℕ}

/-- Members of the star at `z` missing `T`. -/
noncomputable def missing (G : SimpleGraph V) (r : ℕ) (z : V) (T : Finset V) : Finset (Finset V) :=
  (fullStar G {r} z).filter fun K => Disjoint K T

theorem mem_missing {T K : Finset V} : K ∈ missing G r z T ↔
    (G.IsIndepSet (K : Set V) ∧ K.card = r ∧ z ∈ K) ∧ Disjoint K T := by
  unfold missing
  rw [mem_filter, mem_fullStar, mem_singleton]

theorem missing_inter (S T : Finset V) :
    missing G r z S ∩ missing G r z T = missing G r z (S ∪ T) := by
  ext K
  rw [mem_inter, mem_missing, mem_missing, mem_missing, disjoint_union_right]
  tauto

include hG hzu hzv in
theorem card_missing (hr : 1 ≤ r) {T : Finset V} (hz : z ∉ T) (hT : u ∈ T ∨ v ∈ T) :
    (missing G r z T).card = (Fintype.card V - 1 - T.card).choose (r - 1) := by
  have hcard : ((insert z T)ᶜ : Finset V).card = Fintype.card V - 1 - T.card := by
    rw [card_compl, card_insert_of_notMem hz]; omega
  rw [← hcard, ← card_powersetCard]
  refine card_bij (fun K _ => K.erase z) ?_ ?_ ?_
  · intro K hK
    obtain ⟨⟨-, h2, h3⟩, h4⟩ := mem_missing.1 hK
    refine mem_powersetCard.2 ⟨fun x hx => ?_, by rw [card_erase_of_mem h3, h2]⟩
    obtain ⟨h5, h6⟩ := mem_erase.1 hx
    rw [mem_compl, mem_insert, not_or]
    exact ⟨h5, disjoint_left.1 h4 h6⟩
  · intro K hK L hL h
    rw [← insert_erase (mem_missing.1 hK).1.2.2, h, insert_erase (mem_missing.1 hL).1.2.2]
  · intro L hL
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hL
    have hzL : z ∉ L := fun h => mem_compl.1 (h1 h) (mem_insert_self _ _)
    have hLT : Disjoint L T := disjoint_left.2 fun x hx hxT =>
      mem_compl.1 (h1 hx) (mem_insert_of_mem hxT)
    refine ⟨insert z L, mem_missing.2 ⟨⟨(oneEdge_indep hG).2 ?_, ?_, mem_insert_self _ _⟩, ?_⟩,
      erase_insert hzL⟩
    · rintro ⟨h3, h4⟩
      have h3' := (mem_insert.1 h3).resolve_left hzu.symm
      have h4' := (mem_insert.1 h4).resolve_left hzv.symm
      rcases hT with h | h
      · exact disjoint_left.1 hLT h3' h
      · exact disjoint_left.1 hLT h4' h
    · rw [card_insert_of_notMem hzL, h2]; omega
    · rw [disjoint_insert_left]; exact ⟨hz, hLT⟩

/-- Members of the star at `z` which miss at least one of four given sets. -/
noncomputable def deleted (G : SimpleGraph V) (r : ℕ) (z : V) (B₁ B₂ C₁ C₂ : Finset V) :
    Finset (Finset V) :=
  (missing G r z B₁ ∪ missing G r z B₂) ∪ (missing G r z C₁ ∪ missing G r z C₂)

variable {B₁ B₂ C₁ C₂ : Finset V} {d : ℕ}

include hG hzu hzv in
/-- Exact deletion count for two certifying pairs. -/
theorem card_deleted (hn : Fintype.card V = 2 * r + 1 + d) (hd : d + 2 < r)
    (hB1 : B₁.card = r) (hB2 : B₂.card = r) (hC1 : C₁.card = r) (hC2 : C₂.card = r)
    (hB : B₁ ∩ B₂ = {u}) (hC : C₁ ∩ C₂ = {v})
    (z1 : z ∉ B₁) (z2 : z ∉ B₂) (z3 : z ∉ C₁) (z4 : z ∉ C₂) :
    (deleted G r z B₁ B₂ C₁ C₂).card +
      ((d + (B₁ ∩ C₁).card).choose (r - 1) + (d + (B₁ ∩ C₂).card).choose (r - 1) +
        (d + (B₂ ∩ C₁).card).choose (r - 1) + (d + (B₂ ∩ C₂).card).choose (r - 1)) =
      4 * (r + d).choose (r - 1) := by
  have uB1 : u ∈ B₁ := (mem_inter.1 (hB ▸ mem_singleton_self u : u ∈ B₁ ∩ B₂)).1
  have uB2 : u ∈ B₂ := (mem_inter.1 (hB ▸ mem_singleton_self u : u ∈ B₁ ∩ B₂)).2
  have vC1 : v ∈ C₁ := (mem_inter.1 (hC ▸ mem_singleton_self v : v ∈ C₁ ∩ C₂)).1
  have vC2 : v ∈ C₂ := (mem_inter.1 (hC ▸ mem_singleton_self v : v ∈ C₁ ∩ C₂)).2
  have one : ∀ T : Finset V, T.card = r → z ∉ T → (u ∈ T ∨ v ∈ T) →
      (missing G r z T).card = (r + d).choose (r - 1) := by
    intro T h1 h2 h3
    rw [card_missing hG hzu hzv (by omega) h2 h3, hn, h1]
    congr 1; omega
  have two : ∀ S T : Finset V, S.card = r → T.card = r → z ∉ S → z ∉ T → (u ∈ S ∨ v ∈ S) →
      (missing G r z S ∩ missing G r z T).card = (d + (S ∩ T).card).choose (r - 1) := by
    intro S T h1 h2 h3 h4 h5
    have h6 := card_union_add_card_inter S T
    have h7 : (S ∩ T).card ≤ r := h1 ▸ card_le_card inter_subset_left
    rw [missing_inter, card_missing hG hzu hzv (by omega) (by simp [h3, h4])
      (h5.imp (mem_union_left _) (mem_union_left _)), hn]
    congr 1; omega
  have eB : missing G r z B₁ ∩ missing G r z B₂ = ∅ := by
    rw [← card_eq_zero, two _ _ hB1 hB2 z1 z2 (Or.inl uB1), hB, card_singleton]
    exact Nat.choose_eq_zero_of_lt (by omega)
  have eC : missing G r z C₁ ∩ missing G r z C₂ = ∅ := by
    rw [← card_eq_zero, two _ _ hC1 hC2 z3 z4 (Or.inr vC1), hC, card_singleton]
    exact Nat.choose_eq_zero_of_lt (by omega)
  have cB := card_union_add_card_inter (missing G r z B₁) (missing G r z B₂)
  have cC := card_union_add_card_inter (missing G r z C₁) (missing G r z C₂)
  rw [eB, card_empty, one _ hB1 z1 (Or.inl uB1), one _ hB2 z2 (Or.inl uB2)] at cB
  rw [eC, card_empty, one _ hC1 z3 (Or.inr vC1), one _ hC2 z4 (Or.inr vC2)] at cC
  have cU := card_union_add_card_inter (missing G r z B₁ ∪ missing G r z B₂)
    (missing G r z C₁ ∪ missing G r z C₂)
  have half : ∀ X : Finset (Finset V), (X ∩ (missing G r z C₁ ∪ missing G r z C₂)).card =
      (X ∩ missing G r z C₁).card + (X ∩ missing G r z C₂).card := by
    intro X
    rw [inter_union_distrib_left, card_union_of_disjoint]
    exact (disjoint_iff_inter_eq_empty.2 eC).mono inter_subset_right inter_subset_right
  have cI : ((missing G r z B₁ ∪ missing G r z B₂) ∩
      (missing G r z C₁ ∪ missing G r z C₂)).card =
      ((d + (B₁ ∩ C₁).card).choose (r - 1) + (d + (B₁ ∩ C₂).card).choose (r - 1)) +
        ((d + (B₂ ∩ C₁).card).choose (r - 1) + (d + (B₂ ∩ C₂).card).choose (r - 1)) := by
    rw [union_inter_distrib_right, card_union_of_disjoint
      ((disjoint_iff_inter_eq_empty.2 eB).mono inter_subset_left inter_subset_left), half, half,
      two _ _ hB1 hC1 z1 z3 (Or.inl uB1), two _ _ hB1 hC2 z1 z4 (Or.inl uB1),
      two _ _ hB2 hC1 z2 z3 (Or.inl uB2), two _ _ hB2 hC2 z2 z4 (Or.inl uB2)]
  unfold deleted
  omega

theorem choose_two_eq (hr : 1 ≤ r) : 2 * (r + 1).choose (r - 1) = r * (r + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have h := Nat.triangle_succ (n + 1)
  have h1 : (n + 1 + 1).choose (n + 1 - 1) = (n + 1 + 1).choose 2 := by
    rw [← Nat.choose_symm_of_eq_add (by omega : n + 1 + 1 = 2 + (n + 1 - 1))]
  rw [h1, Nat.choose_two_right]
  have h2 : 2 ∣ (n + 1 + 1) * (n + 1 + 1 - 1) := by
    simpa [mul_comm] using (Nat.even_mul_succ_self (n + 1)).two_dvd
  rw [Nat.mul_div_cancel' h2]
  simp; ring

theorem choose_pred_self (hr : 1 ≤ r) : r.choose (r - 1) = r := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  simp

include hG hzu hzv in
/-- **Deletion bound**, attained by the example (`deletion_bound_attained`). Let two pairs of
independent `r`-sets in a graph with the single edge `uv` meet exactly in `{u}` and in `{v}`, with
all cross intersections nonempty, and let `z` be an isolated vertex outside the four sets. With
`2r + 1` vertices at least `4r` members of the star at `z` miss one of the sets. With `2r + 2`
vertices at least `2r(r+1) - 2` do. -/
theorem deletion_bound (hr : 4 ≤ r)
    (iB1 : G.IsIndepSet (B₁ : Set V)) (iB2 : G.IsIndepSet (B₂ : Set V))
    (hB1 : B₁.card = r) (hB2 : B₂.card = r) (hC1 : C₁.card = r) (hC2 : C₂.card = r)
    (hB : B₁ ∩ B₂ = {u}) (hC : C₁ ∩ C₂ = {v})
    (h11 : (B₁ ∩ C₁).Nonempty) (h12 : (B₁ ∩ C₂).Nonempty)
    (h21 : (B₂ ∩ C₁).Nonempty) (h22 : (B₂ ∩ C₂).Nonempty)
    (iC1 : G.IsIndepSet (C₁ : Set V)) (iC2 : G.IsIndepSet (C₂ : Set V))
    (z1 : z ∉ B₁) (z2 : z ∉ B₂) (z3 : z ∉ C₁) (z4 : z ∉ C₂) :
    (Fintype.card V = 2 * r + 1 → 4 * r ≤ (deleted G r z B₁ B₂ C₁ C₂).card) ∧
    (Fintype.card V = 2 * r + 2 →
      2 * r * (r + 1) ≤ (deleted G r z B₁ B₂ C₁ C₂).card + 2) := by
  have uB1 : u ∈ B₁ := (mem_inter.1 (hB ▸ mem_singleton_self u : u ∈ B₁ ∩ B₂)).1
  have uB2 : u ∈ B₂ := (mem_inter.1 (hB ▸ mem_singleton_self u : u ∈ B₁ ∩ B₂)).2
  have vC1 : v ∈ C₁ := (mem_inter.1 (hC ▸ mem_singleton_self v : v ∈ C₁ ∩ C₂)).1
  have vC2 : v ∈ C₂ := (mem_inter.1 (hC ▸ mem_singleton_self v : v ∈ C₁ ∩ C₂)).2
  have uC1 : u ∉ C₁ := fun h => (oneEdge_indep hG).1 iC1 ⟨h, vC1⟩
  have uC2 : u ∉ C₂ := fun h => (oneEdge_indep hG).1 iC2 ⟨h, vC2⟩
  -- the overlaps with `C₁` and `C₂` compete
  have row : ∀ B : Finset V, B.card = r → u ∈ B → v ∉ B →
      (B ∩ C₁).card + (B ∩ C₂).card + 1 ≤ r := by
    intro B hBr huB hvB
    have hd : Disjoint (B ∩ C₁) (B ∩ C₂) := by
      refine disjoint_left.2 fun x hx hx' => hvB ?_
      have : x ∈ C₁ ∩ C₂ := mem_inter.2 ⟨(mem_inter.1 hx).2, (mem_inter.1 hx').2⟩
      rw [hC, mem_singleton] at this
      exact this ▸ (mem_inter.1 hx).1
    rw [← card_union_of_disjoint hd, ← hBr,
      ← card_insert_of_notMem (s := B ∩ C₁ ∪ B ∩ C₂) (a := u) (by simp [uC1, uC2])]
    exact card_le_card (insert_subset huB (union_subset inter_subset_left inter_subset_left))
  have r1 := row B₁ hB1 uB1 fun h => (oneEdge_indep hG).1 iB1 ⟨uB1, h⟩
  have r2 := row B₂ hB2 uB2 fun h => (oneEdge_indep hG).1 iB2 ⟨uB2, h⟩
  have p11 := card_pos.2 h11
  have p12 := card_pos.2 h12
  have p21 := card_pos.2 h21
  have p22 := card_pos.2 h22
  constructor
  · intro hn
    have h := card_deleted hG hzu hzv (d := 0) (by omega) (by omega) hB1 hB2 hC1 hC2 hB hC
      z1 z2 z3 z4
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 + (B₁ ∩ C₁).card < r - 1),
      Nat.choose_eq_zero_of_lt (by omega : 0 + (B₁ ∩ C₂).card < r - 1),
      Nat.choose_eq_zero_of_lt (by omega : 0 + (B₂ ∩ C₁).card < r - 1),
      Nat.choose_eq_zero_of_lt (by omega : 0 + (B₂ ∩ C₂).card < r - 1), Nat.add_zero r,
      choose_pred_self (by omega)] at h
    omega
  · intro hn
    have h := card_deleted hG hzu hzv (d := 1) (by omega) (by omega) hB1 hB2 hC1 hC2 hB hC
      z1 z2 z3 z4
    have small : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b + 1 ≤ r →
        (1 + a).choose (r - 1) + (1 + b).choose (r - 1) ≤ 1 := by
      intro a b ha hb hab
      rcases Nat.lt_or_ge (1 + a) (r - 1) with h1 | h1
      · rw [Nat.choose_eq_zero_of_lt h1]
        rcases Nat.lt_or_ge (1 + b) (r - 1) with h2 | h2
        · rw [Nat.choose_eq_zero_of_lt h2]; omega
        · rw [show 1 + b = r - 1 by omega, Nat.choose_self]
      · rw [show 1 + a = r - 1 by omega, Nat.choose_self,
          Nat.choose_eq_zero_of_lt (by omega : 1 + b < r - 1)]
    have s1 := small _ _ p11 p12 r1
    have s2 := small _ _ p21 p22 r2
    have h3 := choose_two_eq (r := r) (by omega)
    have h4 : 2 * r * (r + 1) = 4 * (r + 1).choose (r - 1) := by
      rw [mul_assoc, ← h3]; ring
    omega

include hG hzu hzv in
/-- The star at an isolated vertex is a maximum star. -/
theorem star_le_isolated (x : V) :
    (fullStar G {r} x).card ≤ (fullStar G {r} z).card := by
  by_cases hxz : x = z
  · rw [hxz]
  -- the vertex exchanged for `x` when `z` is already present
  obtain ⟨w, hwz, hw⟩ : ∃ w, w ≠ z ∧ ((x = u ∧ w = v) ∨ (x = v ∧ w = u) ∨
      (w = x ∧ x ≠ u ∧ x ≠ v)) := by
    by_cases h1 : x = u
    · exact ⟨v, hzv.symm, Or.inl ⟨h1, rfl⟩⟩
    · by_cases h2 : x = v
      · exact ⟨u, hzu.symm, Or.inr (Or.inl ⟨h2, rfl⟩)⟩
      · exact ⟨x, hxz, Or.inr (Or.inr ⟨rfl, h1, h2⟩)⟩
  have hwK : ∀ K ∈ fullStar G {r} x, w ∉ K.erase x := by
    intro K hK h
    obtain ⟨h1, -, h3⟩ := mem_fullStar.1 hK
    obtain ⟨h4, h5⟩ := mem_erase.1 h
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h6, -⟩
    · exact (oneEdge_indep hG).1 h1 ⟨h3, h5⟩
    · exact (oneEdge_indep hG).1 h1 ⟨h5, h3⟩
    · exact h4 h6
  refine card_le_card_of_injOn
    (fun K => if z ∈ K then insert w (K.erase x) else insert z (K.erase x)) ?_ ?_
  · intro K hK
    have hK' := mem_coe.1 hK
    obtain ⟨h1, h2, h3⟩ := mem_fullStar.1 hK'
    have h1' := (oneEdge_indep hG).1 h1
    have h0 : 0 < K.card := card_pos.2 ⟨x, h3⟩
    rw [mem_singleton] at h2
    refine mem_coe.2 ?_
    dsimp only
    split_ifs with h
    · refine mem_fullStar.2 ⟨(oneEdge_indep hG).2 ?_, ?_,
        mem_insert_of_mem (mem_erase.2 ⟨Ne.symm hxz, h⟩)⟩
      · rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -⟩
        · simp [hG.1]
        · simp [hG.1.symm]
        · rwa [insert_erase h3]
      · rw [mem_singleton, card_insert_of_notMem (hwK K hK'), card_erase_of_mem h3]; omega
    · refine mem_fullStar.2 ⟨(oneEdge_indep hG).2 ?_, ?_, mem_insert_self _ _⟩
      · rintro ⟨h4, h5⟩
        exact h1' ⟨mem_of_mem_erase ((mem_insert.1 h4).resolve_left hzu.symm),
          mem_of_mem_erase ((mem_insert.1 h5).resolve_left hzv.symm)⟩
      · rw [mem_singleton, card_insert_of_notMem fun h' => h (mem_of_mem_erase h'),
          card_erase_of_mem h3]; omega
  · intro K hK L hL hKL
    have hK' := mem_coe.1 hK
    have hL' := mem_coe.1 hL
    have hxK := (mem_fullStar.1 hK').2.2
    have hxL := (mem_fullStar.1 hL').2.2
    have cross : ∀ A ∈ fullStar G {r} x,
        ∀ B : Finset V, insert w B ≠ insert z (A.erase x) := by
      intro A hA B h
      have h1 : w ∈ insert z (A.erase x) := h ▸ mem_insert_self _ _
      exact hwK A hA ((mem_insert.1 h1).resolve_left hwz)
    dsimp only at hKL
    split_ifs at hKL with h1 h2 h2
    · have := congrArg (fun A : Finset V => A.erase w) hKL
      rw [erase_insert (hwK K hK'), erase_insert (hwK L hL')] at this
      rw [← insert_erase hxK, this, insert_erase hxL]
    · exact absurd hKL (cross L hL' _)
    · exact absurd hKL.symm (cross K hK' _)
    · have := congrArg (fun A : Finset V => A.erase z) hKL
      rw [erase_insert fun h => h1 (mem_of_mem_erase h),
        erase_insert fun h => h2 (mem_of_mem_erase h)] at this
      rw [← insert_erase hxK, this, insert_erase hxL]

include hG in
/-- Minimum size of a maximal independent set in a graph with one edge. -/
theorem oneEdge_minMaximalIndep : minMaximalIndep G = Fintype.card V - 1 := by
  have key : ∀ M : Finset V, Maximal (fun B : Finset V => G.IsIndepSet (B : Set V)) M →
      M.card = Fintype.card V - 1 := by
    intro M hM
    have h1 := (oneEdge_indep hG).1 hM.prop
    have h2 : ∀ w, w ∉ M → G.IsIndepSet ((univ.erase w : Finset V) : Set V) →
        M.card = Fintype.card V - 1 := by
      intro w hw hi
      have h3 : M ⊆ univ.erase w := fun x hx => mem_erase.2 ⟨fun h => hw (h ▸ hx), mem_univ _⟩
      rw [← hM.eq_of_ge hi h3, card_erase_of_mem (mem_univ _), card_univ]
    by_cases hu : u ∈ M
    · exact h2 v (fun h => h1 ⟨hu, h⟩) ((oneEdge_indep hG).2 (by simp))
    · exact h2 u hu ((oneEdge_indep hG).2 (by simp))
  unfold minMaximalIndep
  obtain ⟨M, -, hM⟩ := (Set.toFinite {B : Finset V | G.IsIndepSet (B : Set V)}).exists_le_maximal
    (a := ∅) (by simp [SimpleGraph.IsIndepSet])
  refine le_antisymm (Nat.sInf_le ⟨M, hM, key M hM⟩) (le_csInf ⟨_, M, hM, rfl⟩ ?_)
  rintro n ⟨A, hA, rfl⟩
  exact (key A hA).ge

end General

section Construction

/-- Vertices of the example: six labels for the pairs in a four-set, two filler sets of size `m`,
the centre and `d` further isolated vertices. The pairs `12, 13, 14, 23, 24, 34` are numbered
`0` to `5`. -/
abbrev ExV (m d : ℕ) : Type := Fin 6 ⊕ Fin m ⊕ Fin m ⊕ Fin (1 + d)

variable (m d : ℕ)

/-- The graph whose only edge joins the labels `12` and `34`. -/
def exG : SimpleGraph (ExV m d) where
  Adj a b := (a = Sum.inl 0 ∧ b = Sum.inl 5) ∨ (a = Sum.inl 5 ∧ b = Sum.inl 0)
  symm := ⟨fun _ _ h => h.symm.imp And.symm And.symm⟩
  loopless := ⟨by
    rintro a (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp at h⟩

theorem exG_oneEdge : OneEdge (exG m d) (Sum.inl 0) (Sum.inl 5) := ⟨by simp, fun _ _ => Iff.rfl⟩

/-- The centre. -/
def exZ : ExV m d := Sum.inr (Sum.inr (Sum.inr ⟨0, by omega⟩))

/-- Three labels with one of the two filler sets. -/
def exA (L : Finset (Fin 6)) (p : Bool) : Finset (ExV m d) :=
  L.disjSum ((if p then univ else ∅ : Finset (Fin m)).disjSum
    ((if p then ∅ else univ : Finset (Fin m)).disjSum ∅))

/-- The four exceptional sets. -/
def exFour : Finset (Finset (ExV m d)) :=
  {exA m d {0, 1, 2} true, exA m d {0, 3, 4} false, exA m d {1, 3, 5} true,
    exA m d {2, 4, 5} false}

open Classical in
/-- The four exceptional sets with all members of the star at the centre meeting each of them. -/
noncomputable def exFamily : Finset (Finset (ExV m d)) :=
  exFour m d ∪ (fullStar (exG m d) {m + 3} (exZ m d)).filter
    fun K => ∀ A ∈ exFour m d, (K ∩ A).Nonempty

variable {m d}

theorem exA_card {L : Finset (Fin 6)} {p : Bool} : (exA m d L p).card = L.card + m := by
  cases p <;> simp [exA, card_disjSum]

theorem exA_label {L : Finset (Fin 6)} {p : Bool} {j : Fin 6} :
    (Sum.inl j : ExV m d) ∈ exA m d L p ↔ j ∈ L := by simp [exA]

theorem exA_z {L : Finset (Fin 6)} {p : Bool} : exZ m d ∉ exA m d L p := by simp [exA, exZ]

theorem exA_inter_ne {L L' : Finset (Fin 6)} {p : Bool} :
    exA m d L p ∩ exA m d L' (!p) = (L ∩ L').map Function.Embedding.inl := by
  ext x
  rcases x with x | x | x | x <;> cases p <;> simp [exA]

theorem exA_inter_eq {L L' : Finset (Fin 6)} {p : Bool} :
    exA m d L p ∩ exA m d L' p = exA m d (L ∩ L') p := by
  ext x
  rcases x with x | x | x | x <;> cases p <;> simp [exA]

theorem exFour_indep : ∀ A ∈ exFour m d, (exG m d).IsIndepSet (A : Set (ExV m d)) := by
  intro A hA
  rw [oneEdge_indep (exG_oneEdge m d)]
  simp only [exFour, mem_insert, mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl <;> rw [exA_label, exA_label] <;> decide

theorem exFour_card : ∀ A ∈ exFour m d, A.card = m + 3 := by
  intro A hA
  simp only [exFour, mem_insert, mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl <;> rw [exA_card, add_comm] <;> rfl

theorem exFour_meet : ∀ A ∈ exFour m d, ∀ B ∈ exFour m d, (A ∩ B).Nonempty := by
  intro A hA B hB
  have key : ∀ L L' : Finset (Fin 6), ∀ p q, (∃ j, j ∈ L ∧ j ∈ L') →
      (exA m d L p ∩ exA m d L' q).Nonempty := by
    rintro L L' p q ⟨j, h1, h2⟩
    exact ⟨Sum.inl j, mem_inter.2 ⟨exA_label.2 h1, exA_label.2 h2⟩⟩
  simp only [exFour, mem_insert, mem_singleton] at hA hB
  rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;>
    exact key _ _ _ _ (by decide)

/-- The two certifying pairs of the example. -/
theorem exFour_pairs :
    exA m d {0, 1, 2} true ∩ exA m d {0, 3, 4} false = {Sum.inl 0} ∧
      exA m d {1, 3, 5} true ∩ exA m d {2, 4, 5} false = {Sum.inl 5} := by
  constructor
  · rw [show false = !true from rfl, exA_inter_ne,
      show ({0, 1, 2} ∩ {0, 3, 4} : Finset (Fin 6)) = {0} by decide]; rfl
  · rw [show false = !true from rfl, exA_inter_ne,
      show ({1, 3, 5} ∩ {2, 4, 5} : Finset (Fin 6)) = {5} by decide]; rfl

/-- The family is an intersecting family of independent `r`-sets, `r = m + 3`. -/
theorem exFamily_isIntersecting :
    IsIntersectingIndepFamily (exG m d) {m + 3} (exFamily m d) := by
  refine ⟨fun A hA => ?_, fun A hA B hB h => ?_⟩
  · rcases mem_union.1 hA with h | h
    · exact ⟨exFour_indep A h, mem_singleton.2 (exFour_card A h)⟩
    · have := mem_fullStar.1 (mem_filter.1 h).1
      exact ⟨this.1, this.2.1⟩
  · rw [disjoint_iff_inter_eq_empty] at h
    have hne : (A ∩ B).Nonempty := by
      rcases mem_union.1 (mem_coe.1 hA) with h1 | h1 <;>
        rcases mem_union.1 (mem_coe.1 hB) with h2 | h2
      · exact exFour_meet A h1 B h2
      · rw [inter_comm]; exact (mem_filter.1 h2).2 A h1
      · exact (mem_filter.1 h1).2 B h2
      · exact ⟨exZ m d, mem_inter.2 ⟨(mem_fullStar.1 (mem_filter.1 h1).1).2.2,
          (mem_fullStar.1 (mem_filter.1 h2).1).2.2⟩⟩
    exact hne.ne_empty h

/-- No independent set meets all pairwise intersections of any family containing the example. -/
theorem exFamily_no_trace {F : Finset (Finset (ExV m d))} (hF : exFour m d ⊆ F) :
    ¬ HasIndepTrace (exG m d) F := by
  rintro ⟨O, hO, h⟩
  have h1 := h _ (hF (by simp [exFour] : exA m d {0, 1, 2} true ∈ exFour m d))
    _ (hF (by simp [exFour] : exA m d {0, 3, 4} false ∈ exFour m d))
  have h2 := h _ (hF (by simp [exFour] : exA m d {1, 3, 5} true ∈ exFour m d))
    _ (hF (by simp [exFour] : exA m d {2, 4, 5} false ∈ exFour m d))
  obtain ⟨e1, e2⟩ := exFour_pairs (m := m) (d := d)
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  rw [e1, mem_inter, mem_singleton] at hx
  rw [e2, mem_inter, mem_singleton] at hy
  exact (oneEdge_indep (exG_oneEdge m d)).1 hO ⟨hx.1 ▸ hx.2, hy.1 ▸ hy.2⟩

theorem exV_card : Fintype.card (ExV m d) = 2 * (m + 3) + 1 + d := by
  simp only [Fintype.card_sum, Fintype.card_fin]; omega

/-- The graph lies at the threshold for `d = 0` and just inside the strict range for `d = 1`. -/
theorem exG_minMaximalIndep : minMaximalIndep (exG m d) = 2 * (m + 3) + d := by
  rw [oneEdge_minMaximalIndep (exG_oneEdge m d), exV_card]; omega

theorem exZ_star_max (x : ExV m d) :
    (fullStar (exG m d) {m + 3} x).card ≤ (fullStar (exG m d) {m + 3} (exZ m d)).card :=
  star_le_isolated (exG_oneEdge m d) (by simp [exZ]) (by simp [exZ]) x

theorem exDeleted_count (hd : d < m + 1) :
    (deleted (exG m d) (m + 3) (exZ m d) (exA m d {0, 1, 2} true) (exA m d {0, 3, 4} false)
      (exA m d {1, 3, 5} true) (exA m d {2, 4, 5} false)).card +
        (2 * (d + (m + 1)).choose (m + 2) + 2 * (d + 1).choose (m + 2)) =
      4 * (m + 3 + d).choose (m + 2) := by
  set z := exZ m d
  have hG := exG_oneEdge m d
  set A₁ := exA m d {0, 1, 2} true with hA1
  set A₂ := exA m d {0, 3, 4} false with hA2
  set A₃ := exA m d {1, 3, 5} true with hA3
  set A₄ := exA m d {2, 4, 5} false with hA4
  obtain ⟨h12, h34⟩ := exFour_pairs (m := m) (d := d)
  have h13 : (A₁ ∩ A₃).card = m + 1 := by
    rw [hA1, hA3, exA_inter_eq, exA_card,
      show ({0, 1, 2} ∩ {1, 3, 5} : Finset (Fin 6)) = {1} by decide]; simp [add_comm]
  have h24 : (A₂ ∩ A₄).card = m + 1 := by
    rw [hA2, hA4, exA_inter_eq, exA_card,
      show ({0, 3, 4} ∩ {2, 4, 5} : Finset (Fin 6)) = {4} by decide]; simp [add_comm]
  have h14 : (A₁ ∩ A₄).card = 1 := by
    rw [hA1, hA4, show false = !true from rfl, exA_inter_ne, card_map]; decide
  have h23 : (A₂ ∩ A₃).card = 1 := by
    rw [inter_comm, hA2, hA3, show false = !true from rfl, exA_inter_ne, card_map]; decide
  have hc : ∀ A ∈ exFour m d, A.card = m + 3 := exFour_card
  have m1 : A₁ ∈ exFour m d := by simp [exFour, A₁]
  have m2 : A₂ ∈ exFour m d := by simp [exFour, A₂]
  have m3 : A₃ ∈ exFour m d := by simp [exFour, A₃]
  have m4 : A₄ ∈ exFour m d := by simp [exFour, A₄]
  have hdel := card_deleted (z := z) hG (by simp [z, exZ]) (by simp [z, exZ]) (r := m + 3) (d := d)
    exV_card (by omega) (hc _ m1) (hc _ m2) (hc _ m3) (hc _ m4) h12 h34 exA_z exA_z exA_z exA_z
  rw [h13, h24, h14, h23, show m + 3 - 1 = m + 2 by omega] at hdel
  omega

/-- **The deletion bound is attained.** The four exceptional sets satisfy the hypotheses of
`deletion_bound` (`exFour_indep`, `exFour_card`, `exFour_meet`, `exFour_pairs`, `exA_z`). With
`r = m + 3 ≥ 4`, exactly `4r` members of the star at the centre miss one of them for `d = 0`,
and exactly `2r(r+1) - 2` do for `d = 1`. -/
theorem deletion_bound_attained (hm : 1 ≤ m) :
    (deleted (exG m 0) (m + 3) (exZ m 0) (exA m 0 {0, 1, 2} true) (exA m 0 {0, 3, 4} false)
      (exA m 0 {1, 3, 5} true) (exA m 0 {2, 4, 5} false)).card = 4 * (m + 3) ∧
    (deleted (exG m 1) (m + 3) (exZ m 1) (exA m 1 {0, 1, 2} true) (exA m 1 {0, 3, 4} false)
      (exA m 1 {1, 3, 5} true) (exA m 1 {2, 4, 5} false)).card + 2 =
        2 * (m + 3) * (m + 3 + 1) := by
  constructor
  · have h := exDeleted_count (m := m) (d := 0) (by omega)
    have h1 := choose_pred_self (r := m + 3) (by omega)
    rw [show m + 3 - 1 = m + 2 by omega] at h1
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 + (m + 1) < m + 2),
      Nat.choose_eq_zero_of_lt (by omega : 0 + 1 < m + 2), Nat.add_zero (m + 3), h1] at h
    omega
  · have h := exDeleted_count (m := m) (d := 1) (by omega)
    rw [show 1 + (m + 1) = m + 2 by omega, Nat.choose_self,
      Nat.choose_eq_zero_of_lt (by omega : 1 + 1 < m + 2)] at h
    have h1 := choose_two_eq (r := m + 3) (by omega)
    rw [show m + 3 - 1 = m + 2 by omega] at h1
    have h2 : 2 * (m + 3) * (m + 3 + 1) = 4 * (m + 3 + 1).choose (m + 2) := by
      rw [mul_assoc, ← h1]; ring
    omega

theorem exFamily_count (hd : d < m + 1) : (exFamily m d).card + 4 * (m + 3 + d).choose (m + 2) =
    (fullStar (exG m d) {m + 3} (exZ m d)).card + 4 + 2 * (d + (m + 1)).choose (m + 2) +
      2 * (d + 1).choose (m + 2) := by
  classical
  set z := exZ m d
  set A₁ := exA m d {0, 1, 2} true
  set A₂ := exA m d {0, 3, 4} false
  set A₃ := exA m d {1, 3, 5} true
  set A₄ := exA m d {2, 4, 5} false
  have hdel : (deleted (exG m d) (m + 3) z A₁ A₂ A₃ A₄).card + _ = _ := exDeleted_count hd
  -- the kept part of the star is the complement of the deleted part
  have hsplit := card_filter_add_card_filter_not (s := fullStar (exG m d) {m + 3} z)
    (fun K => ∀ A ∈ exFour m d, (K ∩ A).Nonempty)
  have hdeleq : (fullStar (exG m d) {m + 3} z).filter
      (fun K => ¬ ∀ A ∈ exFour m d, (K ∩ A).Nonempty) =
      deleted (exG m d) (m + 3) z A₁ A₂ A₃ A₄ := by
    ext K
    have hdj : ∀ A : Finset (ExV m d), ¬ (K ∩ A).Nonempty ↔ Disjoint K A := fun A => by
      rw [not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
    simp only [deleted, missing, mem_union, mem_filter, exFour, mem_insert, mem_singleton,
      forall_eq_or_imp, forall_eq, not_and_or, hdj, ← and_or_left, or_assoc]
    exact Iff.rfl
  rw [hdeleq] at hsplit
  have hfour : (exFour m d).card = 4 := by
    have hne : ∀ (L L' : Finset (Fin 6)) (p q : Bool), (∃ j, j ∈ L ∧ j ∉ L') →
        exA m d L p ≠ exA m d L' q := by
      rintro L L' p q ⟨j, h1, h2⟩ h
      exact h2 (exA_label.1 (h ▸ exA_label.2 h1))
    unfold exFour
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · rw [mem_singleton]; exact hne _ _ _ _ (by decide)
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hne _ _ _ _ (by decide), hne _ _ _ _ (by decide)⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hne _ _ _ _ (by decide), hne _ _ _ _ (by decide), hne _ _ _ _ (by decide)⟩
  have hdisj : Disjoint (exFour m d) ((fullStar (exG m d) {m + 3} z).filter
      fun K => ∀ A ∈ exFour m d, (K ∩ A).Nonempty) := by
    refine disjoint_left.2 fun A hA hA' => ?_
    have hzA := (mem_fullStar.1 (mem_filter.1 hA').1).2.2
    simp only [exFour, mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl <;> exact exA_z hzA
  have hcard : (exFamily m d).card = 4 + ((fullStar (exG m d) {m + 3} z).filter
      fun K => ∀ A ∈ exFour m d, (K ∩ A).Nonempty).card := by
    rw [← hfour, ← card_union_of_disjoint hdisj]; rfl
  omega

/-- **Exact size at the threshold.** With `r = m + 3 ≥ 4` and `μ = 2r`, the example has `4r - 4`
members fewer than the maximum star. -/
theorem exFamily_card_threshold (hm : 1 ≤ m) :
    (exFamily m 0).card + 4 * (m + 3) =
      (fullStar (exG m 0) {m + 3} (exZ m 0)).card + 4 := by
  have h := exFamily_count (m := m) (d := 0) (by omega)
  rw [Nat.choose_eq_zero_of_lt (by omega : 0 + (m + 1) < m + 2),
    Nat.choose_eq_zero_of_lt (by omega : 0 + 1 < m + 2)] at h
  have h1 := choose_pred_self (r := m + 3) (by omega)
  rw [show m + 3 - 1 = m + 2 by omega] at h1
  rw [Nat.add_zero (m + 3), h1] at h
  omega

/-- **Exact size just inside the strict range.** With `r = m + 3 ≥ 4` and `μ = 2r + 1`, the
example has `2r(r+1) - 6` members fewer than the maximum star. -/
theorem exFamily_card_strict (hm : 1 ≤ m) :
    (exFamily m 1).card + 2 * (m + 3) * (m + 3 + 1) =
      (fullStar (exG m 1) {m + 3} (exZ m 1)).card + 6 := by
  have h := exFamily_count (m := m) (d := 1) (by omega)
  rw [show 1 + (m + 1) = m + 2 by omega, Nat.choose_self,
    Nat.choose_eq_zero_of_lt (by omega : 1 + 1 < m + 2)] at h
  have h1 := choose_two_eq (r := m + 3) (by omega)
  rw [show m + 3 - 1 = m + 2 by omega] at h1
  have h2 : 2 * (m + 3) * (m + 3 + 1) = 4 * (m + 3 + 1).choose (m + 2) := by
    rw [mul_assoc, ← h1]; ring
  omega

/-- The maximum star is exponentially large in `r = m + 3`. -/
theorem exZ_star_large :
    (2 * (m + 3) - 2).choose (m + 2) ≤ (fullStar (exG m d) {m + 3} (exZ m d)).card := by
  have h := card_missing (z := exZ m d) (r := m + 3) (T := {Sum.inl 0, Sum.inl 5})
    (exG_oneEdge m d) (by simp [exZ]) (by simp [exZ]) (by omega) (by simp [exZ]) (by simp)
  have h1 : (missing (exG m d) (m + 3) (exZ m d) {Sum.inl 0, Sum.inl 5}).card ≤
      (fullStar (exG m d) {m + 3} (exZ m d)).card := card_le_card (filter_subset _ _)
  rw [h, exV_card, card_pair (by simp)] at h1
  exact (Nat.choose_le_choose _ (by omega)).trans h1

end Construction

end HolroydTalbotDoublePartitions
