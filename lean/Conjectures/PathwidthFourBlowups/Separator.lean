import Conjectures.PathwidthFourBlowups.Basic

/-!
# Separators in graphs without a complete minor

`exists_separator_half` is the theorem of Alon, Seymour and Thomas for a weight on the vertices: if
`G` has no `K_h` minor and `∑ ω² ≤ 1` on `U`, then a set `S ⊆ U` of weight at most `(h + 1)²` halves
every given set, that is, each component of `G[U] - S` contains at most half of it.

The proof keeps a family of disjoint connected sets that touch pairwise and touch a large connected
set `D`, such that the boundary of `D` in each of them is light.  Either a light tree in `D` touches
all of them (`tree_or_separator`) and becomes a new member, or a light set separates `D` from one of
them, and this member absorbs a part of `D`.  In both cases `D` becomes smaller.
-/

namespace PathwidthFourBlowups

open Finset
open scoped Classical

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {ω : V → ℝ}

/-- `G` has no complete graph with `h` vertices as a minor. -/
def NoMinor (h : ℕ) (G : SimpleGraph V) : Prop :=
  ¬ KrillMinorClass.IsMinor (⊤ : SimpleGraph (Fin h)) G

omit [Fintype V] in
/-- Disjoint connected sets that touch pairwise are fewer than `h`. -/
lemma NoMinor.card_lt {h : ℕ} (hG : NoMinor h G) (𝓑 : Finset (Finset V))
    (h1 : ∀ B ∈ 𝓑, Conn G (B : Set V)) (h2 : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → Disjoint B B')
    (h3 : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → ∃ a ∈ B, ∃ b ∈ B', G.Adj a b) : 𝓑.card < h := by
  by_contra hlt
  push Not at hlt
  obtain ⟨f⟩ : Nonempty (Fin h ↪ 𝓑) := Function.Embedding.nonempty_of_card_le (by simpa using hlt)
  have hf : ∀ {i j}, i ≠ j → (f i : Finset V) ≠ f j := fun hij e => hij (f.injective (Subtype.ext e))
  refine hG ⟨fun i => ((f i : Finset V) : Set V), fun i => h1 _ (f i).2, fun i j hij => ?_,
    fun i j hij => ?_⟩
  · exact disjoint_coe.2 (h2 _ (f i).2 _ (f j).2 (hf hij))
  · exact h3 _ (f i).2 _ (f j).2 (hf hij.ne)

omit [Fintype V] in
/-- Given nonempty sets `A 0, …, A (k-1)` in a connected set `D`, either a connected set of weight at
most `1` meets all of them, or there is a set `Z` of weight at most `k ∑ ω²` such that every connected
set in `D - Z` misses one of them. -/
lemma tree_or_separator (hω : ∀ v, 0 ≤ ω v) {D : Finset V} (hD : Conn G (D : Set V)) {k : ℕ}
    (hk : 1 ≤ k) (A : ℕ → Finset V) (hA : ∀ i < k, A i ⊆ D) (hne : ∀ i < k, (A i).Nonempty) :
    (∃ T ⊆ D, Conn G (T : Set V) ∧ ∑ v ∈ T, ω v ≤ 1 ∧ ∀ i < k, ∃ a ∈ T, a ∈ A i) ∨
    ∃ Z ⊆ D, ∑ v ∈ Z, ω v ≤ k * ∑ v ∈ D, ω v ^ 2 ∧
      ∀ K ⊆ D \ Z, Conn G (K : Set V) → ∃ i < k, Disjoint K (A i) := by
  -- the lightest connected set that contains `v` and meets the first `j` sets
  let cand : ℕ → V → Finset (Finset V) := fun j v =>
    D.powerset.filter fun T => v ∈ T ∧ Conn G (T : Set V) ∧ ∀ i < j, ∃ a ∈ T, a ∈ A i
  have hcand : ∀ j ≤ k, ∀ v ∈ D, ∃ T ∈ cand j v, ∀ T' ∈ cand j v, ∑ x ∈ T, ω x ≤ ∑ x ∈ T', ω x := by
    intro j hj v hv
    refine exists_min_image _ _ ⟨D, ?_⟩
    simp only [cand, mem_filter, mem_powerset, subset_refl, true_and]
    refine ⟨hv, hD, fun i hi => ?_⟩
    obtain ⟨a, ha⟩ := hne i (hi.trans_le hj)
    exact ⟨a, hA i (hi.trans_le hj) ha, ha⟩
  choose! T hT hmin using hcand
  have hT' : ∀ j ≤ k, ∀ v ∈ D, T j v ⊆ D ∧ v ∈ T j v ∧ Conn G (T j v : Set V) ∧
      ∀ i < j, ∃ a ∈ T j v, a ∈ A i := fun j hj v hv => by
    simpa only [cand, mem_filter, mem_powerset] using hT j hj v hv
  have hle : ∀ j ≤ k, ∀ v ∈ D, ∀ T' ⊆ D, v ∈ T' → Conn G (T' : Set V) →
      (∀ i < j, ∃ a ∈ T', a ∈ A i) → ∑ x ∈ T j v, ω x ≤ ∑ x ∈ T', ω x :=
    fun j hj v hv T' h1 h2 h3 h4 => hmin j hj v hv T' (by
      simp only [cand, mem_filter, mem_powerset]; exact ⟨h1, h2, h3, h4⟩)
  let W : ℕ → V → ℝ := fun j v => ∑ x ∈ T j v, ω x
  have hLip : ∀ j ≤ k, ∀ u ∈ D, ∀ v ∈ D, G.Adj u v → W j v ≤ W j u + ω v := by
    intro j hj u hu v hv huv
    obtain ⟨h1, h2, h3, h4⟩ := hT' j hj u hu
    refine (hle j hj v hv (insert v (T j u)) (insert_subset hv h1) (mem_insert_self _ _) ?_
      fun i hi => ?_).trans ?_
    · rw [coe_insert, Set.insert_eq, Set.union_comm]
      exact h3.union (conn_singleton v) ⟨u, h2, v, rfl, .inr huv⟩
    · obtain ⟨a, ha, ha'⟩ := h4 i hi
      exact ⟨a, mem_insert_of_mem ha, ha'⟩
    · by_cases hvT : v ∈ T j u
      · rw [insert_eq_of_mem hvT]; exact le_add_of_nonneg_right (hω v)
      · rw [sum_insert hvT, add_comm]
  -- choose the level
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_level_le (Icc 1 k ×ˢ D) (fun p => W p.1 p.2 - ω p.2)
    (fun p => W p.1 p.2) (fun p => ω p.2) (fun p _ => by linarith [hω p.2]) (fun p _ => hω p.2)
    (zero_lt_one' ℝ)
  let Z := D.filter fun v => ∃ j, 1 ≤ j ∧ j ≤ k ∧ θ ∈ Set.Icc (W j v - ω v) (W j v)
  by_cases hK : ∀ K ⊆ D \ Z, Conn G (K : Set V) → ∃ i < k, Disjoint K (A i)
  · refine .inr ⟨Z, filter_subset _ _, ?_, hK⟩
    have h1 : ∑ p ∈ Icc 1 k ×ˢ D, ω p.2 * (W p.1 p.2 - (W p.1 p.2 - ω p.2)) =
        k * ∑ v ∈ D, ω v ^ 2 := by
      rw [sum_product]
      simp [pow_two]
    rw [h1, sub_zero, mul_one] at hθ
    refine le_trans ?_ hθ
    calc ∑ v ∈ Z, ω v ≤ ∑ v ∈ ((Icc 1 k ×ˢ D).filter fun p =>
          θ ∈ Set.Icc (W p.1 p.2 - ω p.2) (W p.1 p.2)).image Prod.snd, ω v := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hω v
          intro v hv
          obtain ⟨hv, j, h1, h2, h3⟩ := mem_filter.1 hv
          exact mem_image.2 ⟨(j, v), mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 ⟨h1, h2⟩, hv⟩, h3⟩, rfl⟩
      _ ≤ _ := sum_image_le_of_nonneg (fun v _ => hω v)
  · left
    push Not at hK
    obtain ⟨K, hKD, hKc, hKA⟩ := hK
    have hKD' : ∀ v ∈ K, v ∈ D := fun v hv => (mem_sdiff.1 (hKD hv)).1
    have hKZ : ∀ v ∈ K, ∀ j, 1 ≤ j → j ≤ k → W j v - ω v < θ → W j v < θ := by
      intro v hv j h1 h2 h3
      by_contra h4
      push Not at h4
      exact (mem_sdiff.1 (hKD hv)).2 (mem_filter.2 ⟨hKD' v hv, j, h1, h2, h3.le, h4⟩)
    have key : ∀ j, 1 ≤ j → j ≤ k → ∀ v ∈ K, W j v < θ := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base =>
        intro h1k
        obtain ⟨a, ha, haA⟩ := not_disjoint_iff.1 (hKA 0 (by omega))
        have h0 : W 1 a < θ := hKZ a ha 1 le_rfl h1k (by
          have := hle 1 h1k a (hKD' a ha) {a} (singleton_subset_iff.2 (hKD' a ha))
            (mem_singleton_self a) (by rw [coe_singleton]; exact conn_singleton a)
            (fun i hi => ⟨a, mem_singleton_self a, by rwa [Nat.lt_one_iff.1 hi]⟩)
          rw [sum_singleton] at this
          linarith)
        refine fun v hv => KrillMinorClass.subset_of_no_cut (A := {v | W 1 v < θ}) hKc ⟨a, ha, h0⟩
          (fun u hu hu' v hv huv => ?_) hv
        have := hLip 1 h1k u (hKD' u hu) v (hKD' v hv) huv
        have hu'' : W 1 u < θ := hu'
        exact hKZ v hv 1 le_rfl h1k (by linarith)
      | succ j hj ih =>
        intro hjk
        obtain ⟨a, ha, haA⟩ := not_disjoint_iff.1 (hKA j (by omega))
        have h0 : W (j + 1) a < θ := by
          obtain ⟨h1, h2, h3, h4⟩ := hT' j (by omega) a (hKD' a ha)
          refine lt_of_le_of_lt (hle (j + 1) hjk a (hKD' a ha) _ h1 h2 h3 fun i hi => ?_)
            (ih (by omega) a ha)
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact h4 i hi
          · exact ⟨a, h2, haA⟩
        refine fun v hv => KrillMinorClass.subset_of_no_cut (A := {v | W (j + 1) v < θ}) hKc
          ⟨a, ha, h0⟩ (fun u hu hu' v hv huv => ?_) hv
        have := hLip (j + 1) hjk u (hKD' u hu) v (hKD' v hv) huv
        have hu'' : W (j + 1) u < θ := hu'
        exact hKZ v hv (j + 1) (by omega) hjk (by linarith)
    obtain ⟨v, hv⟩ := hKc.nonempty
    obtain ⟨h1, -, h3, h4⟩ := hT' k le_rfl v (hKD' v hv)
    exact ⟨T k v, h1, h3, ((key k hk le_rfl v hv).trans_le hθ1).le, h4⟩

/-- The family of connected sets in the proof of the separator theorem, without the condition that
all its members touch `D`. -/
structure Family (G : SimpleGraph V) (ω : V → ℝ) (U Q : Finset V) (ρ : ℝ)
    (𝓑 : Finset (Finset V)) (D : Finset V) : Prop where
  sub : ∀ B ∈ 𝓑, B ⊆ U
  conn : ∀ B ∈ 𝓑, Conn G (B : Set V)
  disj : ∀ B ∈ 𝓑, Disjoint B D
  pair : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → Disjoint B B'
  adj : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → ∃ a ∈ B, ∃ b ∈ B', G.Adj a b
  dsub : D ⊆ U
  dconn : Conn G (D : Set V)
  heavy : Q.card < 2 * (D ∩ Q).card
  bdry : ∀ u ∈ D, ∀ v ∈ U, G.Adj u v → v ∈ D ∨ ∃ B ∈ 𝓑, v ∈ B
  light : ∀ B ∈ 𝓑, ∑ v ∈ B with ∃ u ∈ D, G.Adj u v, ω v ≤ ρ

omit [Fintype V] in
lemma Family.filter {U Q D : Finset V} {ρ : ℝ} {𝓑 : Finset (Finset V)}
    (h : Family G ω U Q ρ 𝓑 D) :
    Family G ω U Q ρ (𝓑.filter fun B => ∃ b ∈ B, ∃ u ∈ D, G.Adj u b) D where
  sub B hB := h.sub B (mem_filter.1 hB).1
  conn B hB := h.conn B (mem_filter.1 hB).1
  disj B hB := h.disj B (mem_filter.1 hB).1
  pair B hB B' hB' := h.pair B (mem_filter.1 hB).1 B' (mem_filter.1 hB').1
  adj B hB B' hB' := h.adj B (mem_filter.1 hB).1 B' (mem_filter.1 hB').1
  dsub := h.dsub
  dconn := h.dconn
  heavy := h.heavy
  bdry u hu v hv huv := (h.bdry u hu v hv huv).imp_right fun ⟨B, hB, hvB⟩ =>
    ⟨B, mem_filter.2 ⟨hB, v, hvB, u, hu, huv⟩, hvB⟩
  light B hB := h.light B (mem_filter.1 hB).1

/-- The component of `x` in `G[S]`, as a finite set. -/
noncomputable def compF (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
  univ.filter (· ∈ comp G (S : Set V) x)

lemma mem_compF {S : Finset V} {x y : V} : y ∈ compF G S x ↔ y ∈ comp G (S : Set V) x := by
  simp [compF]

lemma coe_compF {S : Finset V} {x : V} : (compF G S x : Set V) = comp G (S : Set V) x := by
  ext; simp [compF]

lemma compF_subset {S : Finset V} {x : V} : compF G S x ⊆ S := fun _ h =>
  mem_coe.1 (comp_subset (mem_compF.1 h))

/-- A connected set extends to a component. -/
lemma exists_compF {S K : Finset V} (hK : Conn G (K : Set V)) (hKS : K ⊆ S) :
    ∃ D, K ⊆ D ∧ D ⊆ S ∧ Conn G (D : Set V) ∧ ∀ u ∈ D, ∀ v ∈ S, G.Adj u v → v ∈ D := by
  obtain ⟨x, hx⟩ := hK.nonempty
  refine ⟨compF G S x, fun y hy => ?_, compF_subset, ?_, fun u hu v hv huv => ?_⟩
  · exact mem_compF.2 (hK.subset_comp (coe_subset.2 hKS) hx hy)
  · rw [coe_compF]; exact conn_comp (hKS hx)
  · exact mem_compF.2 (comp_closed (mem_compF.1 hu) huv hv)

omit [Fintype V] in
lemma inter_of_heavy {Q D D' : Finset V} (h : Q.card < 2 * (D ∩ Q).card)
    (h' : Q.card < 2 * (D' ∩ Q).card) : ∃ v ∈ D', v ∈ D := by
  by_contra! hc
  have h1 : Disjoint (D ∩ Q) (D' ∩ Q) := by
    rw [disjoint_left]
    intro v hv hv'
    exact hc v (mem_inter.1 hv').1 (mem_inter.1 hv).1
  have h2 := card_union_of_disjoint h1
  have h3 : ((D ∩ Q) ∪ (D' ∩ Q)).card ≤ Q.card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  omega

omit [Fintype V] in
lemma sum_union_le' (hω : ∀ v, 0 ≤ ω v) (S T : Finset V) :
    ∑ v ∈ S ∪ T, ω v ≤ ∑ v ∈ S, ω v + ∑ v ∈ T, ω v := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun v _ => hω v)

omit [Fintype V] in
lemma sum_biUnion_le' (hω : ∀ v, 0 ≤ ω v) {ι : Type*} (s : Finset ι) (f : ι → Finset V) :
    ∑ v ∈ s.biUnion f, ω v ≤ ∑ i ∈ s, ∑ v ∈ f i, ω v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (sum_union_le' hω _ _).trans (by linarith)

/-- The step of the proof: `D` can be made smaller. -/
lemma Family.descend (hω : ∀ v, 0 ≤ ω v) {h : ℕ} (hG : NoMinor h G) {U Q D : Finset V}
    (hU : ∑ v ∈ U, ω v ^ 2 ≤ 1) {𝓑 : Finset (Finset V)} (hF : Family G ω U Q (h + 1) 𝓑 D)
    (hT : ∀ B ∈ 𝓑, ∃ b ∈ B, ∃ u ∈ D, G.Adj u b)
    (H : ∀ S ⊆ U, ∑ v ∈ S, ω v ≤ ((h : ℝ) + 1) ^ 2 →
      ∃ K ⊆ U \ S, Conn G (K : Set V) ∧ Q.card < 2 * (K ∩ Q).card) :
    ∃ 𝓑' D', Family G ω U Q (h + 1) 𝓑' D' ∧ D'.card < D.card := by
  have hcard : 𝓑.card < h := hG.card_lt 𝓑 hF.conn hF.pair hF.adj
  have hcard' : (𝓑.card : ℝ) + 1 ≤ h := by exact_mod_cast hcard
  -- the boundary of `D`
  let S : Finset V := 𝓑.biUnion fun B => B.filter fun v => ∃ u ∈ D, G.Adj u v
  have hSU : S ⊆ U := biUnion_subset.2 fun B hB => (filter_subset _ _).trans (hF.sub B hB)
  have hSD : ∀ v ∈ S, v ∉ D := by
    intro v hv hvD
    obtain ⟨B, hB, hvB⟩ := mem_biUnion.1 hv
    exact disjoint_left.1 (hF.disj B hB) (mem_filter.1 hvB).1 hvD
  have hSω : ∑ v ∈ S, ω v ≤ 𝓑.card * (h + 1) := by
    refine (sum_biUnion_le' hω _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun B hB => hF.light B hB
  -- after the deletion of `S` and of a light set `Y` a heavy component `D'` remains in `D`
  have hnext : ∀ Y ⊆ D, ∑ v ∈ Y, ω v ≤ h + 1 → ∃ D' ⊆ D \ Y, Conn G (D' : Set V) ∧
      Q.card < 2 * (D' ∩ Q).card ∧ ∀ u ∈ D', ∀ v ∈ D, G.Adj u v → v ∈ D' ∨ v ∈ Y := by
    intro Y hY hYω
    obtain ⟨K, hK, hKc, hKQ⟩ := H (S ∪ Y) (union_subset hSU (hY.trans hF.dsub)) (by
      refine (sum_union_le' hω _ _).trans ?_
      nlinarith)
    obtain ⟨D', hKD, hD', hDc, hDcl⟩ := exists_compF hKc hK
    have hQ : Q.card < 2 * (D' ∩ Q).card :=
      hKQ.trans_le (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter_right hKD)))
    have hsub : D' ⊆ D := by
      refine fun v hv => KrillMinorClass.subset_of_no_cut (A := (D : Set V)) hDc
        (inter_of_heavy hF.heavy hQ) (fun a ha haD b hb hab => ?_) hv
      have hb' := mem_sdiff.1 (hD' hb)
      rcases hF.bdry a haD b hb'.1 hab with h | ⟨B, hB, hbB⟩
      · exact h
      · exact absurd (mem_union_left _ (mem_biUnion.2 ⟨B, hB, mem_filter.2 ⟨hbB, a, haD, hab⟩⟩)) hb'.2
    refine ⟨D', fun v hv => mem_sdiff.2 ⟨hsub hv, fun hvY => ?_⟩, hDc, hQ, fun u hu v hv huv => ?_⟩
    · exact (mem_sdiff.1 (hD' hv)).2 (mem_union_right _ hvY)
    · by_cases hvY : v ∈ Y
      · exact .inr hvY
      · refine .inl (hDcl u hu v (mem_sdiff.2 ⟨hF.dsub hv, fun h => ?_⟩) huv)
        rcases mem_union.1 h with h | h
        · exact hSD v h hv
        · exact hvY h
  -- a light connected set that touches all members gives a new member
  have hnew : ∀ T ⊆ D, Conn G (T : Set V) → ∑ v ∈ T, ω v ≤ 1 →
      (∀ B ∈ 𝓑, ∃ b ∈ B, ∃ t ∈ T, G.Adj t b) →
      ∃ 𝓑' D', Family G ω U Q (h + 1) 𝓑' D' ∧ D'.card < D.card := by
    intro T hTD hTc hTω hTB
    have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    obtain ⟨D', hD', hDc, hQ, hcl⟩ := hnext T hTD (by linarith)
    have hsub : D' ⊆ D := hD'.trans sdiff_subset
    have hTdis : ∀ B ∈ 𝓑, Disjoint T B := fun B hB => (disjoint_of_subset_right hTD (hF.disj B hB)).symm
    refine ⟨insert T 𝓑, D', ⟨?_, ?_, ?_, ?_, ?_, hsub.trans hF.dsub, hDc, hQ, ?_, ?_⟩, ?_⟩
    · intro B hB
      rcases mem_insert.1 hB with rfl | hB
      exacts [hTD.trans hF.dsub, hF.sub B hB]
    · intro B hB
      rcases mem_insert.1 hB with rfl | hB
      exacts [hTc, hF.conn B hB]
    · intro B hB
      rcases mem_insert.1 hB with rfl | hB
      exacts [disjoint_of_subset_right hD' disjoint_sdiff, disjoint_of_subset_right hsub (hF.disj B hB)]
    · intro B hB B' hB' hne
      rcases mem_insert.1 hB with rfl | hB1 <;> rcases mem_insert.1 hB' with rfl | hB'
      · exact absurd rfl hne
      · exact hTdis B' hB'
      · exact (hTdis B hB1).symm
      · exact hF.pair B hB1 B' hB' hne
    · intro B hB B' hB' hne
      rcases mem_insert.1 hB with rfl | hB1 <;> rcases mem_insert.1 hB' with rfl | hB'
      · exact absurd rfl hne
      · obtain ⟨b, hb, t, ht, h⟩ := hTB B' hB'
        exact ⟨t, ht, b, hb, h⟩
      · obtain ⟨b, hb, t, ht, h⟩ := hTB B hB1
        exact ⟨b, hb, t, ht, h.symm⟩
      · exact hF.adj B hB1 B' hB' hne
    · intro u hu v hv huv
      rcases hF.bdry u (hsub hu) v hv huv with h | ⟨B, hB, hvB⟩
      · exact (hcl u hu v h huv).imp_right fun h => ⟨T, mem_insert_self _ _, h⟩
      · exact .inr ⟨B, mem_insert_of_mem hB, hvB⟩
    · intro B hB
      rcases mem_insert.1 hB with rfl | hB
      · refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ => hω v).trans ?_
        linarith
      · refine (sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => hω v).trans (hF.light B hB)
        obtain ⟨hv, u, hu, huv⟩ := mem_filter.1 hv
        exact mem_filter.2 ⟨hv, u, hsub hu, huv⟩
    · obtain ⟨t, ht⟩ := hTc.nonempty
      exact card_lt_card ((ssubset_iff_of_subset hsub).2
        ⟨t, hTD ht, fun h => (mem_sdiff.1 (hD' h)).2 ht⟩)
  rcases 𝓑.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨v, hv⟩ := hF.dconn.nonempty
    refine hnew {v} (singleton_subset_iff.2 hv) (by rw [coe_singleton]; exact conn_singleton v) ?_
      (by simp)
    rw [sum_singleton]
    have h1 := single_le_sum (f := fun v => ω v ^ 2) (fun v _ => sq_nonneg _) (hF.dsub hv)
    have h2 : ω v ^ 2 ≤ 1 := h1.trans hU
    nlinarith [hω v]
  -- the sets `A i` are the neighbourhoods of the members in `D`
  let N : Finset V → Finset V := fun B => D.filter fun u => ∃ b ∈ B, G.Adj u b
  let e := 𝓑.equivFin
  let A : ℕ → Finset V := fun i => if hi : i < 𝓑.card then N (e.symm ⟨i, hi⟩) else ∅
  have hAi : ∀ i (hi : i < 𝓑.card), A i = N (e.symm ⟨i, hi⟩) := fun i hi => by simp [A, hi]
  have hAB : ∀ B (hB : B ∈ 𝓑), A (e ⟨B, hB⟩) = N B := fun B hB => by
    rw [hAi _ (e ⟨B, hB⟩).2]; simp
  have hNne : ∀ B ∈ 𝓑, (N B).Nonempty := fun B hB => by
    obtain ⟨b, hb, u, hu, hub⟩ := hT B hB
    exact ⟨u, mem_filter.2 ⟨hu, b, hb, hub⟩⟩
  rcases tree_or_separator hω hF.dconn (card_pos.2 hne) A
      (fun i hi => by rw [hAi i hi]; exact filter_subset _ _)
      (fun i hi => by rw [hAi i hi]; exact hNne _ (e.symm ⟨i, hi⟩).2) with
    ⟨T, hTD, hTc, hTω, hTA⟩ | ⟨Z, hZD, hZω, hZ⟩
  · refine hnew T hTD hTc hTω fun B hB => ?_
    obtain ⟨t, ht, htA⟩ := hTA _ (e ⟨B, hB⟩).2
    rw [hAB B hB] at htA
    obtain ⟨-, b, hb, h⟩ := mem_filter.1 htA
    exact ⟨b, hb, t, ht, h⟩
  -- a member `B₀` absorbs a part `W` of `D`
  have hZω' : ∑ v ∈ Z, ω v ≤ h + 1 := by
    have h1 : ∑ v ∈ D, ω v ^ 2 ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg hF.dsub fun v _ _ => sq_nonneg _).trans hU
    have h2 : (𝓑.card : ℝ) * ∑ v ∈ D, ω v ^ 2 ≤ 𝓑.card * 1 :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    linarith
  obtain ⟨D', hD', hDc, hQ, hcl⟩ := hnext Z hZD hZω'
  obtain ⟨i, hi, hdis⟩ := hZ D' hD' hDc
  rw [hAi i hi] at hdis
  have hB₀ := (e.symm ⟨i, hi⟩).2
  set B₀ : Finset V := ((e.symm ⟨i, hi⟩ : 𝓑) : Finset V)
  have hsub : D' ⊆ D := hD'.trans sdiff_subset
  let W := (D \ D').filter fun y => ∃ a ∈ N B₀, y ∈ comp G (↑(D \ D') : Set V) a
  have hWD : W ⊆ D \ D' := filter_subset _ _
  have hNW : N B₀ ⊆ W := fun a ha => by
    have : a ∈ D \ D' := mem_sdiff.2 ⟨(mem_filter.1 ha).1, fun h => disjoint_left.1 hdis h ha⟩
    exact mem_filter.2 ⟨this, a, ha, self_mem_comp (mem_coe.2 this)⟩
  have hWcl : ∀ u ∈ W, ∀ v ∈ D \ D', G.Adj u v → v ∈ W := fun u hu v hv huv => by
    obtain ⟨_, a, ha, hua⟩ := mem_filter.1 hu
    exact mem_filter.2 ⟨hv, a, ha, comp_closed hua huv (mem_coe.2 hv)⟩
  have hD'' : D' ⊆ D \ W := fun v hv =>
    mem_sdiff.2 ⟨hsub hv, fun h => (mem_sdiff.1 (hWD h)).2 hv⟩
  -- edges between `D \ W` and `W` have an end in `D'`
  have hcross : ∀ u ∈ D \ W, ∀ v ∈ W, G.Adj u v → u ∈ D' := by
    intro u hu v hv huv
    by_contra hu'
    exact (mem_sdiff.1 hu).2 (hWcl v hv u (mem_sdiff.2 ⟨(mem_sdiff.1 hu).1, hu'⟩) huv.symm)
  obtain ⟨x, hx⟩ := hDc.nonempty
  have hconn : Conn G ((D \ W : Finset V) : Set V) := by
    refine conn_of_reach (ω := 0) (x := x) (mem_coe.2 (hD'' hx)) fun y hy => ?_
    have := KrillMinorClass.subset_of_no_cut
      (A := comp G ((D \ W : Finset V) : Set V) x ∪ (W : Set V)) hF.dconn
      ⟨x, hsub hx, .inl (self_mem_comp (mem_coe.2 (hD'' hx)))⟩ (fun a ha haA b hb hab => ?_)
      (mem_coe.2 (mem_sdiff.1 hy).1)
    · exact this.resolve_right (mem_sdiff.1 hy).2
    · by_cases hbW : b ∈ W
      · exact .inr hbW
      left
      have hb' : b ∈ D \ W := mem_sdiff.2 ⟨hb, hbW⟩
      rcases haA with haA | haA
      · exact comp_closed haA hab (mem_coe.2 hb')
      · exact hDc.subset_comp (coe_subset.2 hD'') hx (hcross b hb' a haA hab.symm)
  have hWne : W.Nonempty := (hNne B₀ hB₀).mono hNW
  have hBW : Conn G ((B₀ ∪ W : Finset V) : Set V) := by
    have hB := hF.conn B₀ hB₀
    obtain ⟨x, hx⟩ := hB.nonempty
    refine conn_of_reach (ω := 0) (x := x) (mem_coe.2 (mem_union_left _ hx)) fun y hy => ?_
    have hreach : ∀ y ∈ B₀, ∃ r, WPath G 0 ((B₀ ∪ W : Finset V) : Set V) x y r := fun y hy => by
      obtain ⟨r, hr⟩ := hB.reach 0 hx hy
      exact ⟨r, hr.mono (coe_subset.2 subset_union_left)⟩
    rcases mem_union.1 hy with hy | hy
    · exact hreach y hy
    · obtain ⟨-, a, ha, s, hs⟩ := mem_filter.1 hy
      obtain ⟨haD, b, hb, hab⟩ := mem_filter.1 ha
      obtain ⟨r, hr⟩ := hreach b hb
      have hs' : WPath G 0 ((B₀ ∪ W : Finset V) : Set V) a y s := hs.in_comp.mono fun z hz =>
        mem_coe.2 (mem_union_right _ (mem_filter.2 ⟨comp_subset hz, a, ha, hz⟩))
      exact ⟨_, (hr.step hab.symm hs'.left_mem).trans hs'⟩
  have hWB : ∀ B ∈ 𝓑, Disjoint B W := fun B hB =>
    disjoint_of_subset_right (hWD.trans sdiff_subset) (hF.disj B hB)
  have hmem : ∀ {B}, B ∈ insert (B₀ ∪ W) (𝓑.erase B₀) → B = B₀ ∪ W ∨ B ≠ B₀ ∧ B ∈ 𝓑 :=
    fun hB => (mem_insert.1 hB).imp_right mem_erase.1
  refine ⟨insert (B₀ ∪ W) (𝓑.erase B₀), D \ W,
    ⟨?_, ?_, ?_, ?_, ?_, sdiff_subset.trans hF.dsub, hconn, ?_, ?_, ?_⟩, ?_⟩
  · intro B hB
    rcases hmem hB with rfl | ⟨-, hB⟩
    exacts [union_subset (hF.sub _ hB₀) ((hWD.trans sdiff_subset).trans hF.dsub), hF.sub B hB]
  · intro B hB
    rcases hmem hB with rfl | ⟨-, hB⟩
    exacts [hBW, hF.conn B hB]
  · intro B hB
    rcases hmem hB with rfl | ⟨-, hB⟩
    · exact disjoint_union_left.2 ⟨disjoint_of_subset_right sdiff_subset (hF.disj _ hB₀),
        disjoint_sdiff⟩
    · exact disjoint_of_subset_right sdiff_subset (hF.disj B hB)
  · intro B hB B' hB' hne
    rcases hmem hB with rfl | ⟨hne1, hB⟩ <;> rcases hmem hB' with rfl | ⟨hne2, hB'⟩
    · exact absurd rfl hne
    · exact disjoint_union_left.2 ⟨hF.pair _ hB₀ B' hB' hne2.symm, (hWB B' hB').symm⟩
    · exact disjoint_union_right.2 ⟨hF.pair B hB _ hB₀ hne1, hWB B hB⟩
    · exact hF.pair B hB B' hB' hne
  · intro B hB B' hB' hne
    rcases hmem hB with rfl | ⟨hne1, hB⟩ <;> rcases hmem hB' with rfl | ⟨hne2, hB'⟩
    · exact absurd rfl hne
    · obtain ⟨a, ha, b, hb, h⟩ := hF.adj _ hB₀ B' hB' hne2.symm
      exact ⟨a, mem_union_left _ ha, b, hb, h⟩
    · obtain ⟨a, ha, b, hb, h⟩ := hF.adj B hB _ hB₀ hne1
      exact ⟨a, ha, b, mem_union_left _ hb, h⟩
    · exact hF.adj B hB B' hB' hne
  · exact hQ.trans_le (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter_right hD'')))
  · intro u hu v hv huv
    rcases hF.bdry u (mem_sdiff.1 hu).1 v hv huv with h | ⟨B, hB, hvB⟩
    · by_cases hvW : v ∈ W
      · exact .inr ⟨_, mem_insert_self _ _, mem_union_right _ hvW⟩
      · exact .inl (mem_sdiff.2 ⟨h, hvW⟩)
    · right
      by_cases hBB : B = B₀
      · exact ⟨_, mem_insert_self _ _, mem_union_left _ (hBB ▸ hvB)⟩
      · exact ⟨B, mem_insert_of_mem (mem_erase.2 ⟨hBB, hB⟩), hvB⟩
  · intro B hB
    rcases hmem hB with rfl | ⟨-, hB⟩
    · refine (sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => hω v).trans hZω'
      obtain ⟨hv, u, hu, huv⟩ := mem_filter.1 hv
      rcases mem_union.1 hv with hv | hv
      · exact absurd (hNW (mem_filter.2 ⟨(mem_sdiff.1 hu).1, v, hv, huv⟩)) (mem_sdiff.1 hu).2
      · have hv' := mem_sdiff.1 (hWD hv)
        exact (hcl u (hcross u hu v hv huv) v hv'.1 huv).resolve_left hv'.2
    · refine (sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => hω v).trans (hF.light B hB)
      obtain ⟨hv, u, hu, huv⟩ := mem_filter.1 hv
      exact mem_filter.2 ⟨hv, u, (mem_sdiff.1 hu).1, huv⟩
  · obtain ⟨w, hw⟩ := hWne
    exact card_lt_card ((ssubset_iff_of_subset sdiff_subset).2
      ⟨w, (mem_sdiff.1 (hWD hw)).1, fun h => (mem_sdiff.1 h).2 hw⟩)

/-- **The separator theorem of Alon, Seymour and Thomas**, for a weight `ω` with `∑ ω² ≤ 1` on `U` and
with a worse constant. -/
theorem exists_separator_half {h : ℕ} (hG : NoMinor h G) (hω : ∀ v, 0 ≤ ω v) (U Q : Finset V)
    (hU : ∑ v ∈ U, ω v ^ 2 ≤ 1) :
    ∃ S ⊆ U, ∑ v ∈ S, ω v ≤ ((h : ℝ) + 1) ^ 2 ∧
      ∀ K ⊆ U \ S, Conn G (K : Set V) → 2 * (K ∩ Q).card ≤ Q.card := by
  by_contra! H
  have key : ∀ n : ℕ, ∀ 𝓑 D, Family G ω U Q (h + 1) 𝓑 D → D.card = n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro 𝓑 D hF hn
      obtain ⟨𝓑', D', hF', hlt⟩ := hF.filter.descend hω hG hU (fun B hB => (mem_filter.1 hB).2) H
      exact ih _ (hn ▸ hlt) 𝓑' D' hF' rfl
  obtain ⟨K, hK, hKc, hKQ⟩ := H ∅ (empty_subset _) (by simp; positivity)
  obtain ⟨D, hKD, hDU, hDc, hcl⟩ := exists_compF hKc hK
  rw [sdiff_empty] at hDU hcl
  exact key _ ∅ D ⟨by simp, by simp, by simp, by simp, by simp, hDU, hDc,
    hKQ.trans_le (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter_right hKD))),
    fun u hu v hv huv => .inl (hcl u hu v hv huv), by simp⟩ rfl

end PathwidthFourBlowups
