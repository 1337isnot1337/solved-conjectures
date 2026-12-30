import Conjectures.FaithfulUniversalGraphs.DenseMinor

/-!
# The theorem of Kostochka and Thomason

`arcs_le`: a graph with `N` vertices and without a `K_t` minor has at most `24 s t N` edges, if `s` is so large
that `t (8 (3/4) ^ s) ^ s < 1 / 2`. One can take `s = O(√(log t))`. The proof follows the short proof of
Alon, Krivelevich and Sudakov ([arXiv:2202.08530](https://arxiv.org/abs/2202.08530)).
-/

namespace FaithfulUniversalGraphs

open Finset SimpleGraph
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass ApexForestBlowups

variable {V : Type u} {G : SimpleGraph V}

/-- A dense set `K` in which any two vertices are joined by a connected set with at most four vertices that avoids
a given set with at most `r` vertices. -/
structure Core (G : SimpleGraph V) (r : ℕ) (K : Finset V) : Prop where
  nonempty : K.Nonempty
  card_le : K.card ≤ 12 * r
  deg : ∀ v ∈ K, 4 * r ≤ (K.filter (G.Adj v)).card
  link : ∀ Z : Finset V, Z.card ≤ r → ∀ x ∈ K \ Z, ∀ y ∈ K \ Z,
    ∃ S ⊆ K \ Z, x ∈ S ∧ y ∈ S ∧ S.card ≤ 4 ∧ Conn G (S : Set V)

/-- Two connected sets with one or two elements that meet or touch. -/
lemma exists_small {T : Finset V} {x y a b : V} (hx : x ∈ T) (hy : y ∈ T) (ha : a ∈ T) (hb : b ∈ T)
    (hxa : a = x ∨ G.Adj x a) (hyb : b = y ∨ G.Adj y b) (hab : a = b ∨ G.Adj a b) :
    ∃ S ⊆ T, x ∈ S ∧ y ∈ S ∧ S.card ≤ 4 ∧ Conn G (S : Set V) := by
  have key : ∀ {x a : V}, (a = x ∨ G.Adj x a) → Conn G ({x, a} : Set V) := by
    rintro x a (rfl | h)
    · rw [Set.pair_eq_singleton]; exact conn_singleton _
    · rw [Set.insert_eq]
      exact (conn_singleton x).union (conn_singleton a) ⟨x, rfl, a, rfl, .inr h⟩
  refine ⟨{x, a} ∪ {y, b}, ?_, by simp, by simp, (card_union_le _ _).trans
    (Nat.add_le_add card_le_two card_le_two), ?_⟩
  · intro z hz
    simp only [mem_union, mem_insert, mem_singleton] at hz
    rcases hz with (rfl | rfl) | (rfl | rfl) <;> assumption
  · have := (key hxa).union (key hyb) ⟨a, .inr rfl, b, .inr rfl, hab⟩
    push_cast
    exact this

/-- Every graph with at most `12 r` vertices and minimum degree at least `6 r` contains such a set. -/
lemma exists_core [Fintype V] [Nonempty V] {r : ℕ} (hr : 0 < r) (hV : Fintype.card V ≤ 12 * r)
    (hd : ∀ v, 6 * r ≤ (univ.filter (G.Adj v)).card) : ∃ K, Core G r K := by
  by_cases hl : ∀ Z : Finset V, Z.card ≤ r → ∀ x ∈ univ \ Z, ∀ y ∈ univ \ Z,
      ∃ S ⊆ univ \ Z, x ∈ S ∧ y ∈ S ∧ S.card ≤ 4 ∧ Conn G (S : Set V)
  · exact ⟨univ, univ_nonempty, by rwa [card_univ], fun v _ => (by omega : 4 * r ≤ 6 * r).trans (hd v), hl⟩
  push Not at hl
  obtain ⟨Z, hZ, x, hx, y, hy, hS⟩ := hl
  let N : V → Finset V := fun v => insert v (univ.filter (G.Adj v)) \ Z
  have hNcard : ∀ v, 5 * r + 1 ≤ (N v).card := fun v => by
    have h1 := le_card_sdiff Z (insert v (univ.filter (G.Adj v)))
    rw [card_insert_of_notMem (by simp)] at h1
    have := hd v
    change _ ≤ (_ \ Z).card
    omega
  have hNmem : ∀ {v a}, a ∈ N v → a ∈ univ \ Z ∧ (a = v ∨ G.Adj v a) := fun {v a} h => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 h
    exact ⟨mem_sdiff.2 ⟨mem_univ _, h2⟩, by simpa using h1⟩
  have hsep : ∀ a ∈ N x, ∀ b ∈ N y, ¬ (a = b ∨ G.Adj a b) := fun a ha b hb hab => by
    obtain ⟨h1, h2⟩ := hNmem ha
    obtain ⟨h3, h4⟩ := hNmem hb
    obtain ⟨S, h5, h6, h7, h8, h9⟩ := exists_small hx hy h1 h3 h2 h4 hab
    exact hS S h5 h6 h7 h8 h9
  have hdis : Disjoint (N x) (N y) := disjoint_left.2 fun a ha hb => hsep a ha a hb (.inl rfl)
  have hx1 := hNcard x
  have hy1 := hNcard y
  have hsum : (N x).card + (N y).card ≤ 12 * r := by
    rw [← card_union_of_disjoint hdis]; exact (card_le_univ _).trans hV
  have hdeg : ∀ v ∈ N x, 4 * r + 2 ≤ ((N x).filter (G.Adj v)).card := fun v hv => by
    have h1 : univ.filter (G.Adj v) ⊆ (N x).filter (G.Adj v) ∪ (N x ∪ N y)ᶜ := by
      intro w hw
      have hw := (mem_filter.1 hw).2
      by_cases h : w ∈ N x
      · exact mem_union_left _ (mem_filter.2 ⟨h, hw⟩)
      · refine mem_union_right _ (mem_compl.2 fun h' => ?_)
        exact (mem_union.1 h').elim h fun h' => hsep v hv w h' (.inr hw)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [card_compl, card_union_of_disjoint hdis] at h2
    have := hd v
    omega
  refine ⟨N x, card_pos.1 (by omega), by omega, fun v hv => by have := hdeg v hv; omega, ?_⟩
  intro Z' hZ' a ha b hb
  have h1 := card_union_add_card_inter ((N x).filter (G.Adj a)) ((N x).filter (G.Adj b))
  have h2 : ((N x).filter (G.Adj a) ∪ (N x).filter (G.Adj b)).card ≤ (N x).card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have h3 := hdeg a (mem_sdiff.1 ha).1
  have h4 := hdeg b (mem_sdiff.1 hb).1
  obtain ⟨c, hc, hcZ⟩ := exists_mem_notMem_of_card_lt_card
    (by omega : Z'.card < ((N x).filter (G.Adj a) ∩ (N x).filter (G.Adj b)).card)
  obtain ⟨hc1, hc2⟩ := mem_inter.1 hc
  obtain ⟨hc1, hc3⟩ := mem_filter.1 hc1
  have hc4 := mem_sdiff.2 ⟨hc1, hcZ⟩
  exact exists_small ha hb hc4 hc4 (.inr hc3) (.inr (mem_filter.1 hc2).2) (.inl rfl)

/-- The vertices of `W` without a neighbour in `B`. -/
noncomputable def missed (G : SimpleGraph V) (W B : Finset V) : Finset V :=
  W.filter fun v => ∀ b ∈ B, ¬ G.Adj v b

lemma mem_missed {W B : Finset V} {v : V} : v ∈ missed G W B ↔ v ∈ W ∧ ∀ b ∈ B, ¬ G.Adj v b := by
  simp [missed]

/-- The maps from `Fin s` to `W`. -/
noncomputable def choices [Fintype V] (W : Finset V) (s : ℕ) : Finset (Fin s → V) :=
  Fintype.piFinset fun _ => W

lemma mem_choices [Fintype V] {W : Finset V} {s : ℕ} {f : Fin s → V} : f ∈ choices W s ↔ ∀ i, f i ∈ W := by
  simp [choices]

lemma card_choices [Fintype V] (W : Finset V) (s : ℕ) : (choices W s).card = W.card ^ s := by
  simp [choices]

/-- The average number of missed vertices. -/
lemma sum_missed_le [Fintype V] {W : Finset V} {r s : ℕ} (hW1 : W.card ≤ 12 * r)
    (hdeg : ∀ v ∈ W, 3 * r ≤ (W.filter (G.Adj v)).card) :
    ∑ f ∈ choices W s, ((missed G W (univ.image f)).card : ℝ) ≤ W.card * (3 / 4 * W.card) ^ s := by
  calc ∑ f ∈ choices W s, ((missed G W (univ.image f)).card : ℝ)
      = ((∑ f ∈ choices W s, (W.filter fun v => v ∈ missed G W (univ.image f)).card : ℕ) : ℝ) := by
        push_cast
        refine sum_congr rfl fun f _ => congrArg _ (congrArg _ ?_)
        ext v
        simp only [mem_filter, mem_missed]
        tauto
    _ = ((∑ v ∈ W, ((choices W s).filter fun f => v ∈ missed G W (univ.image f)).card : ℕ) : ℝ) :=
        congrArg _ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (fun (f : Fin s → V) v => v ∈ missed G W (univ.image f)))
    _ ≤ ∑ _v ∈ W, (3 / 4 * (W.card : ℝ)) ^ s := by
        push_cast
        refine sum_le_sum fun v hv => ?_
        have h2 : ((choices W s).filter fun f => v ∈ missed G W (univ.image f)) ⊆
            choices (W.filter fun w => ¬ G.Adj v w) s := by
          intro f hf
          obtain ⟨h3, h4⟩ := mem_filter.1 hf
          exact mem_choices.2 fun i => mem_filter.2
            ⟨mem_choices.1 h3 i, (mem_missed.1 h4).2 _ (mem_image_of_mem _ (mem_univ i))⟩
        have h3 := card_le_card h2
        rw [card_choices] at h3
        have h4 : ((W.filter fun w => ¬ G.Adj v w).card : ℝ) ≤ 3 / 4 * W.card := by
          have h5 := card_filter_add_card_filter_not (s := W) (G.Adj v)
          have h6 : ((W.filter (G.Adj v)).card : ℝ) + (W.filter fun w => ¬ G.Adj v w).card = W.card := by
            exact_mod_cast h5
          have h7 : (3 * r : ℝ) ≤ (W.filter (G.Adj v)).card := by exact_mod_cast hdeg v hv
          have h8 : (W.card : ℝ) ≤ 12 * r := by exact_mod_cast hW1
          linarith
        calc _ ≤ (((W.filter fun w => ¬ G.Adj v w).card ^ s : ℕ) : ℝ) := Nat.cast_le.2 h3
          _ ≤ _ := by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h4 s
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- The random choice of `s` vertices: they miss few vertices, and they are not all missed by the same earlier
set. -/
lemma exists_choice [Fintype V] {W : Finset V} {r s t : ℕ} (hr : 0 < r) (hW : W.Nonempty)
    (hW1 : W.card ≤ 12 * r) (hdeg : ∀ v ∈ W, 3 * r ≤ (W.filter (G.Adj v)).card)
    (hs : (t : ℝ) * (8 * (3 / 4) ^ s) ^ s < 1 / 2) (𝓑 : Finset (Finset V)) (h𝓑 : 𝓑.card ≤ t)
    (hA : ∀ B ∈ 𝓑, ((missed G W B).card : ℝ) ≤ 24 * r * (3 / 4) ^ s) :
    ∃ f : Fin s → V, (∀ i, f i ∈ W) ∧ ((missed G W (univ.image f)).card : ℝ) ≤ 24 * r * (3 / 4) ^ s ∧
      ∀ B ∈ 𝓑, ∃ i, ∃ b ∈ B, G.Adj (f i) b := by
  by_contra! hc
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 24 * r * (3 / 4) ^ s := ⟨_, rfl⟩
  rw [← hLdef] at hc hA
  let P1 := (choices W s).filter fun f => L < (missed G W (univ.image f)).card
  let P2 := 𝓑.biUnion fun B => choices (missed G W B) s
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hL : 0 < L := hLdef ▸ by positivity
  have hW1R : (W.card : ℝ) ≤ 12 * r := by exact_mod_cast hW1
  have hW3 : (3 * r : ℝ) ≤ W.card := by
    obtain ⟨v, hv⟩ := hW
    exact_mod_cast (hdeg v hv).trans (card_filter_le _ _)
  have hWs : (0 : ℝ) < (W.card : ℝ) ^ s := pow_pos (by linarith) _
  have hcov : choices W s ⊆ P1 ∪ P2 := by
    intro f hf
    have hfW := mem_choices.1 hf
    by_cases h : L < (missed G W (univ.image f)).card
    · exact mem_union_left _ (mem_filter.2 ⟨hf, h⟩)
    · obtain ⟨B, hB, h1⟩ := hc f hfW (not_lt.1 h)
      exact mem_union_right _ (mem_biUnion.2 ⟨B, hB, mem_choices.2 fun i => mem_missed.2 ⟨hfW i, h1 i⟩⟩)
  -- the first bad event
  have h1 : L * P1.card ≤ W.card * ((3 / 4 * W.card) ^ s) := by
    calc L * P1.card = ∑ _f ∈ P1, L := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ f ∈ P1, ((missed G W (univ.image f)).card : ℝ) :=
          sum_le_sum fun f hf => (mem_filter.1 hf).2.le
      _ ≤ ∑ f ∈ choices W s, ((missed G W (univ.image f)).card : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
      _ ≤ _ := sum_missed_le hW1 hdeg
  have h2 : (P1.card : ℝ) ≤ (W.card : ℝ) ^ s / 2 := by
    refine le_of_mul_le_mul_left (h1.trans ?_) hL
    rw [mul_pow]
    calc (W.card : ℝ) * ((3 / 4) ^ s * W.card ^ s) ≤ 12 * r * ((3 / 4) ^ s * W.card ^ s) :=
          mul_le_mul_of_nonneg_right hW1R (by positivity)
      _ = _ := by rw [hLdef]; ring
  -- the second bad event
  have h3 : (P2.card : ℝ) < (W.card : ℝ) ^ s / 2 := by
    calc (P2.card : ℝ) ≤ ((∑ B ∈ 𝓑, (choices (missed G W B) s).card : ℕ) : ℝ) :=
          Nat.cast_le.2 card_biUnion_le
      _ ≤ ∑ _B ∈ 𝓑, (8 * (3 / 4 : ℝ) ^ s) ^ s * (W.card : ℝ) ^ s := by
          push_cast
          refine sum_le_sum fun B hB => ?_
          rw [card_choices, Nat.cast_pow, ← mul_pow]
          refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((hA B hB).trans ?_) s
          have h4 : (0 : ℝ) < 8 * (3 / 4) ^ s := by positivity
          calc L = 8 * (3 / 4) ^ s * (3 * r) := by rw [hLdef]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hW3 h4.le
      _ = 𝓑.card * (8 * (3 / 4 : ℝ) ^ s) ^ s * (W.card : ℝ) ^ s := by
          rw [sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ t * (8 * (3 / 4 : ℝ) ^ s) ^ s * (W.card : ℝ) ^ s := by gcongr
      _ < 1 / 2 * (W.card : ℝ) ^ s := mul_lt_mul_of_pos_right hs hWs
      _ = _ := by ring
  have h4 : ((choices W s).card : ℝ) ≤ P1.card + P2.card := by
    exact_mod_cast (card_le_card hcov).trans (card_union_le _ _)
  rw [card_choices, Nat.cast_pow] at h4
  linarith

/-- The union of connected sets with a common element. -/
lemma conn_biUnion {ι : Type*} {x : V} (S : ι → Finset V) (hS : ∀ i, Conn G (S i : Set V))
    (hx : ∀ i, x ∈ S i) (I : Finset ι) (hI : I.Nonempty) : Conn G (I.biUnion S : Set V) := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton i => rw [singleton_biUnion]; exact hS i
  | cons i I hi hI ih =>
    rw [cons_eq_insert, biUnion_insert, coe_union]
    obtain ⟨j, hj⟩ := hI
    exact (hS i).union ih ⟨x, hx i, x, mem_biUnion.2 ⟨j, hj, hx j⟩, .inl rfl⟩

/-- The branch sets are found one by one. -/
lemma exists_branch_sets [Fintype V] {K : Finset V} {r s t : ℕ} (hr : 0 < r) (hs0 : 0 < s) (hK : Core G r K)
    (hs : (t : ℝ) * (8 * (3 / 4) ^ s) ^ s < 1 / 2) (hrt : 4 * s * t ≤ r) (j : ℕ) (hj : j ≤ t) :
    ∃ 𝓑 : Finset (Finset V), 𝓑.card = j ∧ (∀ B ∈ 𝓑, B ⊆ K) ∧ (∀ B ∈ 𝓑, B.card ≤ 4 * s) ∧
      (∀ B ∈ 𝓑, Conn G (B : Set V)) ∧ (∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → Disjoint B B') ∧
      (∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → ∃ a ∈ B, ∃ b ∈ B', G.Adj a b) ∧
      ∀ B ∈ 𝓑, ((missed G (K \ 𝓑.biUnion id) B).card : ℝ) ≤ 24 * r * (3 / 4) ^ s := by
  induction j with
  | zero => exact ⟨∅, by simp⟩
  | succ j ih =>
    obtain ⟨𝓑, hc, hsub, hcard, hconn, hdis, hadj, hmiss⟩ := ih (by omega)
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = 𝓑.biUnion id := ⟨_, rfl⟩
    rw [← hZ] at hmiss
    have hZr : Z.card ≤ r := by
      calc Z.card ≤ ∑ B ∈ 𝓑, B.card := hZ ▸ card_biUnion_le
        _ ≤ 𝓑.card * (4 * s) := by rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ hcard
        _ ≤ t * (4 * s) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ r := by rwa [mul_comm]
    have hW : (K \ Z).Nonempty := by
      obtain ⟨v, hv⟩ := hK.nonempty
      have h1 := (hK.deg v hv).trans (card_filter_le _ _)
      have h2 := le_card_sdiff Z K
      exact card_pos.1 (by omega)
    obtain ⟨f, hf, hfm, hft⟩ := exists_choice (G := G) (t := t) hr hW
      ((card_le_card sdiff_subset).trans hK.card_le) (fun v hv => by
        have h1 := hK.deg v (mem_sdiff.1 hv).1
        have h2 := le_card_sdiff Z (K.filter (G.Adj v))
        have h3 : K.filter (G.Adj v) \ Z ⊆ (K \ Z).filter (G.Adj v) := fun w hw => by
          obtain ⟨h4, h5⟩ := mem_sdiff.1 hw
          obtain ⟨h4, h6⟩ := mem_filter.1 h4
          exact mem_filter.2 ⟨mem_sdiff.2 ⟨h4, h5⟩, h6⟩
        have h4 := card_le_card h3
        omega) hs 𝓑 (by omega) hmiss
    let o : Fin s := ⟨0, hs0⟩
    choose S hS1 hS2 hS3 hS4 hS5 using fun i => hK.link Z hZr (f o) (hf o) (f i) (hf i)
    let B := univ.biUnion S
    have hBW : B ⊆ K \ Z := biUnion_subset.2 fun i _ => hS1 i
    have hfB : ∀ i, f i ∈ B := fun i => mem_biUnion.2 ⟨i, mem_univ _, hS3 i⟩
    have hBdis : ∀ B' ∈ 𝓑, Disjoint B B' := fun B' hB' => disjoint_left.2 fun x hx hx' =>
      (mem_sdiff.1 (hBW hx)).2 (hZ ▸ mem_biUnion.2 ⟨B', hB', hx'⟩)
    have hBadj : ∀ B' ∈ 𝓑, ∃ a ∈ B, ∃ b ∈ B', G.Adj a b := fun B' hB' => by
      obtain ⟨i, b, hb, h⟩ := hft B' hB'
      exact ⟨f i, hfB i, b, hb, h⟩
    have hBne : B ∉ 𝓑 := fun h => disjoint_left.1 (hBdis B h) (hfB o) (hfB o)
    refine ⟨insert B 𝓑, by rw [card_insert_of_notMem hBne, hc], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro B' hB'
      rcases mem_insert.1 hB' with rfl | h
      exacts [hBW.trans sdiff_subset, hsub _ h]
    · intro B' hB'
      rcases mem_insert.1 hB' with rfl | h
      · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 4 fun i _ => hS4 i).trans ?_)
        rw [card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      · exact hcard _ h
    · intro B' hB'
      rcases mem_insert.1 hB' with rfl | h
      exacts [conn_biUnion S hS5 hS2 univ ⟨o, mem_univ _⟩, hconn _ h]
    · intro B₁ h₁ B₂ h₂ hne
      rcases mem_insert.1 h₁ with rfl | h₁ <;> rcases mem_insert.1 h₂ with rfl | h₂
      exacts [absurd rfl hne, hBdis _ h₂, (hBdis _ h₁).symm, hdis _ h₁ _ h₂ hne]
    · intro B₁ h₁ B₂ h₂ hne
      rcases mem_insert.1 h₁ with rfl | h₁ <;> rcases mem_insert.1 h₂ with rfl | h₂
      · exact absurd rfl hne
      · exact hBadj _ h₂
      · obtain ⟨a, ha, b, hb, h⟩ := hBadj _ h₁
        exact ⟨b, hb, a, ha, h.symm⟩
      · exact hadj _ h₁ _ h₂ hne
    · have hsub' : K \ (insert B 𝓑).biUnion id ⊆ K \ Z := by
        rw [biUnion_insert, hZ]
        exact sdiff_subset_sdiff subset_rfl subset_union_right
      intro B' hB'
      rcases mem_insert.1 hB' with rfl | h
      · refine le_trans ?_ hfm
        refine Nat.cast_le.2 (card_le_card fun v hv => ?_)
        obtain ⟨h1, h2⟩ := mem_missed.1 hv
        refine mem_missed.2 ⟨hsub' h1, fun b hb => ?_⟩
        obtain ⟨i, -, rfl⟩ := mem_image.1 hb
        exact h2 _ (hfB i)
      · refine le_trans ?_ (hmiss B' h)
        exact Nat.cast_le.2 (card_le_card fun v hv => mem_missed.2
          ⟨hsub' (mem_missed.1 hv).1, (mem_missed.1 hv).2⟩)

/-- **The theorem of Kostochka and Thomason.** The number of edges is `arcs G / 2`. -/
theorem arcs_le [Fintype V] {s t : ℕ} (hs0 : 0 < s) (hs : (t : ℝ) * (8 * (3 / 4) ^ s) ^ s < 1 / 2)
    (hG : NoMinor t G) : arcs G ≤ 48 * s * t * Fintype.card V := by
  have ht : 0 < t := hG.card_lt ∅ (by simp) (by simp) (by simp)
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
  · have := Fintype.card_eq_zero_iff.1 h0
    unfold arcs
    rw [univ_eq_empty, filter_empty, card_empty]
    exact Nat.zero_le _
  by_contra! hlt
  have hr : 0 < 4 * s * t := by positivity
  obtain ⟨W, _, H, hHG, hW0, hW, hd⟩ := exists_dense_minor (d := 6 * (4 * s * t)) (by positivity) _ G rfl h0
    (by refine le_trans (le_of_eq ?_) hlt.le; ring)
  have := Fintype.card_pos_iff.1 hW0
  obtain ⟨K, hK⟩ := exists_core hr (hW.trans (by omega)) hd
  obtain ⟨𝓑, hc, -, -, h1, h2, h3, -⟩ := exists_branch_sets hr hs0 hK hs le_rfl t le_rfl
  have hH : NoMinor t H := fun h => hG (isMinor_trans h hHG)
  exact absurd (hH.card_lt 𝓑 h1 h2 h3) (by omega)

end FaithfulUniversalGraphs
