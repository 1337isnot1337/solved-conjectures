import Conjectures.PathwidthFourBlowups.Cuts

/-!
# Minor-closed classes, Lemma 2 and Lemma 3

* `IsProperMinorClosed`: proper minor-closed classes of finite graphs.
* `lemma_two`: Lemma 2 of the written proof.
* `lemma_three`: Lemma 3 of the written proof, with the constant from Lemma 2.
* `sweep`: the recursion of Lemma 3 with general parameters.
* `exists_sweep`: Lemma 3 with better exponents, used in the proof of the theorem.
-/

namespace PathwidthFourBlowups

open Finset
open scoped Classical

universe u

/-! ## Minor-closed classes -/

/-- A proper minor-closed class of finite graphs.  The class is given by its members on the vertex
sets `{0, …, n - 1}`.  Isomorphic graphs are minors of each other, so it is closed under
isomorphism. -/
structure IsProperMinorClosed (𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) : Prop where
  minor : ∀ (m n : ℕ) (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)), 𝒢 n G →
    KrillMinorClass.IsMinor H G → 𝒢 m H
  proper : ∃ (n : ℕ) (H : SimpleGraph (Fin n)), ¬ 𝒢 n H

/-- A graph is a minor of every graph that contains it. -/
lemma isMinor_of_injective {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W} (f : V → W)
    (hf : Function.Injective f) (h : ∀ u v, H.Adj u v → G.Adj (f u) (f v)) :
    KrillMinorClass.IsMinor H G :=
  ⟨fun v => {f v}, fun v => conn_singleton (f v),
    fun _ _ huv => Set.disjoint_singleton.2 (hf.ne huv),
    fun u v huv => ⟨f u, rfl, f v, rfl, h u v huv⟩⟩

lemma IsProperMinorClosed.exists_noMinor {𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (h𝒢 : IsProperMinorClosed 𝒢) : ∃ h : ℕ, ∀ n (G : SimpleGraph (Fin n)), 𝒢 n G → NoMinor h G := by
  obtain ⟨h, H, hH⟩ := h𝒢.proper
  refine ⟨h, fun n G hG hmin => hH ?_⟩
  refine h𝒢.minor h h H ⊤ (h𝒢.minor h n ⊤ G hG hmin) ?_
  exact isMinor_of_injective id Function.injective_id fun _ _ huv => huv.ne

/-! ## Lemma 2 -/

/-- The conclusion of Lemma 2 for the graph `G`.  The sets in the partition are `X`,
`S_{j+1} = {v ∉ X | pos v = 2 j + 1}` for `j < T` and `P_j = {v ∉ X | pos v = 2 j}` for `j ≤ T`.  The
five conditions are (a), (b), the two parts of (c), and (d) together with `pos v ≤ 2 T`. -/
def HasSeparators {V : Type u} [Fintype V] (G : SimpleGraph V) (C : ℝ) (T : ℕ) : Prop :=
  ∃ (X : Finset V) (pos : V → ℕ), (X.card : ℝ) ≤ C * T ^ 2 ∧
    (∀ j < T, ((univ.filter fun v => v ∉ X ∧ pos v = 2 * j + 1).card : ℝ) ≤ C * √(Fintype.card V)) ∧
    ((univ.filter fun v => v ∉ X ∧ pos v ≠ 0).card : ℝ) ≤ 7 / 8 * Fintype.card V ∧
    ((univ.filter fun v => v ∉ X ∧ pos v ≠ 2 * T).card : ℝ) ≤ 7 / 8 * Fintype.card V ∧
    Ordered G {v | v ∉ X} T pos

/-- The statement of Lemma 2 for the class `𝒢` with the constant `C`. -/
def LemmaTwo (𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) (C : ℝ) : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)), 𝒢 m G → ∀ T : ℕ, 1 ≤ T → HasSeparators G C T

lemma exists_hasSeparators (h : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type u} [Fintype V]
    (G : SimpleGraph V), NoMinor h G → ∀ T : ℕ, 1 ≤ T → HasSeparators G C T := by
  obtain ⟨C, hC, H⟩ := exists_ordered.{u} h
  refine ⟨C, hC, fun {V} _ G hG T hT => ?_⟩
  obtain ⟨X, pos, -, h1, h2, h3, -, h4, h5⟩ := H G hG univ T 1 hT le_rfl
  have hset : (↑(univ \ X) : Set V) = {v | v ∉ X} := by ext; simp
  have hfil : ∀ (q : V → Prop) [DecidablePred q], (univ \ X).filter q = univ.filter fun v => v ∉ X ∧ q v := by
    intro q _; ext; simp
  rw [hset] at h2
  simp only [hfil, card_univ] at h3 h4 h5
  have h4' : (5 : ℝ) * (univ.filter fun v => v ∉ X ∧ pos v ≠ 0).card ≤ 3 * Fintype.card V := by
    exact_mod_cast h4
  have h5' : (5 : ℝ) * (univ.filter fun v => v ∉ X ∧ pos v ≠ 2 * T).card ≤ 3 * Fintype.card V := by
    exact_mod_cast h5
  have hm : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  exact ⟨X, pos, by simpa using h1, h3, by linarith, by linarith, h2⟩

/-- **Lemma 2.** -/
theorem lemma_two {𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} (h𝒢 : IsProperMinorClosed 𝒢) :
    ∃ C : ℝ, 1 ≤ C ∧ LemmaTwo 𝒢 C := by
  obtain ⟨h, hh⟩ := h𝒢.exists_noMinor
  obtain ⟨C, hC, H⟩ := exists_hasSeparators.{0} h
  exact ⟨C, hC, fun m G hG T hT => H G (hh m G hG) T hT⟩

/-! ## The sweep -/

/-- The set `∂_i g` of the vertices `v ∈ W` with `g v ≤ i` that have a neighbour `u ∈ W` with
`g u ≥ i + 1`. -/
noncomputable def bdry {V : Type u} (G : SimpleGraph V) (W : Finset V) (g : V → ℕ) (i : ℕ) :
    Finset V :=
  W.filter fun v => g v ≤ i ∧ ∃ u ∈ W, G.Adj v u ∧ i + 1 ≤ g u

lemma mem_bdry {V : Type u} {G : SimpleGraph V} {W : Finset V} {g : V → ℕ} {i : ℕ} {v : V} :
    v ∈ bdry G W g i ↔ v ∈ W ∧ g v ≤ i ∧ ∃ u ∈ W, G.Adj v u ∧ i + 1 ≤ g u := mem_filter

/-- The function `λ` in the proof of Lemma 3.  It counts the separators of the block before a vertex:
there are `n` separators of order at most `s`, at most `d` vertices in the block, and at most `r`
vertices on each side together with the block. -/
structure Block {V : Type u} (G : SimpleGraph V) (U X : Finset V) (lam : V → ℕ) (n : ℕ)
    (s d r : ℝ) : Prop where
  sub : X ⊆ U
  le : ∀ v ∈ U \ X, lam v ≤ n
  step : ∀ u ∈ U \ X, ∀ v ∈ U \ X, G.Adj u v → lam u ≤ lam v + 1
  sep : ∀ i < n, ((bdry G (U \ X) lam i).card : ℝ) ≤ s
  mass : (((U \ X).filter fun v => 1 ≤ lam v ∧ lam v < n).card : ℝ) ≤ d
  left : (((U \ X).filter fun v => lam v < n).card : ℝ) ≤ r
  right : (((U \ X).filter fun v => 1 ≤ lam v).card : ℝ) ≤ r

/-- The function `g` in the conclusion of Lemma 3, for the graph `G[U]`: it has values in
`{1, …, N}`, changes by at most one along edges, its fibres have at most `d` vertices, and its
boundaries have at most `s` vertices. -/
structure Sweep {V : Type u} (G : SimpleGraph V) (U X : Finset V) (g : V → ℕ) (N : ℕ)
    (d s : ℝ) : Prop where
  sub : X ⊆ U
  range : ∀ v ∈ U \ X, 1 ≤ g v ∧ g v ≤ N
  step : ∀ u ∈ U \ X, ∀ v ∈ U \ X, G.Adj u v → g u ≤ g v + 1
  slab : ∀ i, (((U \ X).filter fun v => g v = i).card : ℝ) ≤ d
  bdry : ∀ i, 1 ≤ i → i < N → ((bdry G (U \ X) g i).card : ℝ) ≤ s

/-- The recursion of Lemma 3.  Each step uses a block with `2 ^ (t + 1)` separators. -/
theorem sweep {V : Type u} {G : SimpleGraph V} {s C K D : ℝ} (hs : 0 < s)
    (hK0 : 0 ≤ K) (hK : C + K * √(1 / s) ≤ K) (x cost : ℕ → ℝ) (hx0 : 0 ≤ x 0)
    (hx : ∀ t, cost t + 2 * x t ≤ x (t + 1))
    (HB : ∀ (t : ℕ) (U : Finset V), (U.card : ℝ) ≤ s ^ (t + 1) * D → ∃ X lam,
      Block G U X lam (2 * 2 ^ t) (C * √U.card) D (U.card / s) ∧ (X.card : ℝ) ≤ cost t) :
    ∀ (t : ℕ) (U : Finset V), (U.card : ℝ) ≤ s ^ t * D → ∃ X g,
      Sweep G U X g (2 ^ t) ((t + 1) * D) (K * √U.card) ∧ (X.card : ℝ) ≤ x t := by
  intro t
  induction t with
  | zero =>
    intro U hU
    refine ⟨∅, fun _ => 1, ⟨empty_subset _, by simp, by simp, fun i => ?_, fun i h1 h2 => ?_⟩,
      by simpa using hx0⟩
    · refine le_trans (b := (U.card : ℝ)) (by
        exact_mod_cast card_le_card ((filter_subset _ _).trans sdiff_subset)) (by simpa using hU)
    · rw [pow_zero] at h2; omega
  | succ t ih =>
    intro U hU
    obtain ⟨X₀, lam, hB, hX₀⟩ := HB t U hU
    have hN : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    set N := 2 ^ t with hNdef
    let A := (U \ X₀).filter fun v => lam v < 2 * N
    let B := (U \ X₀).filter fun v => 1 ≤ lam v
    have hr : (U.card : ℝ) / s ≤ s ^ t * D := by
      rw [div_le_iff₀ hs]; refine hU.trans (le_of_eq ?_); ring
    obtain ⟨XA, gA, hA, hXA⟩ := ih A (hB.left.trans hr)
    obtain ⟨XB, gB, hB', hXB⟩ := ih B (hB.right.trans hr)
    have hAU : A ⊆ U := (filter_subset _ _).trans sdiff_subset
    have hBU : B ⊆ U := (filter_subset _ _).trans sdiff_subset
    let X := X₀ ∪ XA ∪ XB
    let g : V → ℕ := fun v => if lam v ≤ N then max (gA v) (lam v) else N + min (gB v) (lam v - N)
    have hW : ∀ v ∈ U \ X, v ∈ U \ X₀ := fun v hv => by
      simp only [X, mem_sdiff, mem_union] at hv ⊢; tauto
    have hWA : ∀ v ∈ U \ X, lam v ≤ N → v ∈ A \ XA := fun v hv hl => by
      refine mem_sdiff.2 ⟨mem_filter.2 ⟨hW v hv, by omega⟩, fun h => ?_⟩
      simp only [X, mem_sdiff, mem_union] at hv; tauto
    have hWB : ∀ v ∈ U \ X, ¬ lam v ≤ N → v ∈ B \ XB := fun v hv hl => by
      refine mem_sdiff.2 ⟨mem_filter.2 ⟨hW v hv, by omega⟩, fun h => ?_⟩
      simp only [X, mem_sdiff, mem_union] at hv; tauto
    have hgl : ∀ v, lam v ≤ N → g v = max (gA v) (lam v) := fun v hv => ite_eq_left hv
    have hgr : ∀ v, ¬ lam v ≤ N → g v = N + min (gB v) (lam v - N) := fun v hv => ite_eq_right hv
    have hrange : ∀ v ∈ U \ X, 1 ≤ g v ∧ g v ≤ 2 * N ∧ (lam v ≤ N ↔ g v ≤ N) := by
      intro v hv
      by_cases hl : lam v ≤ N
      · have h1 := hA.range v (hWA v hv hl)
        rw [hgl v hl]; omega
      · have h1 := hB'.range v (hWB v hv hl)
        rw [hgr v hl]; omega
    refine ⟨X, g, ⟨union_subset (union_subset hB.sub (hA.sub.trans hAU)) (hB'.sub.trans hBU),
      fun v hv => ?_, fun u hu v hv huv => ?_, fun i => ?_, fun i hi1 hi2 => ?_⟩, ?_⟩
    · have := hrange v hv
      rw [pow_succ]; omega
    · have h1 := hB.step u (hW u hu) v (hW v hv) huv
      have h2 := hB.step v (hW v hv) u (hW u hu) huv.symm
      have hu' := hrange u hu
      have hv' := hrange v hv
      by_cases hlu : lam u ≤ N <;> by_cases hlv : lam v ≤ N
      · have h3 := hA.step u (hWA u hu hlu) v (hWA v hv hlv) huv
        rw [hgl u hlu, hgl v hlv]; omega
      · omega
      · have h3 := hgr u hlu
        have h4 := hgl v hlv
        omega
      · have h3 := hB'.step u (hWB u hu hlu) v (hWB v hv hlv) huv
        rw [hgr u hlu, hgr v hlv]; omega
    · -- the fibres
      have key : ∃ (F : Finset V), (F.card : ℝ) ≤ (t + 1) * D ∧ (U \ X).filter (fun v => g v = i) ⊆
          F ∪ (U \ X₀).filter fun v => 1 ≤ lam v ∧ lam v < 2 * N := by
        by_cases hiN : i ≤ N
        · refine ⟨_, hA.slab i, fun v hv => ?_⟩
          obtain ⟨hv, hgi⟩ := mem_filter.1 hv
          have h1 := hrange v hv
          have hl : lam v ≤ N := by omega
          have h2 := hgl v hl
          by_cases h3 : gA v = i
          · exact mem_union_left _ (mem_filter.2 ⟨hWA v hv hl, h3⟩)
          · exact mem_union_right _ (mem_filter.2 ⟨hW v hv, by omega, by omega⟩)
        · refine ⟨_, hB'.slab (i - N), fun v hv => ?_⟩
          obtain ⟨hv, hgi⟩ := mem_filter.1 hv
          have h1 := hrange v hv
          have hl : ¬ lam v ≤ N := by omega
          have h2 := hgr v hl
          have h4 := hB'.range v (hWB v hv hl)
          by_cases h3 : gB v = i - N
          · exact mem_union_left _ (mem_filter.2 ⟨hWB v hv hl, h3⟩)
          · exact mem_union_right _ (mem_filter.2 ⟨hW v hv, by omega, by omega⟩)
      obtain ⟨F, hF, hsub⟩ := key
      have h1 : (((U \ X).filter fun v => g v = i).card : ℝ) ≤
          F.card + ((U \ X₀).filter fun v => 1 ≤ lam v ∧ lam v < 2 * N).card := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      have h2 := hB.mass
      push_cast
      linarith
    · -- the boundaries
      have hsq : ∀ E : Finset V, (E.card : ℝ) ≤ U.card / s →
          K * √E.card ≤ K * √(1 / s) * √U.card := by
        intro E hE
        rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hE.trans (le_of_eq ?_))) hK0
        ring
      have key : ∃ (F : Finset V), (F.card : ℝ) ≤ K * √(1 / s) * √U.card ∧
          bdry G (U \ X) g i ⊆ F ∪ bdry G (U \ X₀) lam i := by
        rcases lt_trichotomy i N with hiN | rfl | hiN
        · refine ⟨_, (hA.bdry i hi1 hiN).trans (hsq A hB.left), fun v hv => ?_⟩
          obtain ⟨hv, hgv, u, hu, huv, hgu⟩ := mem_bdry.1 hv
          have h1 := hrange v hv
          have hlv : lam v ≤ N := by omega
          have h2 := hgl v hlv
          have h3 := hB.step u (hW u hu) v (hW v hv) huv.symm
          have hlu : lam u ≤ N := by omega
          have h4 := hgl u hlu
          by_cases h5 : i + 1 ≤ gA u
          · exact mem_union_left _ (mem_bdry.2 ⟨hWA v hv hlv, by omega, u, hWA u hu hlu, huv, h5⟩)
          · exact mem_union_right _ (mem_bdry.2 ⟨hW v hv, by omega, u, hW u hu, huv, by omega⟩)
        · refine ⟨∅, by rw [card_empty, Nat.cast_zero]; positivity, fun v hv => ?_⟩
          obtain ⟨hv, hgv, u, hu, huv, hgu⟩ := mem_bdry.1 hv
          have h1 := hrange v hv
          have h2 := hrange u hu
          exact mem_union_right _ (mem_bdry.2 ⟨hW v hv, by omega, u, hW u hu, huv, by omega⟩)
        · rw [pow_succ] at hi2
          refine ⟨_, (hB'.bdry (i - N) (by omega) (by omega)).trans (hsq B hB.right), fun v hv => ?_⟩
          obtain ⟨hv, hgv, u, hu, huv, hgu⟩ := mem_bdry.1 hv
          have h1 := hrange u hu
          have hlu : ¬ lam u ≤ N := by omega
          have h2 := hgr u hlu
          have h3 := hB.step u (hW u hu) v (hW v hv) huv.symm
          have hlv : ¬ lam v ≤ N := by omega
          have h4 := hgr v hlv
          by_cases h5 : gB v ≤ i - N
          · exact mem_union_left _ (mem_bdry.2
              ⟨hWB v hv hlv, h5, u, hWB u hu hlu, huv, by omega⟩)
          · exact mem_union_right _ (mem_bdry.2 ⟨hW v hv, by omega, u, hW u hu, huv, by omega⟩)
      obtain ⟨F, hF, hsub⟩ := key
      have h1 : ((bdry G (U \ X) g i).card : ℝ) ≤ F.card + (bdry G (U \ X₀) lam i).card := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      have h2 := hB.sep i (by rw [pow_succ] at hi2; omega)
      have h3 := mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg (U.card : ℝ))
      linarith
    · have h1 : (X.card : ℝ) ≤ X₀.card + XA.card + XB.card := by
        exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      linarith [hx t]

/-- The function `λ` for the block of `n` consecutive separators after the first `k` separators. -/
lemma block_of_ordered {V : Type u} {G : SimpleGraph V} {U X : Finset V} {T : ℕ} {pos : V → ℕ}
    (hX : X ⊆ U) (h : Ordered G (↑(U \ X) : Set V) T pos) {k n : ℕ} (hn : 1 ≤ n) (hkn : k + n ≤ T)
    {s d r : ℝ} (hs : ∀ j < T, (((U \ X).filter fun v => pos v = 2 * j + 1).card : ℝ) ≤ s)
    (hd : (((U \ X).filter fun v => 2 * k + 1 ≤ pos v ∧ pos v < 2 * (k + n)).card : ℝ) ≤ d)
    (h0 : (((U \ X).filter fun v => pos v ≠ 0).card : ℝ) ≤ r)
    (hT : (((U \ X).filter fun v => pos v ≠ 2 * T).card : ℝ) ≤ r) :
    Block G U X (fun v => min (pos v / 2 - k) n) n s d r where
  sub := hX
  le v _ := min_le_right _ _
  step u hu v hv huv := by
    by_contra! hlt
    have hu' := h.le u (mem_coe.2 hu)
    have h1 : max (pos v / 2 + 1) k < T := by omega
    have h2 : pos v < 2 * max (pos v / 2 + 1) k + 1 := by omega
    have h3 : 2 * max (pos v / 2 + 1) k + 1 < pos u := by omega
    exact h.sep _ h1 v (mem_coe.2 hv) u (mem_coe.2 hu) h2 h3 huv.symm
  sep i hi := by
    refine le_trans ?_ (hs (k + i) (by omega))
    refine Nat.cast_le.2 (card_le_card fun v hv => ?_)
    obtain ⟨hv, h1, u, hu, huv, h2⟩ := mem_bdry.1 hv
    refine mem_filter.2 ⟨hv, ?_⟩
    by_contra hne
    exact h.sep (k + i) (by omega) v (mem_coe.2 hv) u (mem_coe.2 hu) (by omega) (by omega) huv
  mass := by
    refine le_trans (Nat.cast_le.2 (card_le_card fun v hv => ?_)) hd
    obtain ⟨hv, h1, h2⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨hv, by omega, by omega⟩
  left := by
    refine le_trans (Nat.cast_le.2 (card_le_card fun v hv => ?_)) hT
    obtain ⟨hv, h1⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨hv, by omega⟩
  right := by
    refine le_trans (Nat.cast_le.2 (card_le_card fun v hv => ?_)) h0
    obtain ⟨hv, h1⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨hv, by omega⟩

/-- Lemma 2 for an induced subgraph, transferred to subsets of the whole vertex set. -/
lemma HasSeparators.induced {V : Type u} {U : Finset V} {G : SimpleGraph V} {C : ℝ} {T : ℕ}
    (e : Fin U.card ≃ U) (hG : HasSeparators (G.comap fun i => (e i : V)) C T) :
    ∃ (X : Finset V) (pos : V → ℕ), X ⊆ U ∧ (X.card : ℝ) ≤ C * T ^ 2 ∧
      Ordered G (↑(U \ X) : Set V) T pos ∧
      (∀ j < T, (((U \ X).filter fun v => pos v = 2 * j + 1).card : ℝ) ≤ C * √U.card) ∧
      (((U \ X).filter fun v => pos v ≠ 0).card : ℝ) ≤ 7 / 8 * U.card ∧
      (((U \ X).filter fun v => pos v ≠ 2 * T).card : ℝ) ≤ 7 / 8 * U.card := by
  let f : Fin U.card → V := fun i => (e i : V)
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hfU : ∀ i, f i ∈ U := fun i => (e i).2
  have hinv : ∀ v ∈ U, ∃ i, f i = v := fun v hv => ⟨e.symm ⟨v, hv⟩, by simp [f]⟩
  obtain ⟨X, pos, h1, h2, h3, h4, h5⟩ := hG
  rw [Fintype.card_fin] at h2 h3 h4
  let pos' : V → ℕ := fun v => if hv : v ∈ U then pos (e.symm ⟨v, hv⟩) else 0
  have hpos : ∀ i, pos' (f i) = pos i := fun i => by
    simp only [pos', hfU i, dite_true]
    congr 1
    exact e.symm_apply_apply i
  have hmem : ∀ i, f i ∈ U \ X.image f ↔ i ∉ X := fun i => by
    rw [mem_sdiff, mem_image]
    refine ⟨fun h hi => h.2 ⟨i, hi, rfl⟩, fun h => ⟨hfU i, ?_⟩⟩
    rintro ⟨j, hj, hji⟩
    exact h (hf hji ▸ hj)
  have hcard : ∀ (q : ℕ → Prop) [DecidablePred q], ((U \ X.image f).filter fun v => q (pos' v)).card =
      (univ.filter fun i => i ∉ X ∧ q (pos i)).card := by
    intro q _
    rw [← card_image_of_injective _ hf]
    congr 1
    ext v
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hv, hq⟩
      obtain ⟨i, rfl⟩ := hinv v (mem_sdiff.1 hv).1
      exact ⟨i, ⟨(hmem i).1 hv, by rwa [← hpos]⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hq⟩, rfl⟩
      exact ⟨(hmem i).2 hi, by rwa [hpos]⟩
  refine ⟨X.image f, pos', image_subset_iff.2 fun i _ => hfU i, ?_, ⟨?_, ?_⟩, fun j hj => ?_, ?_, ?_⟩
  · rwa [card_image_of_injective _ hf]
  · intro v hv
    obtain ⟨i, rfl⟩ := hinv v (mem_sdiff.1 hv).1
    rw [hpos]
    exact h5.le i ((hmem i).1 hv)
  · intro j hj u hu v hv
    obtain ⟨i, rfl⟩ := hinv u (mem_sdiff.1 hu).1
    obtain ⟨i', rfl⟩ := hinv v (mem_sdiff.1 hv).1
    rw [hpos, hpos]
    exact h5.sep j hj i ((hmem i).1 hu) i' ((hmem i').1 hv)
  · exact (Nat.cast_le.2 (hcard fun x => x = 2 * j + 1).le).trans (by convert h2 j hj)
  · exact (Nat.cast_le.2 (hcard fun x => x ≠ 0).le).trans (by convert h3)
  · exact (Nat.cast_le.2 (hcard fun x => x ≠ 2 * T).le).trans (by convert h4)

/-- The conclusion of Lemma 3 for the graph `G`: `X` has at most `x` vertices, `g` has values in
`{1, …, N}` outside `X` and changes by at most one along edges, its fibres have at most `d` vertices,
and the sets `∂_i g` have at most `s` vertices. -/
def HasSweep {V : Type u} [Fintype V] (G : SimpleGraph V) (x : ℝ) (N : ℕ) (d s : ℝ) : Prop :=
  ∃ (X : Finset V) (g : V → ℕ), (X.card : ℝ) ≤ x ∧ (∀ v ∉ X, 1 ≤ g v ∧ g v ≤ N) ∧
    (∀ u ∉ X, ∀ v ∉ X, G.Adj u v → g u ≤ g v + 1) ∧
    (∀ i, ((univ.filter fun v => v ∉ X ∧ g v = i).card : ℝ) ≤ d) ∧
    ∀ i, 1 ≤ i → i < N →
      ((univ.filter fun v => v ∉ X ∧ g v ≤ i ∧ ∃ u ∉ X, G.Adj v u ∧ i + 1 ≤ g u).card : ℝ) ≤ s

lemma hasSweep_of_separators {V : Type u} [Fintype V] {G : SimpleGraph V} {C : ℝ} (hC1 : 1 ≤ C)
    (hC : ∀ (U : Finset V) (T : ℕ), 1 ≤ T →
      ∃ (X : Finset V) (pos : V → ℕ), X ⊆ U ∧ (X.card : ℝ) ≤ C * T ^ 2 ∧
        Ordered G (↑(U \ X) : Set V) T pos ∧
        (∀ j < T, (((U \ X).filter fun v => pos v = 2 * j + 1).card : ℝ) ≤ C * √U.card) ∧
        (((U \ X).filter fun v => pos v ≠ 0).card : ℝ) ≤ 7 / 8 * U.card ∧
        (((U \ X).filter fun v => pos v ≠ 2 * T).card : ℝ) ≤ 7 / 8 * U.card)
    (t : ℕ) {D : ℝ} (hD : 1 ≤ D) (hm : (Fintype.card V : ℝ) ≤ (8 / 7) ^ t * D) :
    HasSweep G (2 * C * 16 ^ t) (2 ^ t) ((t + 1) * D) (16 * C * √(Fintype.card V)) := by
  have hsqrt : √(1 / (8 / 7 : ℝ)) ≤ 15 / 16 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  obtain ⟨X, g, h, hX⟩ := sweep (G := G) (s := 8 / 7) (C := C) (K := 16 * C) (D := D) (by norm_num)
    (by linarith) (by nlinarith) (fun t => 2 * C * 16 ^ t) (fun t => C * 16 ^ (t + 1))
    (by linarith) (fun t => by
      have : 0 ≤ C * 16 ^ t := by positivity
      rw [pow_succ]; linarith) (fun t U hU => by
      let Q := ⌈(8 / 7 : ℝ) ^ (t + 1)⌉₊
      have hQ1 : 1 ≤ Q := Nat.ceil_pos.2 (by positivity)
      have hQ2 : Q ≤ 2 ^ (t + 1) := by
        refine Nat.ceil_le.2 ?_
        push_cast
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      set n := 2 * 2 ^ t with hn
      have hn1 : 1 ≤ n := by have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; omega
      obtain ⟨X, pos, hXU, hX, hord, hsep, h0, hT⟩ := hC U (Q * n)
        (Nat.mul_pos hQ1 hn1)
      -- the lightest block
      obtain ⟨q, hq, hqU⟩ : ∃ q ∈ range Q, (((U \ X).filter fun v =>
          2 * (q * n) + 1 ≤ pos v ∧ pos v < 2 * (q * n + n)).card : ℝ) ≤ U.card / Q := by
        refine exists_le_of_sum_le (nonempty_range_iff.2 (by omega)) ?_
        rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
        rw [← Nat.cast_sum, ← card_biUnion]
        · exact_mod_cast card_le_card (biUnion_subset.2 fun q _ =>
            (filter_subset _ _).trans sdiff_subset)
        · intro q _ q' _ hne
          rw [Function.onFun, disjoint_left]
          intro v hv hv'
          obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
          obtain ⟨-, h3, h4⟩ := mem_filter.1 hv'
          rcases lt_or_gt_of_ne hne with h | h
          · have := Nat.mul_le_mul_right n h
            rw [Nat.succ_mul] at this; omega
          · have := Nat.mul_le_mul_right n h
            rw [Nat.succ_mul] at this; omega
      rw [mem_range] at hq
      have hkn : q * n + n ≤ Q * n := by
        have := Nat.mul_le_mul_right n hq
        rwa [Nat.succ_mul] at this
      refine ⟨X, _, block_of_ordered hXU hord hn1 hkn hsep (hqU.trans ?_)
        (h0.trans_eq (by ring)) (hT.trans_eq (by ring)), hX.trans ?_⟩
      · rw [div_le_iff₀ (by positivity)]
        refine hU.trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by linarith)
      · refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have h1 : ((Q * n : ℕ) : ℝ) ≤ 4 ^ (t + 1) := by
          have : Q * n ≤ 2 ^ (t + 1) * 2 ^ (t + 1) := by
            rw [hn, ← pow_succ']; exact Nat.mul_le_mul_right _ hQ2
          rw [← mul_pow] at this
          exact_mod_cast this
        calc ((Q * n : ℕ) : ℝ) ^ 2 ≤ (4 ^ (t + 1)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
          _ = 16 ^ (t + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num)
    t univ (by simpa using hm)
  have hmem : ∀ v, v ∈ univ \ X ↔ v ∉ X := by simp
  refine ⟨X, g, hX, fun v hv => h.range v ((hmem v).2 hv),
    fun u hu v hv => h.step u ((hmem u).2 hu) v ((hmem v).2 hv), fun i => ?_, fun i h1 h2 => ?_⟩
  · have h1 : (univ.filter fun v => v ∉ X ∧ g v = i) = (univ \ X).filter fun v => g v = i := by
      ext; simp
    rw [h1]; exact h.slab i
  · have h3 := h.bdry i h1 h2
    have h4 : bdry G (univ \ X) g i =
        univ.filter fun v => v ∉ X ∧ g v ≤ i ∧ ∃ u ∉ X, G.Adj v u ∧ i + 1 ≤ g u := by
      ext; simp [mem_bdry]
    rw [h4, card_univ] at h3
    exact h3

/-- **Lemma 3.**  `C` is a constant as in Lemma 2. -/
theorem lemma_three {𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} (h𝒢 : IsProperMinorClosed 𝒢) {C : ℝ}
    (hC1 : 1 ≤ C) (hC : LemmaTwo 𝒢 C) (t : ℕ) {D : ℝ} (hD : 1 ≤ D) {m : ℕ} (G : SimpleGraph (Fin m))
    (hG : 𝒢 m G) (hm : (m : ℝ) ≤ (8 / 7) ^ t * D) :
    HasSweep G (2 * C * 16 ^ t) (2 ^ t) ((t + 1) * D) (16 * C * √m) := by
  have := hasSweep_of_separators (G := G) hC1 (fun U T hT =>
    HasSeparators.induced U.equivFin.symm (hC _ _ (h𝒢.minor _ _ _ G hG
      (isMinor_of_injective _ (Subtype.val_injective.comp U.equivFin.symm.injective)
        fun _ _ h => h)) T hT)) t hD (by simpa using hm)
  rwa [Fintype.card_fin] at this

/-- Lemma 3 with better exponents.  The separators of one step lie in one block, so `T²` in the bound
for `X` becomes `T² / Q`, and each part has at most `3 / 5` of the vertices instead of `7 / 8`. -/
theorem exists_sweep (h : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), NoMinor h G → ∀ (t : ℕ) (D : ℝ), 0 ≤ D →
      ∀ U : Finset V, (U.card : ℝ) ≤ (5 / 3) ^ t * D → ∃ X g,
        Sweep G U X g (2 ^ t) ((t + 1) * D) (C * √U.card) ∧ (X.card : ℝ) ≤ C * (20 / 3) ^ t := by
  obtain ⟨C, hC, H⟩ := exists_ordered.{u} h
  refine ⟨5 * C, by linarith, fun G hG t D hD U hU => ?_⟩
  have hsqrt : √(1 / (5 / 3 : ℝ)) ≤ 4 / 5 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine sweep (G := G) (s := 5 / 3) (C := C) (K := 5 * C) (D := D) (by norm_num) (by linarith)
    (by nlinarith) (fun t => 5 * C * (20 / 3) ^ t) (fun t => 2 * C * (20 / 3) ^ (t + 1))
    (by simp; linarith) (fun t => by
      have : 0 ≤ C * (20 / 3) ^ t := by positivity
      rw [pow_succ]; linarith) (fun t U hU => ?_) t U hU
  let Q := ⌈(5 / 3 : ℝ) ^ (t + 1)⌉₊
  have hQ1 : 1 ≤ Q := Nat.ceil_pos.2 (by positivity)
  have hQ2 : (Q : ℝ) ≤ 2 * (5 / 3) ^ (t + 1) := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (5 / 3) ^ (t + 1))
    have h2 : (1 : ℝ) ≤ (5 / 3) ^ (t + 1) := one_le_pow₀ (by norm_num)
    linarith
  have hn1 : 1 ≤ 2 * 2 ^ t := by have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; omega
  obtain ⟨X, pos, hXU, hX, hord, hsep, hmass, h0, hT⟩ := H G hG U (2 * 2 ^ t) Q hn1 hQ1
  have h0' : (5 : ℝ) * ((U \ X).filter fun v => pos v ≠ 0).card ≤ 3 * U.card := by exact_mod_cast h0
  have hT' : (5 : ℝ) * ((U \ X).filter fun v => pos v ≠ 2 * (2 * 2 ^ t)).card ≤ 3 * U.card := by
    exact_mod_cast hT
  refine ⟨X, _, block_of_ordered (k := 0) hXU hord hn1 (by omega) hsep ?_ (by linarith)
    (by linarith), hX.trans ?_⟩
  · have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ1
    have h1 : (Q : ℝ) * ((U \ X).filter fun v => 1 ≤ pos v ∧ pos v < 2 * (2 * 2 ^ t)).card ≤
        U.card := by exact_mod_cast hmass
    have h2 : (5 / 3 : ℝ) ^ (t + 1) * D ≤ Q * D := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hD
    simp only [mul_zero, zero_add]
    exact le_of_mul_le_mul_left (h1.trans (hU.trans h2)) hQ0
  · have h1 : ((2 * 2 ^ t : ℕ) : ℝ) ^ 2 = 4 ^ (t + 1) := by
      rw [← pow_succ']; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h1]
    calc C * 4 ^ (t + 1) * (Q : ℝ) ≤ C * 4 ^ (t + 1) * (2 * (5 / 3) ^ (t + 1)) :=
          mul_le_mul_of_nonneg_left hQ2 (by positivity)
      _ = 2 * C * (4 * (5 / 3)) ^ (t + 1) := by rw [mul_pow]; ring
      _ = _ := by norm_num

end PathwidthFourBlowups
