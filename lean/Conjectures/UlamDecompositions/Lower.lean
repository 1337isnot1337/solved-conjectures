/-
The lower bounds: a spanning star against disjoint triangles, and the triple formed by
a spanning star, a cycle and a graph with many odd components.
-/
import Conjectures.UlamDecompositions.Shapes
import Mathlib.Algebra.BigOperators.Intervals

namespace UlamDecompositions

open Finset

variable {n : ℕ}

/-- A family of loopless edge sets with `m` edges each splits into `m` single edges. -/
theorem nonempty_commonPieceCounts {F : Set (SimpleGraph (Fin n))} {m : ℕ}
    (hF : F.Nonempty) (h : F ⊆ graphsWithEdges n m) : (commonPieceCounts F).Nonempty := by
  classical
  refine ⟨m, mem_commonPieceCounts.2 ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun G hG => ?_⟩
    have : edges G = ∅ := card_eq_zero.1 ((card_edges G).trans (h hG))
    exact ⟨fun i => i.elim0, by simp [this], fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨G₀, hG₀⟩ := hF
  have hcard : ∀ G ∈ F, (edges G).card = m := fun G hG => (card_edges G).trans (h hG)
  obtain ⟨e₀, he₀⟩ := card_pos.1 ((hcard G₀ hG₀).symm ▸ hm)
  have single : ∀ G : SimpleGraph (Fin n), ∀ e ∈ edges G, IsSingle {e} := by
    intro G e he
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, b, (G.ne_of_adj (mem_edges.1 he)), rfl⟩
  refine ⟨fun _ => {e₀}, fun _ => singleton_nonempty _,
    fun _ e he => mem_singleton.1 he ▸ loopless G₀ _ he₀, fun G hG => ?_⟩
  let f := (edges G).equivFinOfCardEq (hcard G hG)
  refine ⟨fun i => {(f.symm i : Sym2 (Fin n))}, ?_, fun i j hij => ?_, fun i => ?_⟩
  · ext e
    simp only [mem_biUnion, mem_univ, true_and, mem_singleton]
    refine ⟨fun ⟨i, hi⟩ => hi ▸ (f.symm i).2, fun he => ⟨f ⟨e, he⟩, by simp⟩⟩
  · show Disjoint ({(f.symm i : Sym2 (Fin n))} : Finset _) {(f.symm j : Sym2 (Fin n))}
    rw [disjoint_singleton]
    exact fun hc => hij (f.symm.injective (Subtype.ext hc))
  · exact (single G _ (f.symm i).2).iso (single G₀ _ he₀)

theorem exists_isLeast {F : Set (SimpleGraph (Fin n))} (h : (commonPieceCounts F).Nonempty) :
    ∃ s, IsLeast (commonPieceCounts F) s :=
  ⟨_, Nat.sInf_mem h, fun _ hr => Nat.sInf_le hr⟩

/-! ### The spanning star -/

/-- The star at `v` with all `n − 1` edges. -/
def star (v : Fin n) : Finset (Sym2 (Fin n)) := (univ.erase v).image fun w => s(v, w)

theorem mem_star {v : Fin n} {e : Sym2 (Fin n)} : e ∈ star v ↔ v ∈ e ∧ ¬ e.IsDiag := by
  simp only [star, mem_image, mem_erase, mem_univ, and_true]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨Sym2.mem_mk_left _ _, fun h => hw (Sym2.mk_isDiag_iff.1 h).symm⟩
  · rintro ⟨hv, hd⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
    exact ⟨w, fun h => hd (Sym2.mk_isDiag_iff.2 h.symm), rfl⟩

theorem card_star (v : Fin n) : (star v).card = n - 1 := by
  rw [star, card_image_of_injective, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  exact fun a b h => Sym2.congr_right.1 h

theorem star_loopless (v : Fin n) : ∀ e ∈ star v, ¬ e.IsDiag := fun _ h => (mem_star.1 h).2

/-- A part that fits inside a star, placed anywhere, is again a star. -/
theorem exists_center {A B : Finset (Sym2 (Fin n))} {v : Fin n} (hA : A ⊆ star v)
    (h : Iso B A) : ∃ c : Fin n, ∀ e ∈ B, c ∈ e := by
  obtain ⟨σ, rfl⟩ := h
  refine ⟨σ v, fun e he => ?_⟩
  obtain ⟨d, hd, rfl⟩ := mem_image.1 he
  exact Sym2.mem_map.2 ⟨v, (mem_star.1 (hA hd)).1, rfl⟩

theorem Iso.symm {A B : Finset (Sym2 (Fin n))} (h : Iso A B) : Iso B A := by
  obtain ⟨σ, rfl⟩ := h
  refine ⟨σ.symm, ?_⟩
  rw [image_image]
  convert (image_id (s := B)).symm using 2
  funext e
  simp [Sym2.map_map]

theorem Iso.trans {A B C : Finset (Sym2 (Fin n))} (h : Iso A B) (h' : Iso B C) : Iso A C := by
  obtain ⟨σ, rfl⟩ := h
  obtain ⟨τ, rfl⟩ := h'
  refine ⟨τ.trans σ, ?_⟩
  rw [image_image]
  refine image_congr fun e _ => ?_
  rw [Function.comp_apply, Sym2.map_map, Equiv.coe_trans]

/-- In a common decomposition of the star and `G`, every part of `G` is a star. -/
theorem parts_of_star {r : ℕ} {H : Fin r → Finset (Sym2 (Fin n))}
    {G : Finset (Sym2 (Fin n))} {v : Fin n} (hS : Decomp H (star v)) (hG : Decomp H G) :
    ∃ Q : Fin r → Finset (Sym2 (Fin n)), univ.biUnion Q = G ∧
      Pairwise (fun i j => Disjoint (Q i) (Q j)) ∧ (∀ i, (Q i).card = (H i).card) ∧
      ∀ i, ∃ c : Fin n, ∀ e ∈ Q i, c ∈ e := by
  obtain ⟨P, hPu, _, hPi⟩ := hS
  obtain ⟨Q, hQu, hQd, hQi⟩ := hG
  refine ⟨Q, hQu, hQd, fun i => (hQi i).card, fun i => ?_⟩
  exact exists_center (hPu ▸ subset_biUnion_of_mem P (mem_univ i))
    ((hQi i).trans (hPi i).symm)

/-! ### A star against disjoint triangles -/

/-- Edge number `k` of the graph made of consecutive triangles. -/
def triEdge (hn : 1 < n) (k : Fin (n - 1)) : Sym2 (Fin n) :=
  have := k.2
  if h0 : k.1 % 3 = 0 then s(⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩)
  else if h1 : k.1 % 3 = 1 then s(⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩)
  else s(⟨k.1 - 2, by omega⟩, ⟨k.1, by omega⟩)

/-- Disjoint triangles with `n − 1` edges in all, the last one possibly partial. -/
def triangles (hn : 1 < n) : Finset (Sym2 (Fin n)) := univ.image (triEdge hn)

theorem triEdge_injective (hn : 1 < n) : (triEdge hn).Injective := by
  intro a b h
  have ha := a.2
  have hb := b.2
  unfold triEdge at h
  split_ifs at h <;> simp only [Sym2.eq_iff, Fin.mk.injEq] at h <;> exact Fin.ext (by omega)

theorem card_triangles (hn : 1 < n) : (triangles hn).card = n - 1 := by
  rw [triangles, card_image_of_injective _ (triEdge_injective hn), card_univ, Fintype.card_fin]

theorem triangles_loopless (hn : 1 < n) : ∀ e ∈ triangles hn, ¬ e.IsDiag := by
  intro e he
  obtain ⟨k, _, rfl⟩ := mem_image.1 he
  have := k.2
  unfold triEdge
  split_ifs <;> rw [Sym2.mk_isDiag_iff, Fin.mk.injEq] <;> omega

/-- A set of vertices meeting every edge of the triangles has `⌊(2n − 1) / 3⌋` elements. -/
theorem le_card_of_cover (hn : 1 < n) (C : Finset (Fin n))
    (hC : ∀ e ∈ triangles hn, ∃ c ∈ C, c ∈ e) : (2 * n - 1) / 3 ≤ C.card := by
  classical
  -- a vertex of `C` on each edge
  have key : ∀ k, (hk : k < n - 1) → ∃ c ∈ C, c ∈ triEdge hn ⟨k, hk⟩ :=
    fun k hk => hC _ (mem_image_of_mem _ (mem_univ _))
  set D : Finset ℕ := C.image Fin.val with hD
  have hDc : D.card = C.card := card_image_of_injective _ Fin.val_injective
  have hmem : ∀ k, k < n - 1 → (k % 3 ≠ 2 → k ∈ D ∨ k + 1 ∈ D) ∧
      (k % 3 = 2 → k - 2 ∈ D ∨ k ∈ D) := by
    intro k hk
    obtain ⟨c, hc, he⟩ := key k hk
    have hcD : c.1 ∈ D := mem_image_of_mem _ hc
    unfold triEdge at he
    split_ifs at he with h0 h1
    · refine ⟨fun _ => ?_, fun h => by have : k % 3 = 0 := h0; omega⟩
      rcases Sym2.mem_iff.1 he with rfl | rfl
      exacts [Or.inl hcD, Or.inr hcD]
    · refine ⟨fun _ => ?_, fun h => by have : k % 3 = 1 := h1; omega⟩
      rcases Sym2.mem_iff.1 he with rfl | rfl
      exacts [Or.inl hcD, Or.inr hcD]
    · refine ⟨fun h => ?_, fun _ => ?_⟩
      · have a : ¬ k % 3 = 0 := h0
        have b : ¬ k % 3 = 1 := h1
        omega
      rcases Sym2.mem_iff.1 he with rfl | rfl
      exacts [Or.inl hcD, Or.inr hcD]
  -- count block by block
  have block : ∀ q, 3 * q ≤ n →
      (2 * min (3 * q) (n - 1) + 1) / 3 ≤ (D.filter (· < 3 * q)).card := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro hq
      have ih := ih (by omega)
      have split : (D.filter (· < 3 * (q + 1))).card =
          (D.filter (· < 3 * q)).card + (D.filter fun x => 3 * q ≤ x ∧ x < 3 * q + 3).card := by
        rw [← card_union_of_disjoint]
        · congr 1
          ext x
          simp only [mem_union, mem_filter]
          constructor
          · rintro ⟨h, hx⟩
            by_cases h' : x < 3 * q
            · exact Or.inl ⟨h, h'⟩
            · exact Or.inr ⟨h, by omega, by omega⟩
          · rintro (⟨h, hx⟩ | ⟨h, _, hx⟩) <;> exact ⟨h, by omega⟩
        · rw [disjoint_filter]
          omega
      have one : ∀ x, x ∈ D → 3 * q ≤ x → x < 3 * q + 3 →
          1 ≤ (D.filter fun x => 3 * q ≤ x ∧ x < 3 * q + 3).card :=
        fun x hx h1 h2 => card_pos.2 ⟨x, mem_filter.2 ⟨hx, h1, h2⟩⟩
      have two : ∀ x y, x ∈ D → y ∈ D → x ≠ y → 3 * q ≤ x → x < 3 * q + 3 → 3 * q ≤ y →
          y < 3 * q + 3 → 2 ≤ (D.filter fun x => 3 * q ≤ x ∧ x < 3 * q + 3).card :=
        fun x y hx hy hxy h1 h2 h3 h4 =>
          one_lt_card.2 ⟨x, mem_filter.2 ⟨hx, h1, h2⟩, y, mem_filter.2 ⟨hy, h3, h4⟩, hxy⟩
      rw [split]
      rcases (by omega : n - 1 ≤ 3 * q ∨ n - 1 = 3 * q + 1 ∨ n - 1 = 3 * q + 2 ∨
          3 * q + 3 ≤ n - 1) with h | h | h | h
      · omega
      · have h1 := (hmem (3 * q) (by omega)).1 (by omega)
        have : 1 ≤ (D.filter fun x => 3 * q ≤ x ∧ x < 3 * q + 3).card := by
          rcases h1 with h1 | h1 <;> exact one _ h1 (by omega) (by omega)
        omega
      · have h1 := (hmem (3 * q) (by omega)).1 (by omega)
        have : 1 ≤ (D.filter fun x => 3 * q ≤ x ∧ x < 3 * q + 3).card := by
          rcases h1 with h1 | h1 <;> exact one _ h1 (by omega) (by omega)
        omega
      · have h1 := (hmem (3 * q) (by omega)).1 (by omega)
        have h2 := (hmem (3 * q + 1) (by omega)).1 (by omega)
        have h3 := (hmem (3 * q + 2) (by omega)).2 (by omega)
        rw [show 3 * q + 2 - 2 = 3 * q by omega] at h3
        rw [show 3 * q + 1 + 1 = 3 * q + 2 by omega] at h2
        have : 2 ≤ (D.filter fun x => 3 * q ≤ x ∧ x < 3 * q + 3).card := by
          by_cases a : 3 * q ∈ D
          · rcases h2 with h2 | h2 <;>
              exact two _ _ a h2 (by omega) (by omega) (by omega) (by omega) (by omega)
          · have b := h1.resolve_left a
            have c := h3.resolve_left a
            exact two _ _ b c (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
  have hq := block (n / 3) (by omega)
  have hle : (D.filter (· < 3 * (n / 3))).card ≤ D.card := card_filter_le _ _
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
  · omega
  · omega
  · -- the last part is a single edge
    have h1 := (hmem (n - 2) (by omega)).1 (by omega)
    have : (D.filter (· < 3 * (n / 3))).card < D.card := by
      apply card_lt_card
      rw [filter_ssubset]
      rcases h1 with h1 | h1
      · exact ⟨_, h1, by omega⟩
      · exact ⟨_, h1, by omega⟩
    omega

theorem pair_lower_bound {r : ℕ} {H : Fin r → Finset (Sym2 (Fin n))} (hn : 1 < n) {v : Fin n}
    (hS : Decomp H (star v)) (hT : Decomp H (triangles hn)) :
    (2 * n - 1) / 3 ≤ r := by
  obtain ⟨Q, hQu, _, hQc, hQs⟩ := parts_of_star hS hT
  choose c hc using hQs
  refine (le_card_of_cover hn (univ.image c) fun e he => ?_).trans ?_
  · rw [← hQu] at he
    obtain ⟨i, _, hi⟩ := mem_biUnion.1 he
    exact ⟨c i, mem_image_of_mem _ (mem_univ _), hc i e hi⟩
  · exact card_image_le.trans (by simp)

/-- Two graphs need `⌊(2n − 1) / 3⌋` parts. -/
theorem exists_pair_minimum (hn : 4 ≤ n) :
    ∃ s ∈ kGraphMinima n 2, (2 * n - 1) / 3 ≤ s := by
  have h1 : 1 < n := by omega
  let v : Fin n := ⟨0, by omega⟩
  let F : Set (SimpleGraph (Fin n)) := {graph (star v), graph (triangles h1)}
  have hsub : F ⊆ graphsWithEdges n (n - 1) := by
    rintro G (rfl | rfl)
    · exact (card_edges _).symm.trans (by rw [edges_graph (star_loopless v), card_star])
    · exact (card_edges _).symm.trans
        (by rw [edges_graph (triangles_loopless h1), card_triangles])
  have hne : graph (star v) ≠ graph (triangles h1) := by
    intro h
    have h' := congrArg edges h
    rw [edges_graph (star_loopless v), edges_graph (triangles_loopless h1)] at h'
    have : s(⟨1, by omega⟩, ⟨2, by omega⟩) ∈ triangles h1 :=
      mem_image.2 ⟨⟨1, by omega⟩, mem_univ _, by simp [triEdge]⟩
    rw [← h', mem_star, Sym2.mem_iff] at this
    simp [v, Fin.ext_iff] at this
  obtain ⟨s, hs⟩ := exists_isLeast (nonempty_commonPieceCounts (Set.insert_nonempty _ _) hsub)
  refine ⟨s, ⟨n - 1, F, hsub, ?_, hs⟩, ?_⟩
  · rw [Nat.card_coe_set_eq]
    exact Set.ncard_pair hne
  obtain ⟨H, _, _, hH⟩ := mem_commonPieceCounts.1 hs.1
  have a := hH _ (Set.mem_insert _ _)
  have b := hH _ (Set.mem_insert_of_mem _ rfl)
  rw [edges_graph (star_loopless v)] at a
  rw [edges_graph (triangles_loopless h1)] at b
  exact pair_lower_bound h1 a b

end UlamDecompositions
