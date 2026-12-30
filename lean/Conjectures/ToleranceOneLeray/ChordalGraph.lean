import Conjectures.ToleranceOneLeray.CollapseOne
import Conjectures.ToleranceOneLeray.CollapseTwo
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Chordal graphs

The facts (F1) and (F2) on chordal graphs, and the graph forms of the Lemma and of Theorem A. A
graph whose vertices are some of the points of `V` is given by a graph `G` on `V` and the set `S` of
its vertices.
-/

namespace ToleranceOneLeray

open Finset UnexpectedParametersAcyclic SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The graph induced by `G` on `S` is chordal: it has no induced cycle of length at least 4. -/
def IsChordalOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ n, 4 ≤ n → IsEmpty (cycleGraph n ↪g G.induce (S : Set V))

/-- The complex `Cl(G)` of the cliques of the graph induced by `G` on `S`. -/
def cliqueComplex (G : SimpleGraph V) (S : Finset V) : Set (Finset V) :=
  {F | F ⊆ S ∧ G.IsClique (F : Set V)}

omit [Fintype V] [DecidableEq V] in
theorem down_cliqueComplex (G : SimpleGraph V) (S : Finset V) : Down (cliqueComplex G S) :=
  fun _ hF _ hH => ⟨hH.trans hF.1, hF.2.subset (coe_subset.mpr hH)⟩

omit [Fintype V] [DecidableEq V] in
theorem empty_mem_cliqueComplex (G : SimpleGraph V) (S : Finset V) : ∅ ∈ cliqueComplex G S :=
  ⟨empty_subset _, by simp⟩

omit [Fintype V] [DecidableEq V] in
/-- Fact (F2), second part: induced subgraphs of chordal graphs are chordal. -/
theorem IsChordalOn.mono {S T : Finset V} (h : IsChordalOn G S) (hT : T ⊆ S) : IsChordalOn G T :=
  fun n hn => ⟨fun φ => (h n hn).false (φ.trans (induceHomOfLE G (coe_subset.mpr hT)))⟩

omit [Fintype V] [DecidableEq V] in
/-- A cycle without chords as an induced cycle graph. -/
theorem not_isChordalOn_of_cycle {S : Finset V} {n : ℕ} (hn : 4 ≤ n) (q : ℕ → V)
    (hqS : ∀ i < n, q i ∈ S) (hq : ∀ i j, i < j → j < n →
      q i ≠ q j ∧ (G.Adj (q i) (q j) ↔ j = i + 1 ∨ i = 0 ∧ j + 1 = n)) : ¬ IsChordalOn G S := by
  intro h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hlt : ∀ i j : Fin (m + 1), i < j →
      ((cycleGraph (m + 1)).Adj i j ↔ G.Adj (q i) (q j)) := fun i j hij => by
    have hij' : i.val < j.val := hij
    rw [cycleGraph_adj', (hq i j hij j.2).2, Fin.coe_sub_iff_lt.mpr hij, Fin.sub_val_of_le hij.le]
    have := j.2
    omega
  have hinj : ∀ i j : Fin (m + 1), q i = q j → i = j := fun i j h => by
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd h (hq i j h1 j.2).1
    · exact h1
    · exact absurd h.symm (hq j i h1 i.2).1
  refine (h _ hn).false ⟨⟨fun i => ⟨q i, hqS i i.2⟩, fun i j hij => hinj i j (Subtype.ext_iff.mp hij)⟩,
    fun {i j} => ?_⟩
  change G.Adj (q i) (q j) ↔ _
  rcases lt_trichotomy i j with h1 | rfl | h1
  · exact (hlt i j h1).symm
  · simp
  · rw [G.adj_comm, (cycleGraph (m + 1)).adj_comm]; exact (hlt j i h1).symm

omit [Fintype V] in
/-- The theorem of Dirac in a strong form: if `x` is a vertex of a chordal graph that is not
adjacent to some other vertex, then there is a simplicial vertex that is not adjacent to `x`. -/
theorem exists_simplicial_not_adj_of_isChordalOn (n : ℕ) : ∀ S : Finset V, #S = n →
    IsChordalOn G S → ∀ x ∈ S, ∀ y ∈ S, y ≠ x → ¬ G.Adj x y →
      ∃ w ∈ S, w ≠ x ∧ ¬ G.Adj x w ∧
        ∀ a ∈ S, ∀ b ∈ S, G.Adj w a → G.Adj w b → a ≠ b → G.Adj a b := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hSn hS x hx y hy hyx hxy
    -- the component `C` of `y` in the graph on the vertices that are not adjacent to `x`
    let S' := S.filter fun v => v ≠ x ∧ ¬ G.Adj x v
    have hyS' : y ∈ S' := mem_filter.mpr ⟨hy, hyx, hxy⟩
    let r : V → V → Prop := fun a b => G.Adj a b ∧ a ∈ S' ∧ b ∈ S'
    let C := S'.filter fun v => Relation.ReflTransGen r y v
    have hCS' : C ⊆ S' := filter_subset _ _
    have hCS : C ⊆ S := hCS'.trans (filter_subset _ _)
    have hyC : y ∈ C := mem_filter.mpr ⟨hyS', Relation.ReflTransGen.refl⟩
    have hCx : ∀ c ∈ C, c ≠ x ∧ ¬ G.Adj x c := fun c hc => (mem_filter.mp (hCS' hc)).2
    have hclosed : ∀ c ∈ C, ∀ b ∈ S', G.Adj c b → b ∈ C := fun c hc b hb hcb =>
      mem_filter.mpr ⟨hb, (mem_filter.mp hc).2.tail ⟨hcb, hCS' hc, hb⟩⟩
    have hxC : x ∉ C := fun h => (hCx x h).1 rfl
    let N := S.filter fun s => s ∉ C ∧ ∃ c ∈ C, G.Adj c s
    have hNx : ∀ s ∈ N, G.Adj x s := fun s hs => by
      obtain ⟨h1, h2, c, hc, h3⟩ := mem_filter.mp hs
      by_contra h4
      refine h2 (hclosed c hc s (mem_filter.mpr ⟨h1, fun e => ?_, h4⟩) h3)
      exact (hCx c hc).2 (e ▸ h3).symm
    -- paths in `C`
    have hpath : ∀ c ∈ C, ∀ c', Relation.ReflTransGen r c c' → ∃ (m : ℕ) (p : ℕ → V),
        p 0 = c ∧ p m = c' ∧ (∀ i < m, G.Adj (p i) (p (i + 1))) ∧ ∀ i ≤ m, p i ∈ C := by
      intro c hc c' h
      induction h with
      | refl => exact ⟨0, fun _ => c, rfl, rfl, fun i hi => absurd hi (by omega), fun _ _ => hc⟩
      | @tail b d _ hbd ih =>
        obtain ⟨m, p, h1, h2, h3, h4⟩ := ih
        have hd : d ∈ C := hclosed b (h2 ▸ h4 m le_rfl) d hbd.2.2 hbd.1
        refine ⟨m + 1, fun i => if i ≤ m then p i else d, by simp [h1], by simp, fun i hi => ?_,
          fun i _ => ?_⟩
        · dsimp only
          rw [ite_eq_left (show i ≤ m by omega)]
          by_cases h5 : i + 1 ≤ m
          · rw [ite_eq_left h5]; exact h3 i h5
          · obtain rfl : i = m := by omega
            rw [ite_eq_right h5, h2]; exact hbd.1
        · dsimp only
          split_ifs with h5
          exacts [h4 i h5, hd]
    have hrsymm : ∀ {a b}, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ h ih => exact ih.head ⟨h.1.symm, h.2.2, h.2.1⟩
    have hNclique : ∀ s ∈ N, ∀ t ∈ N, s ≠ t → G.Adj s t := by
      intro s hs t ht hst
      by_contra hadj
      obtain ⟨hsS, hsC, c, hc, hcs⟩ := mem_filter.mp hs
      obtain ⟨htS, htC, c', hc', hct⟩ := mem_filter.mp ht
      -- a shortest path from `s` to `t` with all inner points in `C`
      have hex : ∃ m, ∃ p : ℕ → V, p 0 = s ∧ p m = t ∧ (∀ i < m, G.Adj (p i) (p (i + 1))) ∧
          ∀ i, 0 < i → i < m → p i ∈ C := by
        obtain ⟨m, p, h1, h2, h3, h4⟩ := hpath c hc c'
          ((hrsymm (mem_filter.mp hc).2).trans (mem_filter.mp hc').2)
        refine ⟨m + 2, fun i => if i = 0 then s else if i ≤ m + 1 then p (i - 1) else t, by simp,
          by simp, fun i hi => ?_, fun i h5 h6 => ?_⟩
        · dsimp only
          rcases Nat.eq_zero_or_pos i with rfl | h5
          · simp [h1, hcs.symm]
          · rw [ite_eq_right (show i ≠ 0 by omega), ite_eq_left (show i ≤ m + 1 by omega),
              ite_eq_right (show i + 1 ≠ 0 by omega)]
            by_cases h6 : i + 1 ≤ m + 1
            · rw [ite_eq_left h6]
              have := h3 (i - 1) (by omega)
              rwa [Nat.sub_add_cancel h5] at this
            · obtain rfl : i = m + 1 := by omega
              rw [ite_eq_right h6, Nat.add_sub_cancel, h2]; exact hct
        · dsimp only
          rw [ite_eq_right (show i ≠ 0 by omega), ite_eq_left (show i ≤ m + 1 by omega)]
          exact h4 _ (by omega)
      let m := Nat.find hex
      obtain ⟨p, h1, h2, h3, h4⟩ := Nat.find_spec hex
      have hmin := fun j (hj : j < m) => Nat.find_min hex hj
      change p m = t at h2
      change ∀ i < m, G.Adj (p i) (p (i + 1)) at h3
      change ∀ i, 0 < i → i < m → p i ∈ C at h4
      -- a shorter path
      have hshort : ∀ i j, i + 1 < j → j ≤ m → ¬ G.Adj (p i) (p j) := by
        intro i j hij hj h5
        refine hmin (m - (j - i - 1)) (by omega)
          ⟨fun l => if l ≤ i then p l else p (l + (j - i - 1)), by simp [h1], ?_, fun l hl => ?_,
            fun l h6 h7 => ?_⟩
        · dsimp only
          rw [ite_eq_right (by omega), Nat.sub_add_cancel (by omega), h2]
        · dsimp only
          by_cases h6 : l + 1 ≤ i
          · rw [ite_eq_left h6, ite_eq_left (by omega)]; exact h3 l (by omega)
          · rw [ite_eq_right h6]
            by_cases h7 : l ≤ i
            · obtain rfl : l = i := by omega
              rw [ite_eq_left h7, show l + 1 + (j - l - 1) = j by omega]; exact h5
            · rw [ite_eq_right h7, show l + 1 + (j - i - 1) = l + (j - i - 1) + 1 by omega]
              exact h3 _ (by omega)
        · dsimp only
          split_ifs with h8
          exacts [h4 l h6 (by omega), h4 _ (by omega) (by omega)]
      have hne : ∀ i j, i < j → j ≤ m → p i ≠ p j := by
        intro i j hij hj h5
        by_cases h6 : j = m
        · subst h6
          rcases Nat.eq_zero_or_pos i with rfl | h6
          · exact hst (h1.symm.trans (h5.trans h2))
          · exact htC (h2 ▸ h5 ▸ h4 i h6 hij)
        · have h7 := h3 j (by omega)
          rw [← h5] at h7
          exact hshort i (j + 1) (by omega) (by omega) h7
      have hm : 2 ≤ m := by
        by_contra h5
        have h6 : m = 0 ∨ m = 1 := by omega
        rcases h6 with h6 | h6
        · rw [h6] at h2; exact hst (h1.symm.trans h2)
        · have h7 := h3 0 (by omega)
          rw [h6] at h2
          rw [h1, h2] at h7
          exact hadj h7
      refine not_isChordalOn_of_cycle (n := m + 2) (by omega) (fun i => if i ≤ m then p i else x)
        (fun i _ => ?_) (fun i j hij hj => ?_) hS
      · split_ifs with h5
        · rcases Nat.eq_zero_or_pos i with rfl | h6
          · rwa [h1]
          · rcases h5.lt_or_eq with h7 | rfl
            · exact hCS (h4 i h6 h7)
            · rwa [h2]
        · exact hx
      · rw [ite_eq_left (show i ≤ m by omega)]
        by_cases h5 : j ≤ m
        · rw [ite_eq_left h5]
          refine ⟨hne i j hij h5, fun h6 => ?_, fun h6 => ?_⟩
          · by_contra h7
            exact hshort i j (by omega) h5 h6
          · obtain rfl : j = i + 1 := by omega
            exact h3 i (by omega)
        · obtain rfl : j = m + 1 := by omega
          rw [ite_eq_right h5]
          rcases Nat.eq_zero_or_pos i with rfl | h6
          · rw [h1]
            exact ⟨(hNx s hs).ne', by simp [(hNx s hs).symm]⟩
          · rcases (show i ≤ m by omega).lt_or_eq with h7 | rfl
            · obtain ⟨h8, h9⟩ := hCx _ (h4 i h6 h7)
              exact ⟨h8, fun h10 => absurd h10.symm h9, fun h10 => by omega⟩
            · rw [h2]
              exact ⟨(hNx t ht).ne', by simp [(hNx t ht).symm]⟩
    -- the smaller graph
    let T := C ∪ N
    have hTS : T ⊆ S := union_subset hCS (filter_subset _ _)
    have hxN : x ∉ N := fun h => (hNx x h).ne rfl
    have hTlt : #T < n := by
      rw [← hSn]
      refine card_lt_card ((ssubset_iff_of_subset hTS).mpr ⟨x, hx, ?_⟩)
      simp only [T, mem_union, not_or]; exact ⟨hxC, hxN⟩
    have hnb : ∀ w ∈ C, ∀ a ∈ S, G.Adj w a → a ∈ T := fun w hw a ha hwa => by
      by_cases h1 : a ∈ C
      · exact mem_union_left _ h1
      · exact mem_union_right _ (mem_filter.mpr ⟨ha, h1, w, hw, hwa⟩)
    suffices ∃ w ∈ C, ∀ a ∈ T, ∀ b ∈ T, G.Adj w a → G.Adj w b → a ≠ b → G.Adj a b by
      obtain ⟨w, hw, h1⟩ := this
      exact ⟨w, hCS hw, (hCx w hw).1, (hCx w hw).2, fun a ha b hb h2 h3 =>
        h1 a (hnb w hw a ha h2) b (hnb w hw b hb h3) h2 h3⟩
    by_cases h1 : ∃ s ∈ N, ∃ u ∈ T, u ≠ s ∧ ¬ G.Adj s u
    · obtain ⟨s, hs, u, hu, hus, hsu⟩ := h1
      obtain ⟨w, hw, hws, h2, h3⟩ :=
        ih _ hTlt T rfl (hS.mono hTS) s (mem_union_right _ hs) u hu hus hsu
      exact ⟨w, (mem_union.mp hw).resolve_right fun h4 => h2 (hNclique s hs w h4 hws.symm), h3⟩
    push Not at h1
    by_cases h2 : ∃ c ∈ C, ∃ u ∈ T, u ≠ c ∧ ¬ G.Adj c u
    · obtain ⟨c, hc, u, hu, huc, hcu⟩ := h2
      obtain ⟨w, hw, hwc, h2, h3⟩ :=
        ih _ hTlt T rfl (hS.mono hTS) c (mem_union_left _ hc) u hu huc hcu
      exact ⟨w, (mem_union.mp hw).resolve_right fun h4 =>
        h2 (h1 w h4 c (mem_union_left _ hc) hwc.symm).symm, h3⟩
    push Not at h2
    refine ⟨y, hyC, fun a ha b hb _ _ hab => ?_⟩
    rcases mem_union.mp ha with h3 | h3
    · exact h2 a h3 b hb hab.symm
    · exact h1 a h3 b hb hab.symm

omit [Fintype V] in
/-- Fact (F2), first part: a nonempty chordal graph has a vertex whose neighbours form a clique. -/
theorem exists_simplicial_of_isChordalOn {S : Finset V} (h : IsChordalOn G S) (hne : S.Nonempty) :
    ∃ w ∈ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj w a → G.Adj w b → a ≠ b → G.Adj a b := by
  by_cases h1 : ∃ x ∈ S, ∃ y ∈ S, y ≠ x ∧ ¬ G.Adj x y
  · obtain ⟨x, hx, y, hy, hyx, hxy⟩ := h1
    obtain ⟨w, hw, -, -, h2⟩ :=
      exists_simplicial_not_adj_of_isChordalOn _ S rfl h x hx y hy hyx hxy
    exact ⟨w, hw, h2⟩
  · push Not at h1
    obtain ⟨w, hw⟩ := hne
    exact ⟨w, hw, fun a ha b hb _ _ hab => h1 a ha b hb hab.symm⟩

/-- The clique complex of a chordal graph is 1-collapsible. -/
theorem IsChordalOn.isCollapsible {S : Finset V} (h : IsChordalOn G S) :
    IsCollapsible 1 (cliqueComplex G S) := by
  classical
  induction hn : #S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact isCollapsible_of_card_le fun F hF => by rw [subset_empty.mp hF.1]; simp
    obtain ⟨w, hw, h1⟩ := exists_simplicial_of_isChordalOn h hne
    let τ := insert w (S.filter fun a => G.Adj w a)
    have hτ : τ ∈ cliqueComplex G S := by
      refine ⟨insert_subset hw (filter_subset _ _), ?_⟩
      intro a ha b hb hab
      rcases mem_insert.mp (mem_coe.mp ha) with rfl | ha <;>
        rcases mem_insert.mp (mem_coe.mp hb) with rfl | hb
      · exact absurd rfl hab
      · exact (mem_filter.mp hb).2
      · exact (mem_filter.mp ha).2.symm
      · exact h1 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 (mem_filter.mp ha).2
          (mem_filter.mp hb).2 hab
    refine Relation.ReflTransGen.head ⟨{w}, τ, by simp [τ], by simp, fun ρ => ⟨fun h2 =>
      ⟨h2.2, fun a ha => ?_⟩, fun h2 => ⟨down_cliqueComplex G S _ hτ _ h2.2, h2.1⟩⟩, rfl⟩ ?_
    · by_cases h3 : a = w
      · exact h3 ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨h2.1.1 ha, h2.1.2
          (mem_coe.mpr (singleton_subset_iff.mp h2.2)) (mem_coe.mpr ha) (Ne.symm h3)⟩)
    · have e : cliqueComplex G S \ {ρ | {w} ⊆ ρ} = cliqueComplex G (S.erase w) := by
        ext F
        simp only [cliqueComplex, Set.mem_sdiff, Set.mem_ofPred_eq, singleton_subset_iff,
          subset_erase]
        tauto
      rw [e]
      exact ih _ (hn ▸ card_erase_lt_of_mem hw) (h.mono (erase_subset _ _)) rfl

/-- A nonvoid 1-Leray complex is the clique complex of a chordal graph on its vertices. -/
theorem exists_chordal_of_isLeray {k : Type*} [Field k] {K : Set (Finset V)} (hK : Down K)
    (hne : ∅ ∈ K) (h : IsLeray k K 1) :
    ∃ (G : SimpleGraph V) (S : Finset V), IsChordalOn G S ∧ K = cliqueComplex G S := by
  classical
  let o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hε := inc_orderSign (K := k) o
  have hreg := (isLeray_iff hε hK).mp h
  let G : SimpleGraph V :=
    { Adj := fun a b => a ≠ b ∧ {a, b} ∈ K
      symm := ⟨fun a b h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  let S : Finset V := univ.filter fun v => {v} ∈ K
  have hS : ∀ v, v ∈ S ↔ {v} ∈ K := fun v => by simp [S]
  refine ⟨G, S, fun n hn => ⟨fun φ => ?_⟩, ?_⟩
  · -- an induced cycle has no vertex whose neighbours are adjacent
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    let f : Fin (m + 4) → V := fun i => (φ i).1
    have hfS : ∀ i, {f i} ∈ K := fun i => (hS _).mp (mem_coe.mp (φ i).2)
    have hf : ∀ i j, (cycleGraph (m + 4)).Adj i j ↔ G.Adj (f i) (f j) := fun i j =>
      (φ.map_adj_iff (v := i) (w := j)).symm
    obtain ⟨w, hw, h1⟩ := exists_simplicial hε hK hreg (S := univ.image f)
      ⟨f 0, mem_image_of_mem _ (mem_univ _)⟩ fun v hv => by
        obtain ⟨i, -, rfl⟩ := mem_image.mp hv; exact hfS i
    obtain ⟨i, -, rfl⟩ := mem_image.mp hw
    have h2 : (cycleGraph (m + 4)).Adj i (i + 1) := by rw [cycleGraph_adj]; simp
    have h3 : (cycleGraph (m + 4)).Adj i (i - 1) := by rw [cycleGraph_adj]; simp
    have h4 := h1 (f (i + 1)) (mem_image_of_mem _ (mem_univ _)) (f (i - 1))
      (mem_image_of_mem _ (mem_univ _)) ((hf _ _).mp h2).2 ((hf _ _).mp h3).2
    have h5 : i + 1 ≠ i - 1 := fun h5 => by
      have h6 : (1 : Fin (m + 4)) + 1 = 0 := by
        have := congrArg (fun z => z - i + 1) h5
        simpa [add_sub_cancel_left] using this
      have := congrArg Fin.val h6
      simp [Fin.val_add] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      omega
    have h6 : f (i + 1) ≠ f (i - 1) := fun h6 => h5 (φ.injective (Subtype.ext h6))
    have h7 := (hf (i + 1) (i - 1)).mpr ⟨h6, h4⟩
    rw [cycleGraph_adj] at h7
    rcases h7 with h7 | h7
    · have := congrArg Fin.val h7
      have e : i + 1 - (i - 1) = 1 + 1 := by abel
      rw [e] at this
      simp [Fin.val_add] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      omega
    · have e : i - 1 - (i + 1) = -(1 + 1) := by abel
      rw [e, neg_eq_iff_add_eq_zero] at h7
      have := congrArg Fin.val h7
      simp [Fin.val_add] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      omega
  · ext F
    constructor
    · intro hF
      refine ⟨fun a ha => (hS a).mpr (hK _ hF _ (singleton_subset_iff.mpr ha)),
        fun a ha b hb hab => ⟨hab, hK _ hF _ ?_⟩⟩
      exact insert_subset (mem_coe.mp ha) (singleton_subset_iff.mpr (mem_coe.mp hb))
    · rintro ⟨h1, h2⟩
      refine mem_of_pairs hε hK hne hreg fun a ha b hb => ?_
      by_cases hab : a = b
      · subst hab; rw [pair_eq_singleton]; exact (hS a).mp (h1 ha)
      · exact (h2 (mem_coe.mpr ha) (mem_coe.mpr hb) hab).2

/-- **Fact (F1).** For a nonvoid complex `K` the following are equivalent: `K` is 1-collapsible, `K`
is 1-Leray over the field `k`, and `K` is the clique complex of a chordal graph on its vertices. -/
theorem fact_F1 (k : Type*) [Field k] {K : Set (Finset V)} (hK : Down K) (hne : ∅ ∈ K) :
    List.TFAE [IsCollapsible 1 K, IsLeray k K 1,
      ∃ (G : SimpleGraph V) (S : Finset V), IsChordalOn G S ∧ K = cliqueComplex G S] := by
  tfae_have 1 ↔ 2 := isCollapsible_one_iff hK
  tfae_have 2 → 3 := exists_chordal_of_isLeray hK hne
  tfae_have 3 → 1 := by
    rintro ⟨G, S, h, rfl⟩; exact h.isCollapsible
  tfae_finish

/-- **The Lemma** before Theorem B. If the vertices of the chordal graph `G` are the points of
`S ⊆ W`, then the full simplex on `W` can be reduced to `Cl(G)` by elementary 2-collapses. -/
theorem lemma_chordal {S W : Finset V} (h : IsChordalOn G S) (hSW : S ⊆ W) :
    Collapses 2 {F | F ⊆ W} (cliqueComplex G S) := by
  let o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hε := inc_orderSign (K := ℚ) o
  exact collapses_simplex_to hε W _ (down_cliqueComplex G S) (empty_mem_cliqueComplex G S)
    (RegLE.of_isCollapsible hε (down_cliqueComplex G S) h.isCollapsible) fun F hF => hF.1.trans hSW

/-- Theorem A for the clique complex of a chordal graph whose vertices are some of the points. -/
theorem theorem_A_chordal {S : Finset V} (h : IsChordalOn G S) (t : ℕ) :
    IsCollapsible (2 * t + 1) (tolerance (cliqueComplex G S) t) :=
  theorem_A (down_cliqueComplex G S) h.isCollapsible t

end ToleranceOneLeray
