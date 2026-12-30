import Conjectures.ToleranceOneLeray.Collapse

/-!
# Complexes with Leray number at most one

A nonvoid complex is 1-Leray if and only if it is 1-collapsible. The main step is a homological
form of the theorem of Dirac on simplicial vertices of chordal graphs: among any set of vertices of
a 1-Leray complex there is one whose neighbours in this set are pairwise adjacent.
-/

namespace ToleranceOneLeray

open Finset UnexpectedParametersAcyclic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Type*} [Field k] {ε : V → Finset V → k}

/-- A 1-Leray complex is a flag complex: a set of pairwise adjacent vertices is a face. -/
theorem mem_of_pairs (hε : Inc ε) {X : Set (Finset V)} (hX : Down X) (hne : ∅ ∈ X)
    (h : RegLE ε X 1) {F : Finset V} (hF : ∀ a ∈ F, ∀ b ∈ F, {a, b} ∈ X) : F ∈ X := by
  by_contra hFX
  obtain ⟨G, hGF, hGX, hmin⟩ := exists_minimal_nonface hFX
  have hc := card_minimal_nonface hε hX h hGX hmin
  have h2 : #G = 0 ∨ #G = 1 ∨ #G = 2 := by omega
  rcases h2 with h2 | h2 | h2
  · rw [card_eq_zero] at h2; exact hGX (h2 ▸ hne)
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h2
    have ha := hGF (mem_singleton_self a)
    have := hF a ha a ha
    rw [pair_eq_singleton] at this
    exact hGX this
  · obtain ⟨a, b, -, rfl⟩ := card_eq_two.mp h2
    exact hGX (hF a (hGF (by simp)) b (hGF (by simp)))

omit [Fintype V] in
theorem res_insert_connected [Fintype V] (hε : Inc ε) {X : Set (Finset V)} (hX : Down X)
    {A : Finset V} {a b : V} (ha : a ∈ A) (hb : b ∉ A) (hab : {a, b} ∈ X)
    (h : ExactAt ε (res X A) 1) : ExactAt ε (res X (insert b A)) 1 := by
  refine ExactAt.of_del_lnk hε (down_res hX _) (v := b) ?_ ?_
  · rwa [del_res, erase_insert hb]
  · refine exactAt_zero hε (v := a) (mem_lnk_singleton.mpr ⟨?_, ?_, ?_⟩)
    · rw [mem_singleton]; rintro rfl; exact hb ha
    · rwa [pair_comm] at hab
    · exact insert_subset_insert _ (singleton_subset_iff.mpr ha)

/-- The theorem of Dirac for 1-Leray complexes, in a strong form. If `x` is a vertex in `S` that is
not adjacent to some other point of `S`, then `S` contains a vertex that is not adjacent to `x` and
whose neighbours in `S` are pairwise adjacent. -/
theorem exists_simplicial_not_adj (hε : Inc ε) {X : Set (Finset V)} (hX : Down X)
    (h : RegLE ε X 1) (n : ℕ) :
    ∀ S : Finset V, #S = n → (∀ v ∈ S, {v} ∈ X) → ∀ x ∈ S, ∀ y ∈ S, {x, y} ∉ X →
      ∃ w ∈ S, {x, w} ∉ X ∧ ∀ a ∈ S, ∀ b ∈ S, {w, a} ∈ X → {w, b} ∈ X → {a, b} ∈ X := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hSn hS x hx y hy hxy
    have sym : ∀ a b : V, {a, b} ∈ X → {b, a} ∈ X := fun a b h => by rwa [pair_comm]
    -- the component `C` of `y` in the set of the points not adjacent to `x`
    let S' := S.filter fun v => {x, v} ∉ X
    have hyS' : y ∈ S' := mem_filter.mpr ⟨hy, hxy⟩
    obtain ⟨C, hC, hCmax⟩ := (S'.powerset.filter fun A => y ∈ A ∧ ExactAt ε (res X A) 1).exists_max_image
      (fun A => #A) ⟨{y}, by
        rw [mem_filter, mem_powerset, singleton_subset_iff]
        refine ⟨hyS', mem_singleton_self y, exactAt_cone hε (v := y) (D := res X {y}) ?_ 1⟩
        intro F hF
        have h1 : insert y F = {y} := by
          rw [insert_eq, union_eq_left]; exact hF.2
        rw [h1]; exact ⟨hS y hy, subset_rfl⟩⟩
    obtain ⟨hC1, hyC, hCe⟩ := mem_filter.mp hC
    have hCS' := mem_powerset.mp hC1
    have hCS : C ⊆ S := hCS'.trans (filter_subset _ _)
    have hCx : ∀ c ∈ C, {x, c} ∉ X := fun c hc => (mem_filter.mp (hCS' hc)).2
    have hclosed : ∀ c ∈ C, ∀ b ∈ S', {c, b} ∈ X → b ∈ C := by
      intro c hc b hb hcb
      by_contra hbC
      have := hCmax (insert b C) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hb hCS'),
        mem_insert_of_mem hyC, res_insert_connected hε hX hc hbC hcb hCe⟩)
      rw [card_insert_of_notMem hbC] at this
      omega
    have hxC : x ∉ C := fun h' => hCx x h' (by rw [pair_eq_singleton]; exact hS x hx)
    -- its neighbours outside
    let N := S.filter fun s => s ∉ C ∧ ∃ c ∈ C, {c, s} ∈ X
    have hNx : ∀ s ∈ N, {x, s} ∈ X := fun s hs => by
      obtain ⟨h1, h2, c, hc, h3⟩ := mem_filter.mp hs
      by_contra h4
      exact h2 (hclosed c hc s (mem_filter.mpr ⟨h1, h4⟩) h3)
    have hxN : x ∉ N := fun h' => by
      obtain ⟨-, -, c, hc, h3⟩ := mem_filter.mp h'
      exact hCx c hc (sym _ _ h3)
    have hNclique : ∀ s ∈ N, ∀ t ∈ N, {s, t} ∈ X := by
      intro s hs t ht
      by_contra hst
      obtain ⟨hsS, hsC, c, hc, hcs⟩ := mem_filter.mp hs
      obtain ⟨htS, htC, c', hc', hct⟩ := mem_filter.mp ht
      have hne : t ≠ s := fun e => hst (by rw [e, pair_eq_singleton]; exact hS s hsS)
      have h1 := res_insert_connected hε hX hc hsC hcs hCe
      have h2 := res_insert_connected hε hX (mem_insert_of_mem hc')
        (fun h' => (mem_insert.mp h').elim hne htC) hct h1
      set W := insert t (insert s C) with hW
      have hxW : x ∉ W := by
        simp only [hW, mem_insert, not_or]
        exact ⟨fun e => hxN (e ▸ ht), fun e => hxN (e ▸ hs), hxC⟩
      have h3 : ExactAt ε (lnk (res X (insert x W)) {x}) 1 := by
        refine exactAt_lnk hε (down_res hX _) ?_
          ((relExact_iff_exactAt (down_res hX _)).mp (h _ 2 (by omega)))
        rwa [del_res, erase_insert hxW]
      have h4 := h3.connected hε (S := {s}) (r := s) (w := t) (fun u hu v huv => ?_)
        (mem_singleton_self s) ?_ ?_
      · exact hne (mem_singleton.mp h4)
      · obtain rfl := mem_singleton.mp hu
        obtain ⟨h5, h6, h7⟩ := mem_lnk_singleton.mp huv
        have h8 : v ∈ insert x W := h7 (by simp)
        rcases mem_insert.mp h8 with h9 | h9
        · exact absurd (by simp [h9]) h5
        rcases mem_insert.mp h9 with h9 | h9
        · subst h9; exact absurd (hX _ h6 _ (by intro z; simp; tauto)) hst
        rcases mem_insert.mp h9 with h9 | h9
        · exact mem_singleton.mpr h9
        · exact absurd (hX _ h6 _ (by intro z; simp; tauto)) (hCx v h9)
      · refine mem_lnk_singleton.mpr ⟨?_, hNx s hs, ?_⟩
        · rw [mem_singleton]; exact fun e => hxN (e ▸ hs)
        · exact insert_subset_insert _ (singleton_subset_iff.mpr (by simp [hW]))
      · refine mem_lnk_singleton.mpr ⟨?_, hNx t ht, ?_⟩
        · rw [mem_singleton]; exact fun e => hxN (e ▸ ht)
        · exact insert_subset_insert _ (singleton_subset_iff.mpr (by simp [hW]))
    -- the smaller set
    let T := C ∪ N
    have hTS : T ⊆ S := union_subset hCS (filter_subset _ _)
    have hTlt : #T < n := by
      rw [← hSn]
      refine card_lt_card ((ssubset_iff_of_subset hTS).mpr ⟨x, hx, ?_⟩)
      simp only [T, mem_union, not_or]; exact ⟨hxC, hxN⟩
    have hTv : ∀ v ∈ T, {v} ∈ X := fun v hv => hS v (hTS hv)
    have hnb : ∀ w ∈ C, ∀ a ∈ S, {w, a} ∈ X → a ∈ T := fun w hw a ha hwa => by
      by_cases h1 : a ∈ C
      · exact mem_union_left _ h1
      · exact mem_union_right _ (mem_filter.mpr ⟨ha, h1, w, hw, hwa⟩)
    suffices ∃ w ∈ C, ∀ a ∈ T, ∀ b ∈ T, {w, a} ∈ X → {w, b} ∈ X → {a, b} ∈ X by
      obtain ⟨w, hw, h1⟩ := this
      exact ⟨w, hCS hw, hCx w hw, fun a ha b hb h2 h3 =>
        h1 a (hnb w hw a ha h2) b (hnb w hw b hb h3) h2 h3⟩
    by_cases h1 : ∃ s ∈ N, ∃ u ∈ T, {s, u} ∉ X
    · obtain ⟨s, hs, u, hu, hsu⟩ := h1
      obtain ⟨w, hw, h2, h3⟩ := ih _ hTlt T rfl hTv s (mem_union_right _ hs) u hu hsu
      refine ⟨w, (mem_union.mp hw).resolve_right fun h4 => h2 (hNclique s hs w h4), h3⟩
    push Not at h1
    by_cases h2 : ∃ c ∈ C, ∃ u ∈ T, {c, u} ∉ X
    · obtain ⟨c, hc, u, hu, hcu⟩ := h2
      obtain ⟨w, hw, h2, h3⟩ := ih _ hTlt T rfl hTv c (mem_union_left _ hc) u hu hcu
      exact ⟨w, (mem_union.mp hw).resolve_right fun h4 =>
        h2 (sym _ _ (h1 w h4 c (mem_union_left _ hc))), h3⟩
    push Not at h2
    refine ⟨y, hyC, fun a ha b hb _ _ => ?_⟩
    rcases mem_union.mp ha with h3 | h3
    · exact h2 a h3 b hb
    · exact h1 a h3 b hb

/-- Every nonempty set of vertices of a 1-Leray complex contains a vertex whose neighbours in this
set are pairwise adjacent. -/
theorem exists_simplicial (hε : Inc ε) {X : Set (Finset V)} (hX : Down X) (h : RegLE ε X 1)
    {S : Finset V} (hne : S.Nonempty) (hS : ∀ v ∈ S, {v} ∈ X) :
    ∃ w ∈ S, ∀ a ∈ S, ∀ b ∈ S, {w, a} ∈ X → {w, b} ∈ X → {a, b} ∈ X := by
  by_cases h1 : ∃ x ∈ S, ∃ y ∈ S, {x, y} ∉ X
  · obtain ⟨x, hx, y, hy, hxy⟩ := h1
    obtain ⟨w, hw, -, h2⟩ := exists_simplicial_not_adj hε hX h _ S rfl hS x hx y hy hxy
    exact ⟨w, hw, h2⟩
  · push Not at h1
    obtain ⟨w, hw⟩ := hne
    exact ⟨w, hw, fun a ha b hb _ _ => h1 a ha b hb⟩

theorem RegLE.del {X : Set (Finset V)} {m : ℕ} (h : RegLE ε X m) (v : V) :
    RegLE ε (del X v) m := fun W s hs => by
  have : res (UnexpectedParametersAcyclic.del X v) W = res X (W.erase v) := by
    ext F
    simp only [res, UnexpectedParametersAcyclic.del, Set.mem_ofPred_eq, subset_erase]
    tauto
  rw [this]; exact h _ s hs

omit [Fintype V] [DecidableEq V] in
theorem down_del {X : Set (Finset V)} (hX : Down X) (v : V) : Down (del X v) :=
  fun _ hF _ hG => ⟨hX _ hF.1 _ hG, fun h => hF.2 (hG h)⟩

/-- A free vertex of a nonvoid 1-Leray complex: the faces that contain `v` are the sets that contain
`v` and are contained in one face `τ`. -/
theorem exists_free_vertex (hε : Inc ε) {X : Set (Finset V)} (hX : Down X) (hne : ∅ ∈ X)
    (h : RegLE ε X 1) {u : V} (hu : {u} ∈ X) :
    ∃ v, {v} ∈ X ∧ ∃ τ ∈ X, v ∈ τ ∧ (∀ F ∈ X, v ∈ F → F ⊆ τ) ∧ ∀ a, a ∈ τ ↔ {v, a} ∈ X := by
  classical
  obtain ⟨v, hv, h1⟩ := exists_simplicial hε hX h (S := univ.filter fun v => {v} ∈ X)
    ⟨u, by simpa using hu⟩ (by simp)
  have hvX : {v} ∈ X := by simpa using hv
  have hpt : ∀ a b, {a, b} ∈ X → {b} ∈ X := fun a b h => hX _ h _ (by simp)
  let τ : Finset V := univ.filter fun a => {v, a} ∈ X
  have hτ : ∀ a, a ∈ τ ↔ {v, a} ∈ X := fun a => by simp [τ]
  refine ⟨v, hvX, τ, mem_of_pairs hε hX hne h fun a ha b hb => ?_, ?_, fun F hF hvF a ha => ?_, hτ⟩
  · rw [hτ] at ha hb
    exact h1 a (by simpa using hpt _ _ ha) b (by simpa using hpt _ _ hb) ha hb
  · rw [hτ, pair_eq_singleton]; exact hvX
  · exact (hτ a).mpr (hX _ hF _ (insert_subset hvF (singleton_subset_iff.mpr ha)))

/-- Fact (F1) in homological form: a nonvoid 1-Leray complex is 1-collapsible. -/
theorem isCollapsible_one_of_regLE (hε : Inc ε) {X : Set (Finset V)} (hX : Down X)
    (h : RegLE ε X 1) : IsCollapsible 1 X := by
  classical
  by_cases hne : ∅ ∈ X
  · induction hn : #(univ.filter fun v => {v} ∈ X) using Nat.strong_induction_on generalizing X with
    | _ n ih =>
      by_cases hv : ∃ u, {u} ∈ X
      · obtain ⟨u, hu⟩ := hv
        obtain ⟨v, hvX, τ, hτ, hvτ, h1, -⟩ := exists_free_vertex hε hX hne h hu
        have e : X \ {ρ | {v} ⊆ ρ} = del X v := by
          ext F; simp [UnexpectedParametersAcyclic.del]
        refine Relation.ReflTransGen.head ⟨{v}, τ, singleton_subset_iff.mpr hvτ, by simp,
          fun ρ => ⟨fun h2 => ⟨h2.2, h1 ρ h2.1 (singleton_subset_iff.mp h2.2)⟩,
            fun h2 => ⟨hX _ hτ _ h2.2, h2.1⟩⟩, rfl⟩ ?_
        rw [e]
        refine ih _ ?_ (down_del hX v) (h.del v) ⟨hne, by simp⟩ rfl
        rw [← hn]
        refine card_lt_card ((ssubset_iff_of_subset fun w => ?_).mpr ⟨v, by simpa using hvX, ?_⟩)
        · exact fun h2 => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h2).2.1⟩
        · simp [UnexpectedParametersAcyclic.del]
      · refine isCollapsible_of_card_le fun F hF => ?_
        rcases F.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
        · simp
        · exact absurd ⟨a, hX _ hF _ (singleton_subset_iff.mpr ha)⟩ hv
  · have : X = ∅ := by
      by_contra h1
      obtain ⟨F, hF⟩ := Set.nonempty_iff_ne_empty.mpr h1
      exact hne (hX _ hF _ (empty_subset _))
    rw [this]; exact Relation.ReflTransGen.refl

/-- Fact (F1) of the written proof: a complex is 1-collapsible if and only if it is 1-Leray. -/
theorem isCollapsible_one_iff {X : Set (Finset V)} (hX : Down X) :
    IsCollapsible 1 X ↔ IsLeray k X 1 := by
  let o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hε := inc_orderSign (K := k) o
  exact ⟨fun h => h.isLeray hX, fun h => isCollapsible_one_of_regLE hε hX ((isLeray_iff hε hX).mp h)⟩

end ToleranceOneLeray
