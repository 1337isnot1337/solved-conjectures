import Conjectures.ToleranceOneLeray.Chordal

/-!
# The tolerance complexes of a 1-collapsible complex

If `K` is 1-collapsible, then `T_t(K)` is `(2t + 1)`-collapsible for every `t` (Theorem A).
-/

namespace ToleranceOneLeray

open Finset UnexpectedParametersAcyclic

section Chain

variable {V : Type*} [DecidableEq V]

/-- Steps 3 and 4 of the proof of Theorem A in recursive form. Let `𝒩 0 ⊇ … ⊇ 𝒩 s` be families of
subsets of `N` that are closed under supersets, with the exchange property. If `α ∈ 𝒩 i` and the
members of `J` above `α` are the members of `𝒩 s` between `α` and `β`, then these can be removed by
elementary collapses at sets with at most `|α| + s - i` elements. -/
theorem collapses_chain (N : Finset V) (𝒩 : ℕ → Set (Finset V)) (s : ℕ)
    (hup : ∀ i, ∀ ρ ∈ 𝒩 i, ∀ ρ' ⊆ N, ρ ⊆ ρ' → ρ' ∈ 𝒩 i) (hs : ∀ i ≤ s, 𝒩 s ⊆ 𝒩 i)
    (hex : ∀ i < s, ∀ α ∈ 𝒩 i, ∀ ν ∈ 𝒩 s, α ⊆ ν →
      α ∈ 𝒩 (i + 1) ∨ ∃ x ∈ ν, x ∉ α ∧ insert x α ∈ 𝒩 (i + 1)) (j : ℕ) :
    ∀ i, i + j = s → ∀ α ∈ 𝒩 i, ∀ β ⊆ N, α ⊆ β → ∀ J : Set (Finset V),
      (∀ ρ, ρ ∈ J ∧ α ⊆ ρ ↔ ρ ∈ 𝒩 s ∧ α ⊆ ρ ∧ ρ ⊆ β) →
      Collapses (#α + j) J (J \ {ρ | α ⊆ ρ}) := by
  classical
  induction j with
  | zero =>
    rintro i rfl α hα β hβ hαβ J hJ
    refine Relation.ReflTransGen.single ⟨α, β, hαβ, le_rfl, fun ρ => ?_, rfl⟩
    rw [hJ]
    exact ⟨fun h => h.2, fun h => ⟨hup _ α hα _ (h.2.trans hβ) h.1, h⟩⟩
  | succ j ih =>
    intro i hi α hα β hβ hαβ J hJ
    by_cases h1 : α ∈ 𝒩 (i + 1)
    · exact (ih (i + 1) (by omega) α h1 β hβ hαβ J hJ).mono (by omega)
    let W := β.filter fun x => x ∉ α ∧ insert x α ∈ 𝒩 (i + 1)
    let L : Finset V → Set (Finset V) := fun T => {ρ | ρ ∈ J ∧ (α ⊆ ρ → Disjoint ρ T)}
    have hstep := collapses_finset (e := #α + (j + 1)) L W fun T hT x hx hxT => by
      obtain ⟨hxβ, hxα, hx2⟩ := mem_filter.mp hx
      have hαT : Disjoint α T := disjoint_left.mpr fun y hy h2 => (mem_filter.mp (hT h2)).2.1 hy
      have h2 := ih (i + 1) (by omega) (insert x α) hx2 (β \ T) (sdiff_subset.trans hβ)
        (insert_subset (mem_sdiff.mpr ⟨hxβ, hxT⟩) (subset_sdiff.mpr ⟨hαβ, hαT⟩)) (L T) fun ρ => by
          rw [subset_sdiff]
          constructor
          · rintro ⟨⟨h3, h4⟩, h5⟩
            have h6 := (subset_insert _ _).trans h5
            have h7 := (hJ ρ).mp ⟨h3, h6⟩
            exact ⟨h7.1, h5, h7.2.2, h4 h6⟩
          · rintro ⟨h3, h4, h5, h6⟩
            exact ⟨⟨((hJ ρ).mpr ⟨h3, (subset_insert _ _).trans h4, h5⟩).1, fun _ => h6⟩, h4⟩
      have e : L (insert x T) = L T \ {ρ | insert x α ⊆ ρ} := by
        ext ρ
        simp only [L, Set.mem_ofPred_eq, Set.mem_sdiff, disjoint_insert_right, insert_subset_iff]
        tauto
      rw [e]
      exact h2.mono (by rw [card_insert_of_notMem hxα]; omega)
    have e1 : L ∅ = J := by ext ρ; simp [L]
    have e2 : L W = J \ {ρ | α ⊆ ρ} := by
      ext ρ
      constructor
      · rintro ⟨h2, h3⟩
        refine ⟨h2, fun h4 => ?_⟩
        obtain ⟨h5, -, h6⟩ := (hJ ρ).mp ⟨h2, h4⟩
        obtain ⟨x, hx, h7, h8⟩ := (hex i (by omega) α hα ρ h5 h4).resolve_left h1
        exact disjoint_left.mp (h3 h4) hx (mem_filter.mpr ⟨h6 hx, h7, h8⟩)
      · rintro ⟨h2, h3⟩
        exact ⟨h2, fun h4 => absurd h4 h3⟩
    rwa [e1, e2] at hstep

end Chain

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- The elements of `ν` that are not adjacent to some member of `B`. -/
noncomputable def nonadj (K : Set (Finset V)) (B ν : Finset V) : Finset V :=
  ν.filter fun x => ∃ b ∈ B, {b, x} ∉ K

omit [Fintype V] in
theorem mem_nonadj {K : Set (Finset V)} {B ν : Finset V} {x : V} :
    x ∈ nonadj K B ν ↔ x ∈ ν ∧ ∃ b ∈ B, {b, x} ∉ K := by simp [nonadj]

omit [Fintype V] in
theorem nonadj_mono {K : Set (Finset V)} {B B' ν ν' : Finset V} (hB : B ⊆ B') (hν : ν ⊆ ν') :
    nonadj K B ν ⊆ nonadj K B' ν' := fun x hx => by
  obtain ⟨h1, b, h2, h3⟩ := mem_nonadj.mp hx
  exact mem_nonadj.mpr ⟨hν h1, b, hB h2, h3⟩

/-- Condition (H): every face `B ⊆ M` of `K` has at least `|B|` elements of `ν` that are not
adjacent to some member of `B`. -/
def Serves (K : Set (Finset V)) (M ν : Finset V) : Prop :=
  ∀ B ⊆ M, B ∈ K → #B ≤ #(nonadj K B ν)

omit [Fintype V] in
theorem Serves.mono {K : Set (Finset V)} {M M' ν ν' : Finset V} (h : Serves K M ν) (hM : M' ⊆ M)
    (hν : ν ⊆ ν') : Serves K M' ν' := fun B hB hBK =>
  (h B (hB.trans hM) hBK).trans (card_le_card (nonadj_mono subset_rfl hν))

omit [Fintype V] in
/-- The exchange property of Step 2. The point `w` is added to `M`, and its neighbours in `M` are
pairwise adjacent. -/
theorem Serves.exchange {K : Set (Finset V)} (hK : Down K)
    (hflag : ∀ F : Finset V, (∀ a ∈ F, ∀ b ∈ F, {a, b} ∈ K) → F ∈ K) {M : Finset V} {w : V}
    (hw : ∀ a ∈ insert w M, ∀ b ∈ insert w M, {w, a} ∈ K → {w, b} ∈ K → {a, b} ∈ K)
    {α ν : Finset V} (hα : Serves K M α) (hν : Serves K (insert w M) ν) :
    Serves K (insert w M) α ∨ ∃ x ∈ ν, x ∉ α ∧ Serves K (insert w M) (insert x α) := by
  classical
  by_cases h : Serves K (insert w M) α
  · exact Or.inl h
  refine Or.inr ?_
  -- the bound that `α` gives for the faces that contain `w`
  have low : ∀ B ⊆ insert w M, B ∈ K → #B ≤ #(nonadj K B α) + 1 := fun B hB hBK => by
    have h1 := hα (B.erase w) (fun x hx => by
      obtain ⟨h1, h2⟩ := mem_erase.mp hx
      exact (mem_insert.mp (hB h2)).resolve_left h1) (hK _ hBK _ (erase_subset _ _))
    have h2 := card_le_card (nonadj_mono (K := K) (erase_subset w B) (subset_refl α))
    have h3 := pred_card_le_card_erase (s := B) (a := w)
    omega
  have hwB : ∀ B ⊆ insert w M, B ∈ K → #(nonadj K B α) < #B → w ∈ B := fun B hB hBK h1 => by
    by_contra h2
    have := hα B (fun x hx => (mem_insert.mp (hB hx)).resolve_left fun e => h2 (e ▸ hx)) hBK
    omega
  -- the tight faces are closed under intersections
  let 𝒯 : Set (Finset V) := {B | B ⊆ insert w M ∧ B ∈ K ∧ #(nonadj K B α) < #B}
  have hne : 𝒯.Nonempty := by
    unfold Serves at h
    push Not at h
    obtain ⟨B, h1, h2, h3⟩ := h
    exact ⟨B, h1, h2, h3⟩
  have hint : ∀ B₁ ∈ 𝒯, ∀ B₂ ∈ 𝒯, B₁ ∩ B₂ ∈ 𝒯 := by
    rintro B₁ ⟨h1, h2, h3⟩ B₂ ⟨h4, h5, h6⟩
    have hw1 := hwB B₁ h1 h2 h3
    have hw2 := hwB B₂ h4 h5 h6
    have hsub : B₁ ∪ B₂ ⊆ insert w M := union_subset h1 h4
    have hadj : ∀ a ∈ B₁ ∪ B₂, {w, a} ∈ K := fun a ha => by
      rcases mem_union.mp ha with h | h
      · exact hK _ h2 _ (insert_subset hw1 (singleton_subset_iff.mpr h))
      · exact hK _ h5 _ (insert_subset hw2 (singleton_subset_iff.mpr h))
    have hU : B₁ ∪ B₂ ∈ K := hflag _ fun a ha b hb =>
      hw a (hsub ha) b (hsub hb) (hadj a ha) (hadj b hb)
    refine ⟨inter_subset_left.trans h1, hK _ h2 _ inter_subset_left, ?_⟩
    have e1 : nonadj K (B₁ ∪ B₂) α = nonadj K B₁ α ∪ nonadj K B₂ α := by
      ext x
      simp only [mem_union, mem_nonadj]
      constructor
      · rintro ⟨h7, b, h8 | h8, h9⟩
        exacts [Or.inl ⟨h7, b, h8, h9⟩, Or.inr ⟨h7, b, h8, h9⟩]
      · rintro (⟨h7, b, h8, h9⟩ | ⟨h7, b, h8, h9⟩)
        exacts [⟨h7, b, Or.inl h8, h9⟩, ⟨h7, b, Or.inr h8, h9⟩]
    have e2 : nonadj K (B₁ ∩ B₂) α ⊆ nonadj K B₁ α ∩ nonadj K B₂ α :=
      subset_inter (nonadj_mono inter_subset_left subset_rfl)
        (nonadj_mono inter_subset_right subset_rfl)
    have h7 := low _ hsub hU
    have h8 := card_le_card e2
    have h9 := card_union_add_card_inter (nonadj K B₁ α) (nonadj K B₂ α)
    have h10 := card_union_add_card_inter B₁ B₂
    rw [e1] at h7
    omega
  obtain ⟨B₀, hB₀, hmin⟩ := exists_minimal_member hne
  obtain ⟨x, hx, hxα⟩ : ∃ x ∈ nonadj K B₀ ν, x ∉ nonadj K B₀ α := by
    by_contra h1
    push Not at h1
    have := hν B₀ hB₀.1 hB₀.2.1
    have := card_le_card (show nonadj K B₀ ν ⊆ nonadj K B₀ α from h1)
    have := hB₀.2.2
    omega
  obtain ⟨hxν, hxB⟩ := mem_nonadj.mp hx
  have hxα' : x ∉ α := fun h1 => hxα (mem_nonadj.mpr ⟨h1, hxB⟩)
  refine ⟨x, hxν, hxα', fun B hB hBK => ?_⟩
  by_cases h1 : #(nonadj K B α) < #B
  · have h2 : B₀ ⊆ B := by
      rw [← hmin _ (hint B₀ hB₀ B ⟨hB, hBK, h1⟩) inter_subset_left]
      exact inter_subset_right
    have h3 : insert x (nonadj K B α) ⊆ nonadj K B (insert x α) := by
      refine insert_subset ?_ (nonadj_mono subset_rfl (subset_insert _ _))
      obtain ⟨b, hb, h4⟩ := hxB
      exact mem_nonadj.mpr ⟨mem_insert_self _ _, b, h2 hb, h4⟩
    have h4 := card_le_card h3
    rw [card_insert_of_notMem fun h5 => hxα' (mem_nonadj.mp h5).1] at h4
    have := low B hB hBK
    omega
  · exact (not_lt.mp h1).trans (card_le_card (nonadj_mono subset_rfl (subset_insert _ _)))

variable {k : Type*} [Field k] {ε : V → Finset V → k}

/-- The order of the points of `M` in Step 2: each new point has pairwise adjacent neighbours among
the earlier points. -/
theorem exists_elimination (hε : Inc ε) {K : Set (Finset V)} (hK : Down K) (h : RegLE ε K 1)
    (M : Finset V) : ∃ f : ℕ → Finset V, f 0 = ∅ ∧ f #M = M ∧ (∀ i ≤ #M, f i ⊆ M) ∧
      ∀ i < #M, ∃ w, f (i + 1) = insert w (f i) ∧ ∀ a ∈ insert w (f i), ∀ b ∈ insert w (f i),
        {w, a} ∈ K → {w, b} ∈ K → {a, b} ∈ K := by
  classical
  induction hn : #M generalizing M with
  | zero =>
    rw [card_eq_zero] at hn
    subst hn
    exact ⟨fun _ => ∅, rfl, rfl, fun _ _ => subset_rfl, fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
    have hne : M.Nonempty := card_pos.mp (by omega)
    obtain ⟨w, hw, h1⟩ : ∃ w ∈ M, ∀ a ∈ M, ∀ b ∈ M, {w, a} ∈ K → {w, b} ∈ K → {a, b} ∈ K := by
      by_cases h2 : ∀ v ∈ M, {v} ∈ K
      · exact exists_simplicial hε hK h hne h2
      · push Not at h2
        obtain ⟨w, hw, h2⟩ := h2
        exact ⟨w, hw, fun a _ b _ h3 _ => absurd (hK _ h3 _ (by simp)) h2⟩
    obtain ⟨f, h2, h3, h4, h5⟩ := ih (M.erase w) (by rw [card_erase_of_mem hw]; omega)
    refine ⟨fun i => if i ≤ n then f i else M, by simp [h2], by simp, fun i _ => ?_, fun i hi => ?_⟩
    · dsimp only
      split_ifs with h6
      · exact (h4 i h6).trans (erase_subset _ _)
      · exact subset_rfl
    · have h6 : i ≤ n := by omega
      dsimp only
      rw [ite_eq_left h6]
      by_cases h7 : i + 1 ≤ n
      · rw [ite_eq_left h7]; exact h5 i h7
      · obtain rfl : i = n := by omega
        rw [ite_eq_right h7, h3]
        refine ⟨w, ?_⟩
        rw [insert_erase hw]
        exact ⟨rfl, h1⟩

/-- Step 3 of the proof: the family of all sets `ν ⊆ N` with (H) is removed by elementary
collapses at sets with at most `|M|` elements. -/
theorem collapses_serves (hε : Inc ε) {K : Set (Finset V)} (hK : Down K) (hne : ∅ ∈ K)
    (h : RegLE ε K 1) (M N : Finset V) : Collapses #M {ν | ν ⊆ N ∧ Serves K M ν} ∅ := by
  obtain ⟨f, h0, h1, h2, h3⟩ := exists_elimination hε hK h M
  have hflag : ∀ F : Finset V, (∀ a ∈ F, ∀ b ∈ F, {a, b} ∈ K) → F ∈ K := fun F hF =>
    mem_of_pairs hε hK hne h hF
  have h4 := collapses_chain N (fun i => {ν | ν ⊆ N ∧ Serves K (f i) ν}) #M
    (fun i ρ hρ ρ' h5 h6 => ⟨h5, hρ.2.mono subset_rfl h6⟩)
    (fun i hi ρ hρ => ⟨hρ.1, by have := hρ.2; rw [h1] at this; exact this.mono (h2 i hi) subset_rfl⟩)
    (fun i hi α hα ν hν hαν => ?_) #M 0 (by omega) ∅ ⟨empty_subset _, fun B hB _ => ?_⟩ N subset_rfl
    (empty_subset _) {ν | ν ⊆ N ∧ Serves K M ν} fun ρ => ?_
  · rw [card_empty, zero_add] at h4
    convert h4 using 1
    ext ρ; simp
  · obtain ⟨w, h5, h6⟩ := h3 i hi
    have h7 : Serves K (f (i + 1)) ν := by
      have := hν.2; rw [h1] at this; exact this.mono (h2 _ hi) subset_rfl
    rw [h5] at h7
    simp only [Set.mem_ofPred_eq, h5]
    rcases hα.2.exchange hK hflag h6 h7 with h8 | ⟨x, h8, h9, h10⟩
    · exact Or.inl ⟨hα.1, h8⟩
    · exact Or.inr ⟨x, h8, h9, insert_subset (hν.1 h8) hα.1, h10⟩
  · rw [h0, subset_empty] at hB
    simp [hB]
  · simp only [h1, Set.mem_ofPred_eq, empty_subset, true_and, and_true]
    tauto

omit [Fintype V] in
/-- Step 1 of the proof. Let `v` be a vertex, `τ` a face with `v ∈ τ`, `M` a set of `t` points
outside `τ` and `ν ⊆ τ \ v`. Then `{v} ∪ M ∪ ν` is in the tolerance complex of the deletion of `v`
if and only if (H) fails. -/
theorem mem_tolerance_del_iff {K : Set (Finset V)} (hK : Down K)
    (hflag : ∀ F : Finset V, (∀ a ∈ F, ∀ b ∈ F, {a, b} ∈ K) → F ∈ K) {v : V} {τ M ν : Finset V}
    (hτ : τ ∈ K) (hv : v ∈ τ) (hM : Disjoint M τ) (hν : ν ⊆ τ.erase v) :
    insert v M ∪ ν ∈ tolerance (del K v) #M ↔ ¬ Serves K M ν := by
  classical
  have hvM : v ∉ M := fun h => disjoint_left.mp hM h hv
  have hvν : v ∉ ν := fun h => notMem_erase v τ (hν h)
  have hMν : Disjoint M ν := hM.mono_right (hν.trans (erase_subset _ _))
  constructor
  · rintro ⟨η, ⟨h1, h2⟩, h3, h4⟩ h5
    have h6 := h5 (η ∩ M) inter_subset_right (hK _ h1 _ inter_subset_left)
    have h7 : insert v ((M \ η) ∪ nonadj K (η ∩ M) ν) ⊆ (insert v M ∪ ν) \ η := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_sdiff.mpr ⟨by simp, h2⟩
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨h8, h9⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨by simp [h8], h9⟩
      · obtain ⟨h8, b, h9, h10⟩ := mem_nonadj.mp hx
        exact mem_sdiff.mpr ⟨by simp [h8], fun h11 => h10 (hK _ h1 _
          (insert_subset (mem_inter.mp h9).1 (singleton_subset_iff.mpr h11)))⟩
    have h8 := card_le_card h7
    rw [card_insert_of_notMem, card_union_of_disjoint] at h8
    · have h9 := card_sdiff_add_card_inter M η
      rw [inter_comm] at h9
      omega
    · exact disjoint_left.mpr fun x hx h9 =>
        disjoint_left.mp hMν (mem_sdiff.mp hx).1 (mem_nonadj.mp h9).1
    · rw [mem_union, not_or]
      exact ⟨fun h => hvM (mem_sdiff.mp h).1, fun h => hvν (mem_nonadj.mp h).1⟩
  · intro h
    unfold Serves at h
    push Not at h
    obtain ⟨B, h1, h2, h3⟩ := h
    have hx : ∀ x ∈ ν \ nonadj K B ν, x ∈ ν ∧ ∀ b ∈ B, {b, x} ∈ K := fun x hx => by
      obtain ⟨h4, h5⟩ := mem_sdiff.mp hx
      refine ⟨h4, fun b hb => ?_⟩
      by_contra h6
      exact h5 (mem_nonadj.mpr ⟨h4, b, hb, h6⟩)
    refine ⟨B ∪ (ν \ nonadj K B ν), ⟨hflag _ fun a ha b hb => ?_, fun h4 => ?_⟩, ?_, ?_⟩
    · rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
      · exact hK _ h2 _ (insert_subset ha (singleton_subset_iff.mpr hb))
      · exact (hx b hb).2 a ha
      · rw [pair_comm]; exact (hx a ha).2 b hb
      · exact hK _ hτ _ (insert_subset (mem_of_mem_erase (hν (hx a ha).1))
          (singleton_subset_iff.mpr (mem_of_mem_erase (hν (hx b hb).1))))
    · rcases mem_union.mp h4 with h4 | h4
      exacts [hvM (h1 h4), hvν (hx v h4).1]
    · exact union_subset_union (h1.trans (subset_insert _ _)) sdiff_subset
    · have h4 : (insert v M ∪ ν) \ (B ∪ (ν \ nonadj K B ν)) ⊆
          insert v ((M \ B) ∪ nonadj K B ν) := by
        intro x hx'
        simp only [mem_sdiff, mem_union, mem_insert, not_or, not_and, not_not] at hx' ⊢
        obtain ⟨(h5 | h5) | h5, h6, h7⟩ := hx'
        · exact Or.inl h5
        · exact Or.inr (Or.inl ⟨h5, h6⟩)
        · exact Or.inr (Or.inr (h7 h5))
      have h5 := (card_le_card h4).trans (card_insert_le _ _)
      have h6 := card_union_le (M \ B) (nonadj K B ν)
      have h7 := card_sdiff_add_card_eq_card h1
      omega

/-- The step of the induction for Theorem A: the deletion of a free vertex. -/
theorem collapses_tolerance_del (hε : Inc ε) {K : Set (Finset V)} (hK : Down K) (hne : ∅ ∈ K)
    (h : RegLE ε K 1) {v : V} {τ : Finset V} (hτ : τ ∈ K) (hv : v ∈ τ)
    (hmax : ∀ F ∈ K, v ∈ F → F ⊆ τ) (t : ℕ) :
    Collapses (2 * t + 1) (tolerance K t) (tolerance (del K v) t) := by
  classical
  have hflag : ∀ F : Finset V, (∀ a ∈ F, ∀ b ∈ F, {a, b} ∈ K) → F ∈ K := fun F hF =>
    mem_of_pairs hε hK hne h hF
  have hK' := down_del hK v
  have hTK' := down_tolerance hK' t
  -- the faces to be removed
  have key : ∀ F ∈ tolerance K t, F ∉ tolerance (del K v) t → v ∈ F ∧ #(F \ τ) = t := by
    rintro F ⟨η, h1, h2, h3⟩ hF
    have h4 : v ∈ η := by
      by_contra h4; exact hF ⟨η, ⟨h1, h4⟩, h2, h3⟩
    have h5 : F \ τ ⊆ F \ η := sdiff_subset_sdiff subset_rfl (hmax η h1 h4)
    refine ⟨h2 h4, le_antisymm ((card_le_card h5).trans h3) ?_⟩
    by_contra h6
    refine hF ⟨F ∩ τ.erase v, ⟨hK _ hτ _ (inter_subset_right.trans (erase_subset _ _)),
      fun h7 => notMem_erase v τ (mem_inter.mp h7).2⟩, inter_subset_left, ?_⟩
    have h7 : F \ (F ∩ τ.erase v) ⊆ insert v (F \ τ) := fun x hx => by
      simp only [mem_sdiff, mem_inter, mem_erase, not_and, mem_insert] at hx ⊢
      tauto
    have := (card_le_card h7).trans (card_insert_le _ _)
    omega
  let D : Finset V → Set (Finset V) := fun M =>
    {F | insert v M ⊆ F ∧ F \ insert v M ⊆ τ.erase v ∧ Serves K M (F \ insert v M)}
  let L : Finset (Finset V) → Set (Finset V) := fun T => {F | F ∈ tolerance K t ∧ ∀ M ∈ T, F ∉ D M}
  let I := (univ \ τ).powersetCard t
  have hI : ∀ M ∈ I, Disjoint M τ ∧ #M = t := fun M hM => by
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hM
    exact ⟨(subset_sdiff.mp h1).2, h2⟩
  have hchar : ∀ M ∈ I, ∀ ν ⊆ τ.erase v,
      (insert v M ∪ ν ∈ tolerance (del K v) t ↔ ¬ Serves K M ν) := fun M hM ν hν => by
    obtain ⟨h1, rfl⟩ := hI M hM
    exact mem_tolerance_del_iff hK hflag hτ hv h1 hν
  have hstep := collapses_finset (e := 2 * t + 1) L I fun T hT M hM hMT => by
    obtain ⟨hMτ, hMt⟩ := hI M hM
    have hvM : v ∉ M := fun h1 => disjoint_left.mp hMτ h1 hv
    have hl := (collapses_serves hε hK hne h M (τ.erase v)).lift (insert v M) (fun ν hν =>
      disjoint_left.mpr fun x hx h1 => by
        obtain ⟨h2, h3⟩ := mem_erase.mp (hν.1 hx)
        exact disjoint_left.mp hMτ ((mem_insert.mp h1).resolve_left h2) h3) (L T) (by
      rintro ν ⟨hν, hS⟩ -
      constructor
      · refine ⟨⟨insert v ν, hK _ hτ _ (insert_subset hv (hν.trans (erase_subset _ _))), ?_, ?_⟩, ?_⟩
        · exact insert_subset (by simp) subset_union_right
        · refine (card_le_card (t := M) fun x hx => ?_).trans hMt.le
          simp only [mem_sdiff, mem_union, mem_insert, not_or] at hx
          tauto
        · rintro M' hM' ⟨h1, -, -⟩
          obtain ⟨h2, h3⟩ := hI M' (hT hM')
          have h4 : M' ⊆ M := fun x hx => by
            have h5 := h1 (mem_insert_of_mem hx)
            have h6 := disjoint_left.mp h2 hx
            rcases mem_union.mp h5 with h5 | h5
            · exact (mem_insert.mp h5).resolve_left fun e => h6 (e ▸ hv)
            · exact absurd (mem_of_mem_erase (hν h5)) h6
          exact hMT (eq_of_subset_of_card_le h4 (by omega) ▸ hM')
      · intro F hF hsub
        have h1 : F ∉ tolerance (del K v) t := fun h1 =>
          (hchar M hM ν hν).mp (hTK' _ h1 _ hsub) hS
        obtain ⟨h2, h3⟩ := key F hF.1 h1
        have h4 : M = F \ τ := eq_of_subset_of_card_le (subset_sdiff.mpr
          ⟨(subset_insert _ _).trans (subset_union_left.trans hsub), hMτ⟩) (by omega)
        refine ⟨fun x hx => ?_, hS.mono subset_rfl fun x hx => ?_⟩
        · obtain ⟨h5, h6⟩ := mem_sdiff.mp hx
          rw [mem_insert, not_or] at h6
          refine mem_erase.mpr ⟨h6.1, ?_⟩
          by_contra h7
          exact h6.2 (h4 ▸ mem_sdiff.mpr ⟨h5, h7⟩)
        · refine mem_sdiff.mpr ⟨hsub (mem_union_right _ hx), fun h5 => ?_⟩
          obtain ⟨h6, h7⟩ := mem_erase.mp (hν hx)
          exact disjoint_left.mp hMτ ((mem_insert.mp h5).resolve_left h6) h7)
    have e : L (insert M T) = L T \ {F | insert v M ⊆ F ∧
        F \ insert v M ∈ {ν | ν ⊆ τ.erase v ∧ Serves K M ν} ∧
          F \ insert v M ∉ (∅ : Set (Finset V))} := by
      ext F
      simp only [L, D, Set.mem_ofPred_eq, Set.mem_sdiff, mem_insert, forall_eq_or_imp,
        Set.mem_empty_iff_false, not_false_eq_true, and_true]
      tauto
    rw [e]
    exact hl.mono (by rw [card_insert_of_notMem hvM]; omega)
  have e1 : L ∅ = tolerance K t := by ext F; simp [L]
  have e2 : L I = tolerance (del K v) t := by
    ext F
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      obtain ⟨h4, h5⟩ := key F h1 h3
      have hM : F \ τ ∈ I :=
        mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) subset_rfl, h5⟩
      have h6 : insert v (F \ τ) ⊆ F := insert_subset h4 sdiff_subset
      have h7 : F \ insert v (F \ τ) ⊆ τ.erase v := fun x hx => by
        simp only [mem_sdiff, mem_insert, not_or, not_and, not_not, mem_erase] at hx ⊢
        exact ⟨hx.2.1, hx.2.2 hx.1⟩
      refine h2 _ hM ⟨h6, h7, ?_⟩
      by_contra h8
      have h9 := (hchar _ hM _ h7).mpr h8
      rw [union_sdiff_of_subset h6] at h9
      exact h3 h9
    · intro h1
      refine ⟨?_, fun M hM ⟨h2, h3, h4⟩ => ?_⟩
      · obtain ⟨η, h2, h3⟩ := h1
        exact ⟨η, h2.1, h3⟩
      · rw [← union_sdiff_of_subset h2] at h1
        exact (hchar M hM _ h3).mp h1 h4
  rwa [e1, e2] at hstep

theorem isCollapsible_tolerance_of_regLE (hε : Inc ε) {K : Set (Finset V)} (hK : Down K)
    (h : RegLE ε K 1) (t : ℕ) : IsCollapsible (2 * t + 1) (tolerance K t) := by
  classical
  by_cases hne : ∅ ∈ K
  · induction hn : #(univ.filter fun v => {v} ∈ K) using Nat.strong_induction_on generalizing K with
    | _ n ih =>
      by_cases hv : ∃ u, {u} ∈ K
      · obtain ⟨u, hu⟩ := hv
        obtain ⟨v, hvK, τ, hτ, hvτ, h1, -⟩ := exists_free_vertex hε hK hne h hu
        refine (collapses_tolerance_del hε hK hne h hτ hvτ h1 t).trans ?_
        refine ih _ ?_ (down_del hK v) (h.del v) ⟨hne, by simp⟩ rfl
        rw [← hn]
        refine card_lt_card ((ssubset_iff_of_subset fun w => ?_).mpr ⟨v, by simpa using hvK, ?_⟩)
        · exact fun h2 => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h2).2.1⟩
        · simp [UnexpectedParametersAcyclic.del]
      · refine isCollapsible_of_card_le fun F hF => ?_
        obtain ⟨η, hη, -, h2⟩ := hF
        rcases η.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
        · rw [sdiff_empty] at h2; omega
        · exact absurd ⟨a, hK _ hη _ (singleton_subset_iff.mpr ha)⟩ hv
  · have : tolerance K t = ∅ := by
      by_contra h1
      obtain ⟨F, η, hη, -⟩ := Set.nonempty_iff_ne_empty.mpr h1
      exact hne (hK _ hη _ (empty_subset _))
    rw [this]; exact Relation.ReflTransGen.refl

/-- **Theorem A.** If `K` is 1-collapsible, then `T_t(K)` is `(2t + 1)`-collapsible. -/
theorem theorem_A {K : Set (Finset V)} (hK : Down K) (h : IsCollapsible 1 K) (t : ℕ) :
    IsCollapsible (2 * t + 1) (tolerance K t) := by
  let o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hε := inc_orderSign (K := ℚ) o
  exact isCollapsible_tolerance_of_regLE hε hK (RegLE.of_isCollapsible hε hK h) t

end ToleranceOneLeray
