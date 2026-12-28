import Conjectures.UnexpectedParametersAcyclic.CohenMacaulay

/-!
# Stellar subdivisions

A stellar subdivision preserves the vanishing of homology and the Cohen–Macaulay property. The
barycentric subdivision is a sequence of stellar subdivisions.
-/

namespace UnexpectedParametersAcyclic

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] {ε : V → Finset V → K}

omit [Fintype V] in
theorem not_subset_union_iff {σ τ f : Finset V} : (¬ σ ⊆ τ ∪ f) ↔ ¬ σ \ f ⊆ τ := by
  simp only [subset_iff, mem_union, mem_sdiff]
  exact not_congr (forall_congr' fun x => by tauto)

/-- The stellar subdivision of `D` at the face `σ` with the new vertex `b`. -/
def stellar (D : Set (Finset V)) (σ : Finset V) (b : V) : Set (Finset V) :=
  {s | ¬ σ ⊆ s ∧ if b ∈ s then s.erase b ∪ σ ∈ D else s ∈ D}

theorem ExactAt.stellar (hε : Inc ε) {D : Set (Finset V)} (hD : Down D) {σ : Finset V} {b : V}
    (hσ : σ ∈ D) (hne : σ.Nonempty) (hb : ∀ s ∈ D, b ∉ s) {j : ℕ} (h : ExactAt ε D j) :
    ExactAt ε (stellar D σ b) j := by
  obtain ⟨x, hx⟩ := hne
  have hbσ := hb σ hσ
  rcases j with _ | i
  · refine exactAt_zero hε (v := b) ⟨fun h => ?_, ?_⟩
    · have := mem_singleton.mp (h hx)
      exact hbσ (this ▸ hx)
    · simpa using hσ
  let B : Set (Finset V) := {s | if b ∈ s then s.erase b ∪ σ ∈ D else s ∈ D}
  have hB : Down B := by
    intro s h2 t hts
    simp only [B, Set.mem_ofPred_eq] at h2 ⊢
    by_cases hbs : b ∈ s
    · rw [ite_eq_left hbs] at h2
      by_cases hbt : b ∈ t
      · rw [ite_eq_left hbt]
        exact hD _ h2 _ (union_subset_union_left (erase_subset_erase _ hts))
      · rw [ite_eq_right hbt]
        refine hD _ h2 _ (Subset.trans (fun x hx => ?_) subset_union_left)
        exact mem_erase.mpr ⟨fun e => hbt (e ▸ hx), hts hx⟩
    · rw [ite_eq_right hbs] at h2
      rw [ite_eq_right fun h => hbs (hts h)]
      exact hD _ h2 _ hts
  have hdel : del B b = D := by
    ext s
    constructor
    · rintro ⟨h1, h2⟩
      simpa [B, h2] using h1
    · intro hs
      have := hb s hs
      exact ⟨by simpa [B, this] using hs, this⟩
  have hBex : ExactAt ε B (i + 1) := by
    refine ExactAt.of_del_lnk hε hB (v := b) (by rwa [hdel]) (exactAt_cone hε (v := x) ?_ i)
    intro s hs
    obtain ⟨h1, h2⟩ := mem_lnk_singleton.mp hs
    have hbx : b ≠ x := fun e => hbσ (e ▸ hx)
    refine mem_lnk_singleton.mpr ⟨by simp [hbx, h1], ?_⟩
    simp only [B, Set.mem_ofPred_eq, mem_insert_self, ite_true, erase_insert h1] at h2 ⊢
    rw [erase_insert (by simp [hbx, h1]), insert_union, insert_eq_of_mem (mem_union_right _ hx)]
    exact h2
  intro z hz h0
  obtain ⟨w, hw, hwz⟩ := hBex z (fun s hs => ⟨(hz s hs).1.2, (hz s hs).2⟩) h0
  let p : Finset V → K := fun s => if σ ⊆ s ∧ b ∉ s then w s else 0
  have hp : ∀ s, b ∈ s → p s = 0 := fun s hs => by simp [p, hs]
  have hbp : ∀ s, b ∉ s → σ ⊆ s → boundary ε p s = - (ε b s * w (insert b s)) := by
    intro s hbs hσs
    have h1 : boundary ε w s = 0 := by
      rw [hwz]
      by_contra h'
      exact (hz s h').1.1 hσs
    rw [boundary_apply, ← add_sum_erase _ _ (mem_compl.mpr hbs)] at h1 ⊢
    rw [hp _ (mem_insert_self _ _), mul_zero, zero_add]
    rw [eq_neg_iff_add_eq_zero, add_comm, ← h1]
    congr 1
    refine sum_congr rfl fun u hu => ?_
    have hub : u ≠ b := (mem_erase.mp hu).1
    simp only [p]
    rw [ite_eq_left ⟨hσs.trans (subset_insert _ _), by simp [hub.symm, hbs]⟩]
  let w' := w - boundary ε (conePart ε b p)
  have hw' : w' = w - p + conePart ε b (boundary ε p) := by
    simp only [w']; rw [boundary_conePart hε hp]; abel
  refine ⟨w', fun s hs => ?_, by simp only [w']; rw [map_sub, boundary_boundary hε, sub_zero, hwz]⟩
  have hσs : ¬ σ ⊆ s := by
    intro h'
    refine hs ?_
    rw [hw']
    simp only [Pi.add_apply, Pi.sub_apply, conePart]
    by_cases hbs : b ∈ s
    · have h2 : σ ⊆ s.erase b := fun y hy => mem_erase.mpr ⟨fun e => hbσ (e ▸ hy), h' hy⟩
      rw [ite_eq_left hbs, hp s hbs, hbp _ (notMem_erase b s) h2, insert_erase hbs]
      have := hε.ne b _ (notMem_erase b s)
      field_simp
      ring
    · simp [hbs, p, h']
  suffices hsB : s ∈ B ∧ #s = i + 1 + 1 from ⟨⟨hσs, hsB.1⟩, hsB.2⟩
  by_cases hws : w s = 0
  swap
  · exact hw s hws
  have hps : p s = 0 := by simp [p, hσs]
  rw [hw'] at hs
  simp only [Pi.add_apply, Pi.sub_apply, hws, hps, sub_zero, zero_add, conePart] at hs
  by_cases hbs : b ∈ s
  swap
  · simp [hbs] at hs
  rw [ite_eq_left hbs] at hs
  have h3 := right_ne_zero_of_mul hs
  rw [boundary_apply] at h3
  obtain ⟨u, hu, h4⟩ := exists_ne_zero_of_sum_ne_zero h3
  have h5 := right_ne_zero_of_mul h4
  have h6 : σ ⊆ insert u (s.erase b) ∧ b ∉ insert u (s.erase b) := by
    by_contra h'; simp only [p] at h5; rw [ite_eq_right h'] at h5; exact h5 rfl
  simp only [p] at h5
  rw [ite_eq_left h6] at h5
  obtain ⟨h7, h8⟩ := hw _ h5
  constructor
  · simp only [B, Set.mem_ofPred_eq, ite_eq_right h6.2] at h7
    simp only [B, Set.mem_ofPred_eq, ite_eq_left hbs]
    exact hD _ h7 _ (union_subset (subset_insert _ _) h6.1)
  · rw [card_insert_of_notMem (mem_compl.mp hu), card_erase_of_mem hbs] at h8
    have := card_pos.mpr ⟨b, hbs⟩
    omega

/-- The join of `M` with the boundary of the simplex `α`. -/
def joinBoundary (M : Set (Finset V)) (α : Finset V) : Set (Finset V) :=
  {τ | ¬ α ⊆ τ ∧ τ \ α ∈ M}

omit [Fintype V] in
theorem down_joinBoundary {M : Set (Finset V)} (hM : Down M) (α : Finset V) :
    Down (joinBoundary M α) := fun _ hs _ hts =>
  ⟨fun h => hs.1 (h.trans hts), hM _ hs.2 _ (sdiff_subset_sdiff hts Subset.rfl)⟩

theorem exactAt_joinBoundary (hε : Inc ε) {M : Set (Finset V)} (hM : Down M) (h0 : ∅ ∈ M) {k : ℕ}
    (hk : ∀ i < k, ExactAt ε M i) : ∀ (α : Finset V), α.Nonempty → (∀ s ∈ M, Disjoint s α) →
    ∀ i, i + 1 < k + #α → ExactAt ε (joinBoundary M α) i := by
  intro α hα
  induction hα using Finset.Nonempty.cons_induction with
  | singleton v =>
    intro hd i hi
    have : joinBoundary M {v} = M := by
      ext τ
      simp only [joinBoundary, singleton_subset_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩; rwa [sdiff_singleton_eq_erase, erase_eq_of_notMem h1] at h2
      · intro h
        have h1 := disjoint_singleton_right.mp (hd τ h)
        exact ⟨h1, by rwa [sdiff_singleton_eq_erase, erase_eq_of_notMem h1]⟩
    rw [this]
    exact hk i (by simpa using hi)
  | cons v α hv hα ih =>
    intro hd i hi
    rw [cons_eq_insert] at hd hi ⊢
    obtain ⟨x, hx⟩ := hα
    have hxv : x ≠ v := fun e => hv (e ▸ hx)
    rcases i with _ | i
    · refine exactAt_zero hε (v := v)
        ⟨fun h => hxv (mem_singleton.mp (h (mem_insert_of_mem hx))), ?_⟩
      rwa [sdiff_eq_empty_iff_subset.mpr (by simp)]
    refine ExactAt.of_del_lnk hε (down_joinBoundary hM _) (v := v) ?_ ?_
    · refine exactAt_cone hε (v := x) (fun s hs => ?_) _
      have h1 : v ∉ insert x s := by simp [hxv.symm, hs.2]
      refine ⟨⟨fun h => h1 (h (mem_insert_self _ _)), ?_⟩, h1⟩
      rw [insert_sdiff_of_mem _ (mem_insert_of_mem hx)]
      exact hs.1.2
    · have : lnk (joinBoundary M (insert v α)) {v} = joinBoundary M α := by
        ext s
        rw [mem_lnk_singleton]
        simp only [joinBoundary, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun h => h2 (insert_subset_insert _ h), ?_⟩
          rwa [insert_sdiff_of_mem _ (mem_insert_self _ _), sdiff_insert_of_notMem h1] at h3
        · rintro ⟨h2, h3⟩
          have h1 : v ∉ s := fun h => by
            have := disjoint_left.mp (hd _ h3) (mem_sdiff.mpr ⟨h, hv⟩)
            exact this (mem_insert_self _ _)
          refine ⟨h1, fun h => h2 fun y hy => ?_, ?_⟩
          · exact (mem_insert.mp (h (mem_insert_of_mem hy))).resolve_left fun e => hv (e ▸ hy)
          · rwa [insert_sdiff_of_mem _ (mem_insert_self _ _), sdiff_insert_of_notMem h1]
      rw [this]
      refine ih (fun s hs => (hd s hs).mono_right (subset_insert _ _)) i ?_
      rw [card_insert_of_notMem hv] at hi
      omega

theorem CMUpTo.stellar (hε : Inc ε) {D : Set (Finset V)} (hD : Down D) {σ : Finset V} {b : V}
    (hσ : σ ∈ D) (hb : ∀ s ∈ D, b ∉ s) {m : ℕ} (h : CMUpTo ε D m) :
    CMUpTo ε (stellar D σ b) m := by
  have hbσ := hb σ hσ
  rintro f ⟨hf1, hf2⟩ j hj
  by_cases hbf : b ∈ f
  · rw [ite_eq_left hbf] at hf2
    have hα : (σ \ f).Nonempty := by
      rw [sdiff_nonempty]; exact hf1
    have hdj : ∀ s ∈ lnk D (f.erase b ∪ σ), Disjoint s (σ \ f) := fun s hs =>
      hs.1.mono_right (sdiff_subset.trans subset_union_right)
    have he : lnk (UnexpectedParametersAcyclic.stellar D σ b) f =
        joinBoundary (lnk D (f.erase b ∪ σ)) (σ \ f) := by
      ext τ
      simp only [lnk, UnexpectedParametersAcyclic.stellar, joinBoundary, Set.mem_ofPred_eq,
        mem_union, hbf, or_true, ite_true]
      have e1 : (¬ σ ⊆ τ ∪ f) ↔ ¬ σ \ f ⊆ τ := by
        exact not_subset_union_iff
      rw [e1]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hbτ : b ∉ τ := fun h => disjoint_left.mp h1 h hbf
        refine ⟨h2, ?_, ?_⟩
        · rw [disjoint_left]
          intro y hy hy'
          simp only [mem_sdiff, not_and, not_not, mem_union, mem_erase] at hy hy'
          rcases hy' with hy' | hy'
          · exact disjoint_left.mp h1 hy.1 hy'.2
          · exact disjoint_left.mp h1 hy.1 (hy.2 hy')
        · refine hD _ h3 _ fun y hy => ?_
          simp only [mem_sdiff, mem_union, mem_erase] at hy ⊢
          by_cases hyb : y = b
          · subst hyb; tauto
          · tauto
      · rintro ⟨h2, h1, h3⟩
        have hτf : Disjoint τ f := by
          rw [disjoint_left]
          intro y hy hyf
          have hy1 : y ∈ τ \ (σ \ f) := by simp [hy, hyf]
          by_cases hyb : y = b
          · subst hyb
            exact hb _ h3 (mem_union_left _ hy1)
          · exact disjoint_left.mp h1 hy1 (by simp [hyb, hyf])
        refine ⟨hτf, h2, hD _ h3 _ fun y hy => ?_⟩
        simp only [mem_sdiff, mem_union, mem_erase] at hy ⊢
        tauto
    rw [he]
    refine exactAt_joinBoundary hε (hD.link _) (empty_mem_lnk hf2) (k := m - #(f.erase b ∪ σ))
      (fun i hi => h _ hf2 i (by omega)) _ hα hdj j ?_
    have h1 : f.erase b ∪ σ = f.erase b ∪ σ \ f := by
      ext y
      simp only [mem_union, mem_erase, mem_sdiff]
      by_cases hyb : y = b
      · subst hyb; simp [hbσ]
      · tauto
    have h2 : #(f.erase b ∪ σ) = #f - 1 + #(σ \ f) := by
      rw [h1, card_union_of_disjoint (disjoint_sdiff.mono_left (erase_subset _ _)),
        card_erase_of_mem hbf]
    have := card_pos.mpr ⟨b, hbf⟩
    have := card_pos.mpr hα
    omega
  · rw [ite_eq_right hbf] at hf2
    by_cases hu : f ∪ σ ∈ D
    · have he : lnk (UnexpectedParametersAcyclic.stellar D σ b) f =
          UnexpectedParametersAcyclic.stellar (lnk D f) (σ \ f) b := by
        ext τ
        simp only [lnk, UnexpectedParametersAcyclic.stellar, Set.mem_ofPred_eq,
          mem_union, hbf, or_false]
        have e1 : (¬ σ ⊆ τ ∪ f) ↔ ¬ σ \ f ⊆ τ := by
          exact not_subset_union_iff
        rw [e1]
        by_cases hbτ : b ∈ τ
        · simp only [hbτ, ite_true]
          have e2 : (τ ∪ f).erase b ∪ σ = τ.erase b ∪ σ \ f ∪ f := by
            ext y
            simp only [mem_union, mem_erase, mem_sdiff]
            by_cases hyb : y = b
            · subst hyb; simp [hbσ, hbf]
            · tauto
          rw [e2, disjoint_union_left]
          have e3 : Disjoint (τ.erase b) f ↔ Disjoint τ f := by
            constructor
            · intro h'
              rw [disjoint_left] at h' ⊢
              intro y hy hyf
              exact h' (mem_erase.mpr ⟨fun e => hbf (e ▸ hyf), hy⟩) hyf
            · exact fun h' => h'.mono_left (erase_subset _ _)
          rw [e3]
          have : Disjoint (σ \ f) f := sdiff_disjoint
          tauto
        · simp only [hbτ, ite_false]
          tauto
      rw [he]
      exact (h f hf2 j hj).stellar hε (hD.link _)
        ⟨sdiff_disjoint, by rwa [sdiff_union_self_eq_union, union_comm]⟩
        (sdiff_nonempty.mpr hf1) fun s hs h' => hb _ hs.2 (mem_union_left _ h')
    · have he : lnk (UnexpectedParametersAcyclic.stellar D σ b) f = lnk D f := by
        ext τ
        simp only [lnk, UnexpectedParametersAcyclic.stellar, Set.mem_ofPred_eq,
          mem_union, hbf, or_false]
        refine and_congr_right fun hd => ?_
        by_cases hbτ : b ∈ τ
        · simp only [hbτ, ite_true]
          refine iff_of_false (fun h' => hu (hD _ h'.2 _ ?_)) fun h' => hb _ h' (by simp [hbτ])
          refine union_subset_union_left fun y hy => ?_
          exact mem_erase.mpr ⟨fun e => hbf (e ▸ hy), mem_union_right _ hy⟩
        · simp only [hbτ, ite_false]
          refine ⟨fun h' => h'.2, fun h' => ⟨fun h2 => hu (hD _ h' _ ?_), h'⟩⟩
          exact union_subset subset_union_right h2
      rw [he]
      exact h f hf2 j hj

end UnexpectedParametersAcyclic
