import Mathlib.Data.Finset.Sum
import Conjectures.UnexpectedParametersAcyclic.Stellar

/-!
# The barycentric subdivision of a Cohen–Macaulay or acyclic complex

The subdivision is obtained by stellar subdivisions at the faces, where larger faces come first.
All intermediate complexes live on the vertex set `V ⊕ Finset V`.
-/

namespace UnexpectedParametersAcyclic

open Finset HollebenSkeletonQuestions

/-! ### Injective maps of the vertices -/

section Transport

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {K : Type*} [Field K]

/-- The image of a family of faces under an injective map of the vertices. -/
def mapFamily (e : V ↪ W) (D : Set (Finset V)) : Set (Finset W) := (Finset.map e) '' D

/-- The signs on the smaller vertex set. -/
def pullSign (e : V ↪ W) (ε : W → Finset W → K) (v : V) (s : Finset V) : K := ε (e v) (s.map e)

omit [Fintype V] [Fintype W] in
theorem inc_pullSign (e : V ↪ W) {ε : W → Finset W → K} (hε : Inc ε) : Inc (pullSign e ε) where
  ne v s h := hε.ne _ _ (by simpa using h)
  anti u v s h1 h2 h3 := by
    have := hε.anti (e u) (e v) (s.map e) (fun h => h1 (e.injective h)) (by simpa using h2)
      (by simpa using h3)
    simpa only [pullSign, map_insert] using this

theorem boundary_map (e : V ↪ W) (ε : W → Finset W → K) {f : Finset W → K}
    (hf : ∀ t, f t ≠ 0 → ∃ s : Finset V, s.map e = t) (s : Finset V) :
    boundary ε f (s.map e) = boundary (pullSign e ε) (fun t => f (t.map e)) s := by
  rw [boundary_apply, boundary_apply]
  have h1 : sᶜ.map e ⊆ (s.map e)ᶜ := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
    simpa using hv
  rw [← sum_subset h1, sum_map]
  · exact sum_congr rfl fun v _ => by rw [pullSign, map_insert]
  · intro w hw hw'
    by_contra h
    obtain ⟨t, ht⟩ := hf _ (right_ne_zero_of_mul h)
    obtain ⟨v, -, rfl⟩ := mem_map.mp (ht ▸ mem_insert_self w _ : w ∈ t.map e)
    exact hw' (mem_map_of_mem e (by simpa using hw))

theorem exactAt_mapFamily (e : V ↪ W) (ε : W → Finset W → K) (D : Set (Finset V)) (j : ℕ) :
    ExactAt ε (mapFamily e D) j ↔ ExactAt (pullSign e ε) D j := by
  classical
  have hsupp : ∀ {j} {f : Finset W → K}, IsChainOn (mapFamily e D) j f →
      ∀ t, f t ≠ 0 → ∃ s : Finset V, s.map e = t := fun hf t ht => by
    obtain ⟨s, -, h⟩ := (hf t ht).1; exact ⟨s, h⟩
  have hpull : ∀ {j} {f : Finset W → K}, IsChainOn (mapFamily e D) j f →
      IsChainOn D j fun s => f (s.map e) := fun hf s hs => by
    obtain ⟨⟨t, ht, h⟩, h2⟩ := hf _ hs
    rw [map_inj] at h
    exact ⟨h ▸ ht, by simpa using h2⟩
  let ext : (Finset V → K) → Finset W → K := fun g =>
    Function.extend (Finset.map e) g (0 : Finset W → K)
  have hext : ∀ g s, ext g (s.map e) = g s := fun g s =>
    (map_injective e).extend_apply g (0 : Finset W → K) s
  have hext0 : ∀ g t, (¬ ∃ s : Finset V, s.map e = t) → ext g t = 0 := fun g t ht =>
    Function.extend_apply' g (0 : Finset W → K) t ht
  have hpush : ∀ {j} {g : Finset V → K}, IsChainOn D j g → IsChainOn (mapFamily e D) j (ext g) := by
    intro j g hg t ht
    by_cases h : ∃ s : Finset V, s.map e = t
    · obtain ⟨s, rfl⟩ := h
      rw [hext] at ht
      exact ⟨⟨s, (hg s ht).1, rfl⟩, by simpa using (hg s ht).2⟩
    · exact absurd (hext0 g t h) ht
  have hb0 : ∀ {f : Finset W → K}, (∀ t, f t ≠ 0 → ∃ s : Finset V, s.map e = t) →
      ∀ t, (¬ ∃ s : Finset V, s.map e = t) → boundary ε f t = 0 := by
    intro f hf t ht
    rw [boundary_apply]
    refine sum_eq_zero fun w _ => ?_
    by_contra h
    obtain ⟨s, hs⟩ := hf _ (right_ne_zero_of_mul h)
    obtain ⟨s', -, hs'⟩ := subset_map_iff.mp (hs ▸ subset_insert w t : t ⊆ s.map e)
    exact ht ⟨s', hs'.symm⟩
  constructor
  · intro h f hf h0
    obtain ⟨g, hg, hgf⟩ := h (ext f) (hpush hf) (by
      funext t
      by_cases ht : ∃ s : Finset V, s.map e = t
      · obtain ⟨s, rfl⟩ := ht
        rw [boundary_map e ε (hsupp (hpush hf))]
        simp only [hext]
        exact congrFun h0 s
      · exact hb0 (hsupp (hpush hf)) t ht)
    refine ⟨_, hpull hg, ?_⟩
    funext s
    rw [← boundary_map e ε (hsupp hg), hgf, hext]
  · intro h f hf h0
    obtain ⟨g, hg, hgf⟩ := h _ (hpull hf) (by
      funext s
      rw [← boundary_map e ε (hsupp hf), h0]; rfl)
    refine ⟨ext g, hpush hg, ?_⟩
    funext t
    by_cases ht : ∃ s : Finset V, s.map e = t
    · obtain ⟨s, rfl⟩ := ht
      rw [boundary_map e ε (hsupp (hpush hg))]
      simp only [hext]
      exact congrFun hgf s
    · rw [hb0 (hsupp (hpush hg)) t ht]
      by_contra h'
      exact ht (hsupp hf t (Ne.symm h'))

omit [Fintype V] [Fintype W] in
theorem lnk_mapFamily (e : V ↪ W) (D : Set (Finset V)) (σ : Finset V) :
    lnk (mapFamily e D) (σ.map e) = mapFamily e (lnk D σ) := by
  ext t
  constructor
  · rintro ⟨h1, s, hs, h2⟩
    obtain ⟨t', -, rfl⟩ := subset_map_iff.mp (h2 ▸ subset_union_left : t ⊆ s.map e)
    rw [← map_union, map_inj] at h2
    exact ⟨t', ⟨(disjoint_map e).mp h1, h2 ▸ hs⟩, rfl⟩
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    exact ⟨(disjoint_map e).mpr h1, _, h2, map_union _ _⟩

theorem cmUpTo_mapFamily (e : V ↪ W) (ε : W → Finset W → K) (D : Set (Finset V)) (m : ℕ) :
    CMUpTo ε (mapFamily e D) m ↔ CMUpTo (pullSign e ε) D m := by
  constructor
  · intro h σ hσ j hj
    rw [← exactAt_mapFamily, ← lnk_mapFamily]
    exact h _ ⟨σ, hσ, rfl⟩ j (by simpa using hj)
  · rintro h _ ⟨σ, hσ, rfl⟩ j hj
    rw [lnk_mapFamily, exactAt_mapFamily]
    exact h σ hσ j (by simpa using hj)

end Transport

/-! ### The intermediate complexes -/

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]

/-- The faces consist of a face of `D` that is not in `U` and a chain of faces in `U` above it. -/
def mixed (D : Set (Finset V)) (U : Finset (Finset V)) : Set (Finset (V ⊕ Finset V)) :=
  {s | s.toLeft ∈ D ∧ s.toLeft ∉ U ∧ (∀ G, .inr G ∈ s → G ∈ U ∧ s.toLeft ⊆ G) ∧
    ∀ G H, .inr G ∈ s → .inr H ∈ s → G ⊆ H ∨ H ⊆ G}

omit [Fintype V] [DecidableEq V] in
theorem toLeft_map_inl (s : Finset V) :
    (s.map .inl : Finset (V ⊕ Finset V)).toLeft = s := by ext; simp

omit [Fintype V] [DecidableEq V] in
theorem down_mixed {D : Set (Finset V)} (hD : Down D) {U : Finset (Finset V)}
    (hU : ∀ ρ ∈ U, ∀ τ ∈ D, ρ ⊆ τ → τ ∈ U) : Down (mixed D U) := by
  rintro s ⟨h1, h2, h3, h4⟩ t hts
  have hl : t.toLeft ⊆ s.toLeft := toLeft_subset_toLeft hts
  exact ⟨hD _ h1 _ hl, fun h => h2 (hU _ h _ h1 hl),
    fun G hG => ⟨(h3 G (hts hG)).1, hl.trans (h3 G (hts hG)).2⟩,
    fun G H hG hH => h4 G H (hts hG) (hts hH)⟩

omit [Fintype V] in
theorem mixed_insert {D : Set (Finset V)} (hD : Down D) {U : Finset (Finset V)}
    (hU : ∀ ρ ∈ U, ∀ τ ∈ D, ρ ⊆ τ → τ ∈ U) {σ : Finset V} (hσ : σ ∈ D) (hσU : σ ∉ U)
    (hmax : ∀ ρ ∈ D, σ ⊂ ρ → ρ ∈ U) :
    mixed D (insert σ U) = stellar (mixed D U) (σ.map .inl) (.inr σ) := by
  have hsub : ∀ s : Finset (V ⊕ Finset V), σ.map .inl ⊆ s ↔ σ ⊆ s.toLeft := fun s => by
    simp [subset_iff]
  ext s
  simp only [stellar, Set.mem_ofPred_eq, hsub]
  by_cases hs : Sum.inr σ ∈ s
  · rw [ite_eq_left hs]
    have hL : (s.erase (.inr σ) ∪ σ.map .inl).toLeft = s.toLeft ∪ σ := by ext x; simp
    have hR : ∀ G, Sum.inr G ∈ s.erase (.inr σ) ∪ σ.map .inl ↔ G ≠ σ ∧ .inr G ∈ s := fun G => by
      simp
    simp only [mixed, Set.mem_ofPred_eq, hL, hR, mem_insert, not_or]
    constructor
    · rintro ⟨h1, ⟨h2, h2'⟩, h3, h4⟩
      have hle := (h3 σ hs).2
      rw [union_eq_right.mpr hle]
      refine ⟨fun h => h2 (hle.antisymm h), hσ, hσU, fun G hG => ?_,
        fun G H hG hH => h4 G H hG.2 hH.2⟩
      have hGU := (h3 G hG.2).1.resolve_left hG.1
      exact ⟨hGU, (h4 σ G hs hG.2).resolve_right fun h => hσU (hU G hGU σ hσ h)⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      have he : s.toLeft ∪ σ = σ := by
        by_contra h
        exact h3 (hmax _ h2 (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_right, Ne.symm h⟩))
      have hle := union_eq_right.mp he
      rw [he] at h4
      refine ⟨hD _ hσ _ hle, ⟨fun h => h1 h.ge, fun h => hσU (hU _ h σ hσ hle)⟩, fun G hG => ?_,
        fun G H hG hH => ?_⟩
      · by_cases hGσ : G = σ
        · exact ⟨.inl hGσ, hGσ ▸ hle⟩
        · exact ⟨.inr (h4 G ⟨hGσ, hG⟩).1, hle.trans (h4 G ⟨hGσ, hG⟩).2⟩
      · by_cases hGσ : G = σ
        · by_cases hHσ : H = σ
          · exact .inl (hGσ.trans hHσ.symm).le
          · exact .inl (hGσ ▸ (h4 H ⟨hHσ, hH⟩).2)
        · by_cases hHσ : H = σ
          · exact .inr (hHσ ▸ (h4 G ⟨hGσ, hG⟩).2)
          · exact h5 G H ⟨hGσ, hG⟩ ⟨hHσ, hH⟩
  · rw [ite_eq_right hs]
    simp only [mixed, Set.mem_ofPred_eq, mem_insert, not_or]
    constructor
    · rintro ⟨h1, ⟨h2, h2'⟩, h3, h4⟩
      refine ⟨fun h => h2' (hmax _ h1 (Finset.ssubset_iff_subset_ne.mpr ⟨h, Ne.symm h2⟩)), h1, h2',
        fun G hG => ⟨(h3 G hG).1.resolve_left fun e => hs (e ▸ hG), (h3 G hG).2⟩, h4⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h2, ⟨fun h => h1 h.ge, h3⟩, fun G hG => ⟨.inr (h4 G hG).1, (h4 G hG).2⟩, h5⟩

/-- A property that is preserved by stellar subdivisions passes from a complex to its barycentric
subdivision. -/
theorem subdivision_induction (Γ : PreAbstractSimplicialComplex V)
    (P : Set (Finset (V ⊕ Finset V)) → Prop)
    (hP : ∀ (D : Set (Finset (V ⊕ Finset V))) σ b, Down D → σ ∈ D → σ.Nonempty →
      (∀ s ∈ D, b ∉ s) → P D → P (stellar D σ b))
    (h : P (mapFamily .inl (faces Γ))) :
    P (mapFamily ((Function.Embedding.subtype _).trans .inr) (faces (subdivision Γ))) := by
  classical
  have hD := down_faces Γ
  have hempty : ∅ ∈ faces Γ := Or.inl rfl
  have key : ∀ (n : ℕ) (U : Finset (Finset V)), (∀ ρ ∈ U, ρ ∈ faces Γ) → ∅ ∉ U →
      (∀ ρ ∈ U, ∀ τ ∈ faces Γ, ρ ⊆ τ → τ ∈ U) →
      #{ρ : Finset V | ρ ∈ faces Γ ∧ ρ.Nonempty ∧ ρ ∉ U} = n → P (mixed (faces Γ) U) →
      ∃ U' : Finset (Finset V), (∀ ρ, ρ ∈ U' ↔ ρ ∈ Γ) ∧ P (mixed (faces Γ) U') := by
    intro n
    induction n with
    | zero =>
      intro U h1 h2 _ hn hPU
      refine ⟨U, fun ρ => ⟨fun hρ => (h1 ρ hρ).resolve_left fun e => h2 (e ▸ hρ),
        fun hρ => ?_⟩, hPU⟩
      by_contra h'
      exact notMem_empty ρ (card_eq_zero.mp hn ▸ mem_filter.mpr
        ⟨mem_univ _, .inr hρ, (Γ.isRelLowerSet_faces hρ).1, h'⟩)
    | succ n ih =>
      intro U h1 h2 h3 hn hPU
      obtain ⟨σ, hσ, hmax⟩ := exists_max_image _ card (card_pos.mp (by rw [hn]; omega))
      obtain ⟨-, hσD, hσne, hσU⟩ := mem_filter.mp hσ
      have hup : ∀ ρ ∈ faces Γ, σ ⊂ ρ → ρ ∈ U := fun ρ hρ hlt => by
        by_contra h'
        have := hmax ρ (mem_filter.mpr ⟨mem_univ _, hρ, hσne.mono hlt.1, h'⟩)
        have := card_lt_card hlt
        omega
      refine ih (insert σ U) ?_ ?_ ?_ ?_ ?_
      · intro ρ hρ
        rcases mem_insert.mp hρ with rfl | hρ
        · exact hσD
        · exact h1 ρ hρ
      · rw [mem_insert, not_or]
        exact ⟨hσne.ne_empty.symm, h2⟩
      · intro ρ hρ τ hτ hle
        rcases mem_insert.mp hρ with rfl | hρ
        · by_cases he : ρ = τ
          · exact he ▸ mem_insert_self _ _
          · exact mem_insert_of_mem (hup τ hτ (Finset.ssubset_iff_subset_ne.mpr ⟨hle, he⟩))
        · exact mem_insert_of_mem (h3 ρ hρ τ hτ hle)
      · have : ({ρ : Finset V | ρ ∈ faces Γ ∧ ρ.Nonempty ∧ ρ ∉ insert σ U} : Finset _) =
            ({ρ : Finset V | ρ ∈ faces Γ ∧ ρ.Nonempty ∧ ρ ∉ U} : Finset _).erase σ := by
          ext ρ; simp only [mem_filter, mem_univ, true_and, mem_erase, mem_insert]; tauto
        rw [this, card_erase_of_mem hσ, hn]; rfl
      · rw [mixed_insert hD h3 hσD hσU hup]
        refine hP _ _ _ (down_mixed hD h3) ?_ (by simpa using hσne) ?_ hPU
        · refine ⟨?_, ?_, ?_, ?_⟩
          · rwa [toLeft_map_inl]
          · rwa [toLeft_map_inl]
          · intro G hG; simp at hG
          · intro G H hG; simp at hG
        · intro s hs hmem
          exact hσU (hs.2.2.1 σ hmem).1
  have h0 : mixed (faces Γ) ∅ = mapFamily .inl (faces Γ) := by
    ext s
    constructor
    · rintro ⟨h1, -, h3, -⟩
      refine ⟨s.toLeft, h1, ?_⟩
      ext x
      rcases x with x | G
      · simp
      · simpa using fun hG => (notMem_empty _ (h3 G hG).1)
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by rwa [toLeft_map_inl], by simp, fun G hG => by simp at hG,
        fun G H hG => by simp at hG⟩
  obtain ⟨U, hU, hPU⟩ := key _ ∅ (by simp) (by simp) (by simp) rfl (by rwa [h0])
  convert hPU using 1
  ext s
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hL : (c.map ((Function.Embedding.subtype (· ∈ Γ)).trans .inr) :
        Finset (V ⊕ Finset V)).toLeft = ∅ := by ext; simp
    have hc' : ∀ G ∈ c, ∀ H ∈ c, G.1 ⊆ H.1 ∨ H.1 ⊆ G.1 := by
      rcases hc with rfl | hc
      · simp
      · exact hc.2
    refine ⟨hL ▸ hempty, ?_, fun G hG => ?_, fun G H hG hH => ?_⟩
    · rw [hL, hU]
      exact fun h' => not_nonempty_empty (Γ.isRelLowerSet_faces h').1
    · obtain ⟨G', _, h'⟩ := mem_map.mp hG
      obtain rfl : G'.1 = G := by simpa using h'
      exact ⟨(hU _).mpr G'.2, hL ▸ empty_subset _⟩
    · obtain ⟨G', h1, h'⟩ := mem_map.mp hG
      obtain rfl : G'.1 = G := by simpa using h'
      obtain ⟨H', h2, h''⟩ := mem_map.mp hH
      obtain rfl : H'.1 = H := by simpa using h''
      exact hc' _ h1 _ h2
  · rintro ⟨h1, h2, h3, h4⟩
    have hL : s.toLeft = ∅ := by
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd ((hU _).mpr h1) h2
    refine ⟨univ.filter fun G : Γ => .inr G.1 ∈ s, ?_, ?_⟩
    · rcases (univ.filter fun G : Γ => Sum.inr G.1 ∈ s).eq_empty_or_nonempty with h | h
      · exact .inl h
      · exact .inr ⟨h, fun G hG H hH => h4 _ _ (mem_filter.mp hG).2 (mem_filter.mp hH).2⟩
    · ext x
      rcases x with x | G
      · have : Sum.inl x ∉ s := fun h => by
          have := mem_toLeft.mpr h
          rw [hL] at this
          exact notMem_empty _ this
        simp [this]
      · constructor
        · intro h
          obtain ⟨G', h1, h'⟩ := mem_map.mp h
          obtain rfl : G'.1 = G := by simpa using h'
          exact (mem_filter.mp h1).2
        · intro h
          exact mem_map.mpr ⟨⟨G, (hU _).mp (h3 G h).1⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

/-- Some system of signs exists on every vertex type. -/
theorem exists_inc (K : Type*) [Field K] (W : Type*) [Fintype W] [DecidableEq W] :
    ∃ ε : W → Finset W → K, Inc ε :=
  ⟨_, inc_orderSign (LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective)⟩

/-- The barycentric subdivision of an acyclic complex is acyclic. -/
theorem Acyclic.subdivision {Γ : PreAbstractSimplicialComplex V} (h : Acyclic K Γ) :
    Acyclic K (subdivision Γ) := by
  obtain ⟨ε, hε⟩ := exists_inc K (V ⊕ Finset V)
  rw [acyclic_iff (inc_pullSign _ hε)]
  intro j
  rw [← exactAt_mapFamily]
  refine subdivision_induction Γ (fun D => ExactAt ε D j)
    (fun _ _ _ hD hσ hne hb h => h.stellar hε hD hσ hne hb) ?_
  rw [exactAt_mapFamily]
  exact (acyclic_iff (inc_pullSign _ hε) Γ).mp h j

theorem CMUpTo.subdivision {ε : V ⊕ Finset V → Finset (V ⊕ Finset V) → K} (hε : Inc ε)
    {Γ : PreAbstractSimplicialComplex V} {m : ℕ} (h : CMUpTo (pullSign .inl ε) (faces Γ) m) :
    CMUpTo (pullSign ((Function.Embedding.subtype _).trans .inr) ε)
      (faces (subdivision Γ)) m := by
  rw [← cmUpTo_mapFamily] at h ⊢
  exact subdivision_induction Γ (fun D => CMUpTo ε D m)
    (fun _ _ _ hD hσ _ hb h => h.stellar hε hD hσ hb) h

end UnexpectedParametersAcyclic
