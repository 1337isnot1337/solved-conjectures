import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic

/-!
# Bell–Skandera: complexes, joins and the Kruskal–Katona criterion

A finite simplicial complex is modelled as a finite family `K : Finset (Finset ℕ)` closed under
taking subsets (the empty face is then automatically a member as soon as `K` is nonempty).
`Realizable a` says that some complex has exactly `a j` faces of cardinality `j` for every `j`.

* `realizable_join`: realizable sequences are closed under convolution (joins on disjoint
  vertex sets).
* `minShadow h n`: the least size of the shadow of a family of `n` distinct `h`-subsets of `ℕ`.
* `realizable_of_minShadow_le`: the Kruskal–Katona sufficiency direction. If `a 0 = 1`, `a` has
  finite support and `minShadow (j+1) (a (j+1)) ≤ a j` for every `j`, then `a` is realizable.
  This uses Mathlib's `Finset.kruskal_katona` for colex initial segments.
* Upper bounds for `minShadow`: subadditivity, the complete family and the cone
  construction (`minShadowOn` is the same minimum over families inside `range N`).
-/

namespace BellSkandera

open Finset
open scoped FinsetFamily

/-- `K` is a finite simplicial complex on the vertex set `ℕ`: a finite family of finite sets that
is closed under subsets. -/
def IsComplex (K : Finset (Finset ℕ)) : Prop := ∀ s ∈ K, ∀ t ⊆ s, t ∈ K

/-- The sequence `a` is the face-number sequence (empty face included, index = cardinality) of a
finite simplicial complex. -/
def Realizable (a : ℕ → ℕ) : Prop :=
  ∃ K : Finset (Finset ℕ), IsComplex K ∧ ∀ j, #{s ∈ K | #s = j} = a j

/-! ### Joins -/

/-- Shift a finite set of naturals by `M`. -/
def shiftSet (M : ℕ) (t : Finset ℕ) : Finset ℕ := t.map (addLeftEmbedding M)

lemma mem_shiftSet {M : ℕ} {t : Finset ℕ} {x : ℕ} : x ∈ shiftSet M t ↔ M ≤ x ∧ x - M ∈ t := by
  simp only [shiftSet, mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩; simp [hy]
  · rintro ⟨h1, h2⟩; exact ⟨x - M, h2, by simp; omega⟩

lemma card_shiftSet (M : ℕ) (t : Finset ℕ) : #(shiftSet M t) = #t := by simp [shiftSet]

lemma shiftSet_injective (M : ℕ) : Function.Injective (shiftSet M) := by
  intro s t h; exact Finset.map_injective _ h

/-- Any finite family of finite sets of naturals lies inside `range M` for some `M`. -/
lemma exists_bound (K : Finset (Finset ℕ)) : ∃ M, ∀ s ∈ K, ∀ x ∈ s, x < M := by
  refine ⟨(K.sup id).sup id + 1, fun s hs x hx => ?_⟩
  have h1 : s ≤ K.sup id := Finset.le_sup (f := id) hs
  have h2 : x ≤ (K.sup id).sup id := Finset.le_sup (f := id) (h1 hx)
  exact Nat.lt_succ_of_le h2

theorem realizable_join {a b : ℕ → ℕ} (ha : Realizable a) (hb : Realizable b) :
    Realizable (fun j => ∑ x ∈ Finset.antidiagonal j, a x.1 * b x.2) := by
  obtain ⟨K₁, hK₁, ha⟩ := ha
  obtain ⟨K₂, hK₂, hb⟩ := hb
  obtain ⟨M, hM⟩ := exists_bound K₁
  let F : Finset ℕ × Finset ℕ → Finset ℕ := fun p => p.1 ∪ shiftSet M p.2
  have hdisj : ∀ s ∈ K₁, ∀ t : Finset ℕ, Disjoint s (shiftSet M t) := by
    intro s hs t
    rw [Finset.disjoint_left]
    intro x hx hx'
    have := hM s hs x hx
    have := (mem_shiftSet.1 hx').1
    omega
  -- recover the two parts
  have hpart1 : ∀ s ∈ K₁, ∀ t, (F (s, t)).filter (· < M) = s := by
    intro s hs t
    ext x
    simp only [F, mem_filter, mem_union, mem_shiftSet]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact h
      · omega
    · intro hx; exact ⟨Or.inl hx, hM s hs x hx⟩
  have hpart2 : ∀ s ∈ K₁, ∀ t, (F (s, t)).filter (fun x => M ≤ x) = shiftSet M t := by
    intro s hs t
    ext x
    simp only [F, mem_filter, mem_union]
    constructor
    · rintro ⟨h | h, hx⟩
      · have := hM s hs x h; omega
      · exact h
    · intro hx; exact ⟨Or.inr hx, (mem_shiftSet.1 hx).1⟩
  have hinj : Set.InjOn F (K₁ ×ˢ K₂ : Finset _) := by
    rintro ⟨s, t⟩ hst ⟨s', t'⟩ hst' heq
    simp only [mem_coe, mem_product] at hst hst'
    have h1 := hpart1 s hst.1 t
    have h1' := hpart1 s' hst'.1 t'
    have h2 := hpart2 s hst.1 t
    have h2' := hpart2 s' hst'.1 t'
    rw [heq] at h1 h2
    rw [h1] at h1'
    rw [h2] at h2'
    exact Prod.ext h1' (shiftSet_injective M h2')
  refine ⟨(K₁ ×ˢ K₂).image F, ?_, ?_⟩
  · -- closed under subsets
    intro u hu v hv
    simp only [mem_image, mem_product] at hu ⊢
    obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ := hu
    refine ⟨(v.filter (· < M), (v.filter (fun x => M ≤ x)).image (fun x => x - M)), ⟨?_, ?_⟩, ?_⟩
    · apply hK₁ s hs
      intro x hx
      simp only [mem_filter] at hx
      have := hv hx.1
      simp only [F, mem_union, mem_shiftSet] at this
      rcases this with h | h
      · exact h
      · omega
    · apply hK₂ t ht
      intro x hx
      simp only [mem_image, mem_filter] at hx
      obtain ⟨y, ⟨hy, hMy⟩, rfl⟩ := hx
      have := hv hy
      simp only [F, mem_union, mem_shiftSet] at this
      rcases this with h | h
      · have := hM s hs y h; omega
      · exact h.2
    · ext x
      simp only [F, mem_union, mem_filter, mem_shiftSet, mem_image]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hMx, y, ⟨hy, hMy⟩, hyx⟩)
        · exact hx
        · have : y = x := by omega
          rw [← this]; exact hy
      · intro hx
        by_cases h : x < M
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨by omega, x, ⟨hx, by omega⟩, rfl⟩
  · intro j
    rw [Finset.filter_image, Finset.card_image_of_injOn (hinj.mono (by
      intro p hp; simp only [coe_filter] at hp; exact hp.1))]
    have hcardF : ∀ p ∈ K₁ ×ˢ K₂, #(F p) = #p.1 + #p.2 := by
      rintro ⟨s, t⟩ hp
      simp only [mem_product] at hp
      simp only [F]
      rw [card_union_of_disjoint (hdisj s hp.1 t), card_shiftSet]
    rw [Finset.filter_congr (p := fun p => #(F p) = j) (q := fun p => #p.1 + #p.2 = j)
      (fun p hp => by rw [hcardF p hp])]
    have hset : (K₁ ×ˢ K₂).filter (fun p => #p.1 + #p.2 = j) =
        (antidiagonal j).biUnion
          (fun x => K₁.filter (fun s => #s = x.1) ×ˢ K₂.filter (fun t => #t = x.2)) := by
      ext ⟨s, t⟩
      simp only [mem_filter, mem_product, mem_biUnion, mem_antidiagonal]
      constructor
      · rintro ⟨⟨hs, ht⟩, h⟩; exact ⟨(#s, #t), h, ⟨hs, rfl⟩, ⟨ht, rfl⟩⟩
      · rintro ⟨x, hx, ⟨hs, h1⟩, ⟨ht, h2⟩⟩; exact ⟨⟨hs, ht⟩, by rw [h1, h2]; exact hx⟩
    rw [hset, card_biUnion]
    · apply sum_congr rfl
      intro x _
      rw [card_product, ha, hb]
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨s, t⟩ h1 h2
      simp only [mem_product, mem_filter] at h1 h2
      apply hxy
      exact Prod.ext (h1.1.2.symm.trans h2.1.2) (h1.2.2.symm.trans h2.2.2)

/-! ### Minimal shadows -/

/-- The possible shadow sizes of families of `n` distinct `h`-subsets of `range N`. -/
def shadowSizesOn (N h n : ℕ) : Set ℕ :=
  {m | ∃ A : Finset (Finset ℕ), A ⊆ powersetCard h (range N) ∧ #A = n ∧ #(∂ A) = m}

/-- The least shadow size of a family of `n` distinct `h`-subsets of `range N`
(junk value `0` when `n > N.choose h`). -/
noncomputable def minShadowOn (N h n : ℕ) : ℕ := sInf (shadowSizesOn N h n)

/-- The least shadow size of a family of `n` distinct `h`-element sets of naturals
(junk value `0` if there is no such family, i.e. `h = 0` and `n ≥ 2`). -/
noncomputable def minShadow (h n : ℕ) : ℕ := sInf {m | ∃ N, m ∈ shadowSizesOn N h n}

lemma minShadowOn_le {N h : ℕ} {A : Finset (Finset ℕ)} (hA : A ⊆ powersetCard h (range N)) :
    minShadowOn N h #A ≤ #(∂ A) :=
  Nat.sInf_le ⟨A, hA, rfl, rfl⟩

lemma minShadow_le {N h : ℕ} {A : Finset (Finset ℕ)} (hA : A ⊆ powersetCard h (range N)) :
    minShadow h #A ≤ #(∂ A) :=
  Nat.sInf_le ⟨N, A, hA, rfl, rfl⟩

lemma shadowSizesOn_nonempty {N h n : ℕ} (hn : n ≤ N.choose h) :
    (shadowSizesOn N h n).Nonempty := by
  obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq (s := powersetCard h (range N)) (n := n)
    (by rw [card_powersetCard, card_range]; exact hn)
  exact ⟨_, A, hA, hcard, rfl⟩

lemma exists_minShadowOn {N h n : ℕ} (hn : n ≤ N.choose h) :
    ∃ A : Finset (Finset ℕ), A ⊆ powersetCard h (range N) ∧ #A = n ∧
      #(∂ A) = minShadowOn N h n :=
  Nat.sInf_mem (shadowSizesOn_nonempty hn)

lemma minShadow_le_minShadowOn {N h n : ℕ} (hn : n ≤ N.choose h) :
    minShadow h n ≤ minShadowOn N h n := by
  obtain ⟨A, hA, rfl, h2⟩ := exists_minShadowOn hn
  rw [← h2]; exact minShadow_le hA

lemma le_choose_add (n h : ℕ) (hh : 1 ≤ h) : n ≤ (n + h).choose h := by
  induction h, hh using Nat.le_induction with
  | base => simp
  | succ h hh ih =>
    rw [show n + (h + 1) = (n + h) + 1 by ring, Nat.choose_succ_succ]
    omega

lemma exists_minShadow {h n : ℕ} (hh : 1 ≤ h) :
    ∃ N, ∃ A : Finset (Finset ℕ), A ⊆ powersetCard h (range N) ∧ #A = n ∧
      #(∂ A) = minShadow h n := by
  have hne : {m | ∃ N, m ∈ shadowSizesOn N h n}.Nonempty := by
    obtain ⟨m, hm⟩ := shadowSizesOn_nonempty (le_choose_add n h hh)
    exact ⟨m, _, hm⟩
  obtain ⟨N, A, hA, h1, h2⟩ := Nat.sInf_mem hne
  exact ⟨N, A, hA, h1, h2⟩

/-! ### Transport to `Fin N` and the Kruskal–Katona sufficiency direction -/

lemma shadow_map_mapEmbedding {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    (𝒜 : Finset (Finset α)) :
    ∂ (𝒜.map (mapEmbedding f).toEmbedding) = (∂ 𝒜).map (mapEmbedding f).toEmbedding := by
  ext t
  simp only [mem_shadow_iff, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  constructor
  · rintro ⟨s, ⟨s₀, hs₀, rfl⟩, a, ha, rfl⟩
    obtain ⟨b, hb, rfl⟩ := mem_map.1 ha
    exact ⟨s₀.erase b, ⟨s₀, hs₀, b, hb, rfl⟩, by rw [map_erase]⟩
  · rintro ⟨u, ⟨s₀, hs₀, b, hb, rfl⟩, rfl⟩
    exact ⟨s₀.map f, ⟨s₀, hs₀, rfl⟩, f b, mem_map_of_mem f hb, by rw [map_erase]⟩

/-- Colex initial segments of every admissible size exist. -/
lemma exists_isInitSeg (N r n : ℕ) (hn : n ≤ N.choose r) :
    ∃ C : Finset (Finset (Fin N)), Colex.IsInitSeg C r ∧ #C = n := by
  induction n with
  | zero => exact ⟨∅, Colex.isInitSeg_empty, rfl⟩
  | succ n ih =>
    obtain ⟨C, hC, hcard⟩ := ih (by omega)
    have hlt : #C < #(powersetCard r (univ : Finset (Fin N))) := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]; omega
    have hsub : C ⊆ powersetCard r univ := by
      intro s hs; rw [mem_powersetCard]; exact ⟨subset_univ _, hC.1 hs⟩
    have hne : (powersetCard r (univ : Finset (Fin N)) \ C).Nonempty := by
      rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
      intro h
      exact absurd (card_le_card h) (not_le.2 hlt)
    obtain ⟨t, ht, htmin⟩ := exists_min_image _ toColex hne
    rw [mem_sdiff, mem_powersetCard] at ht
    refine ⟨insert t C, ⟨?_, ?_⟩, ?_⟩
    · intro s hs
      rw [coe_insert, Set.mem_insert_iff] at hs
      rcases hs with rfl | hs
      · exact ht.1.2
      · exact hC.1 hs
    · intro s u hs hu
      rw [mem_insert] at hs ⊢
      rcases hs with rfl | hs
      · by_contra hcon
        push Not at hcon
        have := htmin u (by rw [mem_sdiff, mem_powersetCard]; exact ⟨⟨subset_univ _, hu.2⟩, hcon.2⟩)
        exact absurd hu.1 (not_lt.2 this)
      · exact Or.inr (hC.2 hs hu)
    · rw [card_insert_of_notMem ht.2, hcard]

/-- Pull back a family of subsets of `range N` to a family of subsets of `Fin N`. -/
lemma exists_fin_preimage {N h : ℕ} {A : Finset (Finset ℕ)} (hA : A ⊆ powersetCard h (range N)) :
    ∃ A' : Finset (Finset (Fin N)), A'.map (mapEmbedding Fin.valEmbedding).toEmbedding = A ∧
      ((A' : Set (Finset (Fin N))).Sized h) := by
  classical
  refine ⟨A.image (fun s => univ.filter (fun i : Fin N => (i : ℕ) ∈ s)), ?_, ?_⟩
  · have key : ∀ s ∈ A, (univ.filter (fun i : Fin N => (i : ℕ) ∈ s)).map Fin.valEmbedding = s := by
      intro s hs
      have hs' := mem_powersetCard.1 (hA hs)
      ext x
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        have := mem_range.1 (hs'.1 hx)
        exact ⟨⟨x, this⟩, hx, rfl⟩
    ext s
    simp only [mem_map, mem_image, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨s₀, hs₀, rfl⟩, rfl⟩; rw [key s₀ hs₀]; exact hs₀
    · intro hs; exact ⟨_, ⟨s, hs, rfl⟩, key s hs⟩
  · intro s hs
    simp only [coe_image, Set.mem_image, mem_coe] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := hs
    have hs' := mem_powersetCard.1 (hA hs₀)
    rw [← hs'.2]
    have : (univ.filter (fun i : Fin N => (i : ℕ) ∈ s₀)).map Fin.valEmbedding = s₀ := by
      ext x
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        exact ⟨⟨x, mem_range.1 (hs'.1 hx)⟩, hx, rfl⟩
    conv_rhs => rw [← this]
    rw [card_map]

/-- **Kruskal–Katona, sufficiency.** A finitely supported sequence with `a 0 = 1` whose adjacent
terms satisfy `minShadow (j+1) (a (j+1)) ≤ a j` is the face-number sequence of a complex. -/
theorem realizable_of_minShadow_le (a : ℕ → ℕ) (h0 : a 0 = 1) (D : ℕ)
    (hD : ∀ j, D < j → a j = 0) (hsh : ∀ j, minShadow (j + 1) (a (j + 1)) ≤ a j) :
    Realizable a := by
  classical
  have hex := fun j : ℕ => exists_minShadow (h := j + 1) (n := a (j + 1)) (by omega)
  choose Nf Af hAf hAcard hAsh using hex
  set N := (∑ j ∈ range (D + 1), Nf j) + 1 with hN
  have hNf : ∀ j, j ≤ D → Nf j ≤ N := by
    intro j hj
    have : Nf j ≤ ∑ j ∈ range (D + 1), Nf j :=
      single_le_sum (f := Nf) (fun _ _ => Nat.zero_le _) (mem_range.2 (Nat.lt_succ_of_le hj))
    rw [hN]; omega
  have hAN : ∀ j, j ≤ D → Af j ⊆ powersetCard (j + 1) (range N) := by
    intro j hj
    exact (hAf j).trans (powersetCard_mono (range_subset_range.2 (hNf j hj)))
  have hle : ∀ j, a j ≤ N.choose j := by
    intro j
    rcases j with _ | j
    · simp [h0]
    · by_cases hj : j + 1 ≤ D
      · rw [← hAcard j]
        have := card_le_card (hAN j (by omega))
        rwa [card_powersetCard, card_range] at this
      · rw [hD (j + 1) (by omega)]; exact Nat.zero_le _
  have hC := fun j => exists_isInitSeg N j (a j) (hle j)
  choose C hCinit hCcard using hC
  -- the shadow of each level lies in the previous level
  have hstep : ∀ j, ∂ (C (j + 1)) ⊆ C j := by
    intro j
    by_cases hj : j + 1 ≤ D
    · obtain ⟨A', hA'map, hA'sized⟩ := exists_fin_preimage (hAN j (by omega))
      have hcardA' : #A' = a (j + 1) := by
        rw [← hAcard j, ← hA'map, card_map]
      have hshA' : #(∂ A') = minShadow (j + 1) (a (j + 1)) := by
        rw [← hAsh j, ← hA'map, shadow_map_mapEmbedding, card_map]
      have hkk := kruskal_katona hA'sized (by rw [hCcard, hcardA']) (hCinit (j + 1))
      have hseg : Colex.IsInitSeg (∂ (C (j + 1))) j := by
        simpa using (hCinit (j + 1)).shadow
      rcases hseg.total (hCinit j) with h | h
      · exact h
      · have h1 : #(C j) ≤ #(∂ (C (j + 1))) := card_le_card h
        have h2 : #(∂ (C (j + 1))) ≤ #(C j) := by
          rw [hCcard j]; exact hkk.trans (hshA' ▸ hsh j)
        exact (eq_of_subset_of_card_le h h2).symm ▸ subset_refl _
    · have : C (j + 1) = ∅ := by
        rw [← card_eq_zero, hCcard, hD (j + 1) (by omega)]
      rw [this, shadow_empty]; exact empty_subset _
  -- downward closure inside the levels
  have hdown : ∀ m j (s t : Finset (Fin N)), s ∈ C j → t ⊆ s → #s - #t = m → t ∈ C #t := by
    intro m
    induction m with
    | zero =>
      intro j s t hs hts hm
      have hst : t = s := eq_of_subset_of_card_le hts (by omega)
      subst hst
      rw [(hCinit j).1 hs]; exact hs
    | succ m ih =>
      intro j s t hs hts hm
      have hssub : t ⊂ s := by
        refine ssubset_of_subset_of_ne hts ?_
        rintro rfl; omega
      obtain ⟨x, hxs, hxt⟩ := exists_of_ssubset hssub
      have hsj := (hCinit j).1 hs
      have hj : 1 ≤ j := by
        rw [← hsj]; exact card_pos.2 ⟨x, hxs⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hu : s.erase x ∈ C j' := hstep j' (erase_mem_shadow hs hxs)
      refine ih j' (s.erase x) t hu ?_ ?_
      · intro y hy
        exact mem_erase.2 ⟨fun h => hxt (h ▸ hy), hts hy⟩
      · rw [card_erase_of_mem hxs]; omega
  set K' : Finset (Finset (Fin N)) := (range (D + 1)).biUnion C with hK'
  have hmemK' : ∀ s, s ∈ K' ↔ #s ≤ D ∧ s ∈ C #s := by
    intro s
    rw [hK', mem_biUnion]
    constructor
    · rintro ⟨j, hj, hs⟩
      have := (hCinit j).1 hs
      rw [this]; exact ⟨by rw [mem_range] at hj; omega, hs⟩
    · rintro ⟨h1, h2⟩; exact ⟨#s, mem_range.2 (by omega), h2⟩
  let E := (mapEmbedding (Fin.valEmbedding (n := N))).toEmbedding
  refine ⟨K'.map E, ?_, ?_⟩
  · intro s hs t hts
    rw [mem_map] at hs
    obtain ⟨s', hs', rfl⟩ := hs
    rw [hmemK'] at hs'
    -- pull back `t`
    set t' : Finset (Fin N) := s'.filter (fun i => (i : ℕ) ∈ t) with ht'
    have htt' : t'.map Fin.valEmbedding = t := by
      ext x
      simp only [ht', mem_map, mem_filter, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨i, ⟨_, hi⟩, rfl⟩; exact hi
      · intro hx
        have := hts hx
        simp only [E, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map,
          Fin.valEmbedding_apply] at this
        obtain ⟨i, hi, rfl⟩ := this
        exact ⟨i, ⟨hi, hx⟩, rfl⟩
    have ht's : t' ⊆ s' := filter_subset _ _
    have hmem := hdown _ _ s' t' hs'.2 ht's rfl
    rw [mem_map]
    refine ⟨t', (hmemK' t').2 ⟨(card_le_card ht's).trans hs'.1, hmem⟩, ?_⟩
    simp only [E, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]; exact htt'
  · intro j
    have hfilt : (K'.map E).filter (fun s => #s = j) = (K'.filter (fun s => #s = j)).map E := by
      rw [filter_map]
      congr 1
      apply filter_congr
      intro s _
      simp [E]
    rw [hfilt, card_map]
    by_cases hj : j ≤ D
    · have : K'.filter (fun s => #s = j) = C j := by
        ext s
        rw [mem_filter, hmemK']
        constructor
        · rintro ⟨⟨_, h⟩, rfl⟩; exact h
        · intro hs
          have := (hCinit j).1 hs
          exact ⟨⟨by omega, this ▸ hs⟩, this⟩
      rw [this, hCcard]
    · rw [hD j (by omega)]
      rw [card_eq_zero, filter_eq_empty_iff]
      intro s hs
      have := ((hmemK' s).1 hs).1
      omega

/-! ### Upper bounds for minimal shadows -/

lemma shadow_powersetCard_subset (h : ℕ) (S : Finset ℕ) :
    ∂ (powersetCard (h + 1) S) ⊆ powersetCard h S := by
  intro t ht
  rw [mem_shadow_iff] at ht
  obtain ⟨s, hs, a, ha, rfl⟩ := ht
  rw [mem_powersetCard] at hs ⊢
  exact ⟨(erase_subset _ _).trans hs.1, by rw [card_erase_of_mem ha, hs.2]; rfl⟩

lemma minShadowOn_complete (N h : ℕ) :
    minShadowOn N (h + 1) (N.choose (h + 1)) ≤ N.choose h := by
  have := minShadowOn_le (subset_refl (powersetCard (h + 1) (range N)))
  rw [card_powersetCard, card_range] at this
  refine this.trans ?_
  have := card_le_card (shadow_powersetCard_subset h (range N))
  rwa [card_powersetCard, card_range] at this

lemma minShadowOn_le_of_le {N N' h n : ℕ} (hNN : N ≤ N') (hn : n ≤ N.choose h) :
    minShadowOn N' h n ≤ minShadowOn N h n := by
  obtain ⟨A, hA, rfl, h2⟩ := exists_minShadowOn hn
  rw [← h2]
  exact minShadowOn_le (hA.trans (powersetCard_mono (range_subset_range.2 hNN)))

/-- The cone construction: all `(h+1)`-subsets of `range N`, together with the sets `G ∪ {N}`
for a family `G` of `u` subsets of size `h` of `range N`. -/
lemma minShadowOn_cone {N h u : ℕ} (hu : u ≤ N.choose h) :
    minShadowOn (N + 1) (h + 1) (N.choose (h + 1) + u) ≤ N.choose h + minShadowOn N h u := by
  obtain ⟨G, hG, hGcard, hGsh⟩ := exists_minShadowOn hu
  have hNG : ∀ g ∈ G, N ∉ g := by
    intro g hg hN
    have := (mem_powersetCard.1 (hG hg)).1 hN
    simp at this
  have hNG' : ∀ g ∈ ∂ G, N ∉ g := by
    intro g hg hN
    obtain ⟨s, hs, hgs⟩ := exists_subset_of_mem_shadow hg
    exact hNG s hs (hgs hN)
  set F := powersetCard (h + 1) (range N) ∪ G.image (insert N) with hF
  have hinj : Set.InjOn (insert N) (G : Set (Finset ℕ)) := by
    intro g hg g' hg' heq
    have h1 := congrArg (fun s => s.erase N) heq
    rwa [erase_insert (hNG g hg), erase_insert (hNG g' hg')] at h1
  have hdisj : Disjoint (powersetCard (h + 1) (range N)) (G.image (insert N)) := by
    rw [disjoint_left]
    intro s hs hs'
    obtain ⟨g, _, rfl⟩ := mem_image.1 hs'
    have := (mem_powersetCard.1 hs).1 (mem_insert_self N g)
    simp at this
  have hFsub : F ⊆ powersetCard (h + 1) (range (N + 1)) := by
    intro s hs
    rw [hF, mem_union] at hs
    rcases hs with hs | hs
    · exact powersetCard_mono (range_subset_range.2 (Nat.le_succ N)) hs
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 hs
      have hg' := mem_powersetCard.1 (hG hg)
      rw [mem_powersetCard]
      refine ⟨?_, by rw [card_insert_of_notMem (hNG g hg), hg'.2]⟩
      intro x hx
      rw [mem_insert] at hx
      rcases hx with rfl | hx
      · simp
      · have := mem_range.1 (hg'.1 hx); rw [mem_range]; omega
  have hFcard : #F = N.choose (h + 1) + u := by
    rw [hF, card_union_of_disjoint hdisj, card_powersetCard, card_range,
      card_image_of_injOn hinj, hGcard]
  have hshF : ∂ F ⊆ powersetCard h (range N) ∪ (∂ G).image (insert N) := by
    intro t ht
    rw [mem_shadow_iff] at ht
    obtain ⟨s, hs, a, ha, rfl⟩ := ht
    rw [hF, mem_union] at hs
    rcases hs with hs | hs
    · exact mem_union_left _ (shadow_powersetCard_subset h _ (erase_mem_shadow hs ha))
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 hs
      by_cases haN : a = N
      · subst haN
        rw [erase_insert (hNG g hg)]
        exact mem_union_left _ (hG hg)
      · have hag : a ∈ g := by
          rw [mem_insert] at ha; tauto
        rw [erase_insert_of_ne (Ne.symm haN)]
        exact mem_union_right _ (mem_image.2 ⟨g.erase a, erase_mem_shadow hg hag, rfl⟩)
  calc minShadowOn (N + 1) (h + 1) (N.choose (h + 1) + u)
      = minShadowOn (N + 1) (h + 1) #F := by rw [hFcard]
    _ ≤ #(∂ F) := minShadowOn_le hFsub
    _ ≤ #(powersetCard h (range N) ∪ (∂ G).image (insert N)) := card_le_card hshF
    _ ≤ #(powersetCard h (range N)) + #((∂ G).image (insert N)) := card_union_le _ _
    _ ≤ N.choose h + #(∂ G) := by
      rw [card_powersetCard, card_range]; exact Nat.add_le_add_left card_image_le _
    _ = N.choose h + minShadowOn N h u := by rw [hGsh]

/-- Vertex-disjoint unions: the minimal shadow is subadditive. -/
lemma minShadow_add {h : ℕ} (hh : 1 ≤ h) (n₁ n₂ : ℕ) :
    minShadow h (n₁ + n₂) ≤ minShadow h n₁ + minShadow h n₂ := by
  obtain ⟨N₁, A₁, hA₁, hc₁, hs₁⟩ := exists_minShadow (n := n₁) hh
  obtain ⟨N₂, A₂, hA₂, hc₂, hs₂⟩ := exists_minShadow (n := n₂) hh
  let E := (mapEmbedding (addLeftEmbedding N₁)).toEmbedding
  set A₂' := A₂.map E with hA₂'
  have hA₂'sub : A₂' ⊆ powersetCard h (range (N₁ + N₂)) := by
    intro s hs
    rw [hA₂', mem_map] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := hs
    have := mem_powersetCard.1 (hA₂ hs₀)
    rw [mem_powersetCard]
    simp only [E, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map]
    refine ⟨?_, this.2⟩
    intro x hx
    rw [mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := mem_range.1 (this.1 hy)
    simp only [addLeftEmbedding_apply, mem_range]; omega
  have hA₁sub : A₁ ⊆ powersetCard h (range (N₁ + N₂)) :=
    hA₁.trans (powersetCard_mono (range_subset_range.2 (Nat.le_add_right _ _)))
  have hdisj : Disjoint A₁ A₂' := by
    rw [disjoint_left]
    intro s hs hs'
    have h1 := mem_powersetCard.1 (hA₁ hs)
    have h2 := mem_powersetCard.1 (hA₂'sub hs')
    obtain ⟨x, hx⟩ : s.Nonempty := card_pos.1 (by omega)
    rw [hA₂', mem_map] at hs'
    obtain ⟨s₀, _, rfl⟩ := hs'
    simp only [E, RelEmbedding.coe_toEmbedding, mapEmbedding_apply] at hx h1
    rw [mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    have := mem_range.1 (h1.1 (mem_map_of_mem _ ‹y ∈ s₀›))
    simp at this
  have hcard : #(A₁ ∪ A₂') = n₁ + n₂ := by
    rw [card_union_of_disjoint hdisj, hA₂', card_map, hc₁, hc₂]
  calc minShadow h (n₁ + n₂) = minShadow h #(A₁ ∪ A₂') := by rw [hcard]
    _ ≤ #(∂ (A₁ ∪ A₂')) := minShadow_le (union_subset hA₁sub hA₂'sub)
    _ ≤ #(∂ A₁ ∪ ∂ A₂') := by
      apply card_le_card
      intro t ht
      rw [mem_shadow_iff] at ht
      obtain ⟨s, hs, a, ha, rfl⟩ := ht
      rcases mem_union.1 hs with hs | hs
      · exact mem_union_left _ (erase_mem_shadow hs ha)
      · exact mem_union_right _ (erase_mem_shadow hs ha)
    _ ≤ #(∂ A₁) + #(∂ A₂') := card_union_le _ _
    _ = minShadow h n₁ + minShadow h n₂ := by
      rw [hs₁, hA₂', shadow_map_mapEmbedding, card_map, hs₂]

lemma minShadow_zero (h : ℕ) : minShadow h 0 = 0 := by
  have := minShadow_le (h := h) (N := 0) (A := ∅) (empty_subset _)
  simpa using this

lemma minShadow_mul {h : ℕ} (hh : 1 ≤ h) (t n : ℕ) :
    minShadow h (t * n) ≤ t * minShadow h n := by
  induction t with
  | zero => simp [minShadow_zero]
  | succ t ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (minShadow_add hh _ _).trans (Nat.add_le_add_right ih _)

end BellSkandera
