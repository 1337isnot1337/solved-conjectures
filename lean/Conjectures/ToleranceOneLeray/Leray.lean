import Conjectures.ToleranceOneLeray.Chains

/-!
# Leray numbers, links and the identification of two vertices

`IsLeray k X d` says that the reduced homology over the field `k` of all induced subcomplexes of
`X` vanishes in the dimensions `≥ d`. It is preserved by links and by the identification of two
vertices.
-/

namespace ToleranceOneLeray

open Finset UnexpectedParametersAcyclic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Type*} [Field k] {ε : V → Finset V → k}

/-- The complex `X` is `d`-Leray over `k`: for all `W ⊆ V` and `i ≥ d`, every reduced simplicial
cycle of dimension `i` (on the faces with `i + 1` elements) of the induced complex `X[W]` is a
boundary. The signs of the boundary map can come from any order of the points. -/
def IsLeray (k : Type*) [Field k] (X : Set (Finset V)) (d : ℕ) : Prop :=
  ∀ W i, d ≤ i → ∀ o : LinearOrder V, ExactAt (orderSign k o) (res X W) (i + 1)

/-- The Leray number `L(X)`: the least `d ≥ 0` such that `X` is `d`-Leray. -/
noncomputable def lerayNumber (k : Type*) [Field k] (X : Set (Finset V)) : ℕ :=
  sInf {d | IsLeray k X d}

omit [Fintype V] [DecidableEq V] in
theorem down_res {X : Set (Finset V)} (hX : Down X) (W : Finset V) : Down (res X W) :=
  fun _ hF _ hG => ⟨hX _ hF.1 _ hG, hG.trans hF.2⟩

omit [Fintype V] [DecidableEq V] in
theorem down_ordConnected {X : Set (Finset V)} (hX : Down X) : X.OrdConnected :=
  ⟨fun _ _ _ hH _ hG => hX _ hH _ hG.2⟩

omit [Fintype V] [DecidableEq V] in
theorem down_downIn {X : Set (Finset V)} (hX : Down X) (P : Set (Finset V)) : DownIn X P :=
  fun _ hF _ _ h => hX _ hF _ h

/-- One system of signs is enough to test the Leray property. -/
theorem isLeray_iff (hε : Inc ε) {X : Set (Finset V)} (hX : Down X) {d : ℕ} :
    IsLeray k X d ↔ RegLE ε X d := by
  constructor
  · intro h W s hs
    obtain ⟨i, rfl⟩ : ∃ i, s = i + 1 := ⟨s - 1, by omega⟩
    let o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
    exact (relExact_iff_exactAt (down_res hX W)).mpr
      ((h W i (by omega) o).congr_sign (inc_orderSign o) hε)
  · intro h W i hi o
    exact ((relExact_iff_exactAt (down_res hX W)).mp (h W (i + 1) (by omega))).congr_sign hε
      (inc_orderSign o)

theorem IsLeray.mono {X : Set (Finset V)} {d e : ℕ} (h : IsLeray k X d) (hde : d ≤ e) :
    IsLeray k X e := fun W i hi => h W i (hde.trans hi)

theorem exactAt_of_large {D : Set (Finset V)} {s : ℕ} (h : ∀ F ∈ D, #F < s) : ExactAt ε D s := by
  intro f hf _
  have : f = 0 := funext fun F => by
    by_contra h'
    have := hf F h'
    exact (h F this.1).ne this.2
  subst this
  exact ⟨0, fun _ h => absurd rfl h, map_zero _⟩

theorem exists_isLeray (X : Set (Finset V)) : ∃ d, IsLeray k X d :=
  ⟨Fintype.card V, fun _ i hi _ => exactAt_of_large fun F _ => by have := card_le_univ F; omega⟩

theorem isLeray_lerayNumber (X : Set (Finset V)) : IsLeray k X (lerayNumber k X) :=
  Nat.sInf_mem (exists_isLeray X)

/-- `X` is `d`-Leray if and only if `L(X) ≤ d`. -/
theorem isLeray_iff_lerayNumber_le {X : Set (Finset V)} {d : ℕ} :
    IsLeray k X d ↔ lerayNumber k X ≤ d :=
  ⟨fun h => Nat.sInf_le h, fun h => (isLeray_lerayNumber X).mono h⟩

/-! ### Links -/

omit [Fintype V] in
theorem lkPart_conePart (hε : Inc ε) {v : V} {g : Finset V → k} (hg : ∀ s, v ∈ s → g s = 0) :
    lkPart ε v (conePart ε v g) = g := by
  funext s
  by_cases h : v ∈ s
  · simp [lkPart, h, hg s h]
  · simp [lkPart, conePart, h, mul_inv_cancel_left₀ (hε.ne v s h)]

omit [Fintype V] in
theorem lkPart_free {v : V} {g : Finset V → k} (hg : ∀ s, v ∈ s → g s = 0) :
    lkPart ε v g = 0 := by
  funext s; simp [lkPart, hg]

omit [Fintype V] in
theorem lkPart_add (v : V) (f g : Finset V → k) :
    lkPart ε v (f + g) = lkPart ε v f + lkPart ε v g := by
  funext s; by_cases h : v ∈ s <;> simp [lkPart, h, mul_add]

omit [Fintype V] in
theorem conePart_neg (v : V) (f : Finset V → k) : conePart ε v (-f) = -conePart ε v f := by
  funext s; by_cases h : v ∈ s <;> simp [conePart, h]

omit [Fintype V] in
theorem conePart_zero (v : V) : conePart ε v (0 : Finset V → k) = 0 := by
  funext s; simp [conePart]

omit [Fintype V] in
theorem lkPart_mem (v : V) (f : Finset V → k) (s : Finset V) (h : v ∈ s) : lkPart ε v f s = 0 := by
  simp [lkPart, h]

/-- The homology of a link vanishes if the homology of the deletion vanishes in the same dimension
and the homology of the complex one dimension higher. -/
theorem exactAt_lnk (hε : Inc ε) {D : Set (Finset V)} (hD : Down D) {v : V} {s : ℕ}
    (h1 : ExactAt ε (del D v) s) (h2 : ExactAt ε D (s + 1)) : ExactAt ε (lnk D {v}) s := by
  intro z hz h0
  obtain ⟨g, hg, hgz⟩ := h1 z (fun F hF => by
    obtain ⟨h3, h4⟩ := hz F hF
    obtain ⟨h5, h6⟩ := mem_lnk_singleton.mp h3
    exact ⟨⟨hD _ h6 _ (subset_insert _ _), h5⟩, h4⟩) h0
  obtain ⟨w, hw, hwz⟩ := h2 (-g + conePart ε v z)
    (IsChainOn.add (IsChainOn.neg fun F hF => ⟨(hg F hF).1.1, (hg F hF).2⟩)
      (conePart_isChainOn v hz)) (by
    rw [map_add, map_neg, hgz, boundary_conePart hε hz.lnk_free, h0, conePart_zero]; simp)
  refine ⟨-lkPart ε v w, (lkPart_isChainOn v hw).neg, ?_⟩
  rw [map_neg, ← lkPart_boundary hε, hwz, lkPart_add, lkPart_conePart hε hz.lnk_free, lkPart_free,
    zero_add]
  intro F hF
  by_contra h
  have : g F ≠ 0 := fun h' => h (by simp [h'])
  exact (hg F this).1.2 hF

omit [Fintype V] in
theorem res_lnk (X : Set (Finset V)) (v : V) (W : Finset V) :
    res (lnk X {v}) W = lnk (res X (insert v W)) {v} := by
  ext F
  simp only [res, mem_lnk_singleton, Set.mem_ofPred_eq, and_assoc]
  refine and_congr_right fun hF => and_congr_right fun _ => ⟨insert_subset_insert v, fun h u hu => ?_⟩
  exact (mem_insert.mp (h (mem_insert_of_mem hu))).resolve_left fun e => hF (e ▸ hu)

omit [Fintype V] in
theorem del_res (X : Set (Finset V)) (v : V) (W : Finset V) : del (res X W) v = res X (W.erase v) := by
  ext F
  simp only [res, del, Set.mem_ofPred_eq, subset_erase]
  tauto

theorem RegLE.lnk_singleton (hε : Inc ε) {X : Set (Finset V)} (hX : Down X) {m : ℕ}
    (h : RegLE ε X m) (v : V) : RegLE ε (lnk X {v}) m := fun W s hs => by
  rw [res_lnk, relExact_iff_exactAt (Down.link (down_res hX _) _)]
  refine exactAt_lnk hε (down_res hX _) ?_ ((relExact_iff_exactAt (down_res hX _)).mp (h _ _ (by omega)))
  rw [del_res]
  exact (relExact_iff_exactAt (down_res hX _)).mp (h _ _ hs)

omit [Fintype V] in
theorem lnk_empty (X : Set (Finset V)) : lnk X ∅ = X := by ext F; simp [lnk]

omit [Fintype V] in
theorem lnk_insert (X : Set (Finset V)) {v : V} {σ : Finset V} (hv : v ∉ σ) :
    lnk X (insert v σ) = lnk (lnk X σ) {v} := by
  ext F
  rw [mem_lnk_singleton]
  simp only [lnk, Set.mem_ofPred_eq, disjoint_insert_right, disjoint_insert_left, insert_union,
    union_insert]
  tauto

/-- A link in a `d`-Leray complex is `d`-Leray. -/
theorem RegLE.link (hε : Inc ε) {X : Set (Finset V)} (hX : Down X) {m : ℕ} (h : RegLE ε X m)
    (σ : Finset V) : RegLE ε (lnk X σ) m := by
  induction σ using Finset.induction_on with
  | empty => rwa [lnk_empty]
  | insert v σ hv ih => rw [lnk_insert X hv]; exact ih.lnk_singleton hε (hX.link σ) v

/-! ### Identification of two vertices -/

/-- The complex in which `v'` is identified with `v`: the faces do not contain `v'`, and a face
that contains `v` must be a face of `Z` together with `v'`. -/
def glue (Z : Set (Finset V)) (v v' : V) : Set (Finset V) :=
  {F | v' ∉ F ∧ F ∈ Z ∧ (v ∈ F → insert v' F ∈ Z)}

omit [Fintype V] in
theorem down_glue {Z : Set (Finset V)} (hZ : Down Z) (v v' : V) : Down (glue Z v v') :=
  fun _ hF _ hG => ⟨fun h => hF.1 (hG h), hZ _ hF.2.1 _ hG,
    fun h => hZ _ (hF.2.2 (hG h)) _ (insert_subset_insert _ hG)⟩

/-- Identifying two vertices does not raise the Leray number. -/
theorem RegLE.identify (hε : Inc ε) {Z : Set (Finset V)} (hZ : Down Z) {m : ℕ} (h : RegLE ε Z m)
    {v v' : V} (hvv : v ≠ v') : RegLE ε (glue Z v v') m := by
  intro W s hs
  have hL := h.lnk_singleton hε hZ v
  rw [relExact_iff_exactAt (down_res (down_glue hZ v v') W)]
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  intro z hz h0
  have hzZ : IsChainOn (res Z (W.erase v')) (t + 1) z := fun F hF =>
    ⟨⟨(hz F hF).1.1.2.1, subset_erase.mpr ⟨(hz F hF).1.2, (hz F hF).1.1.1⟩⟩, (hz F hF).2⟩
  obtain ⟨g, hg, hgz⟩ := (relExact_iff_exactAt (down_res hZ _)).mp (h _ _ hs) z hzZ h0
  set z1 := lkPart ε v z with hz1
  have hz1c : boundary ε z1 = 0 := lkPart_cycle hε v h0
  have hz1s : ∀ F, z1 F ≠ 0 → v ∉ F ∧ v' ∉ F ∧ insert v' (insert v F) ∈ Z ∧ insert v F ⊆ W ∧
      #F = t := by
    intro F hF
    by_cases hv : v ∈ F
    · exact absurd (lkPart_mem v z F hv) hF
    · rw [hz1, lkPart, ite_eq_right hv] at hF
      obtain ⟨⟨h1, h2⟩, h3⟩ := hz _ (right_ne_zero_of_mul hF)
      rw [card_insert_of_notMem hv] at h3
      exact ⟨hv, fun h' => h1.1 (mem_insert_of_mem h'), h1.2.2 (mem_insert_self _ _), h2, by omega⟩
  have hz1' : ∀ F, v' ∈ F → z1 F = 0 := fun F hF => by
    by_contra h'
    exact (hz1s F h').2.1 hF
  set g1 := lkPart ε v g with hg1
  have hg1b : boundary ε g1 = -z1 := by rw [hz1, ← hgz, lkPart_boundary hε, neg_neg]
  have hg1c := lkPart_isChainOn (ε := ε) v hg
  rw [← hg1] at hg1c
  have hg1' : ∀ F, v' ∈ F → g1 F = 0 := fun F hF => by
    by_contra h'
    have := (mem_lnk_singleton.mp (hg1c F h').1).2.2
    exact notMem_erase v' W (this (mem_insert_of_mem hF))
  obtain ⟨w, hw, hwy⟩ := (relExact_iff_exactAt (down_res (hZ.link {v}) (insert v' W))).mp (hL _ _ hs)
    (g1 + conePart ε v' z1) (IsChainOn.add (fun F hF => by
        obtain ⟨h1, h2⟩ := hg1c F hF
        obtain ⟨h3, h4, h5⟩ := mem_lnk_singleton.mp h1
        exact ⟨⟨mem_lnk_singleton.mpr ⟨h3, h4⟩, (subset_insert _ _).trans (h5.trans
          ((erase_subset _ _).trans (subset_insert _ _)))⟩, h2⟩) fun F hF => by
        by_cases hv : v' ∈ F
        · rw [conePart, ite_eq_left hv] at hF
          obtain ⟨h1, h2, h3, h4, h5⟩ := hz1s _ (right_ne_zero_of_mul hF)
          rw [insert_comm, insert_erase hv] at h3
          refine ⟨⟨mem_lnk_singleton.mpr ⟨fun h' => h1 (mem_erase.mpr ⟨hvv, h'⟩), h3⟩, ?_⟩, ?_⟩
          · rw [← insert_erase hv]
            exact insert_subset_insert _ ((subset_insert _ _).trans h4)
          · rw [← h5, card_erase_add_one hv]
        · simp [conePart, hv] at hF) (by
      rw [map_add, hg1b, boundary_conePart hε hz1', hz1c, conePart_zero]; simp)
  set w1 := lkPart ε v' w with hw1
  have hw1b : boundary ε w1 = -z1 := by
    have h1 := lkPart_boundary hε v' w
    rw [hwy, lkPart_add, lkPart_free hg1', lkPart_conePart hε hz1', zero_add] at h1
    rw [h1, neg_neg]
  have hw1f : ∀ F, v' ∈ F → w1 F = 0 := fun F => lkPart_mem v' w F
  have hw0b : boundary ε (freePart v' w) + w1 = g1 := by
    have h1 := congrArg (boundary ε) (freePart_add hε v' w)
    rw [map_add, ← hw1, boundary_conePart hε hw1f, hw1b, conePart_neg, hwy, sub_neg_eq_add,
      ← add_assoc] at h1
    exact add_right_cancel h1
  have hw1s : ∀ F, w1 F ≠ 0 → v ∉ F ∧ v' ∉ F ∧ insert v' (insert v F) ∈ Z ∧ F ⊆ W ∧
      #F = t + 1 := by
    intro F hF
    by_cases hv : v' ∈ F
    · exact absurd (hw1f F hv) hF
    · rw [hw1, lkPart, ite_eq_right hv] at hF
      obtain ⟨⟨h1, h2⟩, h3⟩ := hw _ (right_ne_zero_of_mul hF)
      obtain ⟨h4, h5⟩ := mem_lnk_singleton.mp h1
      rw [card_insert_of_notMem hv] at h3
      refine ⟨fun h' => h4 (mem_insert_of_mem h'), hv, by rwa [insert_comm], fun u hu => ?_, by omega⟩
      exact (mem_insert.mp (h2 (mem_insert_of_mem hu))).resolve_left fun e => hv (e ▸ hu)
  have hw1v : ∀ F, v ∈ F → w1 F = 0 := fun F hF => by
    by_contra h'
    exact (hw1s F h').1 hF
  by_cases hvW : v ∈ W
  · refine ⟨freePart v g + freePart v' w + conePart ε v w1, ?_, ?_⟩
    · refine (IsChainOn.add (fun F hF => ?_) fun F hF => ?_).add fun F hF => ?_
      · by_cases hv : v ∈ F
        · simp [freePart, hv] at hF
        · rw [freePart, ite_eq_right hv] at hF
          obtain ⟨⟨h1, h2⟩, h3⟩ := hg F hF
          obtain ⟨h4, h5⟩ := subset_erase.mp h2
          exact ⟨⟨⟨h5, h1, fun h' => absurd h' hv⟩, h4⟩, h3⟩
      · by_cases hv : v' ∈ F
        · simp [freePart, hv] at hF
        · rw [freePart, ite_eq_right hv] at hF
          obtain ⟨⟨h1, h2⟩, h3⟩ := hw F hF
          obtain ⟨h4, h5⟩ := mem_lnk_singleton.mp h1
          refine ⟨⟨⟨hv, hZ _ h5 _ (subset_insert _ _), fun h' => absurd h' h4⟩, fun u hu => ?_⟩, h3⟩
          exact (mem_insert.mp (h2 hu)).resolve_left fun e => hv (e ▸ hu)
      · by_cases hv : v ∈ F
        · rw [conePart, ite_eq_left hv] at hF
          obtain ⟨h1, h2, h3, h4, h5⟩ := hw1s _ (right_ne_zero_of_mul hF)
          rw [insert_erase hv] at h3
          refine ⟨⟨⟨fun h' => h2 (mem_erase.mpr ⟨hvv.symm, h'⟩), hZ _ h3 _ (subset_insert _ _),
            fun _ => h3⟩, ?_⟩, ?_⟩
          · rw [← insert_erase hv]; exact insert_subset hvW h4
          · rw [← h5, card_erase_add_one hv]
        · simp [conePart, hv] at hF
    · have hg1v : ∀ F, v ∈ F → g1 F = 0 := lkPart_mem v g
      have h1 := congrArg (boundary ε) (freePart_add hε v g)
      rw [map_add, ← hg1, boundary_conePart hε hg1v, hg1b, conePart_neg, hgz] at h1
      rw [map_add, map_add, boundary_conePart hε hw1v, hw1b, conePart_neg, ← h1, ← hw0b]
      abel
  · refine ⟨g, fun F hF => ⟨⟨⟨?_, (hg F hF).1.1, fun h' => ?_⟩, ?_⟩, (hg F hF).2⟩, hgz⟩
    · exact fun h' => notMem_erase v' W ((hg F hF).1.2 h')
    · exact absurd (erase_subset _ _ ((hg F hF).1.2 h')) hvW
    · exact (hg F hF).1.2.trans (erase_subset _ _)

/-! ### Injective maps of the points -/

section Transport

variable {V' : Type*} [Fintype V'] [DecidableEq V'] {ε' : V' → Finset V' → k}

/-- The signs induced on `V` by an injective map `V → V'`. -/
def pullSign (φ : V ↪ V') (ε' : V' → Finset V' → k) (v : V) (s : Finset V) : k :=
  ε' (φ v) (s.map φ)

omit [Fintype V] [Fintype V'] in
theorem inc_pullSign (φ : V ↪ V') (hε' : Inc ε') : Inc (pullSign φ ε') where
  ne v s h := hε'.ne _ _ (by simpa using h)
  anti u v s h hu hv := by
    have := hε'.anti (φ u) (φ v) (s.map φ) (by simpa using h) (by simpa using hu) (by simpa using hv)
    simpa [pullSign, map_insert] using this

theorem boundary_map (φ : V ↪ V') {g : Finset V' → k}
    (hg : ∀ S, g S ≠ 0 → S ⊆ univ.map φ) (F : Finset V) :
    boundary (pullSign φ ε') (fun G => g (G.map φ)) F = boundary ε' g (F.map φ) := by
  rw [boundary_apply, boundary_apply]
  refine sum_bij_ne_zero (fun v _ _ => φ v) (fun v hv _ => by simpa using hv)
    (fun _ _ _ _ _ _ h => φ.injective h) (fun u hu h => ?_) fun v _ _ => by
      rw [map_insert]; rfl
  have h1 := hg _ (right_ne_zero_of_mul h) (mem_insert_self _ _)
  obtain ⟨v, -, rfl⟩ := mem_map.mp h1
  exact ⟨v, by simpa using hu, by rw [map_insert]; exact h, rfl⟩

/-- Exactness is transported along an injective map of the points. -/
theorem exactAt_map_iff (φ : V ↪ V') {D : Set (Finset V)} (hD : Down D) {s : ℕ} :
    ExactAt ε' ((fun F => F.map φ) '' D) s ↔ ExactAt (pullSign φ ε') D s := by
  have hsub : ∀ j (g : Finset V' → k), IsChainOn ((fun F => F.map φ) '' D) j g →
      ∀ S, g S ≠ 0 → S ⊆ univ.map φ := fun j g hg S hS => by
    obtain ⟨F, _, rfl⟩ := (hg S hS).1
    exact map_subset_map.mpr (subset_univ _)
  have hpull : ∀ j (g : Finset V' → k), IsChainOn ((fun F => F.map φ) '' D) j g →
      IsChainOn D j fun F => g (F.map φ) := fun j g hg F hF => by
    obtain ⟨⟨F', h1, h2⟩, h3⟩ := hg _ hF
    rw [card_map] at h3
    exact ⟨map_injective φ h2 ▸ h1, h3⟩
  let ex : (Finset V → k) → Finset V' → k := fun g S =>
    if S ⊆ univ.map φ then g (univ.filter fun v => φ v ∈ S) else 0
  have hex : ∀ g F, ex g (F.map φ) = g F := fun g F => by
    have : (univ.filter fun v => φ v ∈ F.map φ) = F := by ext; simp
    simp only [ex, map_subset_map, subset_univ, ite_true, this]
  have hran : ∀ S : Finset V', S ⊆ univ.map φ → ∃ F : Finset V, S = F.map φ := fun S hS =>
    ⟨univ.filter fun v => φ v ∈ S, by
      ext u
      simp only [mem_map, mem_filter, mem_univ, true_and]
      refine ⟨fun h => ?_, fun ⟨v, h, e⟩ => e ▸ h⟩
      obtain ⟨v, -, rfl⟩ := mem_map.mp (hS h)
      exact ⟨v, h, rfl⟩⟩
  have hexc : ∀ j g, IsChainOn D j g → IsChainOn ((fun F => F.map φ) '' D) j (ex g) := by
    intro j g hg S hS
    by_cases h : S ⊆ univ.map φ
    · obtain ⟨F, rfl⟩ := hran S h
      rw [hex] at hS
      exact ⟨⟨F, (hg F hS).1, rfl⟩, by rw [card_map]; exact (hg F hS).2⟩
    · simp [ex, h] at hS
  have hbout : ∀ j (g : Finset V' → k), IsChainOn ((fun F => F.map φ) '' D) j g →
      ∀ S, ¬ S ⊆ univ.map φ → boundary ε' g S = 0 := fun j g hg S hS =>
    boundary_eq_zero fun u _ => by
      by_contra h
      exact hS ((subset_insert _ _).trans (hsub j g hg _ h))
  have _ := hD
  constructor
  · intro h z hz h0
    have hz' := hexc s z hz
    have hzz : (fun F : Finset V => ex z (F.map φ)) = z := funext (hex z)
    obtain ⟨g, hg, hgz⟩ := h (ex z) hz' (funext fun S => by
      by_cases hS : S ⊆ univ.map φ
      · obtain ⟨F, rfl⟩ := hran S hS
        rw [← boundary_map φ (hsub _ _ hz'), hzz, h0]; rfl
      · exact hbout _ _ hz' S hS)
    refine ⟨_, hpull _ g hg, funext fun F => ?_⟩
    rw [boundary_map φ (hsub _ _ hg), hgz, hex]
  · intro h z hz h0
    obtain ⟨g, hg, hgz⟩ := h _ (hpull s z hz) (funext fun F => by
      rw [boundary_map φ (hsub _ _ hz), h0]; rfl)
    refine ⟨ex g, hexc _ g hg, funext fun S => ?_⟩
    by_cases hS : S ⊆ univ.map φ
    · obtain ⟨F, rfl⟩ := hran S hS
      rw [← boundary_map φ (hsub _ _ (hexc _ g hg)), funext (hex g), hgz]
    · rw [hbout _ _ (hexc _ g hg) S hS]
      by_contra h'
      exact hS (hsub _ _ hz S (Ne.symm h'))

/-- The complex on `V` induced by an injective map into the points of `X`. -/
theorem RegLE.comap (φ : V ↪ V') {X : Set (Finset V')} (hX : Down X) {m : ℕ}
    (h : RegLE ε' X m) : RegLE (pullSign φ ε') {F | F.map φ ∈ X} m := fun W s hs => by
  have hD : Down {F : Finset V | F.map φ ∈ X} := fun F hF G hG => hX _ hF _ (map_subset_map.mpr hG)
  rw [relExact_iff_exactAt (down_res hD W), ← exactAt_map_iff φ (down_res hD W)]
  have := (relExact_iff_exactAt (down_res hX _)).mp (h (W.map φ) s hs)
  convert this using 1
  ext S
  constructor
  · rintro ⟨F, hF, rfl⟩; exact ⟨hF.1, map_subset_map.mpr hF.2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨F, hF, rfl⟩ := subset_map_iff.mp h2
    exact ⟨F, ⟨h1, hF⟩, rfl⟩

/-- The complex on `V'` whose faces are the sets with preimage in `X`. The points outside the image
are cone points, so the Leray number does not grow. -/
theorem RegLE.of_preimage (hε' : Inc ε') (φ : V ↪ V') {X : Set (Finset V)} (hX : Down X) {m : ℕ}
    (h : RegLE (pullSign φ ε') X m) :
    RegLE ε' {S : Finset V' | (univ.filter fun v => φ v ∈ S) ∈ X} m := fun W s hs => by
  have hD : Down {S : Finset V' | (univ.filter fun v => φ v ∈ S) ∈ X} := fun S hS T hT =>
    hX _ hS _ fun v hv => by simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact hT hv
  rw [relExact_iff_exactAt (down_res hD W)]
  by_cases hW : W ⊆ univ.map φ
  · obtain ⟨W', -, rfl⟩ := subset_map_iff.mp hW
    have := (exactAt_map_iff (ε' := ε') φ (down_res hX W')).mpr
      ((relExact_iff_exactAt (down_res hX W')).mp (h W' s hs))
    convert this using 1
    have e : ∀ F : Finset V, (univ.filter fun v => φ v ∈ F.map φ) = F := fun F => by ext; simp
    ext S
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨F, hF, rfl⟩ := subset_map_iff.mp h2
      rw [Set.mem_ofPred_eq, e] at h1
      exact ⟨F, ⟨h1, hF⟩, rfl⟩
    · rintro ⟨F, hF, rfl⟩
      exact ⟨by rw [Set.mem_ofPred_eq, e]; exact hF.1, map_subset_map.mpr hF.2⟩
  · obtain ⟨x, hx, hx'⟩ := not_subset.mp hW
    refine exactAt_cone hε' (v := x) (fun S (hS : S ∈ res _ W) => ?_) s
    refine (⟨?_, insert_subset hx hS.2⟩ : insert x S ∈ res _ W)
    have : (univ.filter fun v => φ v ∈ insert x S) = univ.filter fun v => φ v ∈ S := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_insert, or_iff_right_iff_imp]
      rintro rfl
      simp at hx'
    rw [Set.mem_ofPred_eq, this]; exact hS.1

end Transport

end ToleranceOneLeray
