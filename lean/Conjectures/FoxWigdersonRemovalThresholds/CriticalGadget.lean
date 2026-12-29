import Conjectures.FoxWigdersonRemovalThresholds.Defs
import Conjectures.FoxWigdersonRemovalThresholds.LemmaSeven

/-!
# A graph with a critical edge that remembers a 3-colourable graph

Section 2 of the second text: the graph `H(J)` and Lemma 5. The number of vertices of `Z` is `m`,
so `r = m + 4`.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph

/-- `c` is a proper 3-colouring of `J` such that any two classes are nonempty and induce a connected
graph. -/
structure IsTriConnected {W : Type*} (J : SimpleGraph W) (c : W → Fin 3) : Prop where
  proper : ∀ {u v}, J.Adj u v → c u ≠ c v
  nonempty : ∀ k, ∃ w, c w = k
  connected : ∀ k, (J.induce {w | c w ≠ k}).Connected

/-- The adjacency of `H(J) - Z`. The vertex `inr (some k)` is `z_{k+1}` and `inr none` is `p`. -/
def gadgetAdj {W : Type*} (J : SimpleGraph W) (c : W → Fin 3) (q : W) :
    W ⊕ Option (Fin 3) → W ⊕ Option (Fin 3) → Prop
  | .inl u, .inl v => J.Adj u v
  | .inl u, .inr (some k) => c u ≠ k
  | .inr (some k), .inl u => c u ≠ k
  | .inl u, .inr none => u = q ∨ c u ≠ 0
  | .inr none, .inl u => u = q ∨ c u ≠ 0
  | .inr _, .inr _ => False

/-- The graph `H(J) - Z`. The first colour class is that of the colour `0`. -/
def gadget {W : Type*} (J : SimpleGraph W) (c : W → Fin 3) (q : W) :
    SimpleGraph (W ⊕ Option (Fin 3)) where
  Adj := gadgetAdj J c q
  symm := ⟨by
    rintro (u | _ | k) (v | _ | l) h <;> first | exact h | exact J.adj_symm h⟩
  loopless := ⟨by
    rintro (u | _ | k) h
    exacts [h.ne rfl, h, h]⟩

/-- The graph `H(J)` for `r = m + 4`. -/
abbrev critGraph {W : Type*} (m : ℕ) (J : SimpleGraph W) (c : W → Fin 3) (q : W) :
    SimpleGraph (Fin m ⊕ (W ⊕ Option (Fin 3))) :=
  joinClique m (gadget J c q)

variable {W : Type*} {J : SimpleGraph W} {c : W → Fin 3} {q : W}

/-- A vertex has neighbours in both other classes. -/
theorem IsTriConnected.exists_adj (h : IsTriConnected J c) (w : W) {k : Fin 3} (hk : k ≠ c w) :
    ∃ w', J.Adj w w' ∧ c w' = k := by
  obtain ⟨w₁, hw₁⟩ := h.nonempty k
  obtain ⟨l, h1, h2, h3⟩ : ∃ l : Fin 3, c w ≠ l ∧ k ≠ l ∧ ∀ s, s ≠ c w → s ≠ l → s = k := by
    have : ∀ a k : Fin 3, k ≠ a → ∃ l : Fin 3, a ≠ l ∧ k ≠ l ∧ ∀ s, s ≠ a → s ≠ l → s = k := by
      decide
    exact this _ _ hk
  obtain ⟨p⟩ := (h.connected l).preconnected ⟨w, h1⟩ ⟨w₁, fun h' => h2 (hw₁.symm.trans h')⟩
  cases p with
  | nil => exact absurd hw₁.symm hk
  | @cons _ v _ ha _ => exact ⟨v.1, ha, h3 _ (h.proper ha).symm v.2⟩

/-- Two properties that change along every edge of a connected graph are equal or opposite. -/
theorem iff_or_iff_not {U : Type*} {A : SimpleGraph U} (hA : A.Connected) {a b : U → Prop}
    (ha : ∀ u v, A.Adj u v → (a u ↔ ¬ a v)) (hb : ∀ u v, A.Adj u v → (b u ↔ ¬ b v)) :
    (∀ u, a u ↔ b u) ∨ ∀ u, a u ↔ ¬ b u := by
  obtain ⟨u₀⟩ := hA.nonempty
  have key : ∀ u v, A.Walk u v → ((a u ↔ b u) ↔ (a v ↔ b v)) := by
    intro u v p
    induction p with
    | nil => rfl
    | cons h _ ih =>
      have := ha _ _ h
      have := hb _ _ h
      tauto
  by_cases h0 : a u₀ ↔ b u₀
  · exact .inl fun u => (key u₀ u (hA.preconnected u₀ u).some).1 h0
  · exact .inr fun u => by
      have := mt (key u₀ u (hA.preconnected u₀ u).some).2 h0
      tauto

/-- Two classes of `J`, coloured with two colours, are coloured by the classes. -/
theorem IsTriConnected.class_iff (h : IsTriConnected J c) {k : Fin 3} {a : W → Prop}
    (ha : ∀ u v, c u ≠ k → c v ≠ k → J.Adj u v → (a u ↔ ¬ a v)) :
    ∃ s, s ≠ k ∧ ∀ w, c w ≠ k → (a w ↔ c w = s) := by
  have hk : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ (∀ x y, x ≠ k → y ≠ k → x ≠ y →
      (x = k + 1 ↔ ¬ y = k + 1)) ∧ ∀ x, x ≠ k → (¬ x = k + 1 ↔ x = k + 2) := by decide
  obtain ⟨h1, h2, h3, h4⟩ := hk k
  rcases iff_or_iff_not (h.connected k) (a := fun u => a u.1) (b := fun u => c u.1 = k + 1)
    (fun u v huv => ha _ _ u.2 v.2 huv) (fun u v huv => h3 _ _ u.2 v.2 (h.proper huv)) with h5 | h5
  · exact ⟨k + 1, h1, fun w hw => h5 ⟨w, hw⟩⟩
  · exact ⟨k + 2, h2, fun w hw => (h5 ⟨w, hw⟩).trans (h4 _ hw)⟩

/-- `H(J) - Z` is not 3-colourable. -/
theorem gadget_not_colorable (h : IsTriConnected J c) (hq : c q = 0) :
    ¬ (gadget J c q).Colorable 3 := by
  rintro ⟨C⟩
  have hC : ∀ {x y}, (gadget J c q).Adj x y → C x ≠ C y := fun hxy => C.valid hxy
  have key : ∀ u v, c u ≠ c v → C (.inl u) ≠ C (.inl v) := by
    intro u v huv he
    obtain ⟨k, hu, hv⟩ : ∃ k, c u ≠ k ∧ c v ≠ k := by
      have : ∀ a b : Fin 3, ∃ k, a ≠ k ∧ b ≠ k := by decide
      exact this _ _
    have h3 : ∀ x y z d : Fin 3, x ≠ d → y ≠ d → z ≠ d → x ≠ y → (x = z ↔ ¬ y = z) := by decide
    obtain ⟨s, -, hs⟩ := h.class_iff (k := k) (a := fun w => C (.inl w) = C (.inl u))
      fun x y hx hy hxy => h3 _ _ _ (C (.inr (some k))) (hC (show c x ≠ k from hx))
        (hC (show c y ≠ k from hy)) (hC (show c u ≠ k from hu)) (hC (show J.Adj x y from hxy))
    exact huv (((hs u hu).1 rfl).trans ((hs v hv).1 he.symm).symm)
  obtain ⟨u, hu⟩ := h.nonempty 1
  obtain ⟨v, hv⟩ := h.nonempty 2
  have h4 : ∀ x y z w : Fin 3, x ≠ y → x ≠ z → y ≠ z → x ≠ w → y ≠ w → z = w := by decide
  refine hC (x := .inl v) (y := .inr none) (.inr (by rw [hv]; decide))
    (h4 _ _ _ _ (key q u ?_) (key q v ?_) (key u v ?_) (hC (.inl rfl)) (hC (.inr ?_)))
  all_goals first | rw [hq, hu] | rw [hq, hv] | rw [hu, hv] | rw [hu]
  all_goals decide

section join

variable {T : Type*} {Q : SimpleGraph T} {m k : ℕ}

/-- A join with a complete graph has the expected chromatic number. -/
theorem joinClique_colorable_iff :
    (joinClique m Q).Colorable (m + k) ↔ Q.Colorable k := by
  classical
  constructor
  · rintro ⟨C⟩
    have hC : ∀ {x y}, (joinClique m Q).Adj x y → C x ≠ C y := fun hxy => C.valid hxy
    have hinj : Function.Injective fun i => C (.inl i) := fun i j hij => by
      by_contra hne
      exact hC (joinClique_inl_inl.2 hne) hij
    let S : Finset (Fin (m + k)) := (univ.image fun i => C (.inl i))ᶜ
    have hS : Fintype.card S = k := by
      rw [Fintype.card_coe, card_compl, card_image_of_injective _ hinj, card_univ, Fintype.card_fin,
        Fintype.card_fin, Nat.add_sub_cancel_left]
    have hmem : ∀ t, C (.inr t) ∈ S := fun t => by
      rw [mem_compl, mem_image]
      rintro ⟨i, -, hi⟩
      exact hC joinClique_inl_inr hi
    have := (Coloring.mk (G := Q) (fun t => (⟨C (.inr t), hmem t⟩ : S)) fun {s t} hst he =>
      hC (joinClique_inr_inr.2 hst) (congrArg Subtype.val he)).colorable
    rwa [hS] at this
  · rintro ⟨C⟩
    refine ⟨Coloring.mk (Sum.elim (Fin.castAdd k) fun t => Fin.natAdd m (C t)) ?_⟩
    rintro (i | s) (j | t) h he
    · exact h (Fin.castAdd_injective _ _ he)
    · have := congrArg Fin.val he
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    · have := congrArg Fin.val he
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    · exact C.valid h (Fin.natAdd_injective _ _ he)

end join

variable {m : ℕ}

/-- The colouring of `H(J) - Z` without the edge `pq`. -/
theorem gadget_delete_colorable (h : IsTriConnected J c) :
    ((gadget J c q).deleteEdges {s(.inr none, .inl q)}).Colorable 3 := by
  refine ⟨Coloring.mk (Sum.elim c fun o => o.getD 0) ?_⟩
  rintro (u | _ | k) (v | _ | l) huv <;> rw [deleteEdges_adj] at huv <;> obtain ⟨h1, h2⟩ := huv
  · exact h.proper h1
  · rcases h1 with rfl | h1
    · exact absurd (by simp) h2
    · exact h1
  · exact h1
  · rcases h1 with rfl | h1
    · exact absurd (by simp) h2
    · exact h1.symm
  · exact h1.elim
  · exact h1.elim
  · exact Ne.symm h1
  · exact h1.elim
  · exact h1.elim

/-- **Lemma 5** (a), the colouring without `pq`. -/
theorem critGraph_delete_colorable (h : IsTriConnected J c) :
    ((critGraph m J c q).deleteEdges {s(.inr (.inr none), .inr (.inl q))}).Colorable (m + 3) := by
  refine (joinClique_colorable_iff.2 (gadget_delete_colorable (q := q) h)).mono_left ?_
  rintro (i | s) (j | t) huv <;> rw [deleteEdges_adj] at huv <;> obtain ⟨h1, h2⟩ := huv
  · exact h1
  · trivial
  · trivial
  · refine joinClique_inr_inr.2 (deleteEdges_adj.2 ⟨h1, fun h3 => h2 ?_⟩)
    rw [Set.mem_singleton_iff] at h3 ⊢
    have := congrArg (Sym2.map (Sum.inr : _ → Fin m ⊕ _)) h3
    simpa using this

/-- Restoring a deleted edge needs at most one more colour. -/
theorem colorable_succ_of_delete {U : Type*} {A : SimpleGraph U} {x y : U} {k : ℕ}
    (h : (A.deleteEdges {s(x, y)}).Colorable k) : A.Colorable (k + 1) := by
  classical
  obtain ⟨C⟩ := h
  have := (Coloring.mk (G := A) (fun u => if u = x then none else some (C u)) fun {u v} huv he => by
    by_cases hu : u = x
    · have hv : v ≠ x := fun hv => huv.ne (hu.trans hv.symm)
      simp [hu, hv] at he
    · by_cases hv : v = x
      · simp [hu, hv] at he
      · simp only [hu, hv, ite_false, Option.some.injEq] at he
        refine C.valid (deleteEdges_adj.2 ⟨huv, fun h3 => ?_⟩) he
        rcases Sym2.eq_iff.1 h3 with ⟨h4, -⟩ | ⟨-, h4⟩
        exacts [hu h4, hv h4]).colorable
  simpa using this

/-- **Lemma 5** (a), the first part. -/
theorem chromaticNumber_critGraph (h : IsTriConnected J c) (hq : c q = 0) :
    (critGraph m J c q).chromaticNumber = (m + 4 : ℕ) :=
  chromaticNumber_eq_iff_colorable_not_colorable.2
    ⟨colorable_succ_of_delete (critGraph_delete_colorable h),
      fun h' => gadget_not_colorable h hq (joinClique_colorable_iff.1 h')⟩

/-- **Lemma 5** (a), the second part. -/
theorem chromaticNumber_critGraph_delete (h : IsTriConnected J c) (hq : c q = 0) :
    ((critGraph m J c q).deleteEdges {s(.inr (.inr none), .inr (.inl q))}).chromaticNumber =
      (m + 3 : ℕ) :=
  chromaticNumber_eq_iff_colorable_not_colorable.2 ⟨critGraph_delete_colorable h, fun h' =>
    gadget_not_colorable h hq (joinClique_colorable_iff.1 (colorable_succ_of_delete h'))⟩

/-- The edge `pq` is critical. -/
theorem critGraph_critical (h : IsTriConnected J c) (hq : c q = 0) :
    IsCriticalEdge (critGraph m J c q) (.inr (.inr none)) (.inr (.inl q)) := by
  refine ⟨show (gadget J c q).Adj (.inr none) (.inl q) from .inl rfl, ?_⟩
  rw [chromaticNumber_critGraph h hq, chromaticNumber_critGraph_delete h hq, Nat.cast_lt]
  omega

/-- **Lemma 5** (b). The assumption that `Q` is triangle-free is not needed. -/
theorem critGraph_hom {T : Type*} {Q : SimpleGraph T} (φ : J →g Q) :
    ∃ f : critGraph m J c q →g joinClique (m + 1) Q, ∀ w, f (.inr (.inl w)) = .inr (φ w) := by
  refine ⟨⟨Sum.elim (fun i => .inl i.castSucc) (Sum.elim (fun w => .inr (φ w)) fun _ =>
    .inl (Fin.last m)), ?_⟩, fun w => rfl⟩
  rintro (i | u | o) (j | v | o') h
  · exact joinClique_inl_inl.2 fun h' => h (Fin.castSucc_injective _ h')
  · trivial
  · exact joinClique_inl_inl.2 (Fin.castSucc_lt_last i).ne
  · trivial
  · exact φ.map_adj h
  · trivial
  · exact joinClique_inl_inl.2 (Fin.castSucc_lt_last j).ne'
  · trivial
  · cases o <;> cases o' <;> exact h.elim

/-- The case `r = 4` of **Lemma 5** (c), for the set `U` of the vertices that are mapped to the
clique. -/
theorem gadget_avoid (h : IsTriConnected J c) (hq : c q = 0) {U : W ⊕ Option (Fin 3) → Prop}
    (h1 : ∀ x y, (gadget J c q).Adj x y → U x → ¬ U y)
    (h2 : ∀ x y z, (gadget J c q).Adj x y → (gadget J c q).Adj x z → (gadget J c q).Adj y z →
      ¬ U x → ¬ U y → U z) (w : W) : ¬ U (.inl w) := by
  by_cases hz : ∀ k, U (.inr (some k))
  · have : ∃ k, c w ≠ k := by
      have : ∀ a : Fin 3, ∃ k, a ≠ k := by decide
      exact this _
    obtain ⟨k, hk⟩ := this
    exact h1 (.inr (some k)) (.inl w) hk (hz k)
  exfalso
  push Not at hz
  obtain ⟨k, hk⟩ := hz
  obtain ⟨s, hsk, hs⟩ := h.class_iff (k := k) (a := fun w => U (.inl w)) fun u v hu hv huv =>
    ⟨fun h3 => h1 (.inl u) (.inl v) huv h3, fun h3 => h2 (.inr (some k)) (.inl v) (.inl u) hv hu
      huv.symm hk h3⟩
  have hs' : ∀ w, U (.inl w) ↔ c w = s := by
    intro w
    by_cases hw : c w = k
    · refine ⟨fun h3 => ?_, fun h3 => absurd (h3.symm.trans hw) hsk⟩
      obtain ⟨w', h4, h5⟩ := h.exists_adj w (k := s) (by rw [hw]; exact hsk)
      exact absurd ((hs w' (by rw [h5]; exact hsk)).2 h5) (h1 (.inl w) (.inl w') h4 h3)
    · exact hs w hw
  by_cases hs0 : s = 0
  · subst hs0
    have hp : ¬ U (.inr none) := h1 (.inl q) (.inr none) (.inl rfl) ((hs' q).2 hq)
    obtain ⟨u, hu⟩ := h.nonempty 1
    obtain ⟨v, huv, hv⟩ := h.exists_adj u (k := 2) (by rw [hu]; decide)
    have h3 := h2 (.inr none) (.inl u) (.inl v) (.inr (by rw [hu]; decide))
      (.inr (by rw [hv]; decide)) huv hp (fun h => by
        have := (hs' u).1 h
        rw [hu] at this
        exact absurd this (by decide))
    have := (hs' v).1 h3
    rw [hv] at this
    exact absurd this (by decide)
  · obtain ⟨u, hu⟩ := h.nonempty s
    have hp : ¬ U (.inr none) := h1 (.inl u) (.inr none) (.inr (by rw [hu]; exact hs0))
      ((hs' u).2 hu)
    obtain ⟨t, ht0, hts⟩ : ∃ t : Fin 3, t ≠ 0 ∧ t ≠ s := by
      have : ∀ s : Fin 3, ∃ t : Fin 3, t ≠ 0 ∧ t ≠ s := by decide
      exact this s
    obtain ⟨v, hqv, hv⟩ := h.exists_adj q (k := t) (by rw [hq]; exact ht0)
    have h3 := h2 (.inr none) (.inl q) (.inl v) (.inl rfl) (.inr (by rw [hv]; exact ht0)) hqv hp
      fun h => hs0 (((hs' q).1 h).symm.trans hq)
    exact hts (hv.symm.trans ((hs' v).1 h3))

/-- **Lemma 5** (c). -/
theorem critGraph_hom_inr (h : IsTriConnected J c) (hq : c q = 0) {T : Type*} {Q : SimpleGraph T}
    (hQ : Q.CliqueFree 3) (f : critGraph m J c q →g joinClique (m + 1) Q) (w : W) :
    ∃ t, f (.inr (.inl w)) = .inr t := by
  classical
  have hf : ∀ {x y}, (critGraph m J c q).Adj x y → (joinClique (m + 1) Q).Adj (f x) (f y) :=
    fun hxy => f.map_adj hxy
  -- the vertices of `Z` are mapped to the clique
  have hZ : ∀ i, ∃ j, f (.inl i) = .inl j := by
    intro i
    rcases hi : f (.inl i) with j | t₀
    · exact ⟨j, rfl⟩
    exfalso
    have hcol : (critGraph m J c q).Colorable (m + 3) := by
      let C : Fin m ⊕ (W ⊕ Option (Fin 3)) → Option (Option (Fin (m + 1))) := fun x =>
        if x = .inl i then none else some (Sum.elim some (fun _ => none) (f x))
      have hadj : ∀ x, x ≠ .inl i → (joinClique (m + 1) Q).Adj (.inr t₀) (f x) := by
        rintro (j | x) hx
        · rw [← hi]
          exact hf (joinClique_inl_inl.2 fun h' => hx (by rw [h']))
        · rw [← hi]
          exact hf joinClique_inl_inr
      have := (Coloring.mk (G := critGraph m J c q) C fun {x y} hxy he => by
        by_cases hx : x = .inl i
        · have hy : y ≠ .inl i := fun hy => hxy.ne (hx.trans hy.symm)
          simp [C, hx, hy] at he
        · by_cases hy : y = .inl i
          · simp [C, hx, hy] at he
          · simp only [C, hx, hy, ite_false, Option.some.injEq] at he
            have h3 := hf hxy
            have h4 := hadj x hx
            have h5 := hadj y hy
            rcases hfx : f x with a | a <;> rcases hfy : f y with b | b <;>
              rw [hfx, hfy] at h3 he <;> rw [hfx] at h4 <;> rw [hfy] at h5
            · exact h3 (Option.some_injective _ he)
            · simp at he
            · simp at he
            · exact hQ _ (is3Clique_triple_iff.2 ⟨h4, h5, h3⟩)).colorable
      simpa using this
    have h1 := chromaticNumber_critGraph (m := m) h hq
    have h2 := hcol.chromaticNumber_le
    rw [h1, Nat.cast_le] at h2
    omega
  choose g hg using hZ
  have hginj : Function.Injective g := fun i j hij => by
    by_contra hne
    have := hf (joinClique_inl_inl (Q := gadget J c q).2 hne)
    rw [hg, hg, hij] at this
    exact this rfl
  have h1 : ∀ x y, (gadget J c q).Adj x y → (∃ j, f (.inr x) = .inl j) →
      ¬ ∃ j, f (.inr y) = .inl j := by
    rintro x y hxy ⟨a, ha⟩ ⟨b, hb⟩
    have hab : a ≠ b := by
      have := hf (joinClique_inr_inr.2 hxy)
      rwa [ha, hb, joinClique_inl_inl] at this
    have hx : ∀ i, g i ≠ a := fun i => by
      have := hf (joinClique_inl_inr (Q := gadget J c q) (i := i) (t := x))
      rwa [ha, hg, joinClique_inl_inl] at this
    have hy : ∀ i, g i ≠ b := fun i => by
      have := hf (joinClique_inl_inr (Q := gadget J c q) (i := i) (t := y))
      rwa [hb, hg, joinClique_inl_inl] at this
    have hinj : Function.Injective (fun o : Option (Option (Fin m)) =>
        o.elim a fun o => o.elim b g) := by
      rintro (_ | _ | i) (_ | _ | j) he <;> simp only [Option.elim] at he
      · rfl
      · exact absurd he hab
      · exact absurd he.symm (hx j)
      · exact absurd he.symm hab
      · rfl
      · exact absurd he.symm (hy j)
      · exact absurd he (hx i)
      · exact absurd he (hy i)
      · rw [hginj he]
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  have h2 := gadget_avoid h hq (U := fun x => ∃ j, f (.inr x) = .inl j) h1
    (by
      intro x y z hxy hxz hyz hx hy
      by_contra hz
      have h3 := hf (joinClique_inr_inr.2 hxy)
      have h4 := hf (joinClique_inr_inr.2 hxz)
      have h5 := hf (joinClique_inr_inr.2 hyz)
      rcases hfx : f (.inr x) with a | a
      · exact hx ⟨a, hfx⟩
      rcases hfy : f (.inr y) with b | b
      · exact hy ⟨b, hfy⟩
      rcases hfz : f (.inr z) with d | d
      · exact hz ⟨d, hfz⟩
      rw [hfx, hfy] at h3
      rw [hfx, hfz] at h4
      rw [hfy, hfz] at h5
      exact hQ _ (is3Clique_triple_iff.2 ⟨h3, h4, h5⟩)) w
  rcases hw : f (.inr (.inl w)) with j | t
  · exact absurd ⟨j, hw⟩ h2
  · exact ⟨t, rfl⟩

end FoxWigdersonRemovalThresholds
