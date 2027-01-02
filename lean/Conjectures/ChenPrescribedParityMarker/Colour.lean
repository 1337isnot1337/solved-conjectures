import Conjectures.ChenPrescribedParityMarker.Mesh
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A two-colouring that keeps a large haven

For every large haven there is a two-colouring `c` of the vertices such that the graph of the edges
with differently coloured ends still has a large haven inside the given one.  The colouring is a
maximum cut of a mesh, which has bounded degree.
-/

namespace ChenPrescribedParityMarker

/-- The edges of `G` whose ends have different colours. -/
def Bic {V : Type} (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ c a ≠ c b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

lemma bic_conn {V : Type} {G : SimpleGraph V} {c : V → Bool} {K : Set V} (h : Conn (Bic G c) K) :
    Conn G K := fun u hu v hv =>
  Relation.ReflTransGen.mono
    (r := fun a b => (Bic G c).Adj a b ∧ a ∈ K ∧ b ∈ K) (fun _ _ h => ⟨h.1.1, h.2⟩) u v (h u hu v hv)

/-- `a` and `b` are consecutive in `l`, in one of the two orders. -/
def Nb {V : Type} (l : List V) (a b : V) : Prop :=
  (∃ s t, l = s ++ a :: b :: t) ∨ ∃ s t, l = s ++ b :: a :: t

lemma Nb.symm {V : Type} {l : List V} {a b : V} (h : Nb l a b) : Nb l b a := Or.symm h

lemma Nb.mem {V : Type} {l : List V} {a b : V} (h : Nb l a b) : a ∈ l ∧ b ∈ l := by
  rcases h with ⟨s, t, rfl⟩ | ⟨s, t, rfl⟩ <;> simp

lemma Nb.adj {V : Type} {G : SimpleGraph V} {l : List V} (hl : l.IsChain G.Adj) {a b : V}
    (h : Nb l a b) : G.Adj a b := by
  rcases h with ⟨s, t, rfl⟩ | ⟨s, t, rfl⟩
  · exact (List.isChain_cons_cons.mp hl.right_of_append).1
  · exact (List.isChain_cons_cons.mp hl.right_of_append).1.symm

lemma succ_unique {V : Type} {l : List V} (hl : l.Nodup) {a b b' : V} {s t s' t' : List V}
    (h : l = s ++ a :: b :: t) (h' : l = s' ++ a :: b' :: t') : b = b' := by
  induction l generalizing s s' with
  | nil => simp at h
  | cons d l ih =>
    have hd := List.nodup_cons.mp hl
    cases s with
    | nil =>
      cases s' with
      | nil => simp at h h'; rw [h.2] at h'; simp at h'; exact h'.2.1
      | cons x s' =>
        simp at h h'
        exact absurd (h.1 ▸ (h'.2 ▸ by simp : a ∈ l)) hd.1
    | cons y s =>
      cases s' with
      | nil =>
        simp at h h'
        exact absurd (h'.1 ▸ (h.2 ▸ by simp : a ∈ l)) hd.1
      | cons x s' =>
        simp at h h'
        exact ih hd.2 h.2 h'.2

lemma pred_unique {V : Type} {l : List V} (hl : l.Nodup) {a b b' : V} {s t s' t' : List V}
    (h : l = s ++ b :: a :: t) (h' : l = s' ++ b' :: a :: t') : b = b' := by
  have e : ∀ (s t : List V) (x : V), l = s ++ x :: a :: t → l.reverse = t.reverse ++ a :: x :: s.reverse := by
    intro s t x h; rw [h]; simp
  exact succ_unique (List.nodup_reverse.mpr hl) (e _ _ _ h) (e _ _ _ h')

lemma nb_card {V : Type} [Fintype V] [DecidableEq V] {κ : Type} (L : κ → List V) (K : Set κ)
    (hn : ∀ k ∈ K, (L k).Nodup) (hd : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → ∀ v ∈ L k, v ∉ L k') (a : V)
    (X : Finset V) (hX : ∀ b ∈ X, ∃ k ∈ K, Nb (L k) a b) : X.card ≤ 2 := by
  classical
  have h1 : (X.filter (fun b => ∃ k ∈ K, ∃ s t, L k = s ++ a :: b :: t)).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro b hb b' hb'
    obtain ⟨_, k, hk, s, t, e⟩ := Finset.mem_filter.mp hb
    obtain ⟨_, k', hk', s', t', e'⟩ := Finset.mem_filter.mp hb'
    have : k = k' := by
      by_contra hne
      exact hd k hk k' hk' hne a (by rw [e]; simp) (by rw [e']; simp)
    subst this
    exact succ_unique (hn k hk) e e'
  have h2 : (X.filter (fun b => ∃ k ∈ K, ∃ s t, L k = s ++ b :: a :: t)).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro b hb b' hb'
    obtain ⟨_, k, hk, s, t, e⟩ := Finset.mem_filter.mp hb
    obtain ⟨_, k', hk', s', t', e'⟩ := Finset.mem_filter.mp hb'
    have : k = k' := by
      by_contra hne
      exact hd k hk k' hk' hne a (by rw [e]; simp) (by rw [e']; simp)
    subst this
    exact pred_unique (hn k hk) e e'
  have h3 : X ⊆ X.filter (fun b => ∃ k ∈ K, ∃ s t, L k = s ++ a :: b :: t) ∪
      X.filter (fun b => ∃ k ∈ K, ∃ s t, L k = s ++ b :: a :: t) := by
    intro b hb
    obtain ⟨k, hk, h | h⟩ := hX b hb
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, k, hk, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, k, hk, h⟩)
  have h4 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
  omega

/-- A list with a member inside and a member outside `A` has consecutive such members. -/
lemma cross_nb {V : Type} (A : Set V) : ∀ l : List V, (∃ v ∈ l, v ∈ A) → (∃ v ∈ l, v ∉ A) →
    ∃ a b, Nb l a b ∧ a ∈ A ∧ b ∉ A := by
  intro l
  induction l with
  | nil => simp
  | cons d l ih =>
    intro h1 h2
    cases l with
    | nil =>
      obtain ⟨v, hv, hvA⟩ := h1
      obtain ⟨w, hw, hwA⟩ := h2
      simp at hv hw; subst hv; subst hw; exact absurd hvA hwA
    | cons e l =>
      have lift : ∀ a b, Nb (e :: l) a b → Nb (d :: e :: l) a b := by
        rintro a b (⟨s, t, h⟩ | ⟨s, t, h⟩)
        · exact Or.inl ⟨d :: s, t, by rw [h]; rfl⟩
        · exact Or.inr ⟨d :: s, t, by rw [h]; rfl⟩
      have here : Nb (d :: e :: l) d e := Or.inl ⟨[], l, rfl⟩
      by_cases hd : d ∈ A <;> by_cases he : e ∈ A
      · obtain ⟨w, hw, hwA⟩ := h2
        have hw' : w ∈ e :: l := (List.mem_cons.mp hw).resolve_left (fun h => hwA (h ▸ hd))
        obtain ⟨a, b, h, h'⟩ := ih ⟨e, by simp, he⟩ ⟨w, hw', hwA⟩
        exact ⟨a, b, lift a b h, h'⟩
      · exact ⟨d, e, here, hd, he⟩
      · exact ⟨e, d, here.symm, he, hd⟩
      · obtain ⟨w, hw, hwA⟩ := h1
        have hw' : w ∈ e :: l := (List.mem_cons.mp hw).resolve_left (fun h => hd (h ▸ hwA))
        obtain ⟨a, b, h, h'⟩ := ih ⟨w, hw', hwA⟩ ⟨e, by simp, he⟩
        exact ⟨a, b, lift a b h, h'⟩

lemma split_card {V κ : Type} (A : Set V) (X : Finset (V × V)) (L : κ → List V) (T : Finset κ)
    (hd : ∀ k ∈ T, ∀ k' ∈ T, k ≠ k' → ∀ v ∈ L k, v ∉ L k')
    (h1 : ∀ k ∈ T, (∃ v ∈ L k, v ∈ A) ∧ ∃ v ∈ L k, v ∉ A)
    (hX : ∀ k ∈ T, ∀ a b, Nb (L k) a b → a ∈ A → b ∉ A → (a, b) ∈ X) : T.card ≤ X.card := by
  refine card_hit X (fun k => {p : V × V | p.1 ∈ L k}) T ?_ ?_
  · intro k hk k' hk' hne
    exact Set.disjoint_left.mpr fun p hp hp' => hd k hk k' hk' hne _ hp hp'
  · intro k hk
    obtain ⟨a, b, h, ha, hb⟩ := cross_nb A (L k) (h1 k hk).1 (h1 k hk).2
    exact ⟨(a, b), hX k hk a b h ha hb, h.mem.1⟩

/-- The edges of a mesh. -/
def Mesh.E {V : Type} {G : SimpleGraph V} {M : ℕ} (m : Mesh G M) (a b : V) : Prop :=
  (∃ i < M, Nb (m.A i) a b) ∨ ∃ u < M, ∃ f < M, u ≠ f ∧ Nb (m.B (m.key u f)) a b

/-- The edge boundary of `A` in a mesh bounds the number of rows that start in `A`, or outside. -/
lemma Mesh.expand {V : Type} {G : SimpleGraph V} {M : ℕ} (m : Mesh G M) (A : Set V)
    (r : ℕ → V) (hr : ∀ i < M, r i ∈ m.A i) (X : Finset (V × V))
    (hX : ∀ a b, m.E a b → a ∈ A → b ∉ A → (a, b) ∈ X) (I J : Finset ℕ)
    (hI : ∀ i ∈ I, i < M ∧ r i ∈ A) (hJ : ∀ i ∈ J, i < M ∧ r i ∉ A) :
    I.card ≤ 2 * X.card ∨ J.card ≤ 2 * X.card := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hcI, hcJ⟩ := hcon
  let sp : ℕ → Prop := fun i => (∃ v ∈ m.A i, v ∈ A) ∧ ∃ v ∈ m.A i, v ∉ A
  have h1 : ((I ∪ J).filter sp).card ≤ X.card := by
    refine split_card A X m.A _ ?_ (fun k hk => (Finset.mem_filter.mp hk).2) ?_
    · intro k hk k' hk'
      have hk := (Finset.mem_filter.mp hk).1
      have hk' := (Finset.mem_filter.mp hk').1
      exact m.rowDisj k ((Finset.mem_union.mp hk).elim (fun h => (hI k h).1) (fun h => (hJ k h).1))
        k' ((Finset.mem_union.mp hk').elim (fun h => (hI k' h).1) (fun h => (hJ k' h).1))
    · intro k hk a b h
      have hk := (Finset.mem_filter.mp hk).1
      exact hX a b (Or.inl ⟨k, (Finset.mem_union.mp hk).elim (fun h => (hI k h).1)
        (fun h => (hJ k h).1), h⟩)
  have hfI : (I.filter sp).card ≤ X.card :=
    (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)).trans h1
  have hfJ : (J.filter sp).card ≤ X.card :=
    (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right)).trans h1
  have sI := Finset.card_filter_add_card_filter_not (s := I) sp
  have sJ := Finset.card_filter_add_card_filter_not (s := J) sp
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (I.filter (fun i => ¬ sp i)).card by omega)
  obtain ⟨huI, hus⟩ := Finset.mem_filter.mp hu
  obtain ⟨huM, huA⟩ := hI u huI
  have huall : ∀ v ∈ m.A u, v ∈ A := by
    intro v hv; by_contra hvA
    exact hus ⟨⟨_, hr u huM, huA⟩, v, hv, hvA⟩
  have hJ' : ∀ f ∈ J.filter (fun i => ¬ sp i), f < M ∧ u ≠ f ∧ ∀ v ∈ m.A f, v ∉ A := by
    intro f hf
    obtain ⟨hfJ, hfs⟩ := Finset.mem_filter.mp hf
    obtain ⟨hfM, hfA⟩ := hJ f hfJ
    refine ⟨hfM, fun e => hfA (e ▸ huA), fun v hv hvA => hfs ⟨⟨v, hv, hvA⟩, _, hr f hfM, hfA⟩⟩
  have h2 := split_card A X (fun f => m.B (m.key u f)) (J.filter (fun i => ¬ sp i)) (by
    intro f hf f' hf' hne
    obtain ⟨a1, a2, _⟩ := hJ' f hf
    obtain ⟨b1, b2, _⟩ := hJ' f' hf'
    exact m.gateDisj u huM f a1 a2 u huM f' b1 b2 (fun e => hne (m.inj u huM f a1 a2 f' b1 b2 e)))
    (by
      intro f hf
      obtain ⟨a1, a2, a3⟩ := hJ' f hf
      obtain ⟨v, hv, hv'⟩ := m.meet1 u huM f a1 a2
      obtain ⟨w, hw, hw'⟩ := m.meet2 u huM f a1 a2
      exact ⟨⟨v, hv, huall v hv'⟩, w, hw, a3 w hw'⟩) (by
      intro f hf a b h
      obtain ⟨a1, a2, a3⟩ := hJ' f hf
      exact hX a b (Or.inr ⟨u, huM, f, a1, a2, h⟩))
  omega

/-- In a maximum cut, at least half of the edges between `A` and its complement are cut. -/
lemma max_cut {V : Type} [Fintype V] [DecidableEq V] (E : V → V → Prop) :
    ∃ c : V → Bool, ∀ A : Set V, ∀ X Y : Finset (V × V),
      (∀ p, p ∈ X ↔ E p.1 p.2 ∧ ¬(p.1 ∈ A ↔ p.2 ∈ A)) →
      (∀ p, p ∈ Y ↔ p ∈ X ∧ c p.1 ≠ c p.2) → X.card ≤ 2 * Y.card := by
  classical
  let N : (V → Bool) → ℕ := fun c =>
    (Finset.univ.filter (fun p : V × V => E p.1 p.2 ∧ c p.1 ≠ c p.2)).card
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image (Finset.univ : Finset (V → Bool)) N
    ⟨fun _ => false, Finset.mem_univ _⟩
  refine ⟨c, fun A X Y hX hY => ?_⟩
  let c' : V → Bool := fun v => if v ∈ A then !c v else c v
  have hm := hc c' (Finset.mem_univ _)
  let R := Finset.univ.filter (fun p : V × V => E p.1 p.2 ∧ c p.1 ≠ c p.2 ∧ (p.1 ∈ A ↔ p.2 ∈ A))
  have e1 : Finset.univ.filter (fun p : V × V => E p.1 p.2 ∧ c p.1 ≠ c p.2) = R ∪ Y := by
    ext p
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hY, hX]
    tauto
  have e2 : Finset.univ.filter (fun p : V × V => E p.1 p.2 ∧ c' p.1 ≠ c' p.2) = R ∪ (X \ Y) := by
    ext p
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff, hY, hX, c']
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;> cases c p.1 <;> cases c p.2 <;>
      simp [h1, h2]
  have d1 : Disjoint R Y := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [R, Finset.mem_filter] at hp
    exact ((hX p).mp ((hY p).mp hp').1).2 hp.2.2.2
  have d2 : Disjoint R (X \ Y) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [R, Finset.mem_filter] at hp
    exact ((hX p).mp (Finset.mem_sdiff.mp hp').1).2 hp.2.2.2
  simp only [N] at hm
  rw [e1, e2, Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint d2] at hm
  have h3 : Y ⊆ X := fun p hp => ((hY p).mp hp).1
  have h4 := Finset.card_sdiff_add_card_eq_card h3
  omega

open Classical in
/-- If every union of components is small or has a small complement, one component is large. -/
lemma big_comp {V : Type} [Fintype V] (G : SimpleGraph V) (R : Set V)
    (M s : ℕ) (r : ℕ → V) (hM : 4 * s < M)
    (hR : ((Finset.range M).filter (fun i => r i ∉ R)).card ≤ s)
    (h : ∀ A : Set V, A ⊆ R → (∀ a ∈ A, ∀ b ∈ R, G.Adj a b → b ∈ A) →
      ((Finset.range M).filter (fun i => r i ∈ A)).card ≤ s ∨
      ((Finset.range M).filter (fun i => r i ∉ A)).card ≤ s) :
    ∃ v ∈ R, ((Finset.range M).filter (fun i => r i ∉ Comp G R v)).card ≤ s := by
  classical
  by_contra hcon
  push Not at hcon
  have hall : ∀ W : Finset V, (∀ v ∈ W, v ∈ R) →
      ((Finset.range M).filter (fun i => r i ∈ ⋃ v ∈ W, Comp G R v)).card ≤ s := by
    intro W
    induction W using Finset.induction with
    | empty => intro _; simp
    | insert v W hv ih =>
      intro hW
      have h1 := ih (fun w hw => hW w (Finset.mem_insert_of_mem hw))
      have hvR := hW v (Finset.mem_insert_self _ _)
      have h2 : ((Finset.range M).filter (fun i => r i ∈ Comp G R v)).card ≤ s :=
        (h _ (comp_sub hvR) (fun a ha b hb hab => comp_closed hvR ha hb hab)).resolve_right
          (by have := hcon v hvR; omega)
      have h3 : ((Finset.range M).filter (fun i => r i ∈ ⋃ w ∈ insert v W, Comp G R w)).card ≤
          s + s := by
        refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add h2 h1))
        intro i hi
        simp only [Finset.mem_filter, Set.mem_iUnion, Finset.mem_union, Finset.mem_insert,
          exists_prop] at hi ⊢
        obtain ⟨h0, w, rfl | hw, h4⟩ := hi
        · exact Or.inl ⟨h0, h4⟩
        · exact Or.inr ⟨h0, w, hw, h4⟩
      refine (h (⋃ w ∈ insert v W, Comp G R w) ?_ ?_).resolve_right ?_
      · intro x hx
        simp only [Set.mem_iUnion, exists_prop] at hx
        obtain ⟨w, hw, hx⟩ := hx
        exact comp_sub (hW w hw) hx
      · intro a ha b hb hab
        simp only [Set.mem_iUnion, exists_prop] at ha ⊢
        obtain ⟨w, hw, ha⟩ := ha
        exact ⟨w, hw, comp_closed (hW w hw) ha hb hab⟩
      · have h5 := Finset.card_filter_add_card_filter_not (s := Finset.range M)
          (fun i => r i ∈ ⋃ w ∈ insert v W, Comp G R w)
        rw [Finset.card_range] at h5
        omega
  have h1 := hall (Finset.univ.filter (fun v => v ∈ R)) (fun v hv => (Finset.mem_filter.mp hv).2)
  have h2 : (Finset.range M).card ≤ s + s := by
    refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ _).trans (Nat.add_le_add hR h1))
    intro i hi
    by_cases hiR : r i ∈ R
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, ?_⟩)
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨r i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiR⟩, comp_self⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hiR⟩)
  rw [Finset.card_range] at h2
  omega

theorem colour_haven (θ' : ℕ) : ∃ θ0 : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (θ : ℕ)
    (h : Haven G θ), θ0 ≤ θ → ∃ (c : V → Bool) (h' : Haven (Bic G c) θ'),
      ∀ S : Finset V, S.card ≤ θ' → h'.β S ⊆ h.β S := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, s = 32 * θ' + 2 := ⟨_, rfl⟩
  obtain ⟨θ1, hθ1⟩ := mesh (8 * s) (θ' + 1) (by omega)
  refine ⟨θ1 + θ', fun V _ G θ h hθ => ?_⟩
  obtain ⟨m, hm⟩ := hθ1 V G θ h (by omega)
  have hr : ∀ i, ∃ v : V, i < 8 * s → v ∈ m.A i := by
    intro i
    by_cases hi : i < 8 * s
    · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (m.rowNe i hi)
      exact ⟨v, fun _ => hv⟩
    · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (m.rowNe 0 (by omega))
      exact ⟨v, fun h => absurd h hi⟩
  choose r hr using hr
  have rinj : ∀ i < 8 * s, ∀ j < 8 * s, r i = r j → i = j := by
    intro i hi j hj e
    by_contra hne
    exact m.rowDisj i hi j hj hne _ (hr i hi) (e ▸ hr j hj)
  obtain ⟨c, hc⟩ := max_cut m.E
  have hmiss : ∀ S : Finset V, S.card ≤ θ' →
      ((Finset.range (8 * s)).filter (fun i => r i ∉ {v | v ∉ S})).card ≤ S.card := by
    intro S _
    refine Finset.card_le_card_of_injOn r ?_ ?_
    · intro i hi
      have := (Finset.mem_filter.mp hi).2
      simpa using this
    · intro i hi j hj e
      exact rinj i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) j
        (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) e
  have hdeg : ∀ (a : V) (X : Finset V), (∀ b ∈ X, m.E a b) → X.card ≤ 4 := by
    intro a X hX
    have h1 := nb_card m.A {i | i < 8 * s} (fun k hk => (m.rowPath k hk).1)
      (fun k hk k' hk' => m.rowDisj k hk k' hk') a (X.filter (fun b => ∃ i < 8 * s, Nb (m.A i) a b))
      (fun b hb => (Finset.mem_filter.mp hb).2)
    have h2 := nb_card m.B {k | ∃ u < 8 * s, ∃ f < 8 * s, u ≠ f ∧ k = m.key u f} (by
        rintro _ ⟨u, hu, f, hf, huf, rfl⟩; exact (m.gatePath u hu f hf huf).1) (by
        rintro _ ⟨u, hu, f, hf, huf, rfl⟩ _ ⟨u', hu', f', hf', huf', rfl⟩ hne
        exact m.gateDisj u hu f hf huf u' hu' f' hf' huf' hne) a
      (X.filter (fun b => ∃ u < 8 * s, ∃ f < 8 * s, u ≠ f ∧ Nb (m.B (m.key u f)) a b)) (by
        intro b hb
        obtain ⟨_, u, hu, f, hf, huf, h⟩ := Finset.mem_filter.mp hb
        exact ⟨_, ⟨u, hu, f, hf, huf, rfl⟩, h⟩)
    have h3 := (Finset.card_le_card (show X ⊆ X.filter (fun b => ∃ i < 8 * s, Nb (m.A i) a b) ∪
        X.filter (fun b => ∃ u < 8 * s, ∃ f < 8 * s, u ≠ f ∧ Nb (m.B (m.key u f)) a b) from
        fun b hb => by
      rcases hX b hb with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, h⟩))).trans
      (Finset.card_union_le _ _)
    omega
  have Esymm : ∀ a b, m.E a b → m.E b a := by
    rintro a b (⟨i, hi, h⟩ | ⟨u, hu, f, hf, huf, h⟩)
    · exact Or.inl ⟨i, hi, h.symm⟩
    · exact Or.inr ⟨u, hu, f, hf, huf, h.symm⟩
  have Eadj : ∀ a b, m.E a b → G.Adj a b := by
    rintro a b (⟨i, hi, h⟩ | ⟨u, hu, f, hf, huf, h⟩)
    · exact h.adj (m.rowPath i hi).2
    · exact h.adj (m.gatePath u hu f hf huf).2
  have hbig : ∀ S : Finset V, S.card ≤ θ' → ∃ v ∈ {v | v ∉ S},
      ((Finset.range (8 * s)).filter (fun i => r i ∉ Comp (Bic G c) {v | v ∉ S} v)).card ≤ s := by
    intro S hS
    refine big_comp (Bic G c) {v | v ∉ S} (8 * s) s r (by omega)
      (by have := (hmiss S hS).trans (show S.card ≤ s by omega); convert this) ?_
    intro A hAS hA
    let X := Finset.univ.filter (fun p : V × V => m.E p.1 p.2 ∧ ¬(p.1 ∈ A ↔ p.2 ∈ A))
    let Y := X.filter (fun p => c p.1 ≠ c p.2)
    have hXY := hc A X Y (by simp [X]) (by simp [Y])
    have hY : Y.card ≤ 8 * S.card := by
      have hY1 : Y ⊆ S.biUnion (fun v => (Finset.univ.filter (fun b => m.E v b)).image (fun b => (v, b))) ∪
          S.biUnion (fun v => (Finset.univ.filter (fun b => m.E v b)).image (fun b => (b, v))) := by
        rintro ⟨a, b⟩ hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hp3, hp4⟩ := Finset.mem_filter.mp hp1
        simp only at hp2 hp3 hp4
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        by_cases haS : a ∈ S
        · exact Or.inl ⟨a, haS, b, hp3, rfl⟩
        by_cases hbS : b ∈ S
        · exact Or.inr ⟨b, hbS, a, Esymm _ _ hp3, rfl⟩
        exact absurd ⟨fun ha => hA a ha b hbS ⟨Eadj _ _ hp3, hp2⟩,
          fun hb => hA b hb a haS ⟨(Eadj _ _ hp3).symm, hp2.symm⟩⟩ hp4
      have hY2 : ∀ g : V → V → V × V,
          (S.biUnion (fun v => (Finset.univ.filter (fun b => m.E v b)).image (g v))).card ≤
            S.card * 4 := by
        intro g
        refine Finset.card_biUnion_le_card_mul _ _ _ (fun v _ => Finset.card_image_le.trans ?_)
        exact hdeg v _ (fun b hb => (Finset.mem_filter.mp hb).2)
      have := (Finset.card_le_card hY1).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (hY2 (fun v b => (v, b))) (hY2 (fun v b => (b, v)))))
      omega
    have hE := m.expand A r hr X (by
        intro a b hab ha hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, fun h => hb (h.mp ha)⟩)
      ((Finset.range (8 * s)).filter (fun i => r i ∈ A))
      ((Finset.range (8 * s)).filter (fun i => r i ∉ A))
      (fun i hi => ⟨Finset.mem_range.mp (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)
      (fun i hi => ⟨Finset.mem_range.mp (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)
    rcases hE with hE | hE
    · left; omega
    · right; omega
  have hv : ∀ S : Finset V, ∃ v : V, S.card ≤ θ' → v ∈ {v | v ∉ S} ∧
      ((Finset.range (8 * s)).filter (fun i => r i ∉ Comp (Bic G c) {v | v ∉ S} v)).card ≤ s := by
    intro S
    by_cases hS : S.card ≤ θ'
    · obtain ⟨v, h1, h2⟩ := hbig S hS
      exact ⟨v, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨r 0, fun h => absurd h hS⟩
  choose v hv using hv
  have common : ∀ S : Finset V, S.card ≤ θ' → ∀ S' : Finset V, S'.card ≤ θ' → ∀ T : Finset ℕ,
      T.card ≤ 2 * θ' → ∃ i < 8 * s, i ∉ T ∧ r i ∈ Comp (Bic G c) {v | v ∉ S} (v S) ∧
        r i ∈ Comp (Bic G c) {v | v ∉ S'} (v S') := by
    intro S hS S' hS' T hT
    by_contra hcon
    push Not at hcon
    have h1 : Finset.range (8 * s) ⊆ T ∪
        ((Finset.range (8 * s)).filter (fun i => r i ∉ Comp (Bic G c) {v | v ∉ S} (v S)) ∪
        (Finset.range (8 * s)).filter (fun i => r i ∉ Comp (Bic G c) {v | v ∉ S'} (v S'))) := by
      intro i hi
      have := hcon i (Finset.mem_range.mp hi)
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have h2 := Finset.card_le_card h1
    have h3 := Finset.card_union_le T
      ((Finset.range (8 * s)).filter (fun i => r i ∉ Comp (Bic G c) {v | v ∉ S} (v S)) ∪
        (Finset.range (8 * s)).filter (fun i => r i ∉ Comp (Bic G c) {v | v ∉ S'} (v S')))
    have h4 := Finset.card_union_le
      ((Finset.range (8 * s)).filter (fun i => r i ∉ Comp (Bic G c) {v | v ∉ S} (v S)))
      ((Finset.range (8 * s)).filter (fun i => r i ∉ Comp (Bic G c) {v | v ∉ S'} (v S')))
    have h5 := (hv S hS).2
    have h6 := (hv S' hS').2
    rw [Finset.card_range] at h2
    omega
  refine ⟨c, { β := fun S => Comp (Bic G c) {v | v ∉ S} (v S)
               conn := fun S _ => comp_conn
               ne := fun S _ => ⟨_, comp_self⟩
               disj := fun S hS a ha haβ => comp_sub (hv S hS).1 haβ ha
               closed := fun S hS a ha b hb hab => comp_closed (hv S hS).1 ha hb hab
               anti := ?_ }, ?_⟩
  · intro S S' hSS hS'
    have hS : S.card ≤ θ' := (Finset.card_le_card hSS).trans hS'
    obtain ⟨i, _, _, h1, h2⟩ := common S hS S' hS' ∅ (by simp)
    exact conn_sub_comp (hv S hS).1 comp_conn
      (fun x hx hxS => comp_sub (hv S' hS').1 hx (hSS hxS)) h2 h1
  · intro S hS
    let T1 := (Finset.range (8 * s)).filter (fun i => ∀ w ∈ m.A i, w ∉ h.β S)
    let T2 := (Finset.range (8 * s)).filter (fun i => ∃ w ∈ S, w ∈ m.A i)
    have hT1 : T1.card ≤ S.card := hm S (by omega) T1 (fun i hi =>
      ⟨Finset.mem_range.mp (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)
    have hT2 : T2.card ≤ S.card := by
      refine card_hit S (fun i => {w | w ∈ m.A i}) T2 ?_ (fun i hi => (Finset.mem_filter.mp hi).2)
      intro i hi j hj hij
      exact Set.disjoint_left.mpr (m.rowDisj i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hij)
    obtain ⟨i, hi, hiT, h1, _⟩ := common S hS S hS (T1 ∪ T2) (by
      have := Finset.card_union_le T1 T2; omega)
    have hi1 : ∃ w ∈ m.A i, w ∈ h.β S := by
      by_contra hcon; push Not at hcon
      exact hiT (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hcon⟩))
    have hi2 : ∀ w ∈ m.A i, w ∉ S := by
      intro w hw hwS
      exact hiT (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, w, hwS, hw⟩))
    obtain ⟨w, hw, hwβ⟩ := hi1
    have hSθ : S.card ≤ θ := by omega
    have h2 : {w | w ∈ m.A i} ⊆ h.β S := conn_sub (list_conn _ (m.rowPath i hi).2) _ hw hwβ
      (fun a _ haβ b hb hab => h.closed S hSθ a haβ b (hi2 b hb) hab)
    exact conn_sub (bic_conn comp_conn) _ h1 (h2 (hr i hi))
      (fun a _ haβ b hb hab => h.closed S hSθ a haβ b (comp_sub (hv S hS).1 hb) hab)

end ChenPrescribedParityMarker
