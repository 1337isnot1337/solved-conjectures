import Conjectures.LeastPlanarUniversal.GraphU

/-!
# The graph `U` is universal (Lemma 6)

* `MinorFree.of_map`: isolated vertices do not matter for `MinorFree`.
* `isContained_chainGraph`: `chainGraph g` contains every countable graph without `K₅` and `K₃,₃` minors.
-/

namespace LeastPlanarUniversal

open SimpleGraph KrillMinorClass Finset

/-- If all vertices of `K` have a neighbour, then all vertices of a model of `K` have a neighbour. -/
lemma exists_adj_of_model {W V : Type*} {K : SimpleGraph W} {H : SimpleGraph V} {B : W → Set V}
    (h : IsModel K H B) (hK : ∀ i, ∃ j, K.Adj i j) {i : W} {x : V} (hx : x ∈ B i) :
    ∃ y, H.Adj x y := by
  by_cases h1 : ∃ b ∈ B i, b ∉ ({x} : Set V)
  · obtain ⟨a, -, rfl, b, -, -, hab⟩ :=
      ((connected_iff_cut _ _).1 (h.connected i)).2 {x} ⟨x, hx, rfl⟩ h1
    exact ⟨b, hab⟩
  · push Not at h1
    obtain ⟨j, hj⟩ := hK i
    obtain ⟨a, ha, b, -, hab⟩ := h.edge i j hj
    obtain rfl : a = x := h1 a ha
    exact ⟨b, hab⟩

/-- A map that sends edges to edges and is injective on the vertices that are not isolated carries minors
over. -/
lemma isMinor_of_map {W V V' : Type*} {K : SimpleGraph W} {H : SimpleGraph V} {G : SimpleGraph V'}
    (r : V → V') (hr : ∀ x y, H.Adj x y → G.Adj (r x) (r y))
    (hinj : ∀ x y x' y', H.Adj x x' → H.Adj y y' → r x = r y → x = y)
    (hK : ∀ i, ∃ j, K.Adj i j) (h : IsMinor K H) : IsMinor K G := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun i => r '' B i, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · exact connected_image_on (hB.connected i) fun x _ y _ => hr x y
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain ⟨x', hx'⟩ := exists_adj_of_model hB hK hx
    obtain ⟨y', hy'⟩ := exists_adj_of_model hB hK hy
    have := hinj y x y' x' hy' hx' hxy
    exact Set.disjoint_left.1 (hB.disjoint i j hij) hx (this ▸ hy)
  · obtain ⟨a, ha, b, hb, hab⟩ := hB.edge i j hij
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hr a b hab⟩

lemma MinorFree.of_map {V : Type*} {G : SimpleGraph V} (hG : MinorFree G) (e : V ↪ ℕ) :
    MinorFree (G.map e) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have h : ∀ x y, ¬ (G.map e).Adj x y := fun x y h => by
      obtain ⟨u, _⟩ := (map_adj e G x y).1 h
      exact hV.false u
    constructor <;> rintro ⟨B, hB⟩
    · obtain ⟨a, -, b, -, hab⟩ := hB.edge 0 1 (by simp)
      exact h a b hab
    · obtain ⟨a, -, b, -, hab⟩ := hB.edge (.inl 0) (.inr 0) (by simp)
      exact h a b hab
  have hr : ∀ x y, (G.map e).Adj x y → G.Adj (Function.invFun e x) (Function.invFun e y) := by
    intro x y h
    obtain ⟨u, v, huv, rfl, rfl⟩ := (map_adj e G x y).1 h
    rwa [Function.leftInverse_invFun e.injective, Function.leftInverse_invFun e.injective]
  have hinj : ∀ x y x' y', (G.map e).Adj x x' → (G.map e).Adj y y' →
      Function.invFun e x = Function.invFun e y → x = y := by
    intro x y x' y' h h' hxy
    obtain ⟨u, _, _, rfl, _⟩ := (map_adj e G x x').1 h
    obtain ⟨v, _, _, rfl, _⟩ := (map_adj e G y y').1 h'
    rw [Function.leftInverse_invFun e.injective, Function.leftInverse_invFun e.injective] at hxy
    rw [hxy]
  refine ⟨fun h => hG.1 (isMinor_of_map _ hr hinj ?_ h), fun h => hG.2 (isMinor_of_map _ hr hinj ?_ h)⟩
  · intro i
    exact ⟨i + 1, by simp only [top_adj]; omega⟩
  · rintro (i | i)
    exacts [⟨.inr 0, by simp⟩, ⟨.inl 0, by simp⟩]

variable (g : ℕ → ℕ)

/-- For a finite set `S` there is a finite set `T` such that `Commit g G S S'` for every `S' ⊇ T`. -/
lemma exists_commit (G : SimpleGraph ℕ) (S : Finset ℕ) :
    ∃ T : Finset ℕ, ∀ S', T ⊆ S' → Commit g G S S' := by
  classical
  let I : Type := Σ v : {v : List Bool // v.length ≤ S.card}, (Fin (size v.1) → S)
  have : Finite {v : List Bool // v.length ≤ S.card} := (List.finite_length_le Bool S.card).to_subtype
  let Ext : I → List Bool → (ℕ → ℕ) → Prop := fun i y φ => y.length = g i.1.1.length + 2 ∧
    Emb (pos (i.1.1 ++ y)) (size (i.1.1 ++ y)) G φ ∧ ∀ x : Fin (size i.1.1), φ x = i.2 x
  have h1 : ∀ i : I, ∃ T : Finset ℕ, (∃ y φ, Ext i y φ) →
      ∃ y φ, Ext i y φ ∧ ∀ x < size (i.1.1 ++ y), φ x ∈ T := by
    intro i
    by_cases h : ∃ y φ, Ext i y φ
    · obtain ⟨y, φ, h⟩ := h
      exact ⟨(range (size (i.1.1 ++ y))).image φ, fun _ => ⟨y, φ, h, fun x hx =>
        mem_image_of_mem _ (mem_range.2 hx)⟩⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose T hT using h1
  have := Fintype.ofFinite I
  refine ⟨univ.biUnion T, fun S' hS' v y φ hy hφ hv => ?_⟩
  have hφ' := hφ.prefix
  have hlen : v.length ≤ S.card := by
    have h2 : ((range (size v)).image φ).card ≤ S.card := card_le_card fun x hx => by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      exact hv a (mem_range.1 ha)
    rw [card_image_of_injOn fun a ha b hb h => hφ'.inj a b (by simpa using ha) (by simpa using hb) h,
      card_range] at h2
    have := length_le_numSteps v
    unfold size at h2
    omega
  let i : I := ⟨⟨v, hlen⟩, fun x => ⟨φ x, hv x x.2⟩⟩
  obtain ⟨y', φ', ⟨h2, h3, h4⟩, h5⟩ := hT i ⟨y, φ, hy, hφ, fun _ => rfl⟩
  exact ⟨y', φ', h2, h3, fun x hx => h4 ⟨x, hx⟩,
    fun x hx => hS' (mem_biUnion.2 ⟨i, mem_univ _, h5 x hx⟩)⟩

/-- The snapshot of a graph on a finite set. -/
noncomputable def snap (G : SimpleGraph ℕ) (S : Finset ℕ) : Snapshot := by
  classical exact (S, (S ×ˢ S).filter fun q => G.Adj q.1 q.2)

lemma snap_adj (G : SimpleGraph ℕ) (S : Finset ℕ) (x y : ℕ) :
    (edgeGraph (snap G S).2).Adj x y ↔ x ∈ S ∧ y ∈ S ∧ G.Adj x y := by
  simp only [edgeGraph, snap, mem_filter, mem_product]
  constructor
  · rintro ⟨-, h | h⟩
    exacts [⟨h.1.1, h.1.2, h.2⟩, ⟨h.1.2, h.1.1, h.2.symm⟩]
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h3.ne, .inl ⟨⟨h1, h2⟩, h3⟩⟩

/-- **Lemma 6**, for graphs on the natural numbers. -/
lemma isContained_chainGraph_nat {G : SimpleGraph ℕ} (hG : MinorFree G) : G ⊑ chainGraph g := by
  classical
  -- the sets `S_i`
  have step : ∀ (n : ℕ) (S : Finset ℕ), ∃ S', S ⊆ S' ∧ n ∈ S' ∧ Strong G S' ∧ Commit g G S S' := by
    intro n S
    obtain ⟨T, hT⟩ := exists_commit g G S
    obtain ⟨S', hS', hs⟩ := exists_strong hG (S ∪ {n} ∪ T)
    exact ⟨S', (subset_union_left.trans subset_union_left).trans hS', hS' (by simp), hs,
      hT S' (subset_union_right.trans hS')⟩
  choose next n1 n2 n3 n4 using step
  let S : ℕ → Finset ℕ := fun n => Nat.rec (motive := fun _ => Finset ℕ) ∅ next n
  have hS0 : S 0 = ∅ := rfl
  have hS : ∀ n, S (n + 1) = next n (S n) := fun _ => rfl
  have hmono : Monotone S := monotone_nat_of_le_succ fun n => by rw [hS]; exact n1 _ _
  have hstrong : ∀ n, Strong G (S n) := fun n => by
    cases n with
    | zero => exact strong_empty hG
    | succ n => rw [hS]; exact n3 _ _
  -- the chains
  let C : ℕ → List Snapshot := fun n => (List.range n).map fun i => snap G (S (i + 1))
  have hCl : ∀ n, (C n).length = n := fun n => by simp [C]
  have hCget : ∀ n i, i < n → (C n).getD i (∅, ∅) = snap G (S (i + 1)) := fun n i hi => by
    simp [C, List.getD, List.getElem?_map, List.getElem?_range hi]
  have hlev : ∀ n i, i ≤ n → lev (C n) i = S i := by
    intro n i hi
    cases i with
    | zero => rfl
    | succ i => simp only [lev]; rw [hCget n i hi]; rfl
  have hgr : ∀ n i, i ≤ n → ∀ x y, (gr (C n) i).Adj x y ↔ x ∈ S i ∧ y ∈ S i ∧ G.Adj x y := by
    intro n i hi x y
    cases i with
    | zero => simp [gr, hS0]
    | succ i => simp only [gr]; rw [hCget n i hi]; exact snap_adj G _ x y
  have hpre : ∀ n m, n ≤ m → C n <+: C m := fun n m h => by
    refine List.IsPrefix.map _ ?_
    exact List.prefix_iff_eq_take.2 (by simp [List.take_range, h])
  have hchain : ∀ n, IsChain g (C n) := by
    intro n k hk
    rw [hCl] at hk
    have hle : gr (C n) k ≤ G := fun x y h => ((hgr n k hk x y).1 h).2.2
    refine ⟨hG.mono (IsContained.of_le hle), fun x y h => ?_, fun i hi => ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [hlev n k hk]
      exact ⟨((hgr n k hk x y).1 h).1, ((hgr n k hk x y).1 h).2.1⟩
    · rw [hlev n k hk, hlev n i (by omega)]
      exact hmono hi.le
    · intro x hx y hy
      rw [hlev n i (by omega)] at hx hy
      rw [hgr n k hk, hgr n i (by omega)]
      have := hmono hi.le hx
      have := hmono hi.le hy
      tauto
    · rw [hlev n i (by omega)]
      exact (hstrong i).of_le hle
    · rw [hlev n i (by omega), hlev n (i + 1) (by omega)]
      intro v y φ hy hφ hv
      have h1 : Commit g G (S i) (S (i + 1)) := by rw [hS]; exact n4 _ _
      obtain ⟨y', φ', h2, h3, h4, h5⟩ := h1 v y φ hy
        ⟨hφ.inj, fun a b ha hb hab => hle (hφ.adj a b ha hb hab)⟩ hv
      refine ⟨y', φ', h2, ⟨h3.inj, fun a b ha hb hab => ?_⟩, h4, h5⟩
      exact (hgr n k hk _ _).2 ⟨hmono hi (h5 a ha), hmono hi (h5 b hb), h3.adj a b ha hb hab⟩
  -- the map
  have hcover : ∀ x : ℕ, ∃ n : ℕ, x ∈ S n := fun x => ⟨x + 1, by rw [hS]; exact n2 _ _⟩
  have hfirst : ∀ x : ℕ, ∃ n : ℕ, x ∈ S n ∧ x ∉ S (n - 1) := by
    intro x
    obtain ⟨n, hn⟩ := hcover x
    induction n with
    | zero => exact absurd hn (by simp [hS0])
    | succ n ih =>
      by_cases h : x ∈ S n
      exacts [ih h, ⟨n + 1, hn, h⟩]
  choose N hN hN' using hfirst
  let f : ℕ → ChainVertex g := fun x => ⟨x, C (N x + 1), hchain _, by
    rw [hCl, hlev _ _ (by omega)]; exact hN x, by
    rw [hCl, hlev _ _ (by omega)]; exact hN' x⟩
  have key : ∀ x y, N x ≤ N y → G.Adj x y → (chainGraph g).Adj (f y) (f x) := by
    intro x y hxy h
    refine .inl ⟨hpre _ _ (by omega), ?_⟩
    change (gr (C (N y + 1)) (C (N y + 1)).length).Adj y x
    rw [hCl, hgr _ _ le_rfl]
    exact ⟨hmono (Nat.le_succ _) (hN y), hmono (hxy.trans (Nat.le_succ _)) (hN x), h.symm⟩
  refine ⟨⟨⟨f, fun {x y} h => ?_⟩, fun x y h => congrArg ChainVertex.val h⟩⟩
  rcases le_total (N x) (N y) with hxy | hxy
  · exact (key x y hxy h).symm
  · exact key y x hxy h.symm

/-- **Lemma 6.** The graph `chainGraph g` contains every countable graph without `K₅` and `K₃,₃`
minors. -/
theorem isContained_chainGraph {V : Type*} [Countable V] {G : SimpleGraph V} (hG : MinorFree G) :
    G ⊑ chainGraph g := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat V
  have h1 : G ⊑ G.map (⟨e, he⟩ : V ↪ ℕ) := ⟨(Embedding.map ⟨e, he⟩ G).toCopy⟩
  exact h1.trans (isContained_chainGraph_nat g (hG.of_map ⟨e, he⟩))

end LeastPlanarUniversal
