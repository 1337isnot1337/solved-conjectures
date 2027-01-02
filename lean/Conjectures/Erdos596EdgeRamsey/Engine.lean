import Conjectures.Erdos596EdgeRamsey.Basic

/-!
# Hosts built in layers, and the selection of blocks

Both constructions (the transfer of the last forward edges and the lift with a direction at each
index edge) build a host in layers along a well-founded index, realize every legal earlier
neighborhood with very many copies, and then select blocks of vertices layer by layer for a given
coloring. This file carries out that common part once.

The data are an index `I` with a well-founded relation `R`, a set `T` of labels, a map `ℓ : T → X`
and sets `S i j t ⊆ X`. A label `t` at layer `i` may be joined to a later label `u` at layer `j` if
`ℓ u ∈ S i j t`.

* For the last forward edges `X = T`, `ℓ = id` and `S i j t` is the set of later neighbors of `t`.
* For the lift `X` consists of shorter windows and `S i j t` is the window at the direction of `ij`.

A vertex is a node of a well-founded tree that stores its layer, its earlier neighborhood with
labels and the name of a copy. The index set of the neighborhood is a subset of a fixed set `P`,
because the neighborhoods that are used have bounded size. This replaces the transfinite recursion
over layers of growing size.
-/

namespace Erdos596EdgeRamsey

open Cardinal Set

universe u

/-- Vertices of the layered host: layer, index set of the earlier neighborhood, the neighbors,
their labels, and the name of the copy. -/
inductive Host (I T P K : Type u) : Type u
  | mk (k : I) (A : Set P) (f : A → Host I T P K) (τ : A → T) (c : K) : Host I T P K

namespace Host

variable {I T P K X : Type u}

/-- The layer of a vertex. -/
def layer : Host I T P K → I
  | mk k _ _ _ _ => k

/-- `inc y x t`: the earlier vertex `x` is a neighbor of `y` and their edge has the label `t`. The
neighborhood stored at `y` counts only if it is legal. -/
def inc (R : I → I → Prop) (ℓ : T → X) (S : I → I → T → Set X) :
    Host I T P K → Host I T P K → T → Prop
  | mk k _ f τ _ => fun x t =>
    (Function.Injective f ∧ (∀ a, R (f a).layer k) ∧ ∀ a b t', inc R ℓ S (f b) (f a) t' →
      t' = τ a ∧ ℓ (τ b) ∈ S (f a).layer (f b).layer (τ a)) ∧ ∃ a, f a = x ∧ τ a = t

end Host

/-- The layered host and the selection of blocks. For every coloring there are blocks `blk i x` in
layer `i`, entries `ent i t` inside the block `ℓ t` and marks `m i t`, such that

* a mark with label `t` at layer `i` is joined in one color to each block in `S i k t` at layer
  `k`;
* if an entry with label `t` at layer `i` is joined in color `d` to one block of layer `k`, then
  for every other block of layer `k` there is an entry with the same label and layer which is
  joined to it in color `d`, and which keeps the joins and colors to all blocks at layers before
  `k`. -/
theorem exists_layered_host {I T X Λ : Type u} [Nonempty T] [Nonempty Λ] {R : I → I → Prop}
    (hR : WellFounded R) (ℓ : T → X) (S : I → I → T → Set X) :
    ∃ (V : Type u) (E : V → V → Prop) (π : V → I) (lab : V → V → T),
      (∀ x y, E x y → R (π x) (π y)) ∧
      (∀ x y z, E x y → E x z → E y z →
        lab x y = lab x z ∧ ℓ (lab y z) ∈ S (π x) (π y) (lab x z)) ∧
      ∀ c : V → V → Λ, ∃ (blk : I → X → Set V) (ent : I → T → Set V) (m : I → T → V),
        (∀ i x, (blk i x).Nonempty) ∧ (∀ i x, ∀ v ∈ blk i x, π v = i) ∧
        (∀ i t, ent i t ⊆ blk i (ℓ t)) ∧ (∀ i t, m i t ∈ ent i t) ∧
        (∀ i k t x, R i k → x ∈ S i k t → ∃ d, ∀ y ∈ blk k x, E (m i t) y ∧ c (m i t) y = d) ∧
        ∀ i k t v d x x', v ∈ ent i t → (∀ y ∈ blk k x, E v y ∧ c v y = d) →
          ∃ v' ∈ ent i t, (∀ y ∈ blk k x', E v' y ∧ c v' y = d) ∧
            ∀ j, R j k → ∀ w d', (∀ y ∈ blk j w, E v y ∧ c v y = d') →
              ∀ y ∈ blk j w, E v' y ∧ c v' y = d' := by
  classical
  -- the cardinals
  let Tab : Type u := I → T → Set ((I → X → Set Λ) × Λ)
  let β : Cardinal.{u} := Order.succ (max ℵ₀ (max #Tab #X))
  have hβ : β.IsRegular := isRegular_succ (le_max_left _ _)
  let B : Type u := Ini β
  let Z : Type u := I → Set B
  let P : Type u := I × T × Z
  let N : Type u := B × T × Z
  let κ : Cardinal.{u} := Order.succ (max ℵ₀ (max #(P → Λ) #N))
  have hκ : κ.IsRegular := isRegular_succ (le_max_left _ _)
  let K : Type u := Ini κ
  let V : Type u := Host I T P K
  let inc : V → V → T → Prop := Host.inc R ℓ S
  let E : V → V → Prop := fun x y => ∃ t, inc y x t
  have hincmk : ∀ k (A : Set P) (f : A → V) τ (q : K) x t, inc (Host.mk k A f τ q) x t ↔
      (Function.Injective f ∧ (∀ a, R (f a).layer k) ∧ ∀ a b t', inc (f b) (f a) t' →
        t' = τ a ∧ ℓ (τ b) ∈ S (f a).layer (f b).layer (τ a)) ∧ ∃ a, f a = x ∧ τ a = t :=
    fun k A f τ q x t => Iff.rfl
  have hincfun : ∀ y x t t', inc y x t → inc y x t' → t = t' := by
    rintro ⟨k, A, f, τ, q⟩ x t t' h h'
    rw [hincmk] at h h'
    obtain ⟨⟨h1, -⟩, a, rfl, rfl⟩ := h
    obtain ⟨-, a', h2, rfl⟩ := h'
    rw [h1 h2]
  let lab : V → V → T := fun x y => if h : ∃ t, inc y x t then h.choose else Classical.arbitrary T
  have hlab : ∀ x y t, inc y x t → lab x y = t := by
    intro x y t h
    have h1 : ∃ t, inc y x t := ⟨t, h⟩
    have h2 : lab x y = h1.choose := dite_eq_left h1
    rw [h2]
    exact hincfun _ _ _ _ h1.choose_spec h
  refine ⟨V, E, Host.layer, lab, ?_, ?_, ?_⟩
  · rintro x ⟨k, A, f, τ, q⟩ ⟨t, h⟩
    obtain ⟨⟨-, h1, -⟩, a, rfl, -⟩ := (hincmk _ _ _ _ _ _ _).1 h
    exact h1 a
  · rintro x y ⟨k, A, f, τ, q⟩ ⟨t, hxy⟩ ⟨t', hxz⟩ ⟨t'', hyz⟩
    rw [hlab _ _ _ hxy, hlab _ _ _ hxz, hlab _ _ _ hyz]
    obtain ⟨⟨h0, -, h1⟩, a, rfl, rfl⟩ := (hincmk _ _ _ _ _ _ _).1 hxz
    obtain ⟨-, b, rfl, rfl⟩ := (hincmk _ _ _ _ _ _ _).1 hyz
    exact h1 a b t hxy
  intro c
  -- many copies with the same colors to the prescribed neighborhood
  have hemb : ∀ (k : I) (A : Set P) (f : A → V) (τ : A → T), ∃ (e : N ↪ K) (s : A → Λ),
      ∀ n a, c (f a) (Host.mk k A f τ (e n)) = s a := by
    intro k A f τ
    obtain ⟨b, hb⟩ := exists_big_fiber hκ (mk_ini κ)
      (β := P → Λ) (Order.lt_succ_of_le ((le_max_left _ _).trans (le_max_right _ _)))
      fun q p => if h : p ∈ A then c (f ⟨p, h⟩) (Host.mk k A f τ q) else Classical.arbitrary Λ
    have h1 : #N ≤ #((fun (q : K) (p : P) => if h : p ∈ A then
        c (f ⟨p, h⟩) (Host.mk k A f τ q) else Classical.arbitrary Λ) ⁻¹' {b}) := by
      rw [hb]
      exact (Order.le_succ _).trans' ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨e⟩ := h1
    refine ⟨e.trans (Function.Embedding.subtype _), fun a => b a, fun n a => ?_⟩
    have h2 := congrFun (e n).2 a.1
    simpa using h2
  choose emb col hcol using hemb
  have hembinj : ∀ k (A : Set P) f τ k' (A' : Set P) f' τ' n n', (Host.mk k A f τ (emb k A f τ n) : V) =
      Host.mk k' A' f' τ' (emb k' A' f' τ' n') → n = n' := by
    intro k A f τ k' A' f' τ' n n' h
    rw [Host.mk.injEq] at h
    obtain ⟨rfl, rfl, h1, h2, h3⟩ := h
    obtain rfl := eq_of_heq h1
    obtain rfl := eq_of_heq h2
    exact (emb k A f τ).injective h3
  -- the selection
  let St : Type u := (N → V) × (X → B)
  let w : (I → St) → P → V := fun s a => (s a.1).1 ((s a.1).2 (ℓ a.2.1), a.2.1, a.2.2)
  let A : I → (I → St) → B → Set P := fun k s b => {a | R a.1 k ∧
    (∀ j, R a.1 j → R j k → a.2.2 j = (s j).2 '' S a.1 j a.2.1) ∧ b ∈ a.2.2 k}
  let Rel : (I → St) → V → I → X → Λ → Prop := fun s v j x d =>
    ∀ n : T × Z, E v ((s j).1 ((s j).2 x, n)) ∧ c v ((s j).1 ((s j).2 x, n)) = d
  let p : I → (I → St) → N → V := fun k s n =>
    Host.mk k (A k s n.1) (fun a => w s a.1) (fun a => a.1.2.1)
      (emb k (A k s n.1) (fun a => w s a.1) (fun a => a.1.2.1) n)
  let tab : I → (I → St) → B → Tab := fun k s b i t => {q | ∃ z, ∃ h : (i, t, z) ∈ A k s b,
    q.2 = col k (A k s b) (fun a => w s a.1) (fun a => a.1.2.1) ⟨_, h⟩ ∧
    q.1 = fun j x => {d | R j k ∧ Rel s (w s (i, t, z)) j x d}}
  rcases isEmpty_or_nonempty I with hI | ⟨⟨k₀⟩⟩
  · exact ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      isEmptyElim, isEmptyElim, isEmptyElim⟩
  have hB0 : Nonempty B := mk_ne_zero_iff.1 (by rw [mk_ini]; exact hβ.ne_zero)
  have hK0 : Nonempty K := mk_ne_zero_iff.1 (by rw [mk_ini]; exact hκ.ne_zero)
  have hV0 : Nonempty V :=
    ⟨Host.mk k₀ ∅ (fun a => a.2.elim) (fun a => a.2.elim) (Classical.arbitrary K)⟩
  have hX0 : Nonempty X := ⟨ℓ (Classical.arbitrary T)⟩
  let s₀ : St := (fun _ => Classical.arbitrary V, fun _ => Classical.arbitrary B)
  obtain ⟨s, hs⟩ := exists_stages hR s₀
    (fun k s x => x.1 = p k s ∧ Function.Injective x.2 ∧
      ∀ u u', tab k s (x.2 u) = tab k s (x.2 u')) (fun k s => by
    obtain ⟨b, hb⟩ := exists_big_fiber hβ (mk_ini β)
      (Order.lt_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))) (tab k s)
    have h1 : #X ≤ #(tab k s ⁻¹' {b}) := by
      rw [hb]
      exact (Order.le_succ _).trans' ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨e⟩ := h1
    exact ⟨(p k s, fun x => (e x).1), rfl, fun x y h => e.injective (Subtype.ext h),
      fun u u' => (e u).2.trans (e u').2.symm⟩)
  let s' : I → I → St := fun k => before R s₀ s k
  have hs' : ∀ k j, R j k → s' k j = s j := fun k j h => before_of h
  have hp : ∀ k, (s k).1 = p k (s' k) := fun k => (hs k).1
  have he : ∀ k, Function.Injective (s k).2 := fun k => (hs k).2.1
  have ht : ∀ k u u', tab k (s' k) ((s k).2 u) = tab k (s' k) ((s k).2 u') := fun k => (hs k).2.2
  have hw : ∀ k a, R a.1 k → w (s' k) a = w s a := fun k a h => by
    simp only [w, hs' k a.1 h]
  have hA : ∀ k b a, a ∈ A k (s' k) b ↔ R a.1 k ∧
      (∀ j, R a.1 j → R j k → a.2.2 j = (s j).2 '' S a.1 j a.2.1) ∧ b ∈ a.2.2 k := by
    intro k b a
    refine and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun j =>
      forall_congr' fun _ => forall_congr' fun h => ?_
    rw [hs' k j h]
  have hRel : ∀ k v j x d, R j k → (Rel (s' k) v j x d ↔ Rel s v j x d) := by
    intro k v j x d h
    simp only [Rel, hs' k j h]
  have hlay : ∀ k n, ((s k).1 n).layer = k := fun k n => by rw [hp]; rfl
  have hpinj : ∀ k, Function.Injective (s k).1 := by
    intro k n n' h
    rw [hp] at h
    exact hembinj _ _ _ _ _ _ _ _ _ _ h
  have hwlay : ∀ a, (w s a).layer = a.1 := fun a => hlay _ _
  have hwinj : ∀ a a', w s a = w s a' → a = a' := by
    rintro ⟨i, t, z⟩ ⟨i', t', z'⟩ h
    have h1 : i = i' := by
      have := congrArg Host.layer h
      rwa [hwlay, hwlay] at this
    subst h1
    have h2 := hpinj i h
    have h3 := (Prod.ext_iff.1 h2).2
    obtain rfl : t = t' := (Prod.ext_iff.1 h3).1
    obtain rfl : z = z' := (Prod.ext_iff.1 h3).2
    rfl
  -- the neighborhood of a selected vertex, if legal
  have hincp : ∀ k n x t, inc ((s k).1 n) x t → ∃ a ∈ A k (s' k) n.1, w s a = x ∧ a.2.1 = t := by
    intro k n x t h
    rw [hp] at h
    obtain ⟨-, a, h1, h2⟩ := (hincmk _ _ _ _ _ _ _).1 h
    exact ⟨a.1, a.2, by rw [← hw k a.1 a.2.1]; exact h1, h2⟩
  have hincp' : ∀ k n, ∀ a ∈ A k (s' k) n.1, inc ((s k).1 n) (w s a) a.2.1 := by
    intro k n a ha
    rw [hp]
    refine (hincmk _ _ _ _ _ _ _).2 ⟨⟨?_, ?_, ?_⟩, ⟨a, ha⟩, hw k a ha.1, rfl⟩
    · intro a b h
      simp only [hw k a.1 a.2.1, hw k b.1 b.2.1] at h
      exact Subtype.ext (hwinj _ _ h)
    · intro a
      rw [hw k a.1 a.2.1, hwlay]
      exact a.2.1
    · intro a b t' h
      simp only [hw k a.1 a.2.1, hw k b.1 b.2.1, hwlay] at h ⊢
      obtain ⟨a', ha', h1, h2⟩ := hincp _ _ _ _ h
      obtain rfl := hwinj _ _ h1
      refine ⟨h2.symm, ?_⟩
      have h3 := ((hA _ _ _).1 ha').2.2
      rw [((hA _ _ _).1 a.2).2.1 _ ha'.1 b.2.1] at h3
      obtain ⟨x, hx, hx'⟩ := h3
      rwa [← he _ hx']
  have hEp : ∀ k n a, E (w s a) ((s k).1 n) ↔ a ∈ A k (s' k) n.1 := by
    intro k n a
    constructor
    · rintro ⟨t, h⟩
      obtain ⟨a', ha', h1, -⟩ := hincp _ _ _ _ h
      rwa [← hwinj _ _ h1]
    · exact fun h => ⟨_, hincp' k n a h⟩
  have hcolp : ∀ k n a (h : a ∈ A k (s' k) n.1), c (w s a) ((s k).1 n) =
      col k (A k (s' k) n.1) (fun a => w (s' k) a.1) (fun a => a.1.2.1) ⟨a, h⟩ := by
    intro k n a h
    rw [hp, ← hw k a h.1]
    exact hcol k (A k (s' k) n.1) (fun a => w (s' k) a.1) (fun a => a.1.2.1) n ⟨a, h⟩
  have hZ0 : Nonempty (T × Z) := ⟨(Classical.arbitrary T, fun _ => ∅)⟩
  have hblk : ∀ i x v d, (∀ y ∈ range (fun n : T × Z => (s i).1 ((s i).2 x, n)),
      E v y ∧ c v y = d) ↔ Rel s v i x d := fun i x v d => by
    simp only [forall_mem_range, Rel]
  refine ⟨fun i x => range fun n : T × Z => (s i).1 ((s i).2 x, n),
    fun i t => range fun z : Z => w s (i, t, z),
    fun i t => w s (i, t, fun j => (s j).2 '' S i j t), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i x => range_nonempty _
  · rintro i x _ ⟨n, rfl⟩
    exact hlay _ _
  · rintro i t _ ⟨z, rfl⟩
    exact ⟨(t, z), rfl⟩
  · exact fun i t => ⟨_, rfl⟩
  · intro i k t x hik hx
    have h1 : (i, t, fun j => (s j).2 '' S i j t) ∈ A k (s' k) ((s k).2 x) :=
      (hA _ _ _).2 ⟨hik, fun j _ _ => rfl, mem_image_of_mem _ hx⟩
    refine ⟨col k (A k (s' k) ((s k).2 x)) (fun a => w (s' k) a.1) (fun a => a.1.2.1) ⟨_, h1⟩,
      (hblk _ _ _ _).2 fun n => ⟨(hEp k _ _).2 h1, hcolp k ((s k).2 x, n) _ h1⟩⟩
  · rintro i k t _ d x x' ⟨z, rfl⟩ hv
    rw [hblk] at hv
    obtain ⟨n₀⟩ := hZ0
    have h1 : (i, t, z) ∈ A k (s' k) ((s k).2 x) := (hEp k _ _).1 (hv n₀).1
    have h2 := hcolp k ((s k).2 x, n₀) _ h1
    rw [(hv n₀).2] at h2
    have h3 : ((fun j x => {d | R j k ∧ Rel (s' k) (w (s' k) (i, t, z)) j x d}), d) ∈
        tab k (s' k) ((s k).2 x) i t := ⟨z, h1, h2, rfl⟩
    rw [ht k x x'] at h3
    obtain ⟨z', h4, h5, h6⟩ := h3
    refine ⟨_, ⟨z', rfl⟩, (hblk _ _ _ _).2 fun n => ⟨(hEp k _ _).2 h4,
      (hcolp k ((s k).2 x', n) _ h4).trans h5.symm⟩,
      fun j hj x d' h => ?_⟩
    rw [hblk] at h ⊢
    have h7 : d' ∈ {d | R j k ∧ Rel (s' k) (w (s' k) (i, t, z)) j x d} :=
      ⟨hj, (hRel k _ _ _ _ hj).2 (by rwa [hw k _ h1.1])⟩
    rw [show {d | R j k ∧ Rel (s' k) (w (s' k) (i, t, z)) j x d} = _ from
      congrFun (congrFun h6 j) x] at h7
    have h8 := (hRel k _ _ _ _ hj).1 h7.2
    rwa [hw k _ h4.1] at h8

end Erdos596EdgeRamsey
