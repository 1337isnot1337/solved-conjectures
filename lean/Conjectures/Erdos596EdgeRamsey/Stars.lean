import Conjectures.Erdos596EdgeRamsey.Countable
import Conjectures.Erdos596EdgeRamsey.StarHost
import Mathlib.Order.InitialSeg
import Mathlib.SetTheory.Ordinal.Basic

/-!
# The star reduction

The theorem and the remaining statements of `results/erdos-596-edge-ramsey/star-reduction.md`.

* `clique_split`: the first split of a clique.
* `exists_clique_list`: the second part of the theorem. Prescribed spoke colors give a coloring of
  the host for which every clique is the graph of a list.
* `star_host`: the theorem, with both parts and the tests of Section 5 for one host.
* `star_clique_test`: the exact test (1) for a clique as the target.
* `exists_blowup`: independent blowups of lists.
* `star_cliqueFree`, `star_countable_cliques`: the tests for forbidden cliques in Section 5.
* `star_contains_iff`: the exact test for finite forbidden graphs by binary trees.
* `star_host_of_tests`: the resulting sufficient test for a finite target.
-/

namespace Erdos596EdgeRamsey

open SimpleGraph Cardinal

universe u v

section

variable {P E Λ : Type u} [LinearOrder E] [WellFoundedLT E] {κ : Cardinal.{u}}
  {z : E → P} {S : E → Set P}

/-! ## Cliques -/

/-- A set of functions with two different members splits at its first difference. -/
lemma exists_first_split {ι : Type*} (q : ι → Coord κ E → Bool) (h : ∃ i j, q i ≠ q j) :
    ∃ ξ : Coord κ E, (∃ i, q i ξ = true) ∧ (∃ i, q i ξ = false) ∧
      ∀ i j, q i ξ = true → q j ξ = false → FirstDiff (ofLex ξ).2 (q i) (q j) := by
  obtain ⟨i, j, hij⟩ := h
  have h1 : {ξ : Coord κ E | ∃ i j, q i ξ ≠ q j ξ}.Nonempty := by
    obtain ⟨ξ, hξ⟩ := Function.ne_iff.1 hij
    exact ⟨ξ, i, j, hξ⟩
  let ξ := wellFounded_lt.min {ξ : Coord κ E | ∃ i j, q i ξ ≠ q j ξ} h1
  have h2 : ∃ i j, q i ξ ≠ q j ξ := wellFounded_lt.min_mem _ h1
  have h3 : ∀ η < ξ, ∀ i j, q i η = q j η := fun η hη i j => by
    by_contra h
    exact wellFounded_lt.not_lt_min (s := {ξ : Coord κ E | ∃ i j, q i ξ ≠ q j ξ}) ⟨i, j, h⟩ hη
  obtain ⟨i, j, h4⟩ := h2
  refine ⟨ξ, ?_, ?_, fun i j hi hj => ⟨ξ, rfl, fun η hη => h3 η hη i j, hi, hj⟩⟩
  · rcases Bool.eq_false_or_eq_true (q i ξ) with h | h
    · exact ⟨i, h⟩
    · exact ⟨j, by simpa [h] using h4⟩
  · rcases Bool.eq_false_or_eq_true (q i ξ) with h | h
    · exact ⟨j, by simpa [h] using h4⟩
    · exact ⟨i, h⟩

/-- **The first split of a clique.** In a clique with at least two vertices there are a vertex and a
star such that the vertex is at the center, all others are at spokes, and every edge from the vertex
belongs to this star. -/
lemma clique_split (hz : ∀ e, z e ∉ S e) {K : Set (P × (Coord κ E → Bool))}
    (hK : (starGraph κ z S).IsClique K) (h2 : ∃ x ∈ K, ∃ y ∈ K, x ≠ y) :
    ∃ x ∈ K, ∃ e, ∀ y ∈ K, y ≠ x → FirstDiff e x.2 y.2 ∧ x.1 = z e ∧ y.1 ∈ S e := by
  have hne : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x.2 ≠ y.2 := by
    intro x hx y hy hxy h
    rcases hK hx hy hxy with ⟨e, h1, -⟩ | ⟨e, h1, -⟩ <;> rw [h] at h1 <;> exact h1.asymm h1
  obtain ⟨x, hx, y, hy, hxy⟩ := h2
  obtain ⟨ξ, ⟨a, ha⟩, ⟨b, hb⟩, hξ⟩ := exists_first_split (fun i : K => i.1.2)
    ⟨⟨x, hx⟩, ⟨y, hy⟩, hne x hx y hy hxy⟩
  have h3 : ∀ i j : K, i.1.2 ξ = true → j.1.2 ξ = false →
      FirstDiff (ofLex ξ).2 i.1.2 j.1.2 ∧ i.1.1 = z (ofLex ξ).2 ∧ j.1.1 ∈ S (ofLex ξ).2 := by
    intro i j hi hj
    have h4 := hξ i j hi hj
    have h5 : i.1 ≠ j.1 := fun h => by rw [h, hj] at hi; exact Bool.false_ne_true hi
    rcases hK i.2 j.2 h5 with ⟨e, h6, h7, h8⟩ | ⟨e, h6, -⟩
    · obtain rfl := h4.unique h6
      exact ⟨h4, h7, h8⟩
    · exact absurd h6 h4.asymm
  refine ⟨a.1, a.2, (ofLex ξ).2, fun y hy hya => ?_⟩
  rcases Bool.eq_false_or_eq_true (y.2 ξ) with h | h
  · -- there is only one member on side one
    have h4 := (h3 ⟨y, hy⟩ b h hb).2.1
    have h5 := (h3 a b ha hb).2.1
    have h6 : y.1 = a.1.1 := h4.trans h5.symm
    rcases hK hy a.2 hya with ⟨e, -, h7, h8⟩ | ⟨e, -, h7, h8⟩
    · rw [← h6, h7] at h8
      exact absurd h8 (hz e)
    · rw [h6, h7] at h8
      exact absurd h8 (hz e)
  · exact h3 a ⟨y, hy⟩ ha h

omit [WellFoundedLT E] in
/-- The coloring of the host for a choice of spoke colors: the edge from the center of `e` to the
spoke `i` gets the color `d e i`. -/
lemma exists_star_coloring [Nonempty Λ] (d : ∀ e, S e → Λ) :
    ∃ c : (starGraph κ z S).edgeSet → Λ, ∀ x y (e : E) (_ : FirstDiff e x.2 y.2) (_ : x.1 = z e)
      (h : y.1 ∈ S e) (h' : s(x, y) ∈ (starGraph κ z S).edgeSet), c ⟨s(x, y), h'⟩ = d e ⟨y.1, h⟩ := by
  classical
  have h1 : ∀ x y : P × (Coord κ E → Bool), ∃ δ : Λ, ∀ (e : E) (_ : FirstDiff e x.2 y.2)
      (h : y.1 ∈ S e), δ = d e ⟨y.1, h⟩ := by
    intro x y
    by_cases h : ∃ e, FirstDiff e x.2 y.2 ∧ y.1 ∈ S e
    · obtain ⟨e, he, hy⟩ := h
      refine ⟨d e ⟨y.1, hy⟩, fun e' he' hy' => ?_⟩
      obtain rfl := he.unique he'
      rfl
    · exact ⟨Classical.arbitrary Λ, fun e he hy => absurd ⟨e, he, hy⟩ h⟩
  choose δ hδ using h1
  let c₀ : P × (Coord κ E → Bool) → P × (Coord κ E → Bool) → Λ := fun x y =>
    if StarArc z S x y then δ x y else if StarArc z S y x then δ y x else Classical.arbitrary Λ
  have hc₀ : ∀ x y, c₀ x y = c₀ y x := by
    intro x y
    by_cases h : StarArc z S x y
    · simp only [c₀, ite_eq_left h, ite_eq_right h.asymm]
    · by_cases h' : StarArc z S y x
      · simp only [c₀, ite_eq_left h', ite_eq_right h]
      · simp only [c₀, ite_eq_right h, ite_eq_right h']
  refine ⟨fun e => Sym2.lift ⟨c₀, hc₀⟩ e.1, fun x y e h1 h2 h h' => ?_⟩
  have h3 : StarArc z S x y := ⟨e, h1, h2, h⟩
  change c₀ x y = _
  simp only [c₀, ite_eq_left h3]
  exact hδ x y e h1 h

/-- **Cliques are lists.** For every choice of spoke colors there is a coloring of the host such
that each clique has a well-order and stars at its members with which it is the colored graph of this
list. -/
theorem exists_clique_list [Nonempty Λ] (hz : ∀ e, z e ∉ S e) (hsurj : ∀ p, ∃ e, z e = p)
    (d : ∀ e, S e → Λ) :
    ∃ c : (starGraph κ z S).edgeSet → Λ, ∀ K : Set (P × (Coord κ E → Bool)),
      (starGraph κ z S).IsClique K → ∃ (_ : LinearOrder K) (_ : WellFoundedLT K) (e : K → E),
        (∀ x, z (e x) = x.1.1) ∧ ∀ x y, x < y → ∃ (h : z (e y) ∈ S (e x))
          (h' : s(x.1, y.1) ∈ (starGraph κ z S).edgeSet), c ⟨s(x.1, y.1), h'⟩ = d (e x) ⟨_, h⟩ := by
  classical
  obtain ⟨c, hc⟩ := exists_star_coloring (κ := κ) (z := z) d
  refine ⟨c, fun K hK => ?_⟩
  let r : K → K → Prop := fun x y => StarArc z S x.1 y.1
  have htri : ∀ x y : K, x ≠ y → r x y ∨ r y x := fun x y h =>
    hK x.2 y.2 fun h' => h (Subtype.ext h')
  -- the first split of a part of the clique
  have hsplit : ∀ T : Set K, (∃ x ∈ T, ∃ y ∈ T, x ≠ y) → ∃ x ∈ T, ∃ e, ∀ y ∈ T, y ≠ x →
      FirstDiff e x.1.2 y.1.2 ∧ x.1.1 = z e ∧ y.1.1 ∈ S e := by
    rintro T ⟨x, hx, y, hy, hxy⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, e, he⟩ := clique_split hz (K := Subtype.val '' T)
      (hK.subset (by rintro _ ⟨a, -, rfl⟩; exact a.2))
      ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, fun h => hxy (Subtype.ext h)⟩
    exact ⟨a, ha, e, fun y hy hya => he _ ⟨y, hy, rfl⟩ fun h => hya (Subtype.ext h)⟩
  have hirr : ∀ x, ¬ r x x := fun x h => h.asymm h
  have htrans : ∀ x y w, r x y → r y w → r x w := by
    intro x y w hxy hyw
    have hne : x ≠ y := fun h => hirr x (by rwa [← h] at hxy)
    obtain ⟨m, hm, e, he⟩ := hsplit {x, y, w} ⟨x, Or.inl rfl, y, Or.inr (Or.inl rfl), hne⟩
    have hrm : ∀ v ∈ ({x, y, w} : Set K), v ≠ m → r m v := fun v hv h => ⟨e, he v hv h⟩
    rcases hm with rfl | rfl | rfl
    · by_cases hwx : w = m
      · subst hwx
        exact absurd hyw hxy.asymm
      · exact hrm w (Or.inr (Or.inr rfl)) hwx
    · exact absurd hxy (hrm x (Or.inl rfl) hne).asymm
    · by_cases hym : y = m
      · subst hym
        exact hxy
      · exact absurd hyw (hrm y (Or.inr (Or.inl rfl)) hym).asymm
  have hwf : WellFounded r := by
    rw [WellFounded.wellFounded_iff_has_min]
    rintro T ⟨x, hx⟩
    by_cases h : ∃ x ∈ T, ∃ y ∈ T, x ≠ y
    · obtain ⟨m, hm, e, he⟩ := hsplit T h
      refine ⟨m, hm, fun y hy h1 => ?_⟩
      have h2 : y ≠ m := fun h => hirr y (by rwa [← h] at h1)
      exact h1.asymm ⟨e, he y hy h2⟩
    · push Not at h
      exact ⟨x, hx, fun y hy h1 => hirr x (by rwa [← h x hx y hy] at h1)⟩
  have hst : IsStrictTotalOrder K r :=
    { trichotomous := fun x y h1 h2 => by
        by_contra h
        exact (htri x y h).elim h1 h2
      irrefl := hirr
      trans := htrans }
  let _ : LinearOrder K := linearOrderOfSTO r
  have hlt : ∀ x y : K, x < y ↔ r x y := fun _ _ => Iff.rfl
  have hstar : ∀ x : K, ∃ e, z e = x.1.1 ∧ ∀ y, x < y → FirstDiff e x.1.2 y.1.2 ∧ y.1.1 ∈ S e := by
    intro x
    by_cases h : ∃ y, x < y
    · obtain ⟨y, hy⟩ := h
      obtain ⟨m, hm, e, he⟩ := hsplit {y | x ≤ y} ⟨x, le_refl x, y, hy.le, hy.ne⟩
      have hmx : x = m := by
        by_contra hne
        have h1 : r m x := ⟨e, he x (le_refl x) hne⟩
        exact absurd ((hlt m x).2 h1) (not_lt.2 hm)
      subst hmx
      exact ⟨e, (he y hy.le hy.ne').2.1.symm, fun y hy =>
        ⟨(he y hy.le hy.ne').1, (he y hy.le hy.ne').2.2⟩⟩
    · obtain ⟨e, he⟩ := hsurj x.1.1
      exact ⟨e, he, fun y hy => absurd ⟨y, hy⟩ h⟩
  choose e he1 he2 using hstar
  refine ⟨inferInstance, ⟨hwf.apply⟩, e, he1, fun x y hxy => ?_⟩
  obtain ⟨h1, h2⟩ := he2 x y hxy
  have h3 : z (e y) ∈ S (e x) := by rw [he1]; exact h2
  have h4 : s(x.1, y.1) ∈ (starGraph κ z S).edgeSet := Or.inl ⟨e x, h1, (he1 x).symm, h2⟩
  refine ⟨h3, h4, ?_⟩
  rw [hc x.1 y.1 (e x) h1 (he1 x).symm h2 h4]
  congr 1
  exact Subtype.ext (he1 y).symm

/-! ## Forbidden cliques -/

/-- The graph `D` on the points: one of them is the center and the other a spoke of some star. -/
def starShadow (z : E → P) (S : E → Set P) : SimpleGraph P :=
  fromRel fun i j => ∃ e, z e = i ∧ j ∈ S e

omit [WellFoundedLT E] in
/-- The first projection is a homomorphism to `D`. -/
lemma starGraph_shadow (hz : ∀ e, z e ∉ S e) {x y : P × (Coord κ E → Bool)}
    (h : (starGraph κ z S).Adj x y) : (starShadow z S).Adj x.1 y.1 := by
  have key : ∀ x y : P × (Coord κ E → Bool), StarArc z S x y → (starShadow z S).Adj x.1 y.1 := by
    rintro x y ⟨e, -, h1, h2⟩
    exact (fromRel_adj _ _ _).2 ⟨fun h => hz e (by rw [← h1, h]; exact h2), Or.inl ⟨e, h1.symm, h2⟩⟩
  rcases h with h | h
  · exact key x y h
  · exact (key y x h).symm

/-- After removing its first member, a clique projects injectively to a clique inside the spokes of
one star. -/
lemma clique_shadow (hz : ∀ e, z e ∉ S e) {K : Set (P × (Coord κ E → Bool))}
    (hK : (starGraph κ z S).IsClique K) (h2 : ∃ x ∈ K, ∃ y ∈ K, x ≠ y) :
    ∃ x ∈ K, ∃ e, Set.InjOn Prod.fst (K \ {x}) ∧ Prod.fst '' (K \ {x}) ⊆ S e ∧
      (starShadow z S).IsClique (Prod.fst '' (K \ {x})) := by
  obtain ⟨x, hx, e, he⟩ := clique_split hz hK h2
  refine ⟨x, hx, e, fun y hy w hw h => ?_, ?_, ?_⟩
  · by_contra hne
    exact (starGraph_shadow hz (hK hy.1 hw.1 hne)).ne h
  · rintro _ ⟨y, hy, rfl⟩
    exact (he y hy.1 hy.2).2.2
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨w, hw, rfl⟩ hne
    exact starGraph_shadow hz (hK hy.1 hw.1 fun h => hne (congrArg Prod.fst h))

/-- If no star has a clique of `s` points of `D` among its spokes, then the host has no clique of
`s + 1` vertices. -/
theorem star_cliqueFree [Nonempty E] (hz : ∀ e, z e ∉ S e) {s : ℕ}
    (h : ∀ e, ((starShadow z S).induce (S e)).CliqueFree s) :
    (starGraph κ z S).CliqueFree (s + 1) := by
  classical
  intro T hT
  obtain ⟨x₀, hx₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hT.card_eq]; exact Nat.succ_pos s)
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · -- the empty clique cannot be avoided
    exact h (Classical.arbitrary E) ∅ (by simp)
  · obtain ⟨y₀, hy₀, hne⟩ := T.exists_mem_ne (by rw [hT.card_eq]; omega) x₀
    obtain ⟨x, hx, e, h1, h2, h3⟩ := clique_shadow hz hT.isClique ⟨x₀, hx₀, y₀, hy₀, hne.symm⟩
    have h4 : Set.InjOn Prod.fst (T.erase x : Set (P × (Coord κ E → Bool))) := by
      rwa [Finset.coe_erase]
    have h5 : ∀ p ∈ (T.erase x).image Prod.fst, p ∈ S e := fun p hp => h2 (by
      rw [← Finset.coe_erase, ← Finset.coe_image]
      exact hp)
    refine h e (((T.erase x).image Prod.fst).subtype (· ∈ S e)) ⟨?_, ?_⟩
    · intro a ha b hb hab
      refine h3 (x := a.1) (y := b.1) ?_ ?_ fun h => hab (Subtype.ext h)
      · rw [← Finset.coe_erase, ← Finset.coe_image]
        exact Finset.mem_subtype.1 ha
      · rw [← Finset.coe_erase, ← Finset.coe_image]
        exact Finset.mem_subtype.1 hb
    · rw [Finset.card_subtype, Finset.filter_true_of_mem h5, Finset.card_image_of_injOn h4,
        Finset.card_erase_of_mem hx, hT.card_eq]
      rfl

/-- If all cliques of `D` among the spokes of a star are countable, then so are the cliques of the
host. -/
theorem star_countable_cliques (hz : ∀ e, z e ∉ S e)
    (h : ∀ e, ∀ K ⊆ S e, (starShadow z S).IsClique K → K.Countable)
    {K : Set (P × (Coord κ E → Bool))} (hK : (starGraph κ z S).IsClique K) : K.Countable := by
  by_cases h2 : ∃ x ∈ K, ∃ y ∈ K, x ≠ y
  · obtain ⟨x, hx, e, h1, h3, h4⟩ := clique_shadow hz hK h2
    have h5 := (Set.countable_of_injective_of_countable_image h1 (h e _ h3 h4)).insert x
    exact h5.mono fun y hy => by
      by_cases hyx : y = x
      · exact Or.inl hyx
      · exact Or.inr ⟨hy, hyx⟩
  · push Not at h2
    exact Set.Subsingleton.countable fun x hx y hy => h2 x hx y hy

/-! ## Finite forbidden graphs and binary trees -/

end

/-- A finite binary tree with two ordered children at each internal node, a point at each leaf and a
star at each internal node. -/
inductive StarTree (P E : Type u) : Type u
  | leaf (p : P) : StarTree P E
  | node (e : E) (l r : StarTree P E) : StarTree P E

namespace StarTree

variable {P E : Type u}

/-- The leaves. -/
def Leaves : StarTree P E → Type
  | leaf _ => Unit
  | node _ l r => l.Leaves ⊕ r.Leaves

/-- The point at a leaf. -/
def label : (T : StarTree P E) → T.Leaves → P
  | leaf p, _ => p
  | node _ l _, .inl a => l.label a
  | node _ _ r, .inr b => r.label b

/-- At the first split of two leaves they are joined if the left label is a spoke and the right label
is the center of the star there. -/
def graph (z : E → P) (S : E → Set P) : (T : StarTree P E) → SimpleGraph T.Leaves
  | leaf _ => ⊥
  | node e l r =>
    { Adj := fun
        | .inl a, .inl b => (graph z S l).Adj a b
        | .inr a, .inr b => (graph z S r).Adj a b
        | .inl a, .inr b => l.label a ∈ S e ∧ r.label b = z e
        | .inr b, .inl a => l.label a ∈ S e ∧ r.label b = z e
      symm := by
        constructor
        rintro (a | a) (b | b) h
        · exact (graph z S l).symm.symm _ _ h
        · exact h
        · exact h
        · exact (graph z S r).symm.symm _ _ h
      loopless := by
        constructor
        rintro (a | a) h
        · exact (graph z S l).loopless.irrefl _ h
        · exact (graph z S r).loopless.irrefl _ h }

end StarTree

section

variable {P E : Type u} [LinearOrder E] {z : E → P} {S : E → Set P}

lemma firstDiff_update {κ : Cardinal.{u}} {p q : Coord κ E → Bool} {ξ : Coord κ E}
    (h : p ξ = q ξ) (b : Bool) {e : E} :
    FirstDiff e (Function.update p ξ b) (Function.update q ξ b) ↔ FirstDiff e p q := by
  have h1 : ∀ η, η ≠ ξ → Function.update p ξ b η = p η ∧ Function.update q ξ b η = q η :=
    fun η hη => ⟨Function.update_of_ne hη _ _, Function.update_of_ne hη _ _⟩
  constructor
  · rintro ⟨η, rfl, h2, h3, h4⟩
    have hη : η ≠ ξ := by
      rintro rfl
      rw [Function.update_self] at h3 h4
      rw [h3] at h4
      exact Bool.false_ne_true h4.symm
    rw [(h1 η hη).1] at h3
    rw [(h1 η hη).2] at h4
    refine ⟨η, rfl, fun η' hη' => ?_, h3, h4⟩
    by_cases h5 : η' = ξ
    · rw [h5, h]
    · have h6 := h2 η' hη'
      rwa [(h1 η' h5).1, (h1 η' h5).2] at h6
  · rintro ⟨η, rfl, h2, h3, h4⟩
    have hη : η ≠ ξ := by
      rintro rfl
      rw [h3, h4] at h
      exact Bool.false_ne_true h.symm
    refine ⟨η, rfl, fun η' hη' => ?_, by rw [(h1 η hη).1, h3], by rw [(h1 η hη).2, h4]⟩
    by_cases h5 : η' = ξ
    · rw [h5, Function.update_self, Function.update_self]
    · rw [(h1 η' h5).1, (h1 η' h5).2, h2 η' hη']

/-- Every tree graph is an induced subgraph of the host. -/
lemma exists_tree_embedding {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) (T : StarTree P E) :
    ∀ ℓ : Ini (Order.succ τ), ∃ φ : T.Leaves → Coord (Order.succ τ) E → Bool,
      (∀ a ξ, (ofLex ξ).1 < ℓ → φ a ξ = false) ∧ Function.Injective φ ∧
      ∀ a b, (starGraph (Order.succ τ) z S).Adj (T.label a, φ a) (T.label b, φ b) ↔
        (T.graph z S).Adj a b := by
  classical
  induction T with
  | leaf p =>
    intro ℓ
    refine ⟨fun _ _ => false, fun _ _ _ => rfl, fun a b _ => Subsingleton.elim (α := Unit) a b,
      fun a b => ?_⟩
    obtain rfl : a = b := Subsingleton.elim (α := Unit) a b
    exact ⟨fun h => absurd rfl h.ne, fun h => absurd rfl h.ne⟩
  | node e l r ihl ihr =>
    intro ℓ
    obtain ⟨ℓ', -, hℓ⟩ := exists_above hτ Set.univ (by rw [mk_univ, mk_ini]) (ι := PUnit)
      (by rw [mk_punit]; exact one_le_aleph0.trans hτ) fun _ => ℓ
    have hℓ := hℓ PUnit.unit
    obtain ⟨φl, l1, l2, l3⟩ := ihl ℓ'
    obtain ⟨φr, r1, r2, r3⟩ := ihr ℓ'
    let ξ : Coord (Order.succ τ) E := toLex (ℓ, e)
    let φ : l.Leaves ⊕ r.Leaves → Coord (Order.succ τ) E → Bool :=
      Sum.elim φl fun b => Function.update (φr b) ξ true
    have hup : ∀ b η, η ≠ ξ → Function.update (φr b) ξ true η = φr b η := fun b η h =>
      Function.update_of_ne h _ _
    have hdiff : ∀ a b, FirstDiff e (Function.update (φr b) ξ true) (φl a) := by
      refine fun a b => ⟨ξ, rfl, fun η hη => ?_, Function.update_self _ _ _, l1 a ξ hℓ⟩
      have h1 : (ofLex η).1 < ℓ' := by
        rcases Prod.Lex.lt_iff.1 hη with h | h
        · exact h.trans hℓ
        · exact h.1 ▸ hℓ
      rw [hup b η hη.ne, r1 b η h1, l1 a η h1]
    have hcross : ∀ a b, (starGraph (Order.succ τ) z S).Adj (l.label a, φl a)
        (r.label b, Function.update (φr b) ξ true) ↔ l.label a ∈ S e ∧ r.label b = z e := by
      intro a b
      constructor
      · rintro (⟨e', h, -⟩ | ⟨e', h, h1, h2⟩)
        · exact absurd h (hdiff a b).asymm
        · obtain rfl := (hdiff a b).unique h
          exact ⟨h2, h1⟩
      · exact fun h => Or.inr ⟨e, hdiff a b, h.2, h.1⟩
    refine ⟨φ, ?_, ?_, ?_⟩
    · rintro (a | b) η hη
      · exact l1 a η (hη.trans hℓ)
      · have h1 : η ≠ ξ := by
          rintro rfl
          exact lt_irrefl _ hη
        exact (hup b η h1).trans (r1 b η (hη.trans hℓ))
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (l2 h)
      · have h1 := hdiff a b
        rw [← show φl a = Function.update (φr b) ξ true from h] at h1
        exact absurd h1 h1.asymm
      · have h1 := hdiff b a
        rw [show Function.update (φr a) ξ true = φl b from h] at h1
        exact absurd h1 h1.asymm
      · refine congrArg Sum.inr (r2 (funext fun η => ?_))
        by_cases hη : η = ξ
        · rw [hη, r1 a ξ hℓ, r1 b ξ hℓ]
        · rw [← hup a η hη, ← hup b η hη]
          exact congrFun h η
    · rintro (a | a) (b | b)
      · exact l3 a b
      · exact hcross a b
      · exact (SimpleGraph.adj_comm _ _ _).trans (hcross b a)
      · refine Iff.trans ?_ (r3 a b)
        have h1 : φr a ξ = φr b ξ := by rw [r1 a ξ hℓ, r1 b ξ hℓ]
        have h2 : ∀ {a b}, φr a ξ = φr b ξ →
            (StarArc z S (r.label a, Function.update (φr a) ξ true)
              (r.label b, Function.update (φr b) ξ true) ↔
            StarArc z S (r.label a, φr a) (r.label b, φr b)) := fun h =>
          exists_congr fun e' => and_congr (firstDiff_update h true) Iff.rfl
        exact or_congr (h2 h1) (h2 h1.symm)

/-- Finitely many vertices of the host, possibly with repetitions, give a tree with one leaf for each
of them whose graph has all edges between them. -/
lemma exists_tree_of_points [WellFoundedLT E] [Nonempty E] {κ : Cardinal.{u}} : ∀ (n : ℕ) (W : Type v)
    [Finite W], Nat.card W = n + 1 → ∀ g : W → P × (Coord κ E → Bool),
      ∃ (T : StarTree P E) (σ : W ≃ T.Leaves), (∀ w, T.label (σ w) = (g w).1) ∧
        ∀ w w', (starGraph κ z S).Adj (g w) (g w') → (T.graph z S).Adj (σ w) (σ w') := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W _ hW g
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨hs, ⟨w₀⟩⟩ := Nat.card_eq_one_iff_unique.1 (by simpa using hW)
    refine ⟨.leaf (g w₀).1, ⟨fun _ => (), fun _ => w₀, fun w => Subsingleton.elim _ _,
      fun _ => rfl⟩, fun w => by rw [Subsingleton.elim w w₀]; rfl, fun w w' h => ?_⟩
    rw [Subsingleton.elim w w'] at h
    exact absurd rfl h.ne
  · -- a split of the index set
    obtain ⟨p, e, ⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩, hp⟩ : ∃ (p : W → Prop) (e : E), (∃ w, p w) ∧ (∃ w, ¬ p w) ∧
        ∀ w w', p w → ¬ p w' → (starGraph κ z S).Adj (g w) (g w') →
          (g w).1 ∈ S e ∧ (g w').1 = z e := by
      by_cases h : ∃ i j, (g i).2 ≠ (g j).2
      · obtain ⟨ξ, ⟨a, ha⟩, ⟨b, hb⟩, hξ⟩ := exists_first_split (fun i => (g i).2) h
        refine ⟨fun w => (g w).2 ξ = false, (ofLex ξ).2, ⟨b, hb⟩, ⟨a, by simp [ha]⟩,
          fun w w' h1 h2 h3 => ?_⟩
        have h4 := hξ w' w (by simpa using h2) h1
        rcases h3 with ⟨e', h5, -⟩ | ⟨e', h5, h6, h7⟩
        · exact absurd h5 h4.asymm
        · obtain rfl := h4.unique h5
          exact ⟨h7, h6⟩
      · push Not at h
        have : Nontrivial W := Finite.one_lt_card_iff_nontrivial.1 (by omega)
        obtain ⟨w₁, w₂, hne⟩ := exists_pair_ne W
        refine ⟨fun w => w = w₁, Classical.arbitrary E, ⟨w₁, rfl⟩, ⟨w₂, hne.symm⟩,
          fun w w' _ _ h3 => ?_⟩
        rcases h3 with ⟨e', h5, -⟩ | ⟨e', h5, -⟩ <;> rw [h w w'] at h5 <;> exact absurd h5 h5.asymm
    have hsum : Nat.card {w // p w} + Nat.card {w // ¬ p w} = n + 1 := by
      rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl p), hW]
    have h1 : 0 < Nat.card {w // p w} := Nat.card_pos_iff.2 ⟨⟨⟨w₁, hw₁⟩⟩, inferInstance⟩
    have h2 : 0 < Nat.card {w // ¬ p w} := Nat.card_pos_iff.2 ⟨⟨⟨w₂, hw₂⟩⟩, inferInstance⟩
    obtain ⟨l, σl, l1, l2⟩ := ih (Nat.card {w // p w} - 1) (by omega) {w // p w} (by omega)
      fun w => g w
    obtain ⟨r, σr, r1, r2⟩ := ih (Nat.card {w // ¬ p w} - 1) (by omega) {w // ¬ p w} (by omega)
      fun w => g w
    let σ : {w // p w} ⊕ {w // ¬ p w} ≃ (StarTree.node e l r).Leaves := Equiv.sumCongr σl σr
    have hlabel : ∀ x, (StarTree.node e l r).label (σ x) = (g (Equiv.sumCompl p x)).1 := by
      rintro (x | x)
      · exact l1 x
      · exact r1 x
    have hadj : ∀ x y, (starGraph κ z S).Adj (g (Equiv.sumCompl p x)) (g (Equiv.sumCompl p y)) →
        ((StarTree.node e l r).graph z S).Adj (σ x) (σ y) := by
      rintro (x | x) (y | y) h
      · exact l2 x y h
      · have h3 := hp x.1 y.1 x.2 y.2 h
        exact ⟨by rw [l1]; exact h3.1, by rw [r1]; exact h3.2⟩
      · have h3 := hp y.1 x.1 y.2 x.2 h.symm
        exact ⟨by rw [l1]; exact h3.1, by rw [r1]; exact h3.2⟩
      · exact r2 x y h
    refine ⟨.node e l r, (Equiv.sumCompl p).symm.trans σ, fun w => ?_, fun w w' h => ?_⟩
    · have h3 := hlabel ((Equiv.sumCompl p).symm w)
      rwa [Equiv.apply_symm_apply] at h3
    · refine hadj _ _ ?_
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **The test for finite forbidden graphs.** A nonempty finite graph `F` is contained in the host
exactly when there is a tree with `|V(F)|` leaves whose graph contains `F`. -/
theorem star_contains_iff [WellFoundedLT E] [Nonempty E] {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ)
    {W : Type v} [Finite W] [Nonempty W] (F : SimpleGraph W) :
    F ⊑ starGraph (Order.succ τ) z S ↔
      ∃ T : StarTree P E, Nat.card T.Leaves = Nat.card W ∧ F ⊑ T.graph z S := by
  constructor
  · rintro ⟨f⟩
    have h1 : 0 < Nat.card W := Nat.card_pos
    obtain ⟨T, σ, -, h2⟩ := exists_tree_of_points (z := z) (S := S) (Nat.card W - 1) W (by omega) f
    exact ⟨T, (Nat.card_congr σ).symm, ⟨⟨⟨σ, fun {x y} h => h2 x y (f.toHom.map_adj h)⟩,
      σ.injective⟩⟩⟩
  · rintro ⟨T, -, h⟩
    obtain ⟨ℓ, -⟩ := exists_above hτ Set.univ (by rw [mk_univ, mk_ini]) (ι := PEmpty)
      (by simp) PEmpty.elim
    obtain ⟨φ, -, h1, h2⟩ := exists_tree_embedding (z := z) (S := S) hτ T ℓ
    exact h.trans ⟨⟨⟨fun a => (T.label a, φ a), fun {a b} h => (h2 a b).2 h⟩, fun a b h =>
      h1 (Prod.ext_iff.1 h).2⟩⟩

end

/-! ## The theorem -/

/-- For the coloring `c` of `G` and the spoke colors `d`, the graph of every well-ordered list of at
most `θ` stars is an induced subgraph of `G` with the colors of the list. Stars can be repeated. -/
def RealizesLists {P E Λ V : Type u} (z : E → P) (S : E → Set P) (θ : Cardinal.{u})
    (G : SimpleGraph V) (c : G.edgeSet → Λ) (d : ∀ e, S e → Λ) : Prop :=
  ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I], #I ≤ θ → ∀ e : I → E,
    ∃ f : listGraph z S e ↪g G, ∀ α β (_ : α < β) (h : z (e β) ∈ S (e α))
      (h' : s(f α, f β) ∈ G.edgeSet), c ⟨s(f α, f β), h'⟩ = d (e α) ⟨_, h⟩

/-- For the coloring `c` of `G` and the spoke colors `d`, every clique of `G` has a well-order and
stars at its members that make it the colored graph of a list. -/
def CliquesAreLists {P E Λ V : Type u} (z : E → P) (S : E → Set P) (G : SimpleGraph V)
    (c : G.edgeSet → Λ) (d : ∀ e, S e → Λ) : Prop :=
  ∀ K : Set V, G.IsClique K → ∃ (_ : LinearOrder K) (_ : WellFoundedLT K) (e : K → E),
    ∀ x y, x < y → ∃ (h : z (e y) ∈ S (e x)) (h' : s(x.1, y.1) ∈ G.edgeSet),
      c ⟨s(x.1, y.1), h'⟩ = d (e x) ⟨_, h⟩

/-- **The star reduction for one host.** Let every star avoid its center, let every point be a
center, and let `θ` be a cardinal. There is one graph with all of the following properties.

1. Every edge coloring gives spoke colors for which all lists of at most `θ` stars are realized.
2. For all spoke colors there is an edge coloring for which all cliques are lists.
3. If no spoke set contains a clique of `s` points of `D`, then the graph has no clique of `s + 1`
   vertices.
4. If all cliques of `D` inside the spoke sets are countable, then so are all cliques of the graph.
5. The graph contains a nonempty finite graph `F` exactly when there is a tree with `|V(F)|` leaves
   whose graph contains `F`. -/
theorem star_host {P E Λ : Type u} [Nonempty E] [Nonempty Λ] (z : E → P) (S : E → Set P)
    (hz : ∀ e, z e ∉ S e) (hsurj : ∀ p, ∃ e, z e = p) (θ : Cardinal.{u}) :
    ∃ (V : Type u) (G : SimpleGraph V), (∀ c : G.edgeSet → Λ, ∃ d, RealizesLists z S θ G c d) ∧
      (∀ d : ∀ e, S e → Λ, ∃ c : G.edgeSet → Λ, CliquesAreLists z S G c d) ∧
      (∀ s : ℕ, (∀ e, ((starShadow z S).induce (S e)).CliqueFree s) → G.CliqueFree (s + 1)) ∧
      ((∀ e, ∀ K ⊆ S e, (starShadow z S).IsClique K → K.Countable) →
        ∀ K : Set V, G.IsClique K → K.Countable) ∧
      ∀ {W : Type v} [Finite W] [Nonempty W] (F : SimpleGraph W),
        F ⊑ G ↔ ∃ T : StarTree P E, Nat.card T.Leaves = Nat.card W ∧ F ⊑ T.graph z S := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT E
  obtain ⟨τ, h0, hτ⟩ := exists_spoke_colors (P := P) (E := E) (Λ := Λ) θ
  refine ⟨_, starGraph (Order.succ τ) z S, hτ τ le_rfl z S, fun d => ?_,
    fun s h => star_cliqueFree hz h, fun h K hK => star_countable_cliques hz h hK,
    fun F => star_contains_iff h0 F⟩
  obtain ⟨c, hc⟩ := exists_clique_list (κ := Order.succ τ) hz hsurj d
  refine ⟨c, fun K hK => ?_⟩
  obtain ⟨h1, h2, e, -, h3⟩ := hc K hK
  exact ⟨h1, h2, e, h3⟩

/-- **The test for clique targets.** Let `G` be a graph with the first two properties of `star_host` and
`r ≤ θ` a finite or infinite cardinal. Then `G` arrows the clique on `r` vertices exactly when for
all spoke colors there is a list of `r` stars, indexed by the initial ordinal, in which every center
is a spoke of all earlier stars, always of the same color. -/
theorem star_clique_test {P E Λ V : Type u} {z : E → P} {S : E → Set P} {θ : Cardinal.{u}}
    {G : SimpleGraph V} (h1 : ∀ c : G.edgeSet → Λ, ∃ d, RealizesLists z S θ G c d)
    (h2 : ∀ d : ∀ e, S e → Λ, ∃ c : G.edgeSet → Λ, CliquesAreLists z S G c d)
    {r : Cardinal.{u}} (hr : r ≤ θ) :
    Arrows G (⊤ : SimpleGraph (Ini r)) Λ ↔ ∀ d : ∀ e, S e → Λ, ∃ (e : Ini r → E) (δ : Λ),
      ∀ α β, α < β → ∃ h : z (e β) ∈ S (e α), d (e α) ⟨_, h⟩ = δ := by
  constructor
  · intro harr d
    obtain ⟨c, hc⟩ := h2 d
    obtain ⟨f, δ, hf⟩ := harr c
    let K : Set V := Set.range f
    have hK : G.IsClique K := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact f.toHom.map_adj fun h => hij (congrArg f h)
    obtain ⟨_, _, e, he⟩ := hc K hK
    have hcard : #K = r := (mk_range_eq f f.injective).trans (mk_ini r)
    obtain ⟨g⟩ : Nonempty (InitialSeg (· < · : Ini r → Ini r → Prop) (· < · : K → K → Prop)) := by
      rw [← Ordinal.type_le_iff]
      have h3 : Ordinal.type (· < · : Ini r → Ini r → Prop) = r.ord := Ordinal.type_toType _
      rw [h3, Cardinal.ord_le, Ordinal.card_type, hcard]
    refine ⟨fun α => e (g α), δ, fun α β h => ?_⟩
    obtain ⟨h3, h4, h5⟩ := he (g α) (g β) (g.map_rel_iff.2 h)
    refine ⟨h3, h5.symm.trans ?_⟩
    obtain ⟨i, hi⟩ := (g α).2
    obtain ⟨j, hj⟩ := (g β).2
    have hij : i ≠ j := by
      rintro rfl
      exact (g.map_rel_iff.2 h).ne (Subtype.ext (hi.symm.trans hj))
    rw [← hf ⟨s(i, j), hij⟩]
    refine congrArg c (Subtype.ext ?_)
    change s((g α).1, (g β).1) = s(f i, f j)
    rw [hi, hj]
  · intro hd c
    obtain ⟨d, hcd⟩ := h1 c
    obtain ⟨e, δ, he⟩ := hd d
    obtain ⟨f, hf⟩ := hcd (Ini r) ((mk_ini r).le.trans hr) e
    have hadj : ∀ α β, α < β → (listGraph z S e).Adj α β := fun α β h => Or.inl ⟨h, (he α β h).1⟩
    have hadj' : ∀ α β, α ≠ β → (listGraph z S e).Adj α β := fun α β h =>
      (lt_or_gt_of_ne h).elim (hadj α β) fun h => (hadj β α h).symm
    refine ⟨⟨⟨f, fun {α β} h => f.map_adj_iff.2 (hadj' α β h)⟩, f.injective⟩, δ, ?_⟩
    have key : ∀ α β, α < β → ∀ h' : s(f α, f β) ∈ G.edgeSet, c ⟨s(f α, f β), h'⟩ = δ := by
      intro α β h h'
      obtain ⟨h3, h4⟩ := he α β h
      rw [hf α β h h3 h', h4]
    rintro ⟨x, hx⟩
    induction x using Sym2.ind with
    | _ α β =>
      rcases lt_or_gt_of_ne (show α ≠ β from hx) with h | h
      · exact key α β h (f.map_adj_iff.2 (hadj' α β hx))
      · refine (congrArg c (Subtype.ext Sym2.eq_swap)).trans
          (key β α h (f.map_adj_iff.2 (hadj' β α h.ne)))

/-- **Blowups.** If all lists of at most `θ` stars are realized, `θ` infinite, then so are their
blowups in which each position is replaced by an independent set of at most `θ` vertices. -/
theorem exists_blowup {P E Λ V : Type u} {z : E → P} {S : E → Set P} (hz : ∀ e, z e ∉ S e)
    {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) {G : SimpleGraph V} {c : G.edgeSet → Λ} {d : ∀ e, S e → Λ}
    (h : RealizesLists z S θ G c d) (I : Type u) [LinearOrder I] [WellFoundedLT I] (hI : #I ≤ θ)
    (e : I → E) (B : I → Type u) (hB : ∀ i, #(B i) ≤ θ) :
    ∃ f : (Σ i, B i) ↪ V, (∀ x y, G.Adj (f x) (f y) ↔ (listGraph z S e).Adj x.1 y.1) ∧
      ∀ x y (_ : x.1 < y.1) (h : z (e y.1) ∈ S (e x.1)) (h' : s(f x, f y) ∈ G.edgeSet),
        c ⟨s(f x, f y), h'⟩ = d (e x.1) ⟨_, h⟩ := by
  have hemb : ∀ i, Nonempty (B i ↪ Ini θ) := fun i => by
    rw [← Cardinal.le_def, mk_ini]
    exact hB i
  let b : ∀ i, B i ↪ Ini θ := fun i => (hemb i).some
  let J := I ×ₗ Ini θ
  have hJ : #J ≤ θ := by
    change #(I × Ini θ) ≤ θ
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_ini]
    exact mul_le_of_le hθ hI le_rfl
  obtain ⟨f, hf⟩ := h J hJ fun x => e (ofLex x).1
  let g : (Σ i, B i) → J := fun x => toLex (x.1, b x.1 x.2)
  have hg : Function.Injective g := by
    rintro ⟨i, x⟩ ⟨j, y⟩ hxy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (toLex.injective hxy)
    obtain rfl : i = j := h1
    obtain rfl : x = y := (b i).injective h2
    rfl
  have hlt : ∀ x y, x.1 < y.1 → g x < g y := fun x y h => Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
  have key : ∀ x y, (g x < g y ∧ z (e y.1) ∈ S (e x.1)) ↔ (x.1 < y.1 ∧ z (e y.1) ∈ S (e x.1)) := by
    refine fun x y => ⟨fun ⟨h1, h2⟩ => ⟨?_, h2⟩, fun ⟨h1, h2⟩ => ⟨hlt x y h1, h2⟩⟩
    rcases Prod.Lex.toLex_lt_toLex.1 h1 with h3 | ⟨h3, -⟩
    · exact h3
    · have h3 : x.1 = y.1 := h3
      rw [h3] at h2
      exact absurd h2 (hz _)
  refine ⟨⟨fun x => f (g x), f.injective.comp hg⟩, fun x y => ?_, fun x y h1 h2 h3 =>
    hf (g x) (g y) (hlt x y h1) h2 h3⟩
  exact f.map_adj_iff.trans (or_congr (key x y) (key y x))

/-- **A sufficient test for a finite pair.** If no tree with `|V(F)|` leaves contains the nonempty
finite graph `F`, and if for all spoke colors some finite list contains the target `H` in one color,
then there is an `F`-free graph that arrows `H`. -/
theorem star_host_of_tests {P E Λ : Type u} [Nonempty E] [Nonempty Λ] (z : E → P) (S : E → Set P)
    {W : Type v} [Finite W] [Nonempty W] {F : SimpleGraph W}
    (hF : ∀ T : StarTree P E, Nat.card T.Leaves = Nat.card W → ¬ F ⊑ T.graph z S)
    {W' : Type*} {H : SimpleGraph W'}
    (hH : ∀ d : ∀ e, S e → Λ, ∃ (I : Type u) (_ : LinearOrder I) (_ : Finite I) (e : I → E)
      (f : Copy H (listGraph z S e)) (δ : Λ), ∀ x y, H.Adj x y → f x < f y →
        ∀ h : z (e (f y)) ∈ S (e (f x)), d (e (f x)) ⟨_, h⟩ = δ) :
    ∃ (V : Type u) (G : SimpleGraph V), F.Free G ∧ Arrows G H Λ := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT E
  obtain ⟨τ, h0, hτ⟩ := exists_spoke_colors (P := P) (E := E) (Λ := Λ) ℵ₀
  refine ⟨_, starGraph (Order.succ τ) z S, fun h => ?_, fun c => ?_⟩
  · obtain ⟨T, h1, h2⟩ := (star_contains_iff h0 F).1 h
    exact hF T h1 h2
  · obtain ⟨d, hd⟩ := hτ τ le_rfl z S c
    obtain ⟨I, _, _, e, f, δ, hf⟩ := hH d
    obtain ⟨g, hg⟩ := hd I (lt_aleph0_of_finite I).le e
    refine ⟨g.toCopy.comp f, δ, ?_⟩
    have key : ∀ x y, H.Adj x y → f x < f y → ∀ h' : s(g (f x), g (f y)) ∈
        (starGraph (Order.succ τ) z S).edgeSet, c ⟨s(g (f x), g (f y)), h'⟩ = δ := by
      intro x y hxy hlt h'
      have h3 : z (e (f y)) ∈ S (e (f x)) := by
        rcases f.toHom.map_adj hxy with h | h
        · exact h.2
        · exact absurd h.1 hlt.not_gt
      rw [hg _ _ hlt h3 h']
      exact hf x y hxy hlt h3
    rintro ⟨x, hx⟩
    induction x using Sym2.ind with
    | _ x y =>
      have h4 : (listGraph z S e).Adj (f x) (f y) := f.toHom.map_adj hx
      rcases lt_or_gt_of_ne h4.ne with h | h
      · exact key x y hx h (g.map_adj_iff.2 h4)
      · exact (congrArg c (Subtype.ext Sym2.eq_swap)).trans
          (key y x hx.symm h (g.map_adj_iff.2 h4.symm))

end Erdos596EdgeRamsey
