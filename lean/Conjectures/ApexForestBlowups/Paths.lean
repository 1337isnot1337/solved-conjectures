import Conjectures.PathwidthFourBlowups.Basic

/-!
# Paths and Menger's theorem

Paths are lists of vertices. `Reach G A x y` says that `y` can be reached from `x` by steps into `A`.

* `exists_extend`: a path can be extended at its first vertex until it reaches a given set.
* `Linked G S T k`: fewer than `k` vertices do not separate `S` from `T`.
* `Linkage G S T p`: the lists `p i` are disjoint paths from `S` to `T`.
* `Linked.exists_linkage`: Menger's theorem.
-/

namespace ApexForestBlowups

open Finset Relation
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass

variable {V : Type u} {G H : SimpleGraph V} {A B S T : Set V} {x y z : V}

/-- `y` can be reached from `x` along edges of `G` by steps into `A`. -/
def Reach (G : SimpleGraph V) (A : Set V) : V → V → Prop := ReflTransGen fun a b => G.Adj a b ∧ b ∈ A

lemma Reach.mono (hGH : G ≤ H) (hAB : A ⊆ B) (h : Reach G A x y) : Reach H B x y :=
  ReflTransGen.mono (fun _ _ h => ⟨hGH h.1, hAB h.2⟩) _ _ h

lemma Reach.mem (h : Reach G A x y) (hx : x ∈ A) : y ∈ A := by
  induction h with
  | refl => exact hx
  | tail _ h _ => exact h.2

lemma Reach.symm (h : Reach G A x y) (hx : x ∈ A) : Reach G A y x := by
  induction h with
  | refl => exact .refl
  | tail h1 h ih => exact .head ⟨h.1.symm, Reach.mem h1 hx⟩ ih

lemma conn_iff : Conn G A ↔ A.Nonempty ∧ ∀ x ∈ A, ∀ y ∈ A, Reach G A x y := by
  constructor
  · refine fun h => ⟨h.nonempty, fun x hx => ?_⟩
    exact subset_of_no_cut (A := {y | Reach G A x y}) h ⟨x, hx, .refl⟩
      fun a _ hxa b hb hab => ReflTransGen.tail hxa ⟨hab, hb⟩
  · rintro ⟨⟨x, hx⟩, h⟩
    refine conn_of_reach (ω := 0) hx fun y hy => ?_
    have := h x hx y hy
    induction this with
    | refl => exact ⟨0, .refl hx⟩
    | tail _ h ih =>
      obtain ⟨r, hr⟩ := ih (Reach.mem ‹_› hx)
      exact ⟨_, hr.step h.1 h.2⟩

/-- A walk from `z` to `b` avoids `x`, or its last part starts at a neighbour of `x` and avoids `x`. -/
lemma reach_diff {b : V} (hb : b ≠ x) (h : Reach G A z b) :
    (z ≠ x ∧ Reach G (A \ {x}) z b) ∨ ∃ y, G.Adj x y ∧ y ∈ A ∧ y ≠ x ∧ Reach G (A \ {x}) y b := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .inl ⟨hb, .refl⟩
  | @head z z' h _ ih =>
    rcases ih with ⟨h1, h2⟩ | h
    · by_cases hz : z = x
      · exact .inr ⟨z', hz ▸ h.1, h.2, h1, h2⟩
      · exact .inl ⟨hz, .head ⟨h.1, h.2, h1⟩ h2⟩
    · exact .inr h

/-- The path `x :: l` is extended at its first vertex inside `A` until it reaches `B`. -/
lemma exists_extend (B : Set V) (n : ℕ) : ∀ (A : Finset V) (x : V) (l : List V), A.card = n →
    (x :: l).IsChain G.Adj → (x :: l).Nodup → x ∈ A → (∀ v ∈ l, v ∉ A ∧ v ∉ B) →
    (∃ b ∈ B, Reach G A x b) → ∃ y l', y ∈ B ∧ (y :: l').IsChain G.Adj ∧ (y :: l').Nodup ∧
      (x :: l) <:+ (y :: l') ∧ y ∈ A ∧ ∀ v ∈ l', v ∉ B := by
  induction n with
  | zero => intro A x l hA _ _ hx; rw [card_eq_zero.1 hA] at hx; simp at hx
  | succ n ih =>
    rintro A x l hA hc hnd hx hl ⟨b, hb, hxb⟩
    by_cases hxB : x ∈ B
    · exact ⟨x, l, hxB, hc, hnd, List.suffix_rfl, hx, fun v hv => (hl v hv).2⟩
    have hbx : b ≠ x := fun h => hxB (h ▸ hb)
    obtain ⟨y, hxy, hy, hyx, hyb⟩ : ∃ y, G.Adj x y ∧ y ∈ A ∧ y ≠ x ∧
        Reach G ((A : Set V) \ {x}) y b := (reach_diff hbx hxb).resolve_left fun h => h.1 rfl
    obtain ⟨z, l', h1, h2, h3, h4, h5, h6⟩ := ih (A.erase x) y (x :: l)
      (by rw [card_erase_of_mem hx, hA]; rfl)
      (List.isChain_cons_cons.2 ⟨hxy.symm, hc⟩)
      (List.nodup_cons.2 ⟨by
        rw [List.mem_cons, not_or]
        exact ⟨hyx, fun h => (hl y h).1 hy⟩, hnd⟩)
      (mem_erase.2 ⟨hyx, hy⟩)
      (fun v hv => by
        rcases List.mem_cons.1 hv with rfl | hv
        · exact ⟨by simp, hxB⟩
        · exact ⟨fun h => (hl v hv).1 (mem_of_mem_erase h), (hl v hv).2⟩)
      ⟨b, hb, by rw [coe_erase]; exact hyb⟩
    exact ⟨z, l', h1, h2, h3, (List.suffix_cons _ _).trans h4, mem_of_mem_erase h5, h6⟩

/-- Walking along a part of a list. -/
lemma reach_getElem {l : List V} {i j : ℕ} (hij : i ≤ j) (hj : j < l.length)
    (hl : ∀ m (hm : m + 1 < l.length), i ≤ m → m < j → G.Adj l[m] l[m + 1])
    (h : ∀ m (hm : m < l.length), i < m → m ≤ j → l[m] ∈ A) : Reach G A l[i] l[j] := by
  induction j, hij using Nat.le_induction with
  | base => exact .refl
  | succ j hij ih =>
    exact (ih (by omega) (fun m hm h1 h2 => hl m hm h1 (by omega))
      fun m hm h1 h2 => h m hm h1 (by omega)).tail ⟨hl j hj hij (by omega), h _ hj (by omega) le_rfl⟩

/-! ## Menger's theorem -/

/-- Fewer than `k` vertices do not separate `S` from `T` in `G`. -/
def Linked (G : SimpleGraph V) (S T : Set V) (k : ℕ) : Prop :=
  ∀ X : Finset V, X.card < k → ∃ s ∈ S, s ∉ X ∧ ∃ t ∈ T, Reach G {v | v ∉ X} s t

lemma Linked.mono {k l : ℕ} (h : Linked G S T k) (hGH : G ≤ H) (hkl : l ≤ k) : Linked H S T l :=
  fun X hX => by
    obtain ⟨s, hs, hsX, t, ht, h⟩ := h X (hX.trans_le hkl)
    exact ⟨s, hs, hsX, t, ht, h.mono hGH subset_rfl⟩

/-- The lists `p i` are pairwise disjoint paths from `S` to `T`. -/
structure Linkage (G : SimpleGraph V) (S T : Set V) {κ : Type*} (p : κ → List V) : Prop where
  chain : ∀ i, (p i).IsChain G.Adj
  nodup : ∀ i, (p i).Nodup
  head : ∀ i, ∃ s ∈ S, (p i).head? = some s
  last : ∀ i, ∃ t ∈ T, (p i).getLast? = some t
  disj : ∀ i j v, v ∈ p i → v ∈ p j → i = j

namespace Linkage

variable {κ : Type*} {p : κ → List V} (h : Linkage G S T p)
include h

lemma pos (i : κ) : 0 < (p i).length := by
  obtain ⟨s, -, hs⟩ := h.head i
  rcases hp : p i with _ | ⟨a, l⟩
  · rw [hp] at hs; simp at hs
  · simp

lemma getElem_zero (i : κ) : (p i)[0]'(h.pos i) ∈ S := by
  obtain ⟨s, hs, hs'⟩ := h.head i
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (h.pos i)] at hs'
  exact Option.some.inj hs' ▸ hs

lemma getElem_last (i : κ) : (p i)[(p i).length - 1]'(Nat.sub_lt (h.pos i) one_pos) ∈ T := by
  obtain ⟨s, hs, hs'⟩ := h.last i
  rw [List.getLast?_eq_getElem?,
    List.getElem?_eq_getElem (Nat.sub_lt (h.pos i) one_pos)] at hs'
  exact Option.some.inj hs' ▸ hs

lemma adj (i : κ) (m : ℕ) (hm : m + 1 < (p i).length) : G.Adj (p i)[m] (p i)[m + 1] :=
  List.isChain_iff_getElem.1 (h.chain i) m hm

lemma mono (hGH : G ≤ H) : Linkage H S T p :=
  ⟨fun i => (h.chain i).imp fun _ _ h => hGH h, h.nodup, h.head, h.last, h.disj⟩

/-- Many disjoint paths cannot be separated by few vertices. -/
lemma linked [Fintype κ] {k : ℕ} (hk : k ≤ Fintype.card κ) : Linked G S T k := by
  intro X hX
  obtain ⟨i, hi⟩ : ∃ i, ∀ v ∈ p i, v ∉ X := by
    by_contra! hc
    choose f hf hfX using hc
    have := card_le_card_of_injOn (s := univ) (t := X) f (fun i _ => hfX i)
      fun i _ j _ hij => h.disj i j _ (hf i) (by rw [hij]; exact hf j)
    rw [card_univ] at this
    omega
  refine ⟨_, h.getElem_zero i, hi _ (List.getElem_mem _), _, h.getElem_last i, ?_⟩
  exact reach_getElem (Nat.zero_le _) _ (fun m hm _ _ => h.adj i m hm)
    fun m hm _ _ => hi _ (List.getElem_mem _)

end Linkage

/-- The vertices of `A` that lie in `T` or have a neighbour in `U` outside `A`. -/
noncomputable def rim (G : SimpleGraph V) (T : Set V) (U A : Finset V) : Finset V :=
  A.filter fun a => a ∈ T ∨ ∃ b ∈ U, b ∉ A ∧ G.Adj a b

lemma mem_rim {U A : Finset V} {a : V} :
    a ∈ rim G T U A ↔ a ∈ A ∧ (a ∈ T ∨ ∃ b ∈ U, b ∉ A ∧ G.Adj a b) := mem_filter

/-- The size of the rim is submodular. -/
lemma card_rim_add_le (U A B : Finset V) : (rim G T U (A ∪ B)).card + (rim G T U (A ∩ B)).card ≤
    (rim G T U A).card + (rim G T U B).card := by
  rw [← card_union_add_card_inter (rim G T U (A ∪ B)), ← card_union_add_card_inter (rim G T U A)]
  refine Nat.add_le_add (card_le_card fun v => ?_) (card_le_card fun v => ?_) <;>
  · simp only [mem_union, mem_inter, mem_rim]
    grind

/-- Menger's theorem for paths that start at the vertices of a given set `X`. The proof moves one start
vertex to a neighbour and uses that the size of the rim is submodular. The same argument is used in
`integrations/mission-proofs/packing_or_cover.lean`, for connected sets in place of paths. -/
lemma exists_paths_from (n : ℕ) : ∀ U X : Finset V, U.card = n → X ⊆ U →
    (∀ A ⊆ U, X ⊆ A → X.card ≤ (rim G T U A).card) → ∃ p : V → List V,
      (∀ x ∈ X, (∃ l, p x = x :: l) ∧ (p x).IsChain G.Adj ∧ (p x).Nodup ∧ (∀ v ∈ p x, v ∈ U) ∧
        ∃ t ∈ T, (p x).getLast? = some t) ∧
      ∀ x ∈ X, ∀ y ∈ X, ∀ v, v ∈ p x → v ∈ p y → x = y := by
  induction n with
  | zero =>
    intro U X hU hX _
    obtain rfl := card_eq_zero.1 hU
    obtain rfl := subset_empty.1 hX
    exact ⟨fun _ => [], by simp, by simp⟩
  | succ n ih =>
    intro U X hU hX hcut
    by_cases hXT : ∀ x ∈ X, x ∈ T
    · exact ⟨fun x => [x], fun x hx => ⟨⟨[], rfl⟩, by simp, by simp, by simpa using hX hx, x, hXT x hx,
        rfl⟩, fun x _ y _ v h1 h2 => (List.mem_singleton.1 h1).symm.trans (List.mem_singleton.1 h2)⟩
    push Not at hXT
    obtain ⟨x, hx, hxT⟩ := hXT
    have hcX : (X.erase x).card + 1 = X.card := card_erase_add_one hx
    have hUc : (U.erase x).card = n := by have := card_erase_add_one (hX hx); omega
    have hins : ∀ A ⊆ U.erase x, X.erase x ⊆ A → insert x A ⊆ U ∧ X ⊆ insert x A := fun A hA hXA =>
      ⟨insert_subset (hX hx) (hA.trans (erase_subset _ _)), by
        rw [← insert_erase hx]; exact insert_subset_insert _ hXA⟩
    have hlow : ∀ A ⊆ U.erase x, X.erase x ⊆ A → (X.erase x).card ≤ (rim G T (U.erase x) A).card := by
      intro A hA hXA
      have h1 := hcut _ (hins A hA hXA).1 (hins A hA hXA).2
      have h2 : rim G T U (insert x A) ⊆ insert x (rim G T (U.erase x) A) := fun v => by
        simp only [mem_insert, mem_rim, mem_erase]
        grind
      have h3 := (card_le_card h2).trans (card_insert_le _ _)
      omega
    by_cases hmove : ∃ u ∈ U, u ∉ X ∧ G.Adj x u ∧ ∀ A ⊆ U.erase x, insert u (X.erase x) ⊆ A →
        (insert u (X.erase x)).card ≤ (rim G T (U.erase x) A).card
    · obtain ⟨u, huU, huX, hxu, hA⟩ := hmove
      have hux : u ≠ x := hxu.ne'
      obtain ⟨p, hp, hd⟩ := ih (U.erase x) (insert u (X.erase x)) hUc
        (insert_subset (mem_erase.2 ⟨hux, huU⟩) (erase_subset_erase x hX)) hA
      have hX' : ∀ {y}, y ∈ X → y ≠ x → y ∈ insert u (X.erase x) := fun hy hyx =>
        mem_insert_of_mem (mem_erase.2 ⟨hyx, hy⟩)
      have hxp : ∀ y ∈ insert u (X.erase x), x ∉ p y := fun y hy h =>
        notMem_erase x U ((hp y hy).2.2.2.1 x h)
      have key : ∀ y ∈ X, y ≠ x → ∀ v ∈ x :: p u, v ∉ p y := by
        intro y hy hyx v hv hvy
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hxp y (hX' hy hyx) hvy
        · exact huX (hd u (mem_insert_self _ _) y (hX' hy hyx) v hv hvy ▸ hy)
      obtain ⟨⟨l, hl⟩, h1, h2, h3, t, ht, h4⟩ := hp u (mem_insert_self _ _)
      refine ⟨fun y => if y = x then x :: p u else p y, fun y hy => ?_, fun a ha b hb v => ?_⟩
      · dsimp only
        split_ifs with hyx
        · subst hyx
          refine ⟨⟨_, rfl⟩, ?_, List.nodup_cons.2 ⟨hxp u (mem_insert_self _ _), h2⟩, ?_, t, ht, ?_⟩
          · rw [hl] at h1 ⊢
            exact List.isChain_cons_cons.2 ⟨hxu, h1⟩
          · intro v hv
            rcases List.mem_cons.1 hv with rfl | hv
            exacts [hX hx, mem_of_mem_erase (h3 v hv)]
          · rw [hl] at h4 ⊢
            simpa using h4
        · obtain ⟨h1, h2, h3, h4, h5⟩ := hp y (hX' hy hyx)
          exact ⟨h1, h2, h3, fun v hv => mem_of_mem_erase (h4 v hv), h5⟩
      · dsimp only
        split_ifs with h1 h2 h2
        · exact fun _ _ => h1.trans h2.symm
        · exact fun h3 h4 => absurd h4 (key b hb h2 v h3)
        · exact fun h3 h4 => absurd h3 (key a ha h1 v h4)
        · exact hd a (hX' ha h1) b (hX' hb h2) v
    · exfalso
      push Not at hmove
      obtain ⟨A, hAF, hmax⟩ := exists_max_image ((U.erase x).powerset.filter fun A => X.erase x ⊆ A ∧
        (rim G T (U.erase x) A).card ≤ (X.erase x).card) card ⟨X.erase x, mem_filter.2
          ⟨mem_powerset.2 (erase_subset_erase x hX), subset_rfl, card_le_card (filter_subset _ _)⟩⟩
      simp only [mem_filter, mem_powerset] at hAF hmax
      obtain ⟨hAU, hXA, hAc⟩ := hAF
      have hnb : ∀ u ∈ U, G.Adj x u → u ∈ A := by
        intro u hu hxu
        by_cases huX : u ∈ X
        · exact hXA (mem_erase.2 ⟨hxu.ne', huX⟩)
        obtain ⟨B, hBU, hXB, hBc⟩ := hmove u hu huX hxu
        rw [card_insert_of_notMem (by simp [huX])] at hBc
        have hXB' : X.erase x ⊆ B := (subset_insert _ _).trans hXB
        have h1 := card_rim_add_le (G := G) (T := T) (U.erase x) A B
        have h2 := hlow (A ∩ B) (inter_subset_left.trans hAU) (subset_inter hXA hXB')
        have h3 := hmax (A ∪ B) ⟨union_subset hAU hBU, hXA.trans subset_union_left, by omega⟩
        rw [eq_of_subset_of_card_le subset_union_left h3]
        exact mem_union_right _ (hXB (mem_insert_self _ _))
      have h1 := hcut _ (hins A hAU hXA).1 (hins A hAU hXA).2
      have h2 : rim G T U (insert x A) ⊆ rim G T (U.erase x) A := fun v hv => by
        obtain ⟨hvA, hv⟩ := mem_rim.1 hv
        rcases mem_insert.1 hvA with rfl | hvA
        · rcases hv with hv | ⟨b, hb, hbA, hvb⟩
          · exact absurd hv hxT
          · exact absurd (mem_insert_of_mem (hnb b hb hvb)) hbA
        · refine mem_rim.2 ⟨hvA, hv.imp_right ?_⟩
          rintro ⟨b, hb, hbA, hvb⟩
          rw [mem_insert, not_or] at hbA
          exact ⟨b, mem_erase.2 ⟨hbA.1, hb⟩, hbA.2, hvb⟩
      have h3 := card_le_card h2
      omega

/-- The graph `G` with `k` new vertices that are joined to all vertices of `S`. -/
def withSources (G : SimpleGraph V) (S : Set V) (k : ℕ) : SimpleGraph (Fin k ⊕ V) where
  Adj
    | .inl _, .inl _ => False
    | .inl _, .inr v => v ∈ S
    | .inr v, .inl _ => v ∈ S
    | .inr u, .inr v => G.Adj u v
  symm := ⟨by rintro (u | x) (v | y) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (u | x) h; exacts [h, G.loopless.irrefl x h]⟩

/-- **Menger's theorem.** -/
theorem Linked.exists_linkage [Fintype V] {k : ℕ} (h : Linked G S T k) :
    ∃ p : Fin k → List V, Linkage G S T p := by
  obtain ⟨p, hp, hd⟩ := exists_paths_from (G := withSources G S k) (T := Sum.inr '' T) _ univ
    (univ.image Sum.inl) rfl (subset_univ _) (by
      intro A _ hA
      rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]
      by_contra! hc
      have hS : ∀ s ∈ S, .inr s ∈ A := by
        intro s hs
        by_contra hsA
        have : (univ.image Sum.inl : Finset (Fin k ⊕ V)) ⊆
            rim (withSources G S k) (Sum.inr '' T) univ A := fun a ha => by
          obtain ⟨i, -, rfl⟩ := mem_image.1 ha
          exact mem_rim.2 ⟨hA ha, .inr ⟨_, mem_univ _, hsA, hs⟩⟩
        have := card_le_card this
        rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin] at this
        omega
      let X : Finset V := univ.filter fun v => .inr v ∈ rim (withSources G S k) (Sum.inr '' T) univ A
      have hX : X.card < k := (card_le_card_of_injOn Sum.inr (fun v hv => (mem_filter.1 hv).2)
        Sum.inr_injective.injOn).trans_lt hc
      obtain ⟨s, hs, hsX, t, ht, hst⟩ := h X hX
      have h1 : ∀ v, Reach G {v | v ∉ X} s v → .inr v ∈ A ∧ v ∉ X := by
        intro v hv
        induction hv with
        | refl => exact ⟨hS s hs, hsX⟩
        | @tail a b _ hab ih =>
          refine ⟨?_, hab.2⟩
          by_contra hb
          exact ih.2 (mem_filter.2 ⟨mem_univ _, mem_rim.2 ⟨ih.1, .inr ⟨_, mem_univ _, hb, hab.1⟩⟩⟩)
      obtain ⟨h2, h3⟩ := h1 t hst
      exact h3 (mem_filter.2 ⟨mem_univ _, mem_rim.2 ⟨h2, .inl ⟨t, ht, rfl⟩⟩⟩))
  have hmem : ∀ i : Fin k, Sum.inl i ∈ (univ.image Sum.inl : Finset (Fin k ⊕ V)) := fun i =>
    mem_image_of_mem _ (mem_univ i)
  have key : ∀ i : Fin k, ∃ l : List V, p (.inl i) = .inl i :: l.map .inr := by
    intro i
    obtain ⟨⟨l, hl⟩, -, h2, -⟩ := hp _ (hmem i)
    have h3 : ∀ a ∈ l, a ∈ Set.range (Sum.inr : V → Fin k ⊕ V) := by
      rintro (j | v) ha
      · have h4 : (.inl i : Fin k ⊕ V) = .inl j := by
          obtain ⟨⟨l', hl'⟩, -⟩ := hp _ (hmem j)
          exact hd _ (hmem i) _ (hmem j) (.inl j) (by rw [hl]; exact List.mem_cons_of_mem _ ha)
            (by rw [hl']; exact List.mem_cons_self)
        rw [hl, h4] at h2
        exact absurd ha (List.nodup_cons.1 h2).1
      · exact ⟨v, rfl⟩
    obtain ⟨l', hl'⟩ : ∃ l', List.map Sum.inr l' = l := by
      rwa [← Set.mem_range, Set.range_list_map]
    exact ⟨l', by rw [hl, hl']⟩
  choose q hq using key
  have hq' : ∀ i, q i ≠ [] := fun i h0 => by
    obtain ⟨-, -, -, -, t, ⟨t', -, rfl⟩, h1⟩ := hp _ (hmem i)
    rw [hq, h0] at h1
    simp at h1
  refine ⟨q, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j v hi hj => ?_⟩
  · have h1 := (hp _ (hmem i)).2.1
    rw [hq] at h1
    exact (List.isChain_map (R := (withSources G S k).Adj) Sum.inr).1 h1.tail
  · have h1 := (hp _ (hmem i)).2.2.1
    rw [hq] at h1
    exact (List.nodup_cons.1 h1).2.of_map _
  · have h1 := (hp _ (hmem i)).2.1
    rw [hq] at h1
    rcases hl : q i with _ | ⟨s, l⟩
    · exact absurd hl (hq' i)
    · rw [hl, List.map_cons] at h1
      exact ⟨s, (List.isChain_cons_cons.1 h1).1, rfl⟩
  · obtain ⟨-, -, -, -, t, ⟨t', ht, rfl⟩, h1⟩ := hp _ (hmem i)
    refine ⟨t', ht, ?_⟩
    rw [hq] at h1
    rcases hl : q i with _ | ⟨s, l⟩
    · exact absurd hl (hq' i)
    · rw [hl, List.map_cons, List.getLast?_cons_cons, ← List.map_cons, List.getLast?_map] at h1
      simpa using h1
  · refine Sum.inl_injective (hd _ (hmem i) _ (hmem j) (.inr v) ?_ ?_) <;> rw [hq] <;>
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem ‹_›)

end ApexForestBlowups
