import Conjectures.ClosenessCoarseStructures.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Relation

/-!
# Cellular structures and close sets

If a finitary coarse structure with a countable base contains a cellular coarse structure with the
same close pairs, then it is cellular.
-/

open Set
open scoped SetRel

namespace ClosenessCoarseStructures

open CoarseStructure

variable {X : Type*} {𝓔 : CoarseStructure X} {S : SetRel X X}

/-! ### Finite connected sets -/

/-- Any two points of the finite set `J` are joined by a path in `J` with steps in `S`. -/
def Conn (S : SetRel X X) (J : Finset X) : Prop :=
  ∀ x ∈ J, ∀ y ∈ J, Relation.ReflTransGen (fun a b => a ∈ J ∧ b ∈ J ∧ (a, b) ∈ S) x y

lemma Conn.union [DecidableEq X] {J J' : Finset X} (h : Conn S J) (h' : Conn S J') {x : X}
    (hx : x ∈ J) (hx' : x ∈ J') : Conn S (J ∪ J') := by
  have h1 : ∀ {a b}, Relation.ReflTransGen (fun a b => a ∈ J ∧ b ∈ J ∧ (a, b) ∈ S) a b →
      Relation.ReflTransGen (fun a b => a ∈ J ∪ J' ∧ b ∈ J ∪ J' ∧ (a, b) ∈ S) a b :=
    fun {a b} => Relation.ReflTransGen.mono (fun _ _ h =>
      ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, h.2.2⟩) a b
  have h2 : ∀ {a b}, Relation.ReflTransGen (fun a b => a ∈ J' ∧ b ∈ J' ∧ (a, b) ∈ S) a b →
      Relation.ReflTransGen (fun a b => a ∈ J ∪ J' ∧ b ∈ J ∪ J' ∧ (a, b) ∈ S) a b :=
    fun {a b} => Relation.ReflTransGen.mono (fun _ _ h =>
      ⟨Finset.mem_union_right _ h.1, Finset.mem_union_right _ h.2.1, h.2.2⟩) a b
  intro a ha b hb
  have ha' : Relation.ReflTransGen (fun a b => a ∈ J ∪ J' ∧ b ∈ J ∪ J' ∧ (a, b) ∈ S) a x :=
    (Finset.mem_union.1 ha).elim (fun ha => h1 (h a ha x hx)) fun ha => h2 (h' a ha x hx')
  exact ha'.trans ((Finset.mem_union.1 hb).elim (fun hb => h1 (h x hx b hb))
    fun hb => h2 (h' x hx' b hb))

/-- The composition of `n + 1` copies of `S`. -/
def iter (S : SetRel X X) : ℕ → SetRel X X
  | 0 => S
  | n + 1 => iter S n ○ S

lemma iter_mem (hS : S ∈ 𝓔.entourages) (n : ℕ) : iter S n ∈ 𝓔.entourages := by
  induction n with
  | zero => exact hS
  | succ n ih => exact 𝓔.comp_mem _ ih _ hS

/-- In a connected set with at most `k` points any two points are related by `iter S k`. -/
lemma Conn.mem_iter (hrefl : ∀ x, (x, x) ∈ S) {J : Finset X} (hJ : Conn S J) {k : ℕ}
    (hk : J.card ≤ k) {x y : X} (hx : x ∈ J) (hy : y ∈ J) : (x, y) ∈ iter S k := by
  classical
  let ball : ℕ → Finset X := fun n => J.filter fun z => (x, z) ∈ iter S n
  have hsub : ∀ n, ball n ⊆ J := fun n => Finset.filter_subset _ _
  have hstep : ∀ n, ball n ⊆ ball (n + 1) := fun n z hz => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
    exact Finset.mem_filter.2 ⟨h1, z, h2, hrefl z⟩
  have hx0 : ∀ n, x ∈ ball n := by
    intro n
    induction n with
    | zero => exact Finset.mem_filter.2 ⟨hx, hrefl x⟩
    | succ n ih => exact hstep n ih
  have key : ∀ n, ball n = J ∨ n + 1 ≤ (ball n).card := by
    intro n
    induction n with
    | zero => exact Or.inr (Finset.card_pos.2 ⟨x, hx0 0⟩)
    | succ n ih =>
      rcases ih with ih | ih
      · exact Or.inl ((hsub _).antisymm (ih ▸ hstep n))
      by_cases heq : ball n = ball (n + 1)
      · refine Or.inl ((hsub _).antisymm fun z hz => ?_)
        have hpath := hJ x hx z hz
        induction hpath with
        | refl => exact hx0 _
        | tail _ hbc ih' =>
          have hb := ih' hbc.1
          rw [← heq] at hb
          exact Finset.mem_filter.2 ⟨hbc.2.1, _, (Finset.mem_filter.1 hb).2, hbc.2.2⟩
      · exact Or.inr (ih.trans_lt
          (Finset.card_lt_card ((hstep n).ssubset_of_ne heq)))
  have hball : ball k = J := (key k).resolve_right fun h => by
    have := Finset.card_le_card (hsub k)
    omega
  rw [← hball] at hy
  exact (Finset.mem_filter.1 hy).2

/-- If an equivalence relation in `𝓔` contains all pairs of `S` outside a finite set, then an
equivalence relation in `𝓔` contains `S`. -/
lemma exists_equiv_of_off_finset (hS : S ∈ 𝓔.entourages) (hsymm : ∀ x y, (x, y) ∈ S → (y, x) ∈ S)
    (F : Finset X) (h : ∃ V ∈ 𝓔.entourages, IsEquiv V ∧
      ∀ x y, (x, y) ∈ S → x ∉ F → y ∉ F → (x, y) ∈ V) :
    ∃ V ∈ 𝓔.entourages, IsEquiv V ∧ S ⊆ V := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨V, hV, hE, hs⟩ := h
    exact ⟨V, hV, hE, fun q hq => hs q.1 q.2 hq (Finset.notMem_empty _) (Finset.notMem_empty _)⟩
  | insert a F _ ih =>
    obtain ⟨Q, hQ, hE, hs⟩ := h
    have hrefl := 𝓔.refl_mem S hS
    let N : X → Prop := fun x => ∃ u, (x, u) ∈ Q ∧ (u, a) ∈ S
    have hN : ∀ {x y}, (x, y) ∈ Q → N y → N x := fun hxy ⟨u, h1, h2⟩ => ⟨u, hE.trans hxy h1, h2⟩
    refine ih ⟨{q | q ∈ Q ∨ (N q.1 ∧ N q.2)}, ?_, ⟨fun x => Or.inl (hE.refl x), ?_, ?_⟩, ?_⟩
    · refine 𝓔.subset_mem _ (union_mem hQ (𝓔.comp_mem _ (𝓔.comp_mem _ hQ _ hS) _
        (𝓔.comp_mem _ hS _ hQ))) _ ?_ fun x => Or.inl (hE.refl x)
      rintro ⟨x, y⟩ (h | ⟨⟨u, h1, h2⟩, ⟨v, h3, h4⟩⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, ⟨u, h1, h2⟩, ⟨v, hsymm _ _ h4, hE.symm h3⟩⟩
    · rintro x y (h | h)
      · exact Or.inl (hE.symm h)
      · exact Or.inr h.symm
    · rintro x y z (h | h) (h' | h')
      · exact Or.inl (hE.trans h h')
      · exact Or.inr ⟨hN h h'.1, h'.2⟩
      · exact Or.inr ⟨h.1, hN (hE.symm h') h.2⟩
      · exact Or.inr ⟨h.1, h'.2⟩
    · intro x y hxy hx hy
      by_cases hxa : x = a
      · subst hxa
        exact Or.inr ⟨⟨x, hE.refl x, hrefl x⟩, ⟨y, hE.refl y, hsymm _ _ hxy⟩⟩
      by_cases hya : y = a
      · subst hya
        exact Or.inr ⟨⟨x, hE.refl x, hxy⟩, ⟨y, hE.refl y, hrefl y⟩⟩
      · exact Or.inl (hs x y hxy (by simp [hxa, hx]) (by simp [hya, hy]))

/-- Statement (5.1): if no equivalence relation in `𝓔` contains `S`, then there are arbitrarily
large finite connected sets outside every finite set. -/
lemma exists_conn (hS : S ∈ 𝓔.entourages) (hsymm : ∀ x y, (x, y) ∈ S → (y, x) ∈ S)
    (hno : ¬ ∃ V ∈ 𝓔.entourages, IsEquiv V ∧ S ⊆ V) (F : Finset X) (k : ℕ) :
    ∃ J, Conn S J ∧ Disjoint J F ∧ k < J.card := by
  classical
  by_contra! hsmall
  have hrefl := 𝓔.refl_mem S hS
  refine hno (exists_equiv_of_off_finset hS hsymm F
    ⟨{q | q.1 = q.2 ∨ ∃ J, Conn S J ∧ Disjoint J F ∧ q.1 ∈ J ∧ q.2 ∈ J}, ?_,
      ⟨fun x => Or.inl rfl, ?_, ?_⟩, ?_⟩)
  · refine 𝓔.subset_mem _ (iter_mem hS k) _ ?_ fun x => Or.inl rfl
    rintro ⟨x, y⟩ (h | ⟨J, hJ, hd, hx, hy⟩)
    · obtain rfl : x = y := h
      exact 𝓔.refl_mem _ (iter_mem hS k) x
    · exact hJ.mem_iter hrefl (hsmall J hJ hd) hx hy
  · rintro x y (h | ⟨J, hJ, hd, hx, hy⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨J, hJ, hd, hy, hx⟩
  · rintro x y z (h | ⟨J, hJ, hd, hx, hy⟩) (h' | ⟨J', hJ', hd', hy', hz⟩)
    · exact Or.inl (h.trans h')
    · obtain rfl : x = y := h
      exact Or.inr ⟨J', hJ', hd', hy', hz⟩
    · obtain rfl : y = z := h'
      exact Or.inr ⟨J, hJ, hd, hx, hy⟩
    · exact Or.inr ⟨J ∪ J', hJ.union hJ' hy hy', Finset.disjoint_union_left.2 ⟨hd, hd'⟩,
        Finset.mem_union_left _ hx, Finset.mem_union_right _ hz⟩
  · intro x y hxy hx hy
    refine Or.inr ⟨{x, y}, ?_, by simp [hx, hy], by simp, by simp⟩
    intro a ha b hb
    refine Relation.ReflTransGen.single ⟨ha, hb, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hrefl _
    · exact hxy
    · exact hsymm _ _ hxy
    · exact hrefl _

/-! ### Colouring -/

/-- Greedy colouring: if each point has fewer than `N` neighbours, then a finite set can be coloured
with `N` colours such that different neighbours have different colours. -/
lemma exists_coloring {α : Type*} (R : α → α → Prop) (hR : ∀ a b, R a b → R b a) {N : ℕ}
    (hN : ∀ a, ∃ t : Finset α, t.card < N ∧ ∀ b, R a b → b ∈ t) (hN0 : 0 < N) (T : Finset α) :
    ∃ c : α → ℕ, (∀ a, c a < N) ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → R a b → c a ≠ c b := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ => hN0, by simp⟩
  | insert a T ha ih =>
    obtain ⟨c, hc, hcT⟩ := ih
    obtain ⟨t, ht, hat⟩ := hN a
    obtain ⟨k, hk, hkt⟩ : ∃ k ∈ Finset.range N, k ∉ t.image c :=
      Finset.exists_mem_notMem_of_card_lt_card (by
        rw [Finset.card_range]
        exact Finset.card_image_le.trans_lt ht)
    have hne : ∀ b, R a b → k ≠ c b := fun b hb h =>
      hkt (Finset.mem_image.2 ⟨b, hat b hb, h.symm⟩)
    refine ⟨Function.update c a k, fun b => ?_, ?_⟩
    · by_cases hb : b = a
      · subst hb; simpa using hk
      · simpa [hb] using hc b
    · intro b hb d hd hbd hRbd
      rcases Finset.mem_insert.1 hb with rfl | hb <;> rcases Finset.mem_insert.1 hd with rfl | hd
      · exact absurd rfl hbd
      · simpa [Ne.symm hbd] using hne d hRbd
      · simpa [hbd] using (hne b (hR _ _ hRbd)).symm
      · have h1 : b ≠ a := fun h => ha (h ▸ hb)
        have h2 : d ≠ a := fun h => ha (h ▸ hd)
        simpa [h1, h2] using hcT b hb d hd hbd hRbd

/-! ### Theorem 5 -/

lemma IsFinitary.exists_finset (h : 𝓔.IsFinitary) {E : SetRel X X} (hE : E ∈ 𝓔.entourages) :
    ∃ m : ℕ, ∀ x, ∃ t : Finset X, t.card ≤ m ∧ ∀ y, (x, y) ∈ E → y ∈ t := by
  obtain ⟨m, hm⟩ := h E hE
  refine ⟨m, fun x => ?_⟩
  have h1 := (hm x).1
  have hfin : (E.image {x}).Finite := finite_of_encard_le_coe h1
  refine ⟨hfin.toFinset, ?_, fun y hy => hfin.mem_toFinset.2 ⟨x, rfl, hy⟩⟩
  rwa [hfin.encard_eq_coe_toFinset_card, Nat.cast_le] at h1

/-- Two pairs of `S` are `E`-near if `E` contains the first point of one and the second point of the
other. -/
def Near (S E : SetRel X X) (e e' : X × X) : Prop :=
  e ∈ S ∧ e' ∈ S ∧ ((e.1, e'.2) ∈ E ∨ (e'.1, e.2) ∈ E)

/-- Each pair is near to a bounded number of pairs. -/
lemma exists_near_bound (hfin : 𝓔.IsFinitary) {E : SetRel X X} (hS : S ∈ 𝓔.entourages)
    (hE : E ∈ 𝓔.entourages) (hSs : ∀ x y, (x, y) ∈ S → (y, x) ∈ S)
    (hEs : ∀ x y, (x, y) ∈ E → (y, x) ∈ E) :
    ∃ N : ℕ, 0 < N ∧ ∀ e, ∃ t : Finset (X × X), t.card < N ∧ ∀ e', Near S E e e' → e' ∈ t := by
  classical
  obtain ⟨m, hm⟩ := IsFinitary.exists_finset hfin (𝓔.comp_mem _ hE _ hS)
  choose t ht hmem using hm
  refine ⟨m * m + m * m + 1, by omega, fun e => ⟨t e.1 ×ˢ t e.1 ∪ t e.2 ×ˢ t e.2, ?_, ?_⟩⟩
  · refine Nat.lt_succ_of_le ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_product, Finset.card_product]
    exact Nat.add_le_add (Nat.mul_le_mul (ht _) (ht _)) (Nat.mul_le_mul (ht _) (ht _))
  · rintro ⟨x, y⟩ ⟨-, hxy, h | h⟩
    · exact Finset.mem_union_left _ (Finset.mem_product.2
        ⟨hmem _ _ ⟨y, h, hSs _ _ hxy⟩, hmem _ _ ⟨y, h, 𝓔.refl_mem _ hS y⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.2
        ⟨hmem _ _ ⟨x, hEs _ _ h, 𝓔.refl_mem _ hS x⟩, hmem _ _ ⟨x, hEs _ _ h, hxy⟩⟩)

/-- Finitely many equivalence relations of a cellular structure are contained in one. -/
lemma exists_equiv_of_finite (𝓔₀ : CoarseStructure X) (hcell : 𝓔₀.IsCellular)
    (hne : 𝓔₀.entourages.Nonempty) (N : ℕ) (P : ℕ → SetRel X X)
    (hP : ∀ b < N, P b ∈ 𝓔₀.entourages) :
    ∃ Q ∈ 𝓔₀.entourages, IsEquiv Q ∧ ∀ b < N, P b ⊆ Q := by
  obtain ⟨B, hB, hBE, hbase⟩ := hcell
  have h1 : ∃ Q ∈ 𝓔₀.entourages, ∀ b < N, P b ⊆ Q := by
    induction N with
    | zero => exact ⟨_, hne.some_mem, fun b hb => by omega⟩
    | succ N ih =>
      obtain ⟨Q, hQ, h⟩ := ih fun b hb => hP b (by omega)
      refine ⟨Q ∪ P N, union_mem hQ (hP N (by omega)), fun b hb => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
      · exact (h b hb).trans subset_union_left
      · exact subset_union_right
  obtain ⟨Q, hQ, h⟩ := h1
  obtain ⟨Q', hQ', hQQ'⟩ := hbase Q hQ
  exact ⟨Q', hBE hQ', hB Q' hQ', fun b hb => (h b hb).trans hQQ'⟩

/-- **Theorem 5.** Let `𝓔` be a finitary coarse structure with a countable base, and let `𝓔₀ ⊆ 𝓔`
be a cellular coarse structure with the same close pairs. Then `𝓔` is cellular. -/
theorem isCellular_of_deltaEquiv {𝓔 𝓔₀ : CoarseStructure X} (hfin : 𝓔.IsFinitary)
    (hbase : 𝓔.HasCountableBase) (hsub : 𝓔₀.entourages ⊆ 𝓔.entourages) (hcell : 𝓔₀.IsCellular)
    (hδ : 𝓔₀.DeltaEquiv 𝓔) : 𝓔.IsCellular := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨𝓔.entourages, fun E _ => ⟨fun x => hX.elim x, fun {x} => hX.elim x,
      fun {x} => hX.elim x⟩, Subset.rfl, fun E hE => ⟨E, hE, Subset.rfl⟩⟩
  have hne₀ : 𝓔₀.entourages.Nonempty :=
    let ⟨E, hE, _⟩ := exists_mem (𝓔 := 𝓔₀) x₀ x₀
    ⟨E, hE⟩
  obtain ⟨E, hE, hsymm, -, hmono, hcof⟩ := exists_seq hbase (hne₀.mono hsub)
  by_contra hnot
  -- some `E s` is contained in no equivalence relation of the structure
  obtain ⟨s, hs⟩ : ∃ s, ¬ ∃ V ∈ 𝓔.entourages, IsEquiv V ∧ E s ⊆ V := by
    by_contra! h
    refine hnot ⟨{V | V ∈ 𝓔.entourages ∧ IsEquiv V}, fun V hV => hV.2, fun V hV => hV.1,
      fun F hF => ?_⟩
    obtain ⟨n, hn⟩ := hcof F hF
    obtain ⟨V, hV, hVe, hVn⟩ := h n
    exact ⟨V, ⟨hV, hVe⟩, hn.trans hVn⟩
  -- the sets `J i`
  choose m t ht htmem using fun i => IsFinitary.exists_finset hfin (hE i)
  choose ch hch1 hch2 hch3 using exists_conn (hE s) (hsymm s) hs
  let U : ℕ → Finset X := fun i => Nat.rec ∅
    (fun i U => U ∪ ch (U.biUnion (t i)) (Nat.unpair i).2) i
  let J : ℕ → Finset X := fun i => ch ((U i).biUnion (t i)) (Nat.unpair i).2
  have hUsucc : ∀ i, U (i + 1) = U i ∪ J i := fun i => rfl
  have hJU : ∀ l i, l < i → J l ⊆ U i := by
    intro l i hli
    induction i with
    | zero => omega
    | succ i ih =>
      rw [hUsucc]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hli with h | rfl
      · exact (ih h).trans Finset.subset_union_left
      · exact Finset.subset_union_right
  have hJconn : ∀ i, Conn (E s) (J i) := fun i => hch1 _ _
  have hJcard : ∀ i, (Nat.unpair i).2 < (J i).card := fun i => hch3 _ _
  -- statement (5.2)
  have hsep0 : ∀ l i, l < i → ∀ x ∈ J l, ∀ y ∈ J i, (x, y) ∉ E i := by
    intro l i hli x hx y hy hxy
    exact Finset.disjoint_left.1 (hch2 _ _) hy
      (Finset.mem_biUnion.2 ⟨x, hJU l i hli hx, htmem i x y hxy⟩)
  have hsep : ∀ i l, i ≠ l → ∀ t ≤ max i l, ∀ x ∈ J i, ∀ y ∈ J l, (x, y) ∉ E t := by
    intro i l hil t ht x hx y hy hxy
    rcases Nat.lt_or_gt_of_ne hil with h | h
    · exact hsep0 i l h x hx y hy (hmono (by omega) hxy)
    · exact hsep0 l i h y hy x hx (hmono (by omega) (hsymm _ _ _ hxy))
  -- the colourings
  choose N hN0 hN using fun n => exists_near_bound hfin (hE s) (hE n) (hsymm s) (hsymm n)
  have hnear : ∀ n a b, Near (E s) (E n) a b → Near (E s) (E n) b a :=
    fun n a b h => ⟨h.2.1, h.1, h.2.2.symm⟩
  choose col hcol hcolne using fun i : ℕ =>
    exists_coloring (Near (E s) (E (Nat.unpair i).1)) (hnear _) (hN _) (hN0 _) (J i ×ˢ J i)
  let edges : (ℕ → ℕ) → Set (X × X) := fun a =>
    {e | ∃ i, e.1 ∈ J i ∧ e.2 ∈ J i ∧ e ∈ E s ∧ col i e = a (Nat.unpair i).1}
  let Wit : (ℕ → ℕ) → ℕ → SetRel X X → Prop := fun a t P =>
    P ∈ 𝓔₀.entourages ∧ P ⊆ E t ∧ ∀ e ∈ edges a, ∃ e' ∈ edges a, (e.1, e'.2) ∈ P
  have hwit : ∀ a, ∃ t P, Wit a t P := by
    intro a
    have hclose : 𝓔.Close (Prod.fst '' edges a) (Prod.snd '' edges a) := by
      refine ⟨E s, hE s, ?_, ?_⟩
      · rintro _ ⟨e, he, rfl⟩
        obtain ⟨i, -, -, hes, -⟩ := id he
        exact ⟨e.2, ⟨e, he, rfl⟩, hsymm _ _ _ hes⟩
      · rintro _ ⟨e, he, rfl⟩
        obtain ⟨i, -, -, hes, -⟩ := id he
        exact ⟨e.1, ⟨e, he, rfl⟩, hes⟩
    obtain ⟨G, hG, hAB, -⟩ := (hδ _ _).2 hclose
    obtain ⟨P, hP, hPe, hGP⟩ := exists_equiv_of_finite 𝓔₀ hcell hne₀ 1 (fun _ => G) fun _ _ => hG
    obtain ⟨t, ht⟩ := hcof P (hsub hP)
    refine ⟨t, P, hP, ht, fun e he => ?_⟩
    obtain ⟨_, ⟨e', he', rfl⟩, h⟩ := hAB ⟨e, he, rfl⟩
    exact ⟨e', he', hPe.symm (hGP 0 one_pos h)⟩
  -- statement (5.3)
  obtain ⟨t, ht⟩ : ∃ t, ∀ b < N t, ∃ a P, Wit a t P ∧ a t = b := by
    by_contra! h
    choose a _ ha using h
    obtain ⟨t, P, hP⟩ := hwit a
    exact ha t a P hP rfl
  choose! a P hP hab using ht
  obtain ⟨Q, hQ, hQe, hPQ⟩ := exists_equiv_of_finite 𝓔₀ hcell hne₀ (N t) P fun b hb => (hP b hb).1
  obtain ⟨M, hM⟩ := IsFinitary.exists_finset hfin (hsub hQ)
  let i := Nat.pair t M
  have hi : Nat.unpair i = (t, M) := Nat.unpair_pair t M
  have hti : t ≤ i := Nat.left_le_pair t M
  -- all pairs of `E s` in `J i` are in `Q`
  have hedge : ∀ x ∈ J i, ∀ y ∈ J i, (x, y) ∈ E s → (x, y) ∈ Q := by
    intro x hx y hy hxy
    have hb : col i (x, y) < N t := by
      have := hcol i (x, y)
      rwa [hi] at this
    have hai := hab _ hb
    obtain ⟨-, hPt, hPw⟩ := hP _ hb
    obtain ⟨e', ⟨l, hl1, hl2, hls, hlc⟩, he'⟩ := hPw (x, y) ⟨i, hx, hy, hxy, by rw [hi, hai]⟩
    have hil : i = l := by
      by_contra hne
      exact hsep i l hne t (hti.trans (le_max_left _ _)) x hx e'.2 hl2 (hPt he')
    subst hil
    rw [hi, hai] at hlc
    have heq : (x, y) = e' := by
      by_contra hne
      refine hcolne i (x, y) (Finset.mem_product.2 ⟨hx, hy⟩) e' (Finset.mem_product.2 ⟨hl1, hl2⟩)
        hne ?_ hlc.symm
      rw [hi]
      exact ⟨hxy, hls, Or.inl (hPt he')⟩
    subst heq
    exact hPQ _ hb he'
  have hcard := hJcard i
  rw [hi] at hcard
  obtain ⟨x, hx⟩ : (J i).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨T, hT, hTmem⟩ := hM x
  have hJT : J i ⊆ T := fun y hy => hTmem y (by
    have hpath := hJconn i x hx y hy
    clear hy
    induction hpath with
    | refl => exact hQe.refl x
    | tail _ hbc ih => exact hQe.trans ih (hedge _ hbc.1 _ hbc.2.1 hbc.2.2))
  have := Finset.card_le_card hJT
  simp only at hcard
  omega

end ClosenessCoarseStructures
