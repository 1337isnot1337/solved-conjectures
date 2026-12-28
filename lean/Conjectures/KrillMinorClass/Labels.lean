import Conjectures.KrillMinorClass.Basic
import Conjectures.KrillMinorClass.Stationary

/-!
# A minor antichain of uncountable graphs

The special case of Komjáth's theorem that the construction uses, proved after M. Pitz, *A note on
minor antichains of uncountable graphs*: for a set `R` of points of cofinality `ω` in a regular
uncountable cardinal, the graph `treeGraph` is the tree of finite sequences with one top for every
element of `R`. For disjoint stationary sets these graphs are not minors of one another.

Then Oporowski's lemma on adding a vertex adjacent to all others is used to make the graphs
robust: they stay connected when at most one vertex is deleted.
-/

universe u v w

open Cardinal Order Set

namespace KrillMinorClass

section Tree

variable {M : Type u}

/-- The first `n` entries of `f`, the last one first. -/
def pre (f : ℕ → M) : ℕ → List M
  | 0 => []
  | n + 1 => f n :: pre f n

theorem length_pre (f : ℕ → M) (n : ℕ) : (pre f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pre, ih]

theorem mem_pre {f : ℕ → M} {n : ℕ} {a : M} : a ∈ pre f n ↔ ∃ k < n, f k = a := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    simp only [pre, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      exacts [⟨n, by omega, rfl⟩, ⟨k, by omega, rfl⟩]
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      exacts [Or.inr ⟨k, h, rfl⟩, Or.inl rfl]

theorem suffix_pre {f : ℕ → M} {n : ℕ} {l : List M} (h : l <:+ pre f n) : ∃ m, l = pre f m := by
  induction n with
  | zero => exact ⟨0, List.suffix_nil.1 h⟩
  | succ n ih =>
    rcases List.suffix_cons_iff.1 h with h | h
    exacts [⟨n + 1, h⟩, ih h]

theorem pre_suffix (f : ℕ → M) {m n : ℕ} (h : m ≤ n) : pre f m <:+ pre f n := by
  induction h with
  | refl => exact List.suffix_rfl
  | step _ ih => exact ih.trans (List.suffix_cons _ _)

/-- The finite sequences below a node: the initial segments of a finite sequence, and all finite
initial segments of the chosen sequence `φ r` for a top `r ∈ R`. Elements outside `R` give isolated
vertices. Finite sequences are written with the last entry first. -/
def below (R : Set M) (φ : M → ℕ → M) : List M ⊕ M → Set (List M)
  | Sum.inl l => {l' | l' <:+ l}
  | Sum.inr r => {l' | r ∈ R ∧ ∃ n, l' = pre (φ r) n}

theorem below_suffix {R : Set M} {φ : M → ℕ → M} {x : List M ⊕ M} {l l' : List M} (h : l <:+ l')
    (h' : l' ∈ below R φ x) : l ∈ below R φ x := by
  rcases x with x | r
  · exact List.IsSuffix.trans h h'
  · obtain ⟨hr, n, rfl⟩ := h'
    exact ⟨hr, suffix_pre h⟩

theorem below_chain {R : Set M} {φ : M → ℕ → M} {x : List M ⊕ M} {l l' : List M}
    (h : l ∈ below R φ x) (h' : l' ∈ below R φ x) : l <:+ l' ∨ l' <:+ l := by
  rcases x with x | r
  · exact List.suffix_or_suffix_of_suffix h h'
  · obtain ⟨-, n, rfl⟩ := h
    obtain ⟨-, m, rfl⟩ := h'
    exact (le_total n m).imp (pre_suffix _) (pre_suffix _)

theorem below_eq_of_length {R : Set M} {φ : M → ℕ → M} {x : List M ⊕ M} {l l' : List M}
    (h : l ∈ below R φ x) (h' : l' ∈ below R φ x) (hl : l.length = l'.length) : l = l' := by
  rcases below_chain h h' with h | h
  exacts [h.eq_of_length hl, (h.eq_of_length hl.symm).symm]

/-- The tree of finite sequences with tops for the elements of `R`. -/
def treeGraph (R : Set M) (φ : M → ℕ → M) : SimpleGraph (List M ⊕ M) where
  Adj
    | Sum.inl l, Sum.inl l' => (∃ a, l' = a :: l) ∨ ∃ a, l = a :: l'
    | Sum.inl l, Sum.inr r => l ∈ below R φ (Sum.inr r)
    | Sum.inr r, Sum.inl l => l ∈ below R φ (Sum.inr r)
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (l | r) (l' | r') h
    exacts [Or.symm h, h, h, h]⟩
  loopless := ⟨by
    rintro (l | r) h
    · rcases h with ⟨a, h⟩ | ⟨a, h⟩ <;> simpa using congrArg List.length h
    · exact h⟩

/-- The tree order on the nodes. -/
def Le (R : Set M) (φ : M → ℕ → M) (x y : List M ⊕ M) : Prop :=
  x = y ∨ ∃ l, x = Sum.inl l ∧ l ∈ below R φ y

theorem Le.trans {R : Set M} {φ : M → ℕ → M} {x y z : List M ⊕ M} (h : Le R φ x y)
    (h' : Le R φ y z) : Le R φ x z := by
  rcases h with rfl | ⟨l, rfl, hl⟩
  · exact h'
  · rcases h' with rfl | ⟨l', rfl, hl'⟩
    exacts [Or.inr ⟨l, rfl, hl⟩, Or.inr ⟨l, rfl, below_suffix hl hl'⟩]

theorem Le.comparable {R : Set M} {φ : M → ℕ → M} {x y z : List M ⊕ M} (h : Le R φ x z)
    (h' : Le R φ y z) : Le R φ x y ∨ Le R φ y x := by
  rcases h with rfl | ⟨l, rfl, hl⟩
  · exact Or.inr h'
  · rcases h' with rfl | ⟨l', rfl, hl'⟩
    · exact Or.inl (Or.inr ⟨l, rfl, hl⟩)
    · exact (below_chain hl hl').imp (fun h => Or.inr ⟨l, rfl, h⟩) fun h => Or.inr ⟨l', rfl, h⟩

theorem le_or_le_of_adj {R : Set M} {φ : M → ℕ → M} {x y : List M ⊕ M}
    (h : (treeGraph R φ).Adj x y) : Le R φ x y ∨ Le R φ y x := by
  rcases x with l | r <;> rcases y with l' | r'
  · rcases h with ⟨a, rfl⟩ | ⟨a, rfl⟩
    exacts [Or.inl (Or.inr ⟨l, rfl, List.suffix_cons _ _⟩),
      Or.inr (Or.inr ⟨l', rfl, List.suffix_cons _ _⟩)]
  · exact Or.inl (Or.inr ⟨l, rfl, h⟩)
  · exact Or.inr (Or.inr ⟨l', rfl, h⟩)
  · exact h.elim

/-- A connected set of nodes has a least element. -/
theorem exists_least {R : Set M} {φ : M → ℕ → M} {S : Set (List M ⊕ M)}
    (hS : ((treeGraph R φ).induce S).Connected) : ∃ t ∈ S, ∀ x ∈ S, Le R φ t x := by
  classical
  obtain ⟨x, hx⟩ := ((connected_iff_cut _ _).1 hS).1
  by_cases hl : ∃ n, ∃ l : List M, l.length = n ∧ Sum.inl l ∈ S
  · obtain ⟨l, hln, hlS⟩ := Nat.find_spec hl
    have hmin : ∀ l', Sum.inl l' ∈ S → l.length ≤ l'.length := fun l' h =>
      hln ▸ Nat.find_min' hl ⟨l', rfl, h⟩
    refine ⟨_, hlS, fun y hy => Or.inr ⟨l, rfl, ?_⟩⟩
    refine subset_of_no_cut (A := {y | l ∈ below R φ y}) hS ⟨_, hlS, List.suffix_rfl⟩ ?_ hy
    rintro (a | r) ha hla (b | r') hb hab
    · rcases hab with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact List.IsSuffix.trans hla (List.suffix_cons _ _)
      · rcases List.suffix_cons_iff.1 hla with h | h
        · have := hmin b hb
          rw [h] at this
          simp at this
        · exact h
    · exact below_suffix hla hab
    · rcases below_chain hla hab with h | h
      · exact h
      · have := h.eq_of_length (le_antisymm h.length_le (hmin b hb))
        subst this
        exact List.suffix_rfl
    · exact hab.elim
  · refine ⟨x, hx, fun y hy => Or.inl ?_⟩
    have h : ∀ y ∈ S, ∃ r, y = Sum.inr r := by
      rintro (l | r) hy
      exacts [absurd ⟨_, l, rfl, hy⟩ hl, ⟨r, rfl⟩]
    have : S ⊆ {x} := subset_of_no_cut hS ⟨x, hx, rfl⟩ (by
      rintro a ha - b hb hab
      obtain ⟨r, rfl⟩ := h a ha
      obtain ⟨r', rfl⟩ := h b hb
      exact hab.elim)
    exact (this hy).symm

variable [LinearOrder M] [WellFoundedLT M] [IsRegularCardinalOrder M]

/-- Pitz's theorem: for disjoint sets `S` and `R` of points of cofinality `ω`, where `S` is
stationary, the tree with tops for `S` is not a minor of the tree with tops for `R`. -/
theorem treeGraph_not_minor (hM : ℵ₀ < #M) {S R : Set M} (hS : IsStationary S)
    (hSR : Disjoint S R) (φ : M → ℕ → M) (hφ : ∀ x ∈ S ∪ R, StrictMono (φ x) ∧ IsLUB (range (φ x)) x) :
    ¬ IsMinor (treeGraph S φ) (treeGraph R φ) := by
  rintro ⟨B, hB⟩
  choose t htB htmin using fun v => exists_least (hB.connected v)
  have htinj : ∀ v w, t v = t w → v = w := fun v w h => by
    by_contra hvw
    exact Set.disjoint_left.1 (hB.disjoint v w hvw) (htB v) (h ▸ htB w)
  have hcomp : ∀ v w, (treeGraph S φ).Adj v w → Le R φ (t v) (t w) ∨ Le R φ (t w) (t v) := by
    intro v w h
    obtain ⟨a, ha, b, hb, hab⟩ := hB.edge v w h
    rcases le_or_le_of_adj hab with h | h
    · exact ((htmin v a ha).trans h).comparable (htmin w b hb)
    · exact (htmin v a ha).comparable ((htmin w b hb).trans h)
  have hlt : ∀ s ∈ S, ∀ n, ∀ a ∈ pre (φ s) n, a < s := by
    intro s hs n a ha
    obtain ⟨k, -, rfl⟩ := mem_pre.1 ha
    obtain ⟨h1, h2⟩ := hφ s (Or.inl hs)
    exact (h1 k.lt_succ_self).trans_le (h2.1 ⟨_, rfl⟩)
  -- tops that are sent to a finite sequence of length `n`
  have hfin : ∀ n : ℕ, ¬ IsStationary {s ∈ S | ∃ l, t (Sum.inr s) = Sum.inl l ∧ l.length = n} := by
    intro n hn
    have key : ∀ s ∈ {s ∈ S | ∃ l, t (Sum.inr s) = Sum.inl l ∧ l.length = n}, ∃ p : List M,
        (∀ a ∈ p, a < s) ∧
        ∃ l, t (Sum.inr s) = Sum.inl l ∧ l.length = n ∧ l ∈ below R φ (t (Sum.inl p)) := by
      rintro s ⟨hs, l, hl, hln⟩
      by_contra! hc
      have h1 : ∀ i : ℕ, ∃ l', t (Sum.inl (pre (φ s) i)) = Sum.inl l' ∧ l' <:+ l ∧
          l'.length < n := by
        intro i
        have hne : t (Sum.inl (pre (φ s) i)) ≠ t (Sum.inr s) := fun h => by
          simpa using htinj _ _ h
        rcases hcomp (Sum.inl (pre (φ s) i)) (Sum.inr s) ⟨hs, i, rfl⟩ with h | h
        · rcases h with h | ⟨l', h, h'⟩
          · exact absurd h hne
          · rw [hl] at h'
            refine ⟨l', h, h', ?_⟩
            rw [← hln]
            refine lt_of_le_of_ne (List.IsSuffix.length_le h') fun he => hne ?_
            rw [h, hl, List.IsSuffix.eq_of_length h' he]
        · rcases h with h | ⟨l', h, h'⟩
          · exact absurd h.symm hne
          · obtain rfl : l = l' := Sum.inl.inj (hl.symm.trans h)
            exact absurd h' (hc _ (hlt s hs i) l hl hln)
      choose g hg1 hg2 hg3 using h1
      obtain ⟨i, -, j, -, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := Finset.range (n + 1)) (t := Finset.range n) (by simp) (f := fun i => (g i).length)
        (fun i _ => by simpa using hg3 i)
      have h2 : g i = g j := below_eq_of_length (R := R) (φ := φ) (x := Sum.inl l) (hg2 i) (hg2 j) he
      have h3 := htinj _ _ ((hg1 i).trans ((congrArg _ h2).trans (hg1 j).symm))
      have h4 := congrArg List.length (Sum.inl.inj h3)
      rw [length_pre, length_pre] at h4
      exact hij h4
    choose! F hF hF' using key
    refine not_injOn_regressive hM hn F hF fun s hs s' hs' he => ?_
    obtain ⟨l, h1, h2, h3⟩ := hF' s hs
    obtain ⟨l', h1', h2', h3'⟩ := hF' s' hs'
    rw [← he] at h3'
    have := below_eq_of_length h3 h3' (h2.trans h2'.symm)
    exact Sum.inr.inj (htinj _ _ (h1.trans ((congrArg _ this).trans h1'.symm)))
  -- so stationary many tops are sent to tops
  have htop : IsStationary {s ∈ S | ∃ r, t (Sum.inr s) = Sum.inr r} := by
    have hcov : S ⊆ (⋃ n : ℕ, {s ∈ S | ∃ l, t (Sum.inr s) = Sum.inl l ∧ l.length = n}) ∪
        {s ∈ S | ∃ r, t (Sum.inr s) = Sum.inr r} := by
      intro s hs
      rcases h : t (Sum.inr s) with l | r
      · exact Or.inl (mem_iUnion.2 ⟨l.length, hs, l, h, rfl⟩)
      · exact Or.inr ⟨hs, r, h⟩
    rcases (isStationary_union_iff (cof_ne hM)).1 (hS.mono hcov) with h | h
    · obtain ⟨n, hn⟩ := (isStationary_iUnion_iff_of_countable (cof_ne hM)).1 h
      exact absurd hn (hfin n)
    · exact h
  have hr : ∀ s ∈ {s ∈ S | ∃ r, t (Sum.inr s) = Sum.inr r}, ∃ r, t (Sum.inr s) = Sum.inr r :=
    fun s hs => hs.2
  choose! r hr using hr
  have hpre : ∀ s ∈ {s ∈ S | ∃ r, t (Sum.inr s) = Sum.inr r}, ∀ n,
      ∃ l, t (Sum.inl (pre (φ s) n)) = Sum.inl l ∧ l ∈ below R φ (Sum.inr (r s)) := by
    intro s hs n
    rcases hcomp (Sum.inl (pre (φ s) n)) (Sum.inr s) ⟨hs.1, n, rfl⟩ with h | h
    · rcases h with h | h
      · simpa using htinj _ _ h
      · rwa [hr s hs] at h
    · rcases h with h | ⟨l, h, -⟩
      · simpa using htinj _ _ h
      · rw [hr s hs] at h
        cases h
  have hrinj : InjOn r {s ∈ S | ∃ r, t (Sum.inr s) = Sum.inr r} := fun s hs s' hs' he =>
    Sum.inr.inj (htinj _ _ ((hr s hs).trans ((congrArg _ he).trans (hr s' hs').symm)))
  have hup : IsStationary {s ∈ {s ∈ S | ∃ r, t (Sum.inr s) = Sum.inr r} | s ≤ r s} := by
    have hcov : {s ∈ S | ∃ r, t (Sum.inr s) = Sum.inr r} ⊆
        {s ∈ {s ∈ S | ∃ r, t (Sum.inr s) = Sum.inr r} | r s < s} ∪
        {s ∈ {s ∈ S | ∃ r, t (Sum.inr s) = Sum.inr r} | s ≤ r s} := fun s hs =>
      (lt_or_ge (r s) s).imp (fun h => ⟨hs, h⟩) fun h => ⟨hs, h⟩
    refine ((isStationary_union_iff (cof_ne hM)).1 (htop.mono hcov)).resolve_left fun h => ?_
    exact not_injOn_regressive hM h (fun s => [r s]) (fun s hs a ha => by
      rw [List.mem_singleton.1 ha]; exact hs.2) fun s hs s' hs' he =>
        hrinj hs.1 hs'.1 (by simpa using he)
  -- closure points
  have hbd : ∀ p : List M, ∃ b : M, ∀ l, t (Sum.inl p) = Sum.inl l → ∀ a ∈ l, a < b := by
    intro p
    rcases h : t (Sum.inl p) with l | x
    · obtain ⟨b, hb⟩ := exists_upper {a | a ∈ l} ((List.finite_toSet l).lt_aleph0.trans hM)
      exact ⟨b, fun l' hl' a ha => hb a (by cases hl'; exact ha)⟩
    · exact ⟨x, fun l' hl' => by cases hl'⟩
  choose h hh using hbd
  obtain ⟨s, ⟨hs, hsr⟩, hsC⟩ := hup (isClub_closed hM h)
  choose g hg hg' using hpre s hs
  have hrR : r s ∈ R := (hg' 0).1
  choose m hm using fun n => (hg' n).2
  have hminj : Function.Injective m := by
    intro a b hab
    have h1 : g a = g b := by rw [hm a, hm b, hab]
    have h3 := htinj _ _ ((hg a).trans ((congrArg _ h1).trans (hg b).symm))
    have h4 := congrArg List.length (Sum.inl.inj h3)
    rwa [length_pre, length_pre] at h4
  have hle : r s ≤ s := by
    refine (hφ (r s) (Or.inr hrR)).2.2 ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n, k < m n := by
      by_contra! hc
      refine infinite_range_of_injective hminj ((Finset.range (k + 1)).finite_toSet.subset ?_)
      rintro _ ⟨n, rfl⟩
      simpa [Nat.lt_succ_iff] using hc n
    have h1 : φ (r s) k ∈ g n := by rw [hm n]; exact mem_pre.2 ⟨k, hn, rfl⟩
    exact ((hh _ _ (hg n) _ h1).trans (hsC _ (hlt s hs.1 n))).le
  have : r s = s := le_antisymm hle hsr
  exact Set.disjoint_left.1 hSR hs.1 (this ▸ hrR)

end Tree

/-- The graph `A⁺`: a new vertex `none`, adjacent to all vertices of `A`. -/
def plus {V : Type u} (A : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some a, some b => A.Adj a b
  symm := ⟨by
    rintro (_ | a) (_ | b) h
    exacts [h, trivial, trivial, SimpleGraph.Adj.symm h]⟩
  loopless := ⟨by
    rintro (_ | a) h
    exacts [h, A.loopless.irrefl a h]⟩

/-- Lemma 1 (Oporowski): if `A⁺` is a minor of `B⁺`, then `A` is a minor of `B`. -/
theorem IsMinor.of_plus {V : Type u} {W : Type v} {A : SimpleGraph V} {B : SimpleGraph W}
    (h : IsMinor (plus A) (plus B)) : IsMinor A B := by
  classical
  obtain ⟨S, hS⟩ := h
  -- branch sets without the new vertex give branch sets in `B`
  have key : ∀ T : V → Set (Option W), IsModel A (plus B) T → (∀ v, none ∉ T v) → IsMinor A B := by
    intro T hT hn
    refine ⟨fun v => {w | some w ∈ T v}, ⟨fun v => ?_, fun v w hvw => ?_, fun v w hvw => ?_⟩⟩
    · have h1 := (connected_iff_cut _ _).1 (hT.connected v)
      rw [connected_iff_cut]
      constructor
      · obtain ⟨_ | w, hw⟩ := h1.1
        exacts [absurd hw (hn v), ⟨w, hw⟩]
      · rintro X ⟨a, ha, haX⟩ ⟨b, hb, hbX⟩
        obtain ⟨_ | c, hc, hcX, _ | d, hd, hdX, hcd⟩ := h1.2 (some '' X) ⟨_, ha, a, haX, rfl⟩
          ⟨_, hb, by simpa using hbX⟩
        · exact hcd.elim
        · exact absurd hc (hn v)
        · exact absurd hd (hn v)
        · exact ⟨c, hc, by simpa using hcX, d, hd, by simpa using hdX, hcd⟩
    · rw [Set.disjoint_left]
      exact fun a ha hb => Set.disjoint_left.1 (hT.disjoint v w hvw) ha hb
    · obtain ⟨_ | a, ha, _ | b, hb, hab⟩ := hT.edge v w hvw
      · exact hab.elim
      · exact absurd ha (hn v)
      · exact absurd hb (hn w)
      · exact ⟨a, ha, b, hb, hab⟩
  by_cases hb : ∃ u, none ∈ S (some u)
  · obtain ⟨u, hu⟩ := hb
    have hne : ∀ x, x ≠ some u → none ∉ S x := fun x hx hx' =>
      Set.disjoint_left.1 (hS.disjoint _ _ hx) hx' hu
    -- the branch set of `u` is replaced by that of the new vertex
    let e : V → Option V := fun v => if v = u then none else some v
    have he : ∀ v, e v ≠ some u := by
      intro v; by_cases h : v = u <;> simp [e, h]
    have hinj : ∀ v w, e v = e w → v = w := by
      intro v w
      by_cases h : v = u <;> by_cases h' : w = u <;> simp [e, h, h']
    refine key (fun v => S (e v)) ⟨fun v => hS.connected _, fun v w hvw => ?_, fun v w hvw => ?_⟩
      fun v => hne _ (he v)
    · exact hS.disjoint _ _ fun h => hvw (hinj v w h)
    · refine hS.edge _ _ ?_
      by_cases h : v = u <;> by_cases h' : w = u
      · exact absurd (h.trans h'.symm) hvw.ne
      · simp [e, h, h', plus]
      · simp [e, h, h', plus]
      · simpa [e, h, h', plus] using hvw
  · push Not at hb
    exact key (fun v => S (some v)) ⟨fun v => hS.connected _,
      fun v w h => hS.disjoint _ _ (by simpa using h), fun v w h => hS.edge _ _ h⟩ hb

/-- `A⁺⁺` stays connected when at most one vertex is deleted. -/
theorem connected_plus_plus {V : Type u} (A : SimpleGraph V) (D : Set (Option (Option V)))
    (hD : D.Subsingleton) : ((plus (plus A)).induce Dᶜ).Connected := by
  have : ∃ c ∈ Dᶜ, ∀ x ∈ Dᶜ, x ≠ c → (plus (plus A)).Adj c x := by
    by_cases h : none ∈ D
    · refine ⟨some none, fun h' => by simpa using hD h h', ?_⟩
      rintro (_ | _ | x) hx hne
      exacts [trivial, absurd rfl hne, trivial]
    · refine ⟨none, h, ?_⟩
      rintro (_ | x) hx hne
      exacts [absurd rfl hne, trivial]
  obtain ⟨c, hc, hadj⟩ := this
  rw [connected_iff_cut]
  refine ⟨⟨c, hc⟩, ?_⟩
  rintro X ⟨a, ha, haX⟩ ⟨b, hb, hbX⟩
  by_cases hcX : c ∈ X
  · exact ⟨c, hc, hcX, b, hb, hbX, hadj b hb fun h => hbX (h ▸ hcX)⟩
  · exact ⟨a, ha, haX, c, hc, hcX, (hadj a ha fun h => hcX (h ▸ haX)).symm⟩

/-- Fact 2, in the case used here: for every infinite cardinal `θ` there are `θ⁺` graphs of size
`θ⁺`, none of which is a minor of another, that stay connected when at most one vertex is
deleted. -/
theorem exists_labels (θ : Cardinal.{u}) (hθ : ℵ₀ ≤ θ) :
    ∃ (I N : Type u) (J : I → SimpleGraph N), #I = succ θ ∧ #N = succ θ ∧
      (∀ x y, x ≠ y → ¬ IsMinor (J x) (J y)) ∧
      ∀ x, ∀ D : Set N, D.Subsingleton → ((J x).induce Dᶜ).Connected := by
  classical
  let M := (succ θ).ord.ToType
  have hcard : #M = succ θ := mk_ord_toType _
  have : IsRegularCardinalOrder M := ⟨by
    rw [Ordinal.type_toType, Ordinal.cof_toType, (isRegular_succ hθ).cof_ord]⟩
  have hM : ℵ₀ < #M := hcard ▸ hθ.trans_lt (lt_succ θ)
  have : Infinite M := infinite_iff.2 hM.le
  obtain ⟨S, hS, hSω, hSd⟩ := exists_disjoint_stationary (M := M) (K := θ.out) (by simpa using hθ)
    (by rw [hcard, mk_out])
  let φ : M → ℕ → M := fun d => if h : CofOmega d then h.choose else fun _ => d
  have hφ : ∀ d, CofOmega d → StrictMono (φ d) ∧ IsLUB (range (φ d)) d := by
    intro d hd
    simp only [φ, dite_eq_left hd]
    exact hd.choose_spec
  refine ⟨M, Option (Option (List M ⊕ M)), fun x => plus (plus (treeGraph (S x) φ)), hcard, ?_, ?_,
    fun x D hD => connected_plus_plus _ D hD⟩
  · have h1 : ∀ X : Type u, [Infinite X] → #(Option X) = #X := fun X _ => by
      rw [mk_option, add_one_eq (aleph0_le_mk X)]
    rw [h1, h1, ← add_def, mk_list_eq_mk, add_eq_self hM.le, hcard]
  · intro x y hxy h
    exact treeGraph_not_minor hM (hS x) (hSd x y hxy) φ
      (fun d hd => hφ d (hd.elim (hSω x d) (hSω y d))) h.of_plus.of_plus

end KrillMinorClass
