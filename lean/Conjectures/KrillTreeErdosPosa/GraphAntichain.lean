import Conjectures.KrillTreeErdosPosa.Extend
import Conjectures.KrillTreeErdosPosa.Unroot
import Conjectures.KrillTreeErdosPosa.Stationary

/-!
# Antichains of connected graphs

For every infinite cardinal `ν` there are `ν` connected graphs of size at most `ν`, none of which is a
subgraph of another (`exists_graph_antichain`). With Lemma 4.1 this gives the connected graph and the
host graph used in the proof of Theorem D (`exists_connected_host`). For regular uncountable `ν` the
graphs come from disjoint stationary sets, and the singular case is reduced to this one.
-/

universe u

namespace KrillTreeErdosPosa

open Set Cardinal Order SimpleGraph KrillMinorClass

/-- No three vertices are pairwise adjacent. -/
def TriangleFree {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c

theorem Copy.uncountable_neighbors {V W : Type u} {G : SimpleGraph V} {Γ : SimpleGraph W}
    (f : Copy G Γ) {v : V} (h : ¬ (G.neighborSet v).Countable) :
    ¬ (Γ.neighborSet (f v)).Countable := fun h' => by
  refine h (Set.MapsTo.countable_of_injOn (f := f) (fun w hw => ?_) f.injective.injOn h')
  exact f.toHom.map_adj hw

/-! ### Regular cardinals -/

section Ladder

variable {M : Type u}

/-- The vertices of `ladderGraph`. -/
inductive LV (S : Set M) : Type u
  | g (ξ : M) : LV S
  | t (d : S) : LV S
  | z : LV S
  | l (ξ k : M) : LV S

/-- The edges of `ladderGraph`. The first vertex is always in the ground set. -/
inductive LadderE (η : M → ℕ → M) (S : Set M) : LV S → LV S → Prop
  | gz (ξ : M) : LadderE η S (.g ξ) .z
  | gt (d : S) (n : ℕ) : LadderE η S (.g (η d n)) (.t d)
  | gl (ξ k : M) : LadderE η S (.g ξ) (.l ξ k)

/-- The graph with ground set `M`, a vertex `z` joined to the ground set, for each `d ∈ S` a vertex
joined to the values of the sequence `η d`, and leaves indexed by `M` at each vertex of the ground
set. -/
def ladderGraph (η : M → ℕ → M) (S : Set M) : SimpleGraph (LV S) where
  Adj a b := LadderE η S a b ∨ LadderE η S b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by rcases h with h | h <;> cases h⟩

variable {η : M → ℕ → M} {S S' : Set M}

theorem ladder_connected [Nonempty M] : (ladderGraph η S).Connected := by
  have hg : ∀ ξ, (ladderGraph η S).Reachable (.g ξ) .z := fun ξ =>
    SimpleGraph.Adj.reachable (Or.inl (.gz ξ))
  have h : ∀ a, (ladderGraph η S).Reachable a .z := by
    rintro (ξ | d | _ | ⟨ξ, k⟩)
    · exact hg ξ
    · exact (SimpleGraph.Adj.reachable (Or.inr (.gt d 0))).trans (hg _)
    · exact Reachable.refl _
    · exact (SimpleGraph.Adj.reachable (Or.inr (.gl ξ k))).trans (hg _)
  have : Nonempty (LV S) := ⟨.z⟩
  exact ⟨fun a b => (h a).trans (h b).symm⟩

theorem ladder_triangleFree : TriangleFree (ladderGraph η S) := by
  let c : LV S → Bool := fun | .g _ => true | _ => false
  have hc : ∀ a b, (ladderGraph η S).Adj a b → c a ≠ c b := by
    rintro a b (h | h) <;> cases h <;> simp [c]
  intro x y w h1 h2 h3
  have h4 := hc _ _ h1
  have h5 := hc _ _ h2
  have h6 := hc _ _ h3
  revert h4 h5 h6
  cases c x <;> cases c y <;> cases c w <;> simp

theorem card_ladder [Infinite M] : #(LV S) = #M := by
  have hM := aleph0_le_mk M
  refine le_antisymm ?_ (mk_le_of_injective (f := LV.g) fun a b h => by cases h; rfl)
  let e : LV S → Option (M ⊕ S ⊕ M × M)
    | .g ξ => some (.inl ξ)
    | .t d => some (.inr (.inl d))
    | .z => none
    | .l ξ k => some (.inr (.inr (ξ, k)))
  have he : Function.Injective e := by
    rintro (_ | _ | _ | _) (_ | _ | _ | _) h <;> simp_all [e]
  refine (mk_le_of_injective he).trans ?_
  simp only [mk_option, mk_sum, mk_prod, lift_id]
  exact add_le_of_le hM (add_le_of_le hM le_rfl (add_le_of_le hM (mk_set_le _)
    (mul_eq_self hM).le)) (one_lt_aleph0.le.trans hM)

theorem ladder_big {a : LV S} (h : ¬ ((ladderGraph η S).neighborSet a).Countable) :
    a = .z ∨ ∃ ξ, a = .g ξ := by
  rcases a with ξ | d | _ | ⟨ξ, k⟩
  · exact Or.inr ⟨ξ, rfl⟩
  · refine absurd ((countable_range fun n => (.g (η d n) : LV S)).mono ?_) h
    rintro b (h | h) <;> cases h
    exact ⟨_, rfl⟩
  · exact Or.inl rfl
  · refine absurd ((countable_singleton (.g ξ : LV S)).mono ?_) h
    rintro b (h | h) <;> cases h; rfl

theorem not_countable_of_injective (hM : ℵ₀ < #M) {V : Type u} {s : Set V} (f : M → V)
    (hf : Function.Injective f) (h : ∀ x, f x ∈ s) : ¬ s.Countable := fun hs => by
  have h1 : #M ≤ #s := mk_le_of_injective (f := fun x => ⟨f x, h x⟩) fun a b hab =>
    hf (congrArg Subtype.val hab)
  exact ((h1.trans hs.le_aleph0).trans_lt hM).false

variable [LinearOrder M] [WellFoundedLT M] [IsRegularCardinalOrder M]

theorem ladder_not_contained (hM : ℵ₀ < #M)
    (hη : ∀ d, CofOmega d → StrictMono (η d) ∧ IsLUB (range (η d)) d)
    (hS : IsStationary S) (hSc : ∀ d ∈ S, CofOmega d) (hSc' : ∀ d ∈ S', CofOmega d)
    (hdis : Disjoint S S') : ¬ ladderGraph η S ⊑ ladderGraph η S' := by
  classical
  rintro ⟨f⟩
  have hadj : ∀ {a b}, LadderE η S a b → LadderE η S' (f a) (f b) ∨ LadderE η S' (f b) (f a) := fun h =>
    f.toHom.map_adj (Or.inl h)
  have hz : f .z = .z ∨ ∃ ξ, f .z = .g ξ := ladder_big (Copy.uncountable_neighbors f
    (not_countable_of_injective hM LV.g (fun a b h => by cases h; rfl) fun ξ => Or.inr (.gz ξ)))
  have hg : ∀ ξ, f (.g ξ) = .z ∨ ∃ ζ, f (.g ξ) = .g ζ := fun ξ => ladder_big
    (Copy.uncountable_neighbors f (not_countable_of_injective hM (LV.l ξ)
      (fun a b h => by cases h; rfl) fun k => Or.inl (.gl ξ k)))
  have : Infinite M := infinite_iff.2 hM.le
  have hz' : f .z = .z := by
    rcases hz with h | ⟨ζ, h⟩
    · exact h
    exfalso
    have h1 : ∀ ξ, f (.g ξ) = .z := fun ξ => by
      rcases hg ξ with h' | ⟨ζ', h'⟩
      · exact h'
      · have := hadj (.gz ξ)
        rw [h, h'] at this
        rcases this with h | h <;> cases h
    obtain ⟨ξ, ξ', hne⟩ := exists_pair_ne M
    have := f.injective ((h1 ξ).trans (h1 ξ').symm)
    cases this
    exact hne rfl
  have hgg : ∀ ξ, ∃ ζ, f (.g ξ) = .g ζ := fun ξ => (hg ξ).resolve_left fun h => by
    have := f.injective (h.trans hz'.symm)
    cases this
  choose h hh using hgg
  have hinj : Function.Injective h := fun a b hab => by
    have := f.injective ((hh a).trans ((congrArg LV.g hab).trans (hh b).symm))
    cases this; rfl
  have ht : ∀ d : S, ∃ d' : S', f (.t d) = .t d' := by
    intro d
    have h0 := hadj (.gt d 0)
    have h1 := hadj (.gt d 1)
    rw [hh] at h0 h1
    have hne : f (.t d) ≠ .z := fun e => by
      have := f.injective (e.trans hz'.symm)
      cases this
    generalize f (.t d) = x at h0 h1 hne
    rcases h0 with h0 | h0
    · generalize ha : LV.g (h (η d 0)) = a at h0
      cases h0 with
      | gz => exact absurd rfl hne
      | gt d' n => exact ⟨d', rfl⟩
      | gl ξ k =>
        exfalso
        have e1 : h (η d 0) = ξ := by cases ha; rfl
        rcases h1 with h1 | h1
        · generalize hb : LV.g (h (η d 1)) = b at h1
          cases h1
          have e2 : h (η d 1) = ξ := by cases hb; rfl
          exact ((hη d (hSc d d.2)).1 Nat.zero_lt_one).ne (hinj (e1.trans e2.symm))
        · cases h1
    · cases h0
  choose p hp using ht
  have hpinj : Function.Injective p := fun a b hab => by
    have := f.injective ((hp a).trans ((congrArg LV.t hab).trans (hp b).symm))
    cases this; rfl
  have hlad : ∀ (d : S) n, ∃ m, h (η d n) = η (p d) m := by
    intro d n
    have h0 := hadj (.gt d n)
    rw [hh, hp] at h0
    generalize h (η d n) = x at h0 ⊢
    rcases h0 with h0 | h0
    · generalize hb : LV.t (p d) = b at h0
      cases h0 with
      | gz => cases hb
      | gl => cases hb
      | gt d' m => cases hb; exact ⟨m, rfl⟩
    · cases h0
  choose q hq using hlad
  have hqinj : ∀ d, Function.Injective (q d) := fun d m n hmn => by
    have h1 := (hq d m).trans ((congrArg _ hmn).trans (hq d n).symm)
    exact (hη d (hSc d d.2)).1.injective (hinj h1)
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  let H : List M → M := fun l => h (l.headD x₀)
  have hreg : ∀ d : S, (∀ l : List M, (∀ a ∈ l, a < d.1) → H l < d) → (p d).1 < d.1 := by
    intro d hd
    have hle : (p d).1 ≤ d.1 := by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨_, ⟨N, rfl⟩, hN⟩ := (lt_isLUB_iff (hη _ (hSc' _ (p d).2)).2).1 hlt
      obtain ⟨n, hn⟩ : ∃ n, N ≤ q d n := by
        by_contra hcon
        push Not at hcon
        exact not_injective_infinite_finite (fun n => (⟨q d n, hcon n⟩ : Fin N)) fun a b hab =>
          hqinj d (congrArg Fin.val hab)
      have h1 : h (η d n) < d := by
        refine hd [η d n] fun a ha => ?_
        rw [List.mem_singleton.1 ha]
        exact ((hη d (hSc d d.2)).1 n.lt_succ_self).trans_le ((hη d (hSc d d.2)).2.1 ⟨n + 1, rfl⟩)
      rw [hq] at h1
      exact (hN.trans_le ((hη _ (hSc' _ (p d).2)).1.monotone hn)).not_gt h1
    refine lt_of_le_of_ne hle fun e => ?_
    exact Set.disjoint_left.1 hdis d.2 (e ▸ (p d).2)
  refine not_injOn_regressive hM (stationary_inter_club hM hS (isClub_closed hM H))
    (fun d => if hd : d ∈ S then [(p ⟨d, hd⟩).1] else []) ?_ ?_
  · rintro d ⟨hd, hd'⟩ a ha
    simp only [hd, ↓reduceDIte, List.mem_singleton] at ha
    rw [ha]; exact hreg ⟨d, hd⟩ hd'
  · rintro d ⟨hd, -⟩ d' ⟨hd', -⟩ hab
    simp only [hd, hd', ↓reduceDIte, List.cons.injEq, and_true] at hab
    exact congrArg Subtype.val (hpinj (Subtype.ext hab))

end Ladder

/-- For a regular uncountable cardinal `μ` there are antichains of `μ` connected triangle-free graphs
of size `μ`. -/
theorem exists_regular_antichain {μ : Cardinal.{u}} (hμ : μ.IsRegular) (hμ' : ℵ₀ < μ) (ι : Type u)
    (hι : #ι ≤ μ) : ∃ (V : ι → Type u) (G : ∀ i, SimpleGraph (V i)), (∀ i, #(V i) = μ) ∧
      (∀ i, (G i).Connected) ∧ (∀ i, TriangleFree (G i)) ∧ Antichain G := by
  have hreg := isRegularCardinalOrder_ord hμ
  have hM : #μ.ord.ToType = μ := mk_ord_toType μ
  have hM' : ℵ₀ < #μ.ord.ToType := hM.symm ▸ hμ'
  have : Infinite μ.ord.ToType := infinite_iff.2 hM'.le
  obtain ⟨S, hS, hSc, hS'⟩ := exists_disjoint_stationary hM'
  have hη : ∀ d : μ.ord.ToType, ∃ f : ℕ → μ.ord.ToType,
      CofOmega d → StrictMono f ∧ IsLUB (range f) d := fun d => by
    by_cases h : CofOmega d
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨fun _ => d, fun h' => absurd h' h⟩
  choose η hη using hη
  rw [← hM] at hι
  obtain ⟨e⟩ := hι
  exact ⟨fun i => LV (S (e i)), fun i => ladderGraph η (S (e i)), fun i => card_ladder.trans hM,
    fun i => ladder_connected, fun i => ladder_triangleFree, fun i j hij =>
      ladder_not_contained hM' hη (hS _) (hSc _) (hSc _) (hS' _ _ (e.injective.ne hij))⟩

/-! ### Pairs of graphs -/

section Pair

/-- The vertices of `pairGraph`. -/
inductive QV (A B : Type u) : Type u
  | a (x : A) : QV A B
  | al (x : A) (k : ℕ) (e : Bool) : QV A B
  | b (y : B) : QV A B
  | bl (y : B) (k : ℕ) : QV A B
  | m : QV A B

variable {A B A' B' : Type u}

/-- The edges of `pairGraph`. -/
inductive QE (G : SimpleGraph A) (H : SimpleGraph B) (a₀ : A) (b₀ : B) : QV A B → QV A B → Prop
  | aa (x x' : A) : G.Adj x x' → QE G H a₀ b₀ (.a x) (.a x')
  | bb (y y' : B) : H.Adj y y' → QE G H a₀ b₀ (.b y) (.b y')
  | al (x : A) (k : ℕ) (e : Bool) : QE G H a₀ b₀ (.a x) (.al x k e)
  | ll (x : A) (k : ℕ) : QE G H a₀ b₀ (.al x k false) (.al x k true)
  | bl (y : B) (k : ℕ) : QE G H a₀ b₀ (.b y) (.bl y k)
  | am : QE G H a₀ b₀ (.a a₀) .m
  | bm : QE G H a₀ b₀ (.b b₀) .m

/-- Join `G` and `H` by a path of length two, attach infinitely many triangles to each vertex of `G`
and infinitely many leaves to each vertex of `H`. -/
def pairGraph (G : SimpleGraph A) (H : SimpleGraph B) (a₀ : A) (b₀ : B) : SimpleGraph (QV A B) where
  Adj v w := QE G H a₀ b₀ v w ∨ QE G H a₀ b₀ w v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by
    have : ∀ v w, QE G H a₀ b₀ v w → v ≠ w := by
      rintro _ _ (⟨x, x', h⟩ | ⟨y, y', h⟩ | _ | _ | _ | _ | _) <;> intro e <;> cases e
      · exact G.loopless.irrefl _ h
      · exact H.loopless.irrefl _ h
    rcases h with h | h <;> exact this _ _ h rfl⟩

variable {G : SimpleGraph A} {H : SimpleGraph B} {a₀ : A} {b₀ : B}
  {G' : SimpleGraph A'} {H' : SimpleGraph B'} {a₀' : A'} {b₀' : B'}

theorem pair_aa {x x' : A} : (pairGraph G H a₀ b₀).Adj (.a x) (.a x') ↔ G.Adj x x' := by
  constructor
  · rintro (h | h) <;> cases h
    · assumption
    · exact SimpleGraph.Adj.symm ‹_›
  · exact fun h => Or.inl (.aa _ _ h)

theorem pair_bb {x x' : B} : (pairGraph G H a₀ b₀).Adj (.b x) (.b x') ↔ H.Adj x x' := by
  constructor
  · rintro (h | h) <;> cases h
    · assumption
    · exact SimpleGraph.Adj.symm ‹_›
  · exact fun h => Or.inl (.bb _ _ h)

theorem pair_ab {x : A} {y : B} : ¬ (pairGraph G H a₀ b₀).Adj (.a x) (.b y) := by
  rintro (h | h) <;> cases h

theorem pair_connected (hG : G.Connected) (hH : H.Connected) :
    (pairGraph G H a₀ b₀).Connected := by
  have ha : ∀ x, (pairGraph G H a₀ b₀).Reachable (.a x) .m := fun x => by
    have h1 : (pairGraph G H a₀ b₀).Reachable (.a x) (.a a₀) :=
      (hG.preconnected x a₀).map ⟨QV.a, fun h => pair_aa.2 h⟩
    exact h1.trans (SimpleGraph.Adj.reachable (Or.inl .am))
  have hb : ∀ x, (pairGraph G H a₀ b₀).Reachable (.b x) .m := fun x => by
    have h1 : (pairGraph G H a₀ b₀).Reachable (.b x) (.b b₀) :=
      (hH.preconnected x b₀).map ⟨QV.b, fun h => pair_bb.2 h⟩
    exact h1.trans (SimpleGraph.Adj.reachable (Or.inl .bm))
  have h : ∀ v, (pairGraph G H a₀ b₀).Reachable v .m := by
    rintro (x | ⟨x, k, e⟩ | y | ⟨y, k⟩ | _)
    · exact ha x
    · exact (SimpleGraph.Adj.reachable (Or.inr (.al x k e))).trans (ha x)
    · exact hb y
    · exact (SimpleGraph.Adj.reachable (Or.inr (.bl y k))).trans (hb y)
    · exact Reachable.refl _
  have : Nonempty (QV A B) := ⟨.m⟩
  exact ⟨fun v w => (h v).trans (h w).symm⟩

theorem pair_infinite {v : QV A B} (h : ((pairGraph G H a₀ b₀).neighborSet v).Infinite) :
    (∃ x, v = .a x) ∨ ∃ y, v = .b y := by
  rcases v with x | ⟨x, k, e⟩ | y | ⟨y, k⟩ | _
  · exact Or.inl ⟨x, rfl⟩
  · refine absurd ((toFinite {.a x, .al x k true, .al x k false}).subset ?_) h
    rintro w (h | h) <;> cases h <;> simp
  · exact Or.inr ⟨y, rfl⟩
  · refine absurd ((toFinite {.b y}).subset ?_) h
    rintro w (h | h) <;> cases h; simp
  · refine absurd ((toFinite {.a a₀, .b b₀}).subset ?_) h
    rintro w (h | h) <;> cases h <;> simp

/-- An embedding of `pairGraph` graphs gives embeddings of the parts. -/
theorem contained_of_pair (hG : G.Connected) (hH : H.Connected) (hH' : TriangleFree H')
    (hHG : ¬ H ⊑ G') (h : pairGraph G H a₀ b₀ ⊑ pairGraph G' H' a₀' b₀') : G ⊑ G' ∧ H ⊑ H' := by
  obtain ⟨f⟩ := h
  have hfa : ∀ x, (∃ x', f (.a x) = .a x') ∨ ∃ y, f (.a x) = .b y := fun x => pair_infinite
    (Copy.infinite_neighbors f ((infinite_range_of_injective (f := fun k : ℕ =>
      (.al x k true : QV A B)) fun a b h => by cases h; rfl).mono (by
        rintro _ ⟨k, rfl⟩; exact Or.inl (.al x k true))))
  have hfb : ∀ x, (∃ x', f (.b x) = .a x') ∨ ∃ y, f (.b x) = .b y := fun x => pair_infinite
    (Copy.infinite_neighbors f ((infinite_range_of_injective (f := fun k : ℕ =>
      (.bl x k : QV A B)) fun a b h => by cases h; rfl).mono (by
        rintro _ ⟨k, rfl⟩; exact Or.inl (.bl x k))))
  -- a connected graph of vertices of infinite degree stays on one side
  have key : ∀ {C : Type u} {L : SimpleGraph C} (_ : L.Connected) (g : Copy L (pairGraph G' H' a₀' b₀'))
      (_ : ∀ x, (∃ x', g x = .a x') ∨ ∃ y, g x = .b y),
      (∃ k : Copy L G', ∀ x, g x = .a (k x)) ∨ ∃ k : Copy L H', ∀ x, g x = .b (k x) := by
    intro C L hL g hg
    obtain ⟨c⟩ := hL.nonempty
    have hstep : ∀ u v, L.Walk u v → ((∃ x, g u = .a x) → ∃ x, g v = .a x) ∧
        ((∃ x, g u = .b x) → ∃ x, g v = .b x) := by
      intro u v p
      induction p with
      | nil => exact ⟨id, id⟩
      | @cons u v _ h _ ih =>
        have hadj := g.toHom.map_adj h
        change (pairGraph G' H' a₀' b₀').Adj (g u) (g v) at hadj
        refine ⟨fun ⟨x, hx⟩ => ih.1 ?_, fun ⟨x, hx⟩ => ih.2 ?_⟩
        · refine (hg v).resolve_right ?_
          rintro ⟨y, hy⟩
          rw [hx, hy] at hadj; exact pair_ab hadj
        · refine (hg v).resolve_left ?_
          rintro ⟨y, hy⟩
          rw [hx, hy] at hadj; exact pair_ab hadj.symm
    rcases hg c with h | h
    · have hall : ∀ x, ∃ x', g x = .a x' := fun x => by
        obtain ⟨p⟩ := hL.preconnected c x
        exact (hstep _ _ p).1 h
      choose k hk using hall
      refine Or.inl ⟨⟨⟨k, fun {u v} huv => ?_⟩, fun u v huv => g.injective ?_⟩, hk⟩
      · have := g.toHom.map_adj huv
        change (pairGraph G' H' a₀' b₀').Adj (g u) (g v) at this
        rw [hk, hk] at this
        exact pair_aa.1 this
      · change g u = g v
        rw [hk, hk]; exact congrArg QV.a huv
    · have hall : ∀ x, ∃ x', g x = .b x' := fun x => by
        obtain ⟨p⟩ := hL.preconnected c x
        exact (hstep _ _ p).2 h
      choose k hk using hall
      refine Or.inr ⟨⟨⟨k, fun {u v} huv => ?_⟩, fun u v huv => g.injective ?_⟩, hk⟩
      · have := g.toHom.map_adj huv
        change (pairGraph G' H' a₀' b₀').Adj (g u) (g v) at this
        rw [hk, hk] at this
        exact pair_bb.1 this
      · change g u = g v
        rw [hk, hk]; exact congrArg QV.b huv
  let ia : Copy G (pairGraph G H a₀ b₀) :=
    ⟨⟨QV.a, fun h => pair_aa.2 h⟩, fun a b h => by cases h; rfl⟩
  let ib : Copy H (pairGraph G H a₀ b₀) :=
    ⟨⟨QV.b, fun h => pair_bb.2 h⟩, fun a b h => by cases h; rfl⟩
  constructor
  · rcases key hG (f.comp ia) hfa with ⟨k, -⟩ | ⟨k, hk⟩
    · exact ⟨k⟩
    exfalso
    have h1 := f.toHom.map_adj (Or.inl (.al a₀ 0 false) : (pairGraph G H a₀ b₀).Adj _ _)
    have h2 := f.toHom.map_adj (Or.inl (.al a₀ 0 true) : (pairGraph G H a₀ b₀).Adj _ _)
    have h3 := f.toHom.map_adj (Or.inl (.ll a₀ 0) : (pairGraph G H a₀ b₀).Adj _ _)
    have h0 : f (.a a₀) = .b (k a₀) := hk a₀
    change (pairGraph G' H' a₀' b₀').Adj (f _) (f _) at h1 h2 h3
    rw [h0] at h1 h2
    generalize f (.al a₀ 0 false) = v at h1 h3
    generalize f (.al a₀ 0 true) = w at h2 h3
    generalize k a₀ = y at h1 h2
    have hnb : ∀ v, (pairGraph G' H' a₀' b₀').Adj (.b y) v → (∃ y', v = .b y' ∧ H'.Adj y y') ∨
        (∃ k, v = .bl y k) ∨ (v = .m ∧ y = b₀') := by
      rintro v (h | h) <;> cases h
      · exact Or.inl ⟨_, rfl, ‹_›⟩
      · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl ⟨_, rfl, SimpleGraph.Adj.symm ‹_›⟩
    rcases hnb v h1 with ⟨y₁, rfl, e1⟩ | ⟨k₁, rfl⟩ | ⟨rfl, e1⟩ <;>
      rcases hnb w h2 with ⟨y₂, rfl, e2⟩ | ⟨k₂, rfl⟩ | ⟨rfl, e2⟩
    · exact hH' _ _ _ e1 (pair_bb.1 h3) e2
    all_goals rcases h3 with h3 | h3 <;> cases h3
    · exact H'.loopless.irrefl _ e1
    · rw [e2] at e1; exact H'.loopless.irrefl _ e1
    · exact H'.loopless.irrefl _ e2
    · rw [e1] at e2; exact H'.loopless.irrefl _ e2
  · rcases key hH (f.comp ib) hfb with ⟨k, -⟩ | ⟨k, -⟩
    · exact absurd ⟨k⟩ hHG
    · exact ⟨k⟩

theorem card_pairGraph {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hA : #A ≤ κ) (hB : #B ≤ κ) :
    #(QV A B) ≤ κ := by
  let e : QV A B → Option (A ⊕ A × ULift.{u} (ℕ × Bool) ⊕ B ⊕ B × ULift.{u} ℕ)
    | .a x => some (.inl x)
    | .al x k e => some (.inr (.inl (x, ⟨(k, e)⟩)))
    | .b y => some (.inr (.inr (.inl y)))
    | .bl y k => some (.inr (.inr (.inr (y, ⟨k⟩))))
    | .m => none
  have he : Function.Injective e := by
    rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;> simp_all [e]
  refine (mk_le_of_injective he).trans ?_
  simp only [mk_option, mk_sum, mk_prod, lift_id]
  have h1 : #(ULift.{u} (ℕ × Bool)) ≤ κ := (mk_le_aleph0 (α := ULift.{u} (ℕ × Bool))).trans hκ
  have h2 : #(ULift.{u} ℕ) ≤ κ := (mk_le_aleph0 (α := ULift.{u} ℕ)).trans hκ
  exact add_le_of_le hκ (add_le_of_le hκ hA (add_le_of_le hκ (mul_le_of_le hκ hA h1)
    (add_le_of_le hκ hB (mul_le_of_le hκ hB h2)))) (one_lt_aleph0.le.trans hκ)

end Pair

/-- For every infinite cardinal `ν` there is an antichain of `ν` connected graphs of size at most
`ν`. -/
theorem exists_graph_antichain {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) :
    ∃ (V : ν.out → Type u) (G : ∀ i, SimpleGraph (V i)), (∀ i, #(V i) ≤ ν) ∧
      (∀ i, (G i).Connected) ∧ Antichain G := by
  rcases hν.eq_or_lt with rfl | hν'
  · obtain ⟨V, G, h1, h2, -, h3⟩ := exists_antichain le_rfl not_arrow_aleph0
    exact ⟨V, G, fun i => (h1 i).le, fun i => (h2 i).connected, h3⟩
  by_cases hr : ν.IsRegular
  · obtain ⟨V, G, h1, h2, -, h3⟩ := exists_regular_antichain hr hν' ν.out (mk_out ν).le
    exact ⟨V, G, fun i => (h1 i).le, h2, h3⟩
  have hsucc : ∀ μ < ν, ℵ₀ ≤ μ → succ μ < ν := fun μ hμ hμ' =>
    lt_of_le_of_ne (succ_le_of_lt hμ) fun e => hr (e ▸ isRegular_succ hμ')
  obtain ⟨I, hI, hIc⟩ := Order.exists_cof_eq (α := ν.ord.ToType)
  rw [Ordinal.cof_toType] at hIc
  have hIν : #I < ν := by
    rw [hIc]
    exact not_le.1 fun h => hr ⟨hν, h⟩
  have hm : max ℵ₀ #I < ν := max_lt hν' hIν
  let θ : Cardinal.{u} := succ (max ℵ₀ #I)
  have hθ : θ < ν := hsucc _ hm (le_max_left _ _)
  have hθ' : ℵ₀ ≤ θ := (le_max_left _ _).trans (le_succ _)
  obtain ⟨VE, E, hE1, hE2, -, hE3⟩ := exists_regular_antichain (isRegular_succ (le_max_left ℵ₀ #I))
    (lt_succ_of_le (le_max_left _ _)) I ((le_max_right _ _).trans (le_succ _))
  have hIic : ∀ i : ν.ord.ToType, #(Iic i) < ν := fun i => by
    rw [← Iio_insert]
    exact mk_insert_le.trans_lt (add_lt_of_lt hν (card_Iio_ord i) (one_lt_aleph0.trans hν'))
  have hμ : ∀ i : ν.ord.ToType, max θ #(Iic i) < ν := fun i => max_lt hθ (hIic i)
  choose VF F hF1 hF2 hF3 hF4 using fun i : ν.ord.ToType =>
    exists_regular_antichain (isRegular_succ (hθ'.trans (le_max_left θ #(Iic i))))
      (lt_succ_of_le (hθ'.trans (le_max_left _ _))) (Iic i) ((le_max_right _ _).trans (le_succ _))
  choose i hi hij using hI
  obtain ⟨e⟩ := Cardinal.eq.1 ((mk_out ν).trans (mk_ord_toType ν).symm)
  refine ⟨fun x => QV (VE ⟨i (e x), hi _⟩) (VF (i (e x)) ⟨e x, hij _⟩), fun x =>
    pairGraph (E _) (F _ _) (hE2 _).nonempty.some (hF2 _ _).nonempty.some, fun x => ?_, fun x =>
      pair_connected (hE2 _) (hF2 _ _), fun x y hxy h => ?_⟩
  · exact card_pairGraph hν ((hE1 _).trans_le hθ.le)
      ((hF1 _ _).trans_le (hsucc _ (hμ _) (hθ'.trans (le_max_left _ _))).le)
  · obtain ⟨h1, h2⟩ := contained_of_pair (hE2 _) (hF2 _ _) (hF3 _ _) (by
      rintro ⟨f⟩
      have h3 := mk_le_of_injective f.injective
      rw [hE1, hF1] at h3
      exact (lt_succ_of_le (le_max_left θ _)).not_ge h3) h
    have h3 : i (e x) = i (e y) := by
      by_contra hne
      exact hE3 _ _ (fun h => hne (congrArg Subtype.val h)) h1
    have h4 : ∀ k (hk : e x ≤ k) k' (hk' : e y ≤ k'), k = k' →
        F k ⟨e x, hk⟩ ⊑ F k' ⟨e y, hk'⟩ → e x = e y := by
      rintro k hk _ hk' rfl h5
      by_contra hne
      exact hF4 _ _ _ (fun h => hne (congrArg Subtype.val h)) h5
    exact hxy (e.injective (h4 _ _ _ _ h3 h2))

/-- The fact used for Theorem D: for every infinite cardinal `ν` there are a connected graph `J` of
size `ν` and a graph `Γ` such that any two copies of `J` in `Γ` meet and no set of fewer than `ν`
vertices meets all copies. -/
theorem exists_connected_host {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) :
    ∃ (V W : Type u) (J : SimpleGraph V) (Γ : SimpleGraph W), #V = ν ∧ J.Connected ∧
      (∀ f g : Copy J Γ, ∃ v w, f v = g w) ∧
        ∀ X : Set W, #X < ν → ∃ f : Copy J Γ, ∀ v, f v ∉ X := by
  obtain ⟨V, G, h1, h2, h3⟩ := exists_graph_antichain hν
  have : Infinite ν.out := infinite_iff.2 (by rwa [mk_out])
  let t : ∀ i, V i := fun i => (h2 i).nonempty.some
  obtain ⟨Γ, h4, h5⟩ := exists_host (K := ν.out) (t := t) h2 h3
  rw [mk_out] at h5
  refine ⟨_, _, joinGraph ν.out G t, Γ, card_join hν (mk_out ν) (mk_out ν).le h1, ?_, h4, h5⟩
  have hm : ∀ i, (joinGraph ν.out G t).Reachable (.m i) .r := fun i =>
    SimpleGraph.Adj.reachable (Or.inr (.rm i))
  have ht : ∀ i x, (joinGraph ν.out G t).Reachable (.t i x) .r := fun i x => by
    have h6 : (joinGraph ν.out G t).Reachable (.t i x) (.t i (t i)) :=
      ((h2 i).preconnected x (t i)).map ⟨JV.t i, fun h => Or.inl (.tt i _ _ h)⟩
    exact (h6.trans (SimpleGraph.Adj.reachable (Or.inr (.mt i)))).trans (hm i)
  have h : ∀ a, (joinGraph ν.out G t).Reachable a .r := by
    rintro (_ | i | ⟨i, x⟩ | ⟨i, x, k⟩)
    · exact Reachable.refl _
    · exact hm i
    · exact ht i x
    · exact (SimpleGraph.Adj.reachable (Or.inr (.tl i x k))).trans (ht i x)
  have : Nonempty (JV V ν.out) := ⟨.r⟩
  exact ⟨fun a b => (h a).trans (h b).symm⟩

end KrillTreeErdosPosa
