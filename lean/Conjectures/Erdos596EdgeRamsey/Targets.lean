import Conjectures.Erdos596EdgeRamsey.LastEdges
import Conjectures.Erdos596EdgeRamsey.Shift
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Order.PiLex

/-!
# Hosts that start from shifts, joins with cliques, and pairs of cliques

Section 6 of `results/erdos-596-edge-ramsey/last-edges.md` and the consequences stated at its
beginning.

* `forced_of_shift_pattern`: any order of `H` that, without the last forward edges, maps to a shift.
* `forced_join_shift`, `forced_join_cycle`, `forced_odd_wheel`: joins of a clique with a finite
  subgraph of a shift, with an odd cycle, and odd wheels.
* `forced_clique`, `clique_pair_not_exceptional`: clique targets.
* `join_shift_decides`: clique against a join target.
-/

namespace Erdos596EdgeRamsey

open SimpleGraph Cardinal Set

universe u v w

/-! ## The general statement for shifts -/

/-- A finite number of points of a linear order can be mapped to numbers in the same order. -/
lemma exists_nat_rank {ι L₀ : Type*} [Finite ι] [LinearOrder L₀] (p : ι → L₀) :
    ∃ (ρ : L₀ → ℕ) (h : ℕ), (∀ i j, p i < p j → ρ (p i) < ρ (p j)) ∧ ∀ i, ρ (p i) < h := by
  classical
  have := Fintype.ofFinite ι
  let ρ : L₀ → ℕ := fun l => (Finset.univ.filter fun i => p i < l).card
  refine ⟨ρ, Fintype.card ι + 1, fun i j h => Finset.card_lt_card ?_, fun i => ?_⟩
  · rw [Finset.ssubset_iff_of_subset fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.trans h]
    exact ⟨i, by simpa using h, by simp⟩
  · exact Nat.lt_succ_of_le (Finset.card_le_univ _)

/-- Homogeneous sets for arcs of a shift: for every palette there is a shift such that every
coloring of its arcs is constant on the arcs inside a finite set of any given size. -/
lemma exists_shift_homogeneous (t : ℕ) (ht : 1 ≤ t) (C : Type u) [Nonempty C] :
    ∃ (J : Type u) (_ : LinearOrder J) (_ : WellFoundedLT J),
      ∀ (c : Window t J → Window t J → C) (h : ℕ), ∃ (g : Fin h → J) (hg : StrictMono g) (d : C),
        ∀ x y : Window t (Fin h), ShiftArc x y → c (x.map g hg) (y.map g hg) = d := by
  classical
  obtain ⟨J, _, _, hJ⟩ := exists_homogeneous (t + 1) C
  refine ⟨J, inferInstance, inferInstance, fun c h => ?_⟩
  obtain ⟨g, d, hg, hd⟩ := hJ (fun z => if hz : StrictMono z then
    c ⟨fun i => z i.castSucc, hz.comp (Fin.strictMono_castSucc)⟩ ⟨fun i => z i.succ,
      hz.comp (Fin.strictMono_succ)⟩ else Classical.arbitrary C) h
  refine ⟨g, hg, d, fun x y hxy => ?_⟩
  obtain ⟨z, hz1, hz2⟩ := hxy.exists_tuple ht
  have h1 := hd z.1 z.2
  simp only [dite_eq_left (hg.comp z.2)] at h1
  rw [← h1]
  congr 1
  · exact Subtype.ext (funext fun i => congrArg g (hz1 i).symm)
  · exact Subtype.ext (funext fun i => congrArg g (hz2 i).symm)

/-- **Starting from shifts.** Let `t ≥ 2`, let the vertices of the finite graph `H` be ordered by
the injective function `ord`, and let `a` map them to increasing `t`-tuples in a linear order such
that every forward edge `pq` which is not the last one at `p` goes to an arc. Then for every
infinite palette there is a well-ordered graph that arrows `H` and has no `K₄`, and in which the
earlier neighbors of a vertex have no odd closed walk shorter than `2 t + 1`. -/
theorem forced_of_shift_pattern {W : Type v} [Finite W] (H : SimpleGraph W) {t : ℕ} (ht : 2 ≤ t)
    {L₀ : Type w} [LinearOrder L₀] (ord : W → ℕ) (hord : Function.Injective ord)
    (a : W → Window t L₀)
    (ha : ∀ p q, H.Adj p q → ord p < ord q → (∃ r, H.Adj p r ∧ ord q < ord r) →
      ShiftArc (a p) (a q)) (L : Type u) (hL : ℵ₀ ≤ #L) :
    ∃ (V : Type u) (_ : LinearOrder V) (_ : WellFoundedLT V) (G : SimpleGraph V),
      Arrows G H L ∧ G.CliqueFree 4 ∧
      ∀ (z : V) (x : {x | x < z ∧ G.Adj x z}) (p : (G.induce {x | x < z ∧ G.Adj x z}).Walk x x),
        Odd p.length → 2 * t + 1 ≤ p.length := by
  classical
  have hL0 : Nonempty L := mk_ne_zero_iff.1 (aleph0_pos.trans_le hL).ne'
  let I : Type u := Ini (Order.succ ((2 : Cardinal.{u}) ^ #L))
  have hIc : #I = Order.succ ((2 : Cardinal.{u}) ^ #L) := mk_ini _
  obtain ⟨J, _, _, hJ⟩ := exists_shift_homogeneous t (by omega) (I → I → L)
  have hT0 : Nonempty (Window t J) := by
    obtain ⟨g, hg, -⟩ := hJ (fun _ _ _ _ => Classical.arbitrary L) t
    exact ⟨⟨g, hg⟩⟩
  have hcore : ∀ c : Window t J → Window t J → I → I → L, LastEdgePattern ShiftArc H c := by
    intro c
    obtain ⟨ρ, h, hρ, hh⟩ := exists_nat_rank fun i : W × Fin t => (a i.1).1 i.2
    obtain ⟨g, hg, f, hf⟩ := hJ c (h + 1)
    let a' : W → Window t (Fin (h + 1)) := fun p =>
      ⟨fun i => ⟨ρ ((a p).1 i), (hh (p, i)).trans (Nat.lt_succ_self h)⟩, fun i j hij =>
        Fin.lt_def.2 (hρ (p, i) (p, j) ((a p).2 hij))⟩
    have ha' : ∀ p q, ShiftArc (a p) (a q) → ShiftArc (a' p) (a' q) := fun p q hpq =>
      ⟨fun i j hij => Fin.ext (congrArg ρ (hpq.1 i j hij)), fun i hi =>
        Fin.lt_def.2 (hρ (p, i) (q, i) (hpq.2 i hi))⟩
    -- the extra greatest coordinate gives every label a successor
    have hsucc : ∀ x : Window t (Fin (h + 1)), (∀ i, (x.1 i : ℕ) < h) →
        ∃ y : Window t (Fin (h + 1)), ShiftArc x y := by
      intro x hx
      refine ⟨⟨fun i => if hi : (i : ℕ) + 1 < t then x.1 ⟨i + 1, hi⟩ else Fin.last h,
        fun i j hij => ?_⟩, fun i j hij => ?_, fun i hi => ?_⟩
      · have hij' : (i : ℕ) < j := hij
        have hi : (i : ℕ) + 1 < t := by omega
        simp only [dite_eq_left hi]
        by_cases hj : (j : ℕ) + 1 < t
        · rw [dite_eq_left hj]
          exact x.2 (Fin.lt_def.2 (by simpa using hij'))
        · rw [dite_eq_right hj]
          exact Fin.lt_def.2 (hx _)
      · have hi : (i : ℕ) + 1 < t := by omega
        simp only [dite_eq_left hi]
        exact congrArg x.1 (Fin.ext hij)
      · simp only [dite_eq_right (show ¬ (i : ℕ) + 1 < t by omega)]
        exact Fin.lt_def.2 (hx _)
    refine ⟨ord, fun p => (a' p).map g hg, f, hord, fun p q r hpq hpr h1 h2 => ?_,
      fun p q _ _ => ?_⟩
    · have h3 := ha' p q (ha p q hpq h1 ⟨r, hpr, h2⟩)
      exact ⟨h3.map hg, hf _ _ h3⟩
    · obtain ⟨y, hy⟩ := hsucc (a' p) fun i => hh (p, i)
      exact ⟨y.map g hg, hy.map hg, hf _ _ hy⟩
  obtain ⟨V, E, π, τ, hπ, hτ, hc⟩ := last_edges_core (I := I) (erdosRado_pairs hL hIc)
    ShiftArc H hcore
  obtain ⟨_, _, hlt⟩ := exists_layer_order π
  have hE : ∀ x y, x < y → (fromRel E).Adj x y → E x y := fun x y h h' =>
    (((fromRel_adj _ _ _).1 h').2).resolve_right fun h'' => lt_asymm h (hlt _ _ (hπ _ _ h''))
  have hfree : (shiftGraph t J).CliqueFree (2 + 1) := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.1 hs
    have h1 := shift_odd_walk (Walk.cons hxy (Walk.cons hyz (Walk.cons hxz.symm Walk.nil)))
      ⟨1, rfl⟩
    simp only [Walk.length_cons, Walk.length_nil] at h1
    omega
  refine ⟨V, inferInstance, inferInstance, fromRel E,
    arrows_fromRel (fun x y h h' => lt_asymm (hπ _ _ h) (hπ _ _ h')) hc,
    cliqueFree_of_earlier hπ (fun x y z h1 h2 h3 => (hτ x y z h1 h2 h3).adj (by omega)) hfree,
    fun z x p hp => ?_⟩
  let φ : (fromRel E).induce {x | x < z ∧ (fromRel E).Adj x z} →g shiftGraph t J :=
    ⟨fun x => τ x.1 z, fun {x y} h => by
      have h1 : E x.1 z := hE _ _ x.2.1 x.2.2
      have h2 : E y.1 z := hE _ _ y.2.1 y.2.2
      have h3 : (fromRel E).Adj x.1 y.1 := h
      rcases ((fromRel_adj _ _ _).1 h3).2 with h | h
      · exact (hτ _ _ _ h h1 h2).adj (by omega)
      · exact ((hτ _ _ _ h h2 h1).adj (by omega)).symm⟩
  have h1 := shift_odd_walk (p.map φ) (by rwa [Walk.length_map])
  rwa [Walk.length_map] at h1

/-! ## Cones over finite shifts -/

/-- The cone over a finite shift of width `t ≥ 2` can be forced without `K₄`. -/
lemma forced_cone_shift {t : ℕ} (ht : 2 ≤ t) (n : ℕ) :
    ForcedWithoutClique.{u} (cone (shiftGraph t (Fin n))) 4 := by
  classical
  intro L hL
  obtain ⟨ord, h1, h2, h3⟩ := exists_rank (W := Window t (Fin n)) (fun x => toLex x.1)
    fun x y h => Subtype.ext h
  have hval : StrictMono (Fin.val : Fin n → ℕ) := fun _ _ h => h
  let a : Option (Window t (Fin n)) → Window t ℕ := fun o => o.elim
    ⟨fun i => i, fun _ _ h => h⟩ fun x => x.map Fin.val hval
  have harc : ∀ x y : Window t (Fin n), ShiftArc x y → ord x < ord y := fun x y h =>
    (h2 x y).2 ⟨⟨0, by omega⟩, fun j hj => absurd hj (Fin.not_lt.2 (Fin.le_def.2 (Nat.zero_le _))),
      h.lt_first _ rfl⟩
  obtain ⟨V, _, _, G, hG, hfree, -⟩ := forced_of_shift_pattern (cone (shiftGraph t (Fin n))) ht
    (fun o => o.elim (Nat.card (Window t (Fin n))) ord) (by
      rintro (_ | p) (_ | q) hpq
      · rfl
      · exact absurd hpq (h3 q).ne'
      · exact absurd hpq (h3 p).ne
      · exact congrArg some (h1 hpq)) a (by
      rintro (_ | p) (_ | q) hpq h4 ⟨r, -, h5⟩
      · exact absurd h4 (lt_irrefl _)
      · exact absurd h4 (h3 q).not_gt
      · rcases r with _ | r
        · exact absurd h5 (lt_irrefl _)
        · exact absurd h5 (h3 r).not_gt
      · have h6 : (shiftGraph t (Fin n)).Adj p q := hpq
        rcases ((fromRel_adj _ _ _).1 h6).2 with h7 | h7
        · exact h7.map hval
        · exact absurd h4 (harc _ _ h7).not_gt) L hL
  exact ⟨V, G, hfree, hG⟩

/-! ## Joins with cliques -/

/-- The join of `X` with the complete graph on `s` vertices. -/
def joinClique {W : Type v} (X : SimpleGraph W) (s : ℕ) : SimpleGraph (W ⊕ Fin s) where
  Adj
    | .inl x, .inl y => X.Adj x y
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr i, .inr j => i ≠ j
  symm := by
    constructor
    rintro (x | i) (y | j) h
    · exact X.symm.symm _ _ h
    · trivial
    · trivial
    · exact Ne.symm h
  loopless := by
    constructor
    rintro (x | i) h
    · exact X.loopless.irrefl _ h
    · exact h rfl

lemma joinClique_mono {W W' : Type*} {X : SimpleGraph W} {Y : SimpleGraph W'} (h : X ⊑ Y) (s : ℕ) :
    joinClique X s ⊑ joinClique Y s := by
  obtain ⟨f⟩ := h
  refine ⟨⟨⟨Sum.map f id, ?_⟩, Sum.map_injective.2 ⟨f.injective, Function.injective_id⟩⟩⟩
  rintro (x | i) (y | j) h
  · exact f.toHom.map_adj h
  · trivial
  · trivial
  · exact h

lemma joinClique_succ_contained {W : Type*} (X : SimpleGraph W) (s : ℕ) :
    joinClique X (s + 1) ⊑ cone (joinClique X s) := by
  let f : W ⊕ Fin (s + 1) → Option (W ⊕ Fin s) := fun o => o.elim (fun x => some (.inl x))
    fun i : Fin (s + 1) => if h : (i : ℕ) < s then some (.inr ⟨i, h⟩) else none
  have hf : ∀ a b, (joinClique X (s + 1)).Adj a b → (cone (joinClique X s)).Adj (f a) (f b) := by
    rintro (x | i) (y | j) h
    · exact h
    · by_cases hj : (j : ℕ) < s
      · simp only [f, Sum.elim_inl, Sum.elim_inr, dite_eq_left hj]; trivial
      · simp only [f, Sum.elim_inl, Sum.elim_inr, dite_eq_right hj]; trivial
    · by_cases hi : (i : ℕ) < s
      · simp only [f, Sum.elim_inl, Sum.elim_inr, dite_eq_left hi]; trivial
      · simp only [f, Sum.elim_inl, Sum.elim_inr, dite_eq_right hi]; trivial
    · have hne : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
      by_cases hi : (i : ℕ) < s <;> by_cases hj : (j : ℕ) < s
      · simp only [f, Sum.elim_inr, dite_eq_left hi, dite_eq_left hj]
        exact fun h' => hne (congrArg (Fin.val : Fin s → ℕ) h')
      · simp only [f, Sum.elim_inr, dite_eq_left hi, dite_eq_right hj]; trivial
      · simp only [f, Sum.elim_inr, dite_eq_right hi, dite_eq_left hj]; trivial
      · omega
  refine ⟨⟨⟨f, fun {a b} h => hf a b h⟩, fun a b h => ?_⟩⟩
  rcases a with x | i <;> rcases b with y | j
  · simpa [f] using h
  · by_cases hj : (j : ℕ) < s
    · simp [f, hj] at h
    · simp [f, hj] at h
  · by_cases hi : (i : ℕ) < s
    · simp [f, hi] at h
    · simp [f, hi] at h
  · by_contra hne
    have h1 := hf _ _ (show (joinClique X (s + 1)).Adj (.inr i) (.inr j) from
      fun h' => hne (congrArg Sum.inr h'))
    rw [show f (.inr i) = f (.inr j) from h] at h1
    exact h1.ne rfl

/-- The join of a graph with an edge and `K_s` contains `K_{s+2}`. -/
lemma clique_contained_join {W : Type*} {X : SimpleGraph W} {x y : W} (h : X.Adj x y) (s : ℕ) :
    (⊤ : SimpleGraph (Fin (s + 2))) ⊑ joinClique X s := by
  let f : Fin (s + 2) → W ⊕ Fin s := fun i => if hi : (i : ℕ) < s then .inr ⟨i, hi⟩
    else if (i : ℕ) = s then .inl x else .inl y
  have hf : ∀ i j, i ≠ j → (joinClique X s).Adj (f i) (f j) := by
    intro i j hij
    have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    have h1 := i.2
    have h2 := j.2
    by_cases hi : (i : ℕ) < s <;> by_cases hj : (j : ℕ) < s
    · simp only [f, dite_eq_left hi, dite_eq_left hj]
      exact fun h' => hne (congrArg (Fin.val : Fin s → ℕ) h')
    · simp only [f, dite_eq_left hi, dite_eq_right hj]; split_ifs <;> trivial
    · simp only [f, dite_eq_right hi, dite_eq_left hj]; split_ifs <;> trivial
    · simp only [f, dite_eq_right hi, dite_eq_right hj]
      split_ifs with h3 h4 h4
      · omega
      · exact h
      · exact h.symm
      · omega
  refine ⟨⟨⟨f, fun {i j} h => hf i j h⟩, fun i j h' => ?_⟩⟩
  by_contra hne
  have h1 := hf i j hne
  rw [show f i = f j from h'] at h1
  exact h1.ne rfl

/-- A graph that contains a triangle is not bipartite. -/
lemma not_colorable_two {W : Type*} {X : SimpleGraph W} {n : ℕ}
    (h : (⊤ : SimpleGraph (Fin (n + 3))) ⊑ X) : ¬ X.Colorable 2 := by
  rintro hc
  obtain ⟨f⟩ := h
  have h1 := hc.of_hom f.toHom
  have h2 := h1.card_le_of_pairwise_adj (fun i : Fin (n + 3) => i) fun i j h => h
  simp at h2

lemma shift_has_arc {t n : ℕ} (ht : 1 ≤ t) (hn : t + 1 ≤ n) :
    ∃ x y, (shiftGraph t (Fin n)).Adj x y := by
  refine ⟨⟨fun i => ⟨i, by omega⟩, fun _ _ h => h⟩, ⟨fun i => ⟨i + 1, by omega⟩, fun i j h =>
    Fin.lt_def.2 (Nat.succ_lt_succ h)⟩, ShiftArc.adj ht ⟨fun i j h => Fin.ext h, fun i _ =>
      Fin.lt_def.2 (Nat.lt_succ_self _)⟩⟩

lemma forced_join_finite_shift {t : ℕ} (ht : 2 ≤ t) {n : ℕ} (hn : t + 1 ≤ n) (s : ℕ) :
    ForcedWithoutClique.{u} (joinClique (shiftGraph t (Fin n)) (s + 1)) (s + 4) := by
  induction s with
  | zero =>
    refine (forced_cone_shift ht n).mono ((joinClique_succ_contained _ 0).trans ?_) le_rfl
    refine ⟨⟨⟨Option.map (Sum.elim id Fin.elim0), ?_⟩, Option.map_injective ?_⟩⟩
    · rintro (_ | (x | i)) (_ | (y | j)) h
      · exact h
      · trivial
      · exact j.elim0
      · trivial
      · exact h
      · exact j.elim0
      all_goals exact i.elim0
    · rintro (x | i) (y | j) h
      · exact congrArg Sum.inl h
      · exact j.elim0
      · exact i.elim0
      · exact i.elim0
  | succ s ih =>
    obtain ⟨x, y, hxy⟩ := shift_has_arc (by omega : 1 ≤ t) hn
    exact (forced_cone (r := s + 3) (not_colorable_two (clique_contained_join hxy (s + 1))) ih).mono
      (joinClique_succ_contained _ _) le_rfl

/-- **Joins with finite subgraphs of shifts.** Let `X` be a finite graph contained in a shift of
width `t ≥ 2`, and let `s ≥ 1`. For every infinite palette there is a graph without `K_{s+3}` that
arrows the join of `X` and `K_s`. -/
theorem forced_join_shift {W : Type v} [Finite W] {X : SimpleGraph W} {t : ℕ} (ht : 2 ≤ t)
    {L₀ : Type w} [LinearOrder L₀] (hX : X ⊑ shiftGraph t L₀) {s : ℕ} (hs : 1 ≤ s) :
    ForcedWithoutClique.{u} (joinClique X s) (s + 3) := by
  obtain ⟨f⟩ := hX
  obtain ⟨ρ, h, hρ, hh⟩ := exists_nat_rank fun i : W × Fin t => (f i.1).1 i.2
  let n := max h (t + 1)
  let F : W → Window t (Fin n) := fun p =>
    ⟨fun i => ⟨ρ ((f p).1 i), (hh (p, i)).trans_le (le_max_left _ _)⟩, fun i j hij =>
      Fin.lt_def.2 (hρ (p, i) (p, j) ((f p).2 hij))⟩
  have hF : ∀ p q, ShiftArc (f p) (f q) → ShiftArc (F p) (F q) := fun p q hpq =>
    ⟨fun i j hij => Fin.ext (congrArg ρ (hpq.1 i j hij)), fun i hi =>
      Fin.lt_def.2 (hρ (p, i) (q, i) (hpq.2 i hi))⟩
  have hinj : Function.Injective F := by
    intro p q hpq
    refine f.injective (Subtype.ext (funext fun i => ?_))
    have h1 : ρ ((f p).1 i) = ρ ((f q).1 i) :=
      congrArg Fin.val (congrFun (congrArg Subtype.val hpq) i)
    rcases lt_trichotomy ((f p).1 i) ((f q).1 i) with h2 | h2 | h2
    · exact absurd h1 (hρ (p, i) (q, i) h2).ne
    · exact h2
    · exact absurd h1 (hρ (q, i) (p, i) h2).ne'
  have h1 : X ⊑ shiftGraph t (Fin n) := by
    refine ⟨⟨⟨F, fun {p q} h => ?_⟩, hinj⟩⟩
    rcases ((fromRel_adj _ _ _).1 (f.toHom.map_adj h)).2 with h | h
    · exact (hF _ _ h).adj (by omega)
    · exact ((hF _ _ h).adj (by omega)).symm
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact (forced_join_finite_shift ht (le_max_right _ _) s).mono (joinClique_mono h1 _) le_rfl

/-- **Joins with odd cycles.** For `s ≥ 1` and `t ≥ 2` the join of `K_s` and `C_{2t+1}` can be
forced for every infinite palette without `K_{s+3}`. -/
theorem forced_join_cycle {s t : ℕ} (hs : 1 ≤ s) (ht : 2 ≤ t) :
    ForcedWithoutClique.{u} (joinClique (cycleGraph (2 * t + 1)) s) (s + 3) :=
  forced_join_shift ht (cycle_contained_shift ht) hs

/-- The wheel with a rim of `n` vertices. -/
abbrev wheel (n : ℕ) : SimpleGraph (Fin n ⊕ Fin 1) := joinClique (cycleGraph n) 1

/-- Every odd wheel with a rim of at least five vertices can be forced without `K₄`. -/
theorem forced_odd_wheel {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    ForcedWithoutClique.{u} (wheel n) 4 := by
  obtain ⟨t, rfl⟩ := hodd
  exact forced_join_cycle le_rfl (by omega)

/-- The chromatic numbers of these targets are unbounded: for all `t ≥ 2`, `s ≥ 1` and `q` there is
a finite shift of width `t` whose join with `K_s` is not `q`-colorable and can be forced for every
infinite palette without `K_{s+3}`. -/
theorem forced_join_large_chromatic {t s : ℕ} (ht : 2 ≤ t) (hs : 1 ≤ s) (q : ℕ) :
    ∃ n, ¬ (joinClique (shiftGraph t (Fin n)) s).Colorable q ∧
      ForcedWithoutClique.{u} (joinClique (shiftGraph t (Fin n)) s) (s + 3) := by
  obtain ⟨n, hn⟩ := exists_shift_not_colorable (by omega : 1 ≤ t) q
  refine ⟨n, fun h => hn ?_, forced_join_shift ht (IsContained.refl _) hs⟩
  exact h.of_hom ⟨Sum.inl, fun {_ _} h => h⟩

/-! ## Pairs of cliques -/

/-- For every `r ≥ 2` the clique `K_r` can be forced for every infinite palette without
`K_{r+1}`. -/
theorem forced_clique {r : ℕ} (hr : 2 ≤ r) :
    ForcedWithoutClique.{u} (⊤ : SimpleGraph (Fin r)) (r + 1) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · intro L hL
    have hL0 : Nonempty L := mk_ne_zero_iff.1 (aleph0_pos.trans_le hL).ne'
    refine ⟨ULift (Fin 2), ⊤, ?_, arrows_of_pair fun c hc => ?_⟩
    · exact cliqueFree_of_card_lt (by simp)
    · refine ⟨⟨⟨ULift.up, fun {x y} h h' => h (congrArg ULift.down h')⟩, ULift.up_injective⟩,
        c (ULift.up 0) (ULift.up 1), fun x y h => ?_⟩
      have h1 : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
        have : x ≠ y := h
        revert x y
        decide
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact hc _ _
  · obtain ⟨x, y, hxy⟩ := shift_has_arc (t := 2) (n := 3) (by omega) le_rfl
    exact (forced_join_shift (L₀ := Fin 3) le_rfl (IsContained.refl _) hs).mono
      (clique_contained_join hxy s) le_rfl

lemma clique_mono {m r : ℕ} (h : m ≤ r) :
    (⊤ : SimpleGraph (Fin m)) ⊑ (⊤ : SimpleGraph (Fin r)) :=
  isContained_top_iff.2 ⟨Fin.castLEEmb h⟩

/-- If the forbidden clique is contained in the target, then no host works, not even for a palette
with one color. -/
lemma no_host_of_clique_contained {V W L : Type*} [Nonempty L] {G : SimpleGraph V}
    {H : SimpleGraph W} {m : ℕ} (h : (⊤ : SimpleGraph (Fin m)) ⊑ H) (hG : G.CliqueFree m) :
    ¬ Arrows G H L := fun h' =>
  cliqueFree_iff_free_top_fin.1 hG (h.trans h'.contained)

/-- **Clique against clique.** For `r ≥ 2` and a forbidden clique `K_m`: if `m ≤ r` there is no
host even for one color, and if `m ≥ r + 1` there is a host for every infinite palette. -/
theorem clique_pair_decided {m r : ℕ} (hr : 2 ≤ r) :
    (m ≤ r → ∀ (V : Type u) (G : SimpleGraph V), G.CliqueFree m →
      ¬ Arrows G (⊤ : SimpleGraph (Fin r)) (Fin 1)) ∧
    (r + 1 ≤ m → ForcedWithoutClique.{u} (⊤ : SimpleGraph (Fin r)) m) :=
  ⟨fun h _ _ hG => no_host_of_clique_contained (clique_mono h) hG,
    fun h => (forced_clique hr).mono (IsContained.refl _) h⟩

lemma ForcedWithoutClique.countable {W : Type v} {H : SimpleGraph W} {m : ℕ}
    (h : ForcedWithoutClique.{u} H m) :
    CountableConclusion.{u} (⊤ : SimpleGraph (Fin m)) H := by
  obtain ⟨V, G, h1, h2⟩ := h (ULift ℕ) (by simp)
  exact ⟨V, G, cliqueFree_iff_free_top_fin.1 h1, h2.of_embedding Equiv.ulift.symm.toEmbedding⟩

/-- **No pair of finite cliques with a target of at least two vertices is exceptional.** -/
theorem clique_pair_not_exceptional (m : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    ¬ Exceptional.{u} (⊤ : SimpleGraph (Fin m)) (⊤ : SimpleGraph (Fin r)) := by
  rintro ⟨h1, h2⟩
  rcases Nat.lt_or_ge r m with h | h
  · exact h2 ((clique_pair_decided hr).2 h).countable
  · obtain ⟨V, G, hG, harr⟩ := h1 1 le_rfl
    exact (clique_pair_decided hr).1 h V G (cliqueFree_iff_free_top_fin.2 hG) harr

/-- **Clique against a join target.** Let `X` be a finite graph with an edge, contained in a shift
of width at least two, and let `s ≥ 1`. If the forbidden clique has at most `s + 2` vertices, there
is no host for one color. If it is larger, there is a host for every infinite palette. -/
theorem join_shift_decides {W : Type v} [Finite W] {X : SimpleGraph W} {t : ℕ} (ht : 2 ≤ t)
    {L₀ : Type w} [LinearOrder L₀] (hX : X ⊑ shiftGraph t L₀) (hne : ∃ x y, X.Adj x y) {s m : ℕ}
    (hs : 1 ≤ s) :
    (m ≤ s + 2 → ∀ (V : Type u) (G : SimpleGraph V), G.CliqueFree m →
      ¬ Arrows G (joinClique X s) (Fin 1)) ∧
    (s + 3 ≤ m → ForcedWithoutClique.{u} (joinClique X s) m) := by
  obtain ⟨x, y, hxy⟩ := hne
  exact ⟨fun h _ _ hG => no_host_of_clique_contained
      ((clique_mono h).trans (clique_contained_join hxy s)) hG,
    fun h => (forced_join_shift ht hX hs).mono (IsContained.refl _) h⟩

end Erdos596EdgeRamsey
