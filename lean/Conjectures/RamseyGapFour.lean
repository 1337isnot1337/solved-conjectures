import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith

/-!
# Erdős–Sós, problem 544(i), the uniform gap of four

The four-cycle replacement is from the repository's written proof. In the
absence of a four-cycle we apply the separated-neighborhood construction
of Open Math Agents, part i, R2.H2, to just three neighbors of the center.
All vertices other than these four are kept.
-/

namespace RamseyGapFour
open SimpleGraph

variable {V : Type}

/-- The two old four-vertex pieces have labels 0 to 3. In the square the
shores are {0,1}, {2,3}. In the star the center is 0. -/
private abbrev old (sq : Bool) (i j : Fin 4) : Prop :=
  if sq then i.val / 2 ≠ j.val / 2 else (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)

/-- The Wagner graph or the two shores L and R, respectively. -/
private abbrev edge (sq : Bool) (i j : Fin 8) : Prop :=
  if sq then (i.val + 1) % 8 = j.val ∨ (j.val + 1) % 8 = i.val ∨ (i.val + 4) % 8 = j.val
  else i.val / 4 ≠ j.val / 4 ∧ (i.val % 4 ≠ j.val % 4 ∨ i.val % 4 = 0)

/-- T is the set of old neighbors of an outside vertex. -/
private abbrev touch (sq : Bool) (T : Finset (Fin 4)) (i : Fin 8) : Prop :=
  if sq then
    ![0,1,2,1,2,3,0,3] i ∈ T ∧ (i = 0 → 1 ∉ T) ∧ (i = 4 → 3 ∉ T)
  else (i.val % 4 ≠ 0 ∧ (⟨i.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) ∈ T)

private abbrev valid (sq : Bool) (T : Finset (Fin 4)) : Prop :=
  (∀ i ∈ T, ∀ j ∈ T, ¬old sq i j) ∧ (sq = true ∨ T.card ≤ 1)

private instance (b : Bool) (i j : Fin 8) : Decidable (edge b i j) := by
  unfold edge
  split <;> infer_instance

private instance (b : Bool) (i j : Fin 4) : Decidable (old b i j) := by
  unfold old
  split <;> infer_instance

private instance (b : Bool) (T : Finset (Fin 4)) (i : Fin 8) : Decidable (touch b T i) := by
  unfold touch
  split <;> infer_instance

private instance (b : Bool) (T : Finset (Fin 4)) : Decidable (valid b T) := by
  unfold valid
  infer_instance

private theorem edge_symm : ∀ b i j, edge b i j → edge b j i := by decide +kernel
private theorem edge_irrefl : ∀ b i, ¬ edge b i i := by decide +kernel
private theorem edge_tri : ∀ b i j k, edge b i j → edge b j k → ¬edge b k i := by
  decide +kernel
private theorem one_outside : ∀ b T, valid b T →
    ∀ i j, touch b T i → touch b T j → ¬edge b i j := by decide +kernel
private theorem two_outside : ∀ b S T, valid b S → valid b T →
    (∀ j ∈ S, j ∉ T) → ∀ i, touch b S i → ¬touch b T i := by decide +kernel

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 2000000 in
private theorem restore : ∀ b (I : Finset (Fin 8)),
    (∀ i ∈ I, ∀ j ∈ I, ¬edge b i j) →
    ∃ J : Finset (Fin 4), I.card ≤ J.card + 1 ∧
      (∀ i ∈ J, ∀ j ∈ J, ¬old b i j) ∧
      ∀ T, valid b T → (∀ i ∈ I, ¬touch b T i) → ∀ j ∈ J, j ∉ T := by
  decide +kernel


def TriangleFree (G : SimpleGraph V) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj y z → ¬G.Adj z x

def Independent (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ¬G.Adj x y

variable {G : SimpleGraph V} {k : ℕ} {sq : Bool}

private noncomputable def hit (G : SimpleGraph V) (f : Fin 4 → V) (x : V) :
    Finset (Fin 4) := by
  classical
  exact Finset.univ.filter fun i => G.Adj (f i) x

private lemma mem_hit {f : Fin 4 → V} {x : V} {i : Fin 4} :
    i ∈ hit G f x ↔ G.Adj (f i) x := by
  classical
  simp [hit]

private structure Piece (G : SimpleGraph V) (sq : Bool) where
  f : Fin 4 → V
  inj : Function.Injective f
  table : ∀ i j, G.Adj (f i) (f j) ↔ old sq i j
  ok : ∀ x, x ∉ Set.range f → valid sq (hit G f x)

private abbrev Out (P : Piece G sq) := {x : V // x ∉ Set.range P.f}

private def meet (P : Piece G sq) : Out P ⊕ Fin 8 → Out P ⊕ Fin 8 → Prop
  | .inl x, .inl y => G.Adj x.val y.val
  | .inl x, .inr i => touch sq (hit G P.f x.val) i
  | .inr i, .inl x => touch sq (hit G P.f x.val) i
  | .inr i, .inr j => edge sq i j

private def swap (P : Piece G sq) : SimpleGraph (Out P ⊕ Fin 8) where
  Adj := meet P
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact edge_symm _ _ _ h⟩
  loopless := ⟨fun x h => by
    cases x
    · exact G.irrefl h
    · exact edge_irrefl _ _ h⟩

private lemma swap_free (hG : TriangleFree G) (P : Piece G sq) : TriangleFree (swap P) := by
  have one (x : Out P) (i j : Fin 8) := one_outside sq _ (P.ok x x.property) i j
  have two (x y : Out P) (e : G.Adj x.val y.val) (i : Fin 8) :=
    two_outside sq _ _ (P.ok x x.property) (P.ok y y.property)
      (fun j hx hy => hG _ _ _ (mem_hit.mp hx) e (mem_hit.mp hy).symm) i
  intro a b c ab bc ca
  rcases a with x|i <;> rcases b with y|j <;> rcases c with z|l
  · exact hG _ _ _ ab bc ca
  · exact two x y ab l ca bc
  · exact two z x ca j bc ab
  · exact one x j l ab ca bc
  · exact two y z bc i ab ca
  · exact one y l i bc ab ca
  · exact one z i j ca bc ab
  · exact edge_tri sq i j l ab bc ca

private lemma project (P : Piece G sq) (s : Finset (Out P ⊕ Fin 8))
    (hs : Independent (swap P) s) :
    ∃ t : Finset V, Independent G t ∧ s.card ≤ t.card + 1 := by
  classical
  have hi : ∀ i ∈ s.toRight, ∀ j ∈ s.toRight, ¬edge sq i j :=
    fun i h j k => hs _ (Finset.mem_toRight.mp h) _ (Finset.mem_toRight.mp k)
  obtain ⟨J,hcard,hj,avoid⟩ := restore sq s.toRight hi
  let A := s.toLeft.image (fun x => x.val)
  let B := J.image P.f
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v ha hb
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i, -, eq⟩ := Finset.mem_image.mp hb
    exact x.property ⟨i,eq⟩
  have cross (x : Out P) (hx : x ∈ s.toLeft) (i : Fin 4) (h : i ∈ J) : ¬ G.Adj (P.f i) x.val :=
    fun e => avoid _ (P.ok x x.property)
      (fun j hj => hs _ (Finset.mem_toLeft.mp hx) _ (Finset.mem_toRight.mp hj))
      i h (mem_hit.mpr e)
  refine ⟨A ∪ B, ?_, ?_⟩
  · intro x hx y hy
    simp only [A, B, Finset.mem_union, Finset.mem_image] at hx hy
    rcases hx with ⟨u, hu, rfl⟩ | ⟨i, h, rfl⟩ <;>
      rcases hy with ⟨v, hv, rfl⟩ | ⟨j, g, rfl⟩
    · exact hs _ (Finset.mem_toLeft.mp hu) _ (Finset.mem_toLeft.mp hv)
    · exact fun e => cross u hu j g e.symm
    · exact cross v hv i h
    · exact fun e => hj i h j g ((P.table i j).mp e)
  · rw [Finset.card_union_of_disjoint dis]
    have ha : A.card = s.toLeft.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hb : B.card = J.card := Finset.card_image_of_injective _ P.inj
    rw [ha,hb,← Finset.card_toLeft_add_card_toRight (u := s)]
    omega

private lemma hit_free (h : TriangleFree G) (f : Fin 4 → V)
    (tab : ∀ i j, G.Adj (f i) (f j) ↔ old sq i j) (x : V) :
    ∀ i ∈ hit G f x, ∀ j ∈ hit G f x, ¬old sq i j := by
  intro i hi j hj e
  exact h _ _ _ ((tab i j).mpr e) (mem_hit.mp hj) (mem_hit.mp hi).symm

private def Square (G : SimpleGraph V) :=
  ∃ a b c d, a ≠ b ∧ c ≠ d ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d

def HasStar (G : SimpleGraph V) :=
  ∃ v a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c

private lemma get_piece (h : TriangleFree G) (star : HasStar G) :
    ∃ sq, Nonempty (Piece G sq) := by
  by_cases ex : Square G
  · obtain ⟨a,b,c,d,ab,cd,ac,ad,bc,bd⟩ := ex
    have nab := h _ _ _ bc ac.symm
    have nba := h _ _ _ ac bc.symm
    have ncd := h _ _ _ ad.symm ac
    have ndc := h _ _ _ ac.symm ad
    let f : Fin 4 → V := ![a,b,c,d]
    have inj : Function.Injective f := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [f, ab, ab.symm, cd, cd.symm, ac.ne, ac.ne.symm, ad.ne, ad.ne.symm,
          bc.ne, bc.ne.symm, bd.ne, bd.ne.symm]
    have tab : ∀ i j, G.Adj (f i) (f j) ↔ old true i j := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [f, old, ac, ad, bc, bd, ac.symm, ad.symm, bc.symm, bd.symm, nab, nba, ncd, ndc]
    exact ⟨true, ⟨f, inj, tab, fun x _ => ⟨hit_free h f tab x, .inl rfl⟩⟩⟩
  · obtain ⟨v,a,b,c,ab,ac,bc,va,vb,vc⟩ := star
    have nab := h _ _ _ vb.symm va
    have nba := h _ _ _ va.symm vb
    have nac := h _ _ _ vc.symm va
    have nca := h _ _ _ va.symm vc
    have nbc := h _ _ _ vc.symm vb
    have ncb := h _ _ _ vb.symm vc
    let f : Fin 4 → V := ![v,a,b,c]
    have inj : Function.Injective f := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [f, ab, ab.symm, ac, ac.symm, bc, bc.symm, va.ne, va.ne.symm,
          vb.ne, vb.ne.symm, vc.ne, vc.ne.symm]
    have tab : ∀ i j, G.Adj (f i) (f j) ↔ old false i j := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [f, old, va, vb, vc, va.symm, vb.symm, vc.symm, nab, nba, nac, nca, nbc, ncb]
    refine ⟨false, ⟨f, inj, tab, ?_⟩⟩
    intro x hx
    have hf := hit_free h f tab x
    refine ⟨hf, .inr (Finset.card_le_one.mpr ?_)⟩
    intro i hi j hj
    by_contra ne
    have i0 : i ≠ 0 := fun e => hf i hi j hj (.inl ⟨e, fun ej => ne (e.trans ej.symm)⟩)
    have j0 : j ≠ 0 := fun e => hf i hi j hj (.inr ⟨e, i0⟩)
    exact ex ⟨f 0,x,f i,f j,fun e => hx ⟨_,e⟩,inj.ne ne,
      (tab 0 i).mpr (.inl ⟨rfl,i0⟩), (tab 0 j).mpr (.inl ⟨rfl,j0⟩),
      (mem_hit.mp hi).symm, (mem_hit.mp hj).symm⟩

/-- The graph operation, on arbitrary finite vertex types. -/
theorem four_more [Fintype V] (h : TriangleFree G) (star : HasStar G) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      Fintype.card W = Fintype.card V + 4 ∧ TriangleFree H ∧
        ∀ s, Independent H s → ∃ t : Finset V, Independent G t ∧ s.card ≤ t.card + 1 := by
  classical
  obtain ⟨sq, ⟨P⟩⟩ := get_piece h star
  refine ⟨Out P ⊕ Fin 8, inferInstance, swap P, ?_, swap_free h P, project P⟩
  have hc := Fintype.card_le_of_injective P.f P.inj
  rw [Fintype.card_fin] at hc
  have hr : Fintype.card (Set.range P.f) = 4 := by
    let e := Equiv.ofInjective P.f P.inj
    rw [← Fintype.card_congr e, Fintype.card_fin]
  rw [Fintype.card_sum, Fintype.card_fin]
  have ho : Fintype.card (Out P) = Fintype.card V - 4 := by
    unfold Out
    rw [Fintype.card_subtype_compl]
    exact congrArg (Fintype.card V - ·) hr
  omega


private noncomputable def nbr (G : SimpleGraph V) (U : Finset V) (v : V) : Finset V := by
  classical
  exact U.filter fun u => G.Adj v u

private lemma mem_nbr {U : Finset V} {u v : V} :
    u ∈ nbr G U v ↔ u ∈ U ∧ G.Adj v u := by
  classical
  simp [nbr]

/-- A greedy packing argument. Delete D, keep the independent subset B
and recurse. No vertex of B sees an undeleted vertex. -/
private theorem pack (G : SimpleGraph V) [DecidableEq V] (l r : ℕ)
    (step : ∀ U : Finset V, U.Nonempty →
      ∃ D B : Finset V, D ⊆ U ∧ D.Nonempty ∧ B ⊆ D ∧ Independent G B ∧
        (∀ x ∈ B, ∀ y ∈ U, G.Adj x y → y ∈ D) ∧ l * D.card ≤ r * B.card)
    (U : Finset V) : ∃ A ⊆ U, Independent G A ∧ l * U.card ≤ r * A.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases non : U.Nonempty
    · obtain ⟨D, B, du, dn, bd, ind, see, cost⟩ := step U non
      have ss : U \ D ⊂ U := by
        obtain ⟨x, hx⟩ := dn
        exact ⟨Finset.sdiff_subset, fun s => (Finset.mem_sdiff.mp (s (du hx))).2 hx⟩
      obtain ⟨A, ha, hi, hc⟩ := ih _ ss
      have dis : Disjoint A B :=
        Finset.disjoint_left.mpr fun _ x y => (Finset.mem_sdiff.mp (ha x)).2 (bd y)
      refine ⟨A ∪ B, Finset.union_subset (ha.trans ss.1) (bd.trans du), ?_, ?_⟩
      · intro x hx y hy e
        rcases Finset.mem_union.mp hx with ax|bx <;> rcases Finset.mem_union.mp hy with ay|by'
        · exact hi x ax y ay e
        · have xt := Finset.mem_sdiff.mp (ha ax)
          exact xt.2 (see y by' x xt.1 e.symm)
        · have yt := Finset.mem_sdiff.mp (ha ay)
          exact yt.2 (see x bx y yt.1 e)
        · exact ind x bx y by' e
      · rw [Finset.card_union_of_disjoint dis, ← Finset.card_sdiff_add_card_eq_card du,
          Nat.mul_add, Nat.mul_add]
        exact Nat.add_le_add hc cost
    · rw [Finset.not_nonempty_iff_eq_empty.mp non]
      exact ⟨∅, Finset.Subset.refl _, by simp [Independent], by simp⟩

private lemma single [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (v : V)
    (hv : v ∈ U) (l r : ℕ) (le : l * ((nbr G U v).card + 1) ≤ r) :
    ∃ D B : Finset V, D ⊆ U ∧ D.Nonempty ∧ B ⊆ D ∧ Independent G B ∧
        (∀ x ∈ B, ∀ y ∈ U, G.Adj x y → y ∈ D) ∧ l * D.card ≤ r * B.card := by
  refine ⟨insert v (nbr G U v), {v},
    Finset.insert_subset hv (fun _ h => (mem_nbr.mp h).1), Finset.insert_nonempty _ _,
    by simp, by simp [Independent], ?_, ?_⟩
  · intro x hx y hy e
    rw [Finset.mem_singleton.mp hx] at e
    exact Finset.mem_insert_of_mem (mem_nbr.mpr ⟨hy,e⟩)
  · rw [Finset.card_singleton, Nat.mul_one]
    exact (Nat.mul_le_mul_left l (Finset.card_insert_le _ _)).trans le

private lemma order_bound [Fintype V] (h : TriangleFree G)
    (limit : ∀ A, Independent G A → A.card < k) : Fintype.card V ≤ k*k := by
  classical
  have degree (U : Finset V) (v : V) : (nbr G U v).card < k := by
    apply limit
    intro a ha b hb ab
    exact h _ _ _ (mem_nbr.mp ha).2 ab (mem_nbr.mp hb).2.symm
  obtain ⟨A, -, ai, le⟩ := pack G 1 k (fun U hn => by
    obtain ⟨v, hv⟩ := hn
    exact single G U v hv _ _ (by rw [one_mul]; exact degree U v)) Finset.univ
  rw [Finset.card_univ, one_mul] at le
  exact le.trans (Nat.mul_le_mul_left _ (limit A ai).le)

/-- At maximum degree two there is always an independent set on at least
two fifths of the vertices. Two neighbors of the same vertex cost at most
five vertices in total, counting the two retained ones. -/
private lemma low_degree [Fintype V] (h : TriangleFree G) (hn : ¬HasStar G) :
    ∃ A, Independent G A ∧ 2 * Fintype.card V ≤ 5 * A.card := by
  classical
  have deg (U : Finset V) (v : V) : (nbr G U v).card ≤ 2 := by
    by_contra! big
    obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := Finset.two_lt_card.mp big
    exact hn ⟨v,a,b,c,ab,ac,bc,(mem_nbr.mp ha).2,(mem_nbr.mp hb).2,(mem_nbr.mp hc).2⟩
  suffices ∀ U : Finset V, U.Nonempty →
      ∃ D B : Finset V, D ⊆ U ∧ D.Nonempty ∧ B ⊆ D ∧ Independent G B ∧
        (∀ x ∈ B, ∀ y ∈ U, G.Adj x y → y ∈ D) ∧ 2 * D.card ≤ 5 * B.card by
    obtain ⟨A,-,hA,hc⟩ := pack G 2 5 this Finset.univ
    rw [Finset.card_univ] at hc
    exact ⟨A,hA,hc⟩
  intro U non
  obtain ⟨v,hv⟩ := non
  by_cases small : (nbr G U v).card ≤ 1
  · exact single G U v hv _ _ (by omega)
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (lt_of_not_ge small)
  obtain ⟨au,va⟩ := mem_nbr.mp ha
  obtain ⟨bu,vb⟩ := mem_nbr.mp hb
  let B : Finset V := {a,b}
  let N := nbr G U a ∪ nbr G U b
  have bs : B ⊆ U := Finset.insert_subset au (Finset.singleton_subset_iff.mpr bu)
  have ns : N ⊆ U :=
    Finset.union_subset (fun _ t => (mem_nbr.mp t).1) (fun _ t => (mem_nbr.mp t).1)
  have bi : Independent G B := by
    intro x hx y hy e
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact G.irrefl e
    · exact h _ _ _ va e vb.symm
    · exact h _ _ _ vb e va.symm
    · exact G.irrefl e
  refine ⟨B ∪ N, B, Finset.union_subset bs ns, ⟨a, by simp [B]⟩, Finset.subset_union_left, bi,?_,?_⟩
  · intro x hx y hy e
    apply Finset.mem_union_right
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_union_left _ (mem_nbr.mpr ⟨hy,e⟩)
    · exact Finset.mem_union_right _ (mem_nbr.mpr ⟨hy,e⟩)
  · have inter : 0 < (nbr G U a ∩ nbr G U b).card :=
      Finset.card_pos.mpr ⟨v,Finset.mem_inter.mpr
        ⟨mem_nbr.mpr ⟨hv,va.symm⟩,mem_nbr.mpr ⟨hv,vb.symm⟩⟩⟩
    have nsiz : N.card ≤ 3 := by
      unfold N
      have := Finset.card_union_add_card_inter (nbr G U a) (nbr G U b)
      have := deg U a
      have := deg U b
      omega
    have two : B.card = 2 := by simp [B, ab]
    have := Finset.card_union_le B N
    omega


/-- Orders of triangle-free graphs without an independent k-set. -/
def feasible (k : ℕ) : Set ℕ :=
  {n | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), Fintype.card V = n ∧
      TriangleFree G ∧ ∀ A, Independent G A → A.card < k}

/-- One plus the largest order of a counterexample. The finite Ramsey
property at exactly n vertices is proved in ramsey_iff below. -/
noncomputable def ramsey (k : ℕ) : ℕ := sSup (feasible k) + 1

private lemma bounded (k : ℕ) : BddAbove (feasible k) := by
  refine ⟨k*k, ?_⟩
  rintro n ⟨V, inst, G, rfl, h, lim⟩
  exact order_bound h lim

private def wagner : SimpleGraph (Fin 8) where
  Adj := edge true
  symm := ⟨edge_symm true⟩
  loopless := ⟨edge_irrefl true⟩

private lemma eight (hk : 4 ≤ k) : 8 ∈ feasible k := by
  refine ⟨Fin 8, inferInstance, wagner, Fintype.card_fin _, edge_tri true, ?_⟩
  intro I hI
  obtain ⟨J,hc,hi,-⟩ := restore true I hI
  have h2 : ∀ J : Finset (Fin 4), (∀ x ∈ J, ∀ y ∈ J, ¬old true x y) → J.card ≤ 2 := by
    decide +kernel
  have := h2 J hi
  omega

private lemma extremal (hk : 4 ≤ k) : sSup (feasible k) ∈ feasible k :=
  Nat.sSup_mem ⟨_,eight hk⟩ (bounded k)

theorem ramsey_iff (hk : 4 ≤ k) (n : ℕ) :
    ramsey k ≤ n ↔ ∀ G : SimpleGraph (Fin n), TriangleFree G →
      ∃ A, Independent G A ∧ A.card = k := by
  classical
  constructor
  · intro le G h
    by_contra! no
    have ok : n ∈ feasible k := by
      refine ⟨Fin n, inferInstance, G, Fintype.card_fin _, h, ?_⟩
      intro A ia
      by_contra! big
      obtain ⟨B, sub, sz⟩ := Finset.exists_subset_card_eq big
      exact no B (fun x hx y hy => ia x (sub hx) y (sub hy)) sz
    have : n ≤ sSup (feasible k) := le_csSup (bounded k) ok
    unfold ramsey at le
    omega
  · intro all
    by_contra! lt
    obtain ⟨V,inst,G,hc,free,lim⟩ := extremal hk
    let f : Fin n ↪ V := (Fin.castLEEmb (show n ≤ Fintype.card V by
      unfold ramsey at lt; omega)).trans (Fintype.equivFin V).symm.toEmbedding
    let H : SimpleGraph (Fin n) := {
      Adj := fun x y => G.Adj (f x) (f y)
      symm := ⟨fun _ _ e => e.symm⟩
      loopless := ⟨fun _ e => G.irrefl e⟩ }
    obtain ⟨A, ai, ak⟩ := all H (fun x y z => free (f x) (f y) (f z))
    have ind : Independent G (A.image f) := by
      intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact ai a ha b hb
    have := lim _ ind
    rw [Finset.card_image_of_injective _ f.injective, ak] at this
    exact (lt_irrefl _ this)

private lemma advance (hk : 4 ≤ k) (hl : 4*(k-2) ≤ sSup (feasible k)) :
    sSup (feasible k) + 4 ≤ sSup (feasible (k+1)) := by
  obtain ⟨V,inst,G,hc,h,lim⟩ := extremal hk
  have star : HasStar G := by
    by_contra hn
    obtain ⟨A,hi,le⟩ := low_degree h hn
    have := lim A hi
    omega
  obtain ⟨W,inst',H,more,tri,restore'⟩ := four_more h star
  apply le_csSup (bounded (k+1))
  refine ⟨W,inst',H,by omega,tri,?_⟩
  intro I hi
  obtain ⟨J,hj,size⟩ := restore' I hi
  have := lim J hj
  omega

/-- The uniform lower bound. This proves the published partial result
on Erdős 544(i). Divergence of the gaps is a separate question. -/
theorem gap_four (k : ℕ) (hk : 4 ≤ k) : ramsey (k+1) - ramsey k ≥ 4 := by
  have hl : 4*(k-2) ≤ sSup (feasible k) := by
    induction k, hk using Nat.le_induction with
    | base => exact le_csSup (bounded 4) (eight le_rfl)
    | succ k h ih =>
      have := advance h ih
      omega
  have := advance hk hl
  unfold ramsey
  omega

end RamseyGapFour
