import Conjectures.ListColourUniversal.Excess
import Mathlib.Order.Int.LeastGreatest

/-!
# A universal graph for lists of size at most two

For a graph `R` let `star R` arise from `R` by attaching, at every vertex, a tree in which every
vertex has countably many children. The universal graph for `d = 2` is the disjoint union of
countably many copies of `star R` for all finite 2-choosable graphs `R`. To embed a connected
2-choosable graph `G`, take a finite set `S` of vertices for which the number of edges in `S` minus
`|S|` is as large as possible. Then `G` consists of `G[S]` and of trees attached to its vertices.
-/

namespace ListColourUniversal

open Finset
open scoped SimpleGraph

/-- The graph `R` with an infinite tree attached at every vertex `a`. The vertices of this tree are
the pairs `(a, s)` with a list `s`; the root is `(a, [])`, and `(a, c :: s)` is a child of
`(a, s)`. -/
def star (R : SimpleGraph ℕ) : SimpleGraph (ℕ × List ℕ) where
  Adj x y := (x.2 = [] ∧ y.2 = [] ∧ R.Adj x.1 y.1) ∨
    (x.1 = y.1 ∧ ((∃ c, y.2 = c :: x.2) ∨ ∃ c, x.2 = c :: y.2))
  symm := ⟨fun x y h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨-, -, h⟩ | ⟨-, ⟨c, h⟩ | ⟨c, h⟩⟩
    · exact h.ne rfl
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)⟩

/-- Attaching trees preserves `d`-choosability for `d ≥ 2`. -/
lemma star_choosable {R : SimpleGraph ℕ} {d : ℕ} (hd : 2 ≤ d) (hR : Choosable R d) :
    Choosable (star R) d := by
  intro L hL
  obtain ⟨f₀, hf₀⟩ := hR (fun a => L (a, [])) fun a => hL _
  have hex : ∀ (x : ℕ × List ℕ) (k : ℕ), ∃ c ∈ L x, c ≠ k := fun x k => by
    obtain ⟨c, hc, hck⟩ := exists_mem_notMem_of_card_lt_card
      (by rw [card_singleton, hL]; omega : #({k} : Finset ℕ) < #(L x))
    exact ⟨c, hc, by simpa using hck⟩
  choose g hg hgk using hex
  let f : ℕ → List ℕ → ℕ := fun a s => List.rec (f₀ a) (fun c s k => g (a, c :: s) k) s
  have hf : ∀ a c s, f a (c :: s) = g (a, c :: s) (f a s) := fun _ _ _ => rfl
  refine ⟨SimpleGraph.Coloring.mk (fun x => f x.1 x.2) ?_, ?_⟩
  · rintro ⟨a, s⟩ ⟨a', s'⟩ (⟨h1, h2, h3⟩ | ⟨h1, ⟨c, h2⟩ | ⟨c, h2⟩⟩)
    · simp only at h1 h2 h3
      subst h1 h2
      exact f₀.valid h3
    · simp only at h1 h2
      subst h1 h2
      exact (hgk _ _).symm
    · simp only at h1 h2
      subst h1 h2
      exact hgk _ _
  · rintro ⟨a, s⟩
    cases s with
    | nil => exact hf₀ a
    | cons c s => exact hg _ _

/-- Isolated vertices do not matter. -/
lemma Choosable.map {α β : Type*} {K : SimpleGraph α} {d : ℕ} (hd : 1 ≤ d) (hK : Choosable K d)
    (i : α ↪ β) : Choosable (K.map i) d := by
  classical
  intro L hL
  obtain ⟨f, hf⟩ := hK (fun a => L (i a)) fun a => hL _
  choose g hg using fun b => card_pos.1 (by rw [hL b]; omega : 0 < #(L b))
  let F : β → ℕ := fun b => if h : ∃ a, i a = b then f h.choose else g b
  have hF : ∀ a, F (i a) = f a := fun a => by
    have h : ∃ a', i a' = i a := ⟨a, rfl⟩
    simp only [F, dite_eq_left h]
    rw [i.injective h.choose_spec]
  refine ⟨SimpleGraph.Coloring.mk F ?_, fun b => ?_⟩
  · intro u v huv
    obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj i K u v).1 huv
    rw [hF, hF]
    exact f.valid hab
  · by_cases h : ∃ a, i a = b
    · obtain ⟨a, rfl⟩ := h
      change F (i a) ∈ _
      rw [hF]
      exact hf a
    · change F b ∈ _
      simp only [F, dite_eq_right h]
      exact hg b

variable {W : Type*} {G : SimpleGraph W}

/-- A finite set `S` with levels: `par v` is the only neighbour of `v ∉ S` whose level is not larger
than that of `v`. So `G` arises from `G[S]` by attaching trees. -/
structure IsCore (G : SimpleGraph W) (S : Finset W) (lev : W → ℕ) (par : W → W) : Prop where
  lev_eq_zero : ∀ v, lev v = 0 ↔ v ∈ S
  adj_par : ∀ v ∉ S, G.Adj v (par v)
  lev_par : ∀ v ∉ S, lev v = lev (par v) + 1
  unique : ∀ v ∉ S, ∀ w, G.Adj v w → lev w ≤ lev v → w = par v

/-- Every nonempty finite set in a connected graph has levels, namely the distances. -/
lemma exists_levels (hconn : G.Connected) {S : Finset W} (hS : S.Nonempty) :
    ∃ (lev : W → ℕ) (par : W → W), (∀ v, lev v = 0 ↔ v ∈ S) ∧ (∀ v ∉ S, G.Adj v (par v)) ∧
      ∀ v ∉ S, lev v = lev (par v) + 1 := by
  classical
  choose near hnear hmin using fun v => exists_min_image S (fun s => G.dist v s) hS
  have hzero : ∀ v, G.dist v (near v) = 0 ↔ v ∈ S := fun v => by
    constructor
    · intro h
      rw [hconn.dist_eq_zero_iff] at h
      rw [h]
      exact hnear v
    · intro h
      have := hmin v v h
      rw [SimpleGraph.dist_self] at this
      omega
  have hpar : ∀ v, ∃ w, v ∉ S → G.Adj v w ∧ G.dist v (near v) = G.dist w (near w) + 1 := by
    intro v
    by_cases hv : v ∈ S
    · exact ⟨v, fun h => absurd hv h⟩
    obtain ⟨p, -, hp⟩ := hconn.exists_path_of_dist v (near v)
    have hne : G.dist v (near v) ≠ 0 := fun h => hv ((hzero v).1 h)
    revert hp hne
    have hle : ∀ w, G.Adj v w → G.dist v (near v) ≤ G.dist w (near w) + 1 := fun w hw =>
      (hmin v _ (hnear w)).trans ((hconn.dist_triangle (v := w)).trans (by
        rw [SimpleGraph.dist_eq_one_iff_adj.2 hw, add_comm]))
    have hmin' : ∀ w, G.dist w (near w) ≤ G.dist w (near v) := fun w => hmin w _ (hnear v)
    generalize near v = s at p hle hmin'
    intro hp hne
    cases p with
    | nil => exact absurd SimpleGraph.dist_self hne
    | @cons _ z _ hz q =>
      refine ⟨z, fun _ => ⟨hz, le_antisymm (hle z hz) ?_⟩⟩
      rw [← hp, SimpleGraph.Walk.length_cons]
      exact Nat.succ_le_succ ((hmin' z).trans (SimpleGraph.dist_le q))
  choose par hpar using hpar
  exact ⟨fun v => G.dist v (near v), par, hzero, fun v hv => (hpar v hv).1,
    fun v hv => (hpar v hv).2⟩

/-- The closure of `S ∪ {v, w}` under `par` has more edges than expected if `w` is a second
neighbour of `v` whose level is not larger. -/
lemma exists_larger {S : Finset W} {lev : W → ℕ} {par : W → W}
    (h0 : ∀ v, lev v = 0 ↔ v ∈ S) (hadj : ∀ v ∉ S, G.Adj v (par v))
    (hlev : ∀ v ∉ S, lev v = lev (par v) + 1) {v w : W} (hv : v ∉ S) (hvw : G.Adj v w)
    (hwv : lev w ≤ lev v) (hw : w ≠ par v) :
    ∃ T, S ⊆ T ∧ #(adjPairs G S S) + 2 * (#T - #S) + 2 ≤ #(adjPairs G T T) := by
  classical
  let par' : W → W := fun u => if u ∈ S then u else par u
  have hS : ∀ u ∈ S, par' u = u := fun u hu => ite_eq_left hu
  have hnS : ∀ u ∉ S, par' u = par u := fun u hu => ite_eq_right hu
  have hiter : ∀ n u, lev u ≤ n → par'^[n] u ∈ S := by
    intro n
    induction n with
    | zero => exact fun u hu => (h0 u).1 (Nat.le_zero.1 hu)
    | succ n ih =>
      intro u hu
      rw [Function.iterate_succ_apply]
      by_cases huS : u ∈ S
      · rw [hS u huS]
        exact ih u (by rw [(h0 u).2 huS]; omega)
      · rw [hnS u huS]
        exact ih _ (by have := hlev u huS; omega)
  set N := lev v
  let T : Finset W := S ∪ ((range (N + 1)).image (fun k => par'^[k] v) ∪
    (range (N + 1)).image fun k => par'^[k] w)
  have hclosed1 : ∀ x, lev x ≤ N → ∀ k ∈ range (N + 1), par' (par'^[k] x) ∈ S ∨
      par' (par'^[k] x) ∈ (range (N + 1)).image fun k => par'^[k] x := by
    intro x hx k hk
    rcases Nat.lt_or_ge k N with h | h
    · refine Or.inr (mem_image.2 ⟨k + 1, mem_range.2 (by omega), ?_⟩)
      rw [Function.iterate_succ_apply']
    · have : k = N := by have := mem_range.1 hk; omega
      subst this
      have := hiter N x hx
      exact Or.inl (by rwa [hS _ this])
  have hclosed : ∀ u ∈ T, par' u ∈ T := by
    intro u hu
    rcases mem_union.1 hu with hu | hu
    · rw [hS u hu]; exact mem_union_left _ hu
    · rcases mem_union.1 hu with hu | hu
      · obtain ⟨k, hk, rfl⟩ := mem_image.1 hu
        rcases hclosed1 v le_rfl k hk with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_union_left _ h)
      · obtain ⟨k, hk, rfl⟩ := mem_image.1 hu
        rcases hclosed1 w hwv k hk with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_union_right _ h)
  have hvT : v ∈ T := mem_union_right _ (mem_union_left _ (mem_image.2 ⟨0, by simp, rfl⟩))
  have hwT : w ∈ T := mem_union_right _ (mem_union_right _ (mem_image.2 ⟨0, by simp, rfl⟩))
  have hST : S ⊆ T := subset_union_left
  refine ⟨T, hST, ?_⟩
  have hD : ∀ u ∈ T \ S, u ∈ T ∧ u ∉ S ∧ par u ∈ T := fun u hu => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hu
    exact ⟨h1, h2, hnS u h2 ▸ hclosed u h1⟩
  let A := (T \ S).image fun u => (u, par u)
  let B := (T \ S).image fun u => (par u, u)
  have hA : #A = #(T \ S) := card_image_of_injective _ fun a b h => congrArg Prod.fst h
  have hB : #B = #(T \ S) := card_image_of_injective _ fun a b h => congrArg Prod.snd h
  have hsub : (adjPairs G S S ∪ (A ∪ B)) ∪ {(v, w), (w, v)} ⊆ adjPairs G T T := by
    intro q hq
    rw [mem_adjPairs]
    simp only [A, B, mem_union, mem_image, mem_insert, mem_singleton, mem_adjPairs] at hq
    rcases hq with (h | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | rfl | rfl
    · exact ⟨hST h.1, hST h.2.1, h.2.2⟩
    · exact ⟨(hD u hu).1, (hD u hu).2.2, hadj u (hD u hu).2.1⟩
    · exact ⟨(hD u hu).2.2, (hD u hu).1, (hadj u (hD u hu).2.1).symm⟩
    · exact ⟨hvT, hwT, hvw⟩
    · exact ⟨hwT, hvT, hvw.symm⟩
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro q hq hq'
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hq
    obtain ⟨u', hu', h⟩ := mem_image.1 hq'
    simp only [Prod.mk.injEq] at h
    have h1 := hlev u (hD u hu).2.1
    have h2 := hlev u' (hD u' hu').2.1
    rw [h.1, h.2] at h2
    omega
  have hSAB : Disjoint (adjPairs G S S) (A ∪ B) := by
    rw [disjoint_left]
    intro q hq hq'
    rw [mem_adjPairs] at hq
    rcases mem_union.1 hq' with h | h
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 h
      exact (hD u hu).2.1 hq.1
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 h
      exact (hD u hu).2.1 hq.2.1
  have hlast : Disjoint (adjPairs G S S ∪ (A ∪ B)) {(v, w), (w, v)} := by
    rw [disjoint_right]
    intro q hq hq'
    simp only [A, B, mem_union, mem_image, mem_adjPairs] at hq'
    rcases mem_insert.1 hq with rfl | hq
    · rcases hq' with h | ⟨u, hu, h⟩ | ⟨u, hu, h⟩
      · exact hv h.1
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, h⟩ := h
        exact hw h.symm
      · simp only [Prod.mk.injEq] at h
        obtain ⟨h, rfl⟩ := h
        have := hlev u (hD u hu).2.1
        rw [h] at this
        omega
    · rw [mem_singleton] at hq
      subst hq
      rcases hq' with h | ⟨u, hu, h⟩ | ⟨u, hu, h⟩
      · exact hv h.2.1
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, h⟩ := h
        have := hlev u (hD u hu).2.1
        rw [h] at this
        omega
      · simp only [Prod.mk.injEq] at h
        obtain ⟨h, rfl⟩ := h
        exact hw h.symm
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hlast, card_union_of_disjoint hSAB, card_union_of_disjoint hAB, hA, hB,
    card_pair (fun h => hvw.ne (congrArg Prod.fst h)), card_sdiff_of_subset hST] at h1
  omega

/-- A connected 2-choosable graph arises from a finite graph by attaching trees. -/
theorem exists_isCore (hG : Choosable G 2) (hconn : G.Connected) :
    ∃ (S : Finset W) (lev : W → ℕ) (par : W → W), IsCore G S lev par := by
  classical
  obtain ⟨K, hK⟩ := exists_excess_bound hG hconn
  obtain ⟨x, ⟨S, hS, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ S : Finset W, S.Nonempty ∧ (#(adjPairs G S S) : ℤ) - 2 * #S = z)
    ⟨K, by rintro z ⟨S, -, rfl⟩; have := hK S; omega⟩
    ⟨_, {hconn.nonempty.some}, by simp, rfl⟩
  obtain ⟨lev, par, h0, hadj, hlev⟩ := exists_levels hconn hS
  refine ⟨S, lev, par, h0, hadj, hlev, fun v hv w hvw hwv => ?_⟩
  by_contra hw
  obtain ⟨T, hST, hT⟩ := exists_larger h0 hadj hlev hv hvw hwv hw
  have h1 := hmax _ ⟨T, hS.mono hST, rfl⟩
  have h2 := card_le_card hST
  omega

/-- If `G` arises from `G[S]` by attaching trees and `G[S]` is contained in `R`, then `G` is
contained in `star R`. -/
lemma IsCore.exists_embedding {S : Finset W} {lev : W → ℕ} {par : W → W} (h : IsCore G S lev par)
    [Countable W] (R : SimpleGraph ℕ) (j : W → ℕ) (hj : Set.InjOn j S)
    (hjR : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → R.Adj (j u) (j v)) :
    ∃ φ : W → ℕ × List ℕ, Function.Injective φ ∧ ∀ u v, G.Adj u v → (star R).Adj (φ u) (φ v) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat W
  let A : ℕ → W → ℕ × List ℕ := fun n => Nat.rec (fun v => (j v, []))
    (fun _ f v => ((f (par v)).1, e v :: (f (par v)).2)) n
  let φ : W → ℕ × List ℕ := fun v => A (lev v) v
  have hφS : ∀ v ∈ S, φ v = (j v, []) := fun v hv => by
    change A (lev v) v = _
    rw [(h.lev_eq_zero v).2 hv]
    rfl
  have hφ : ∀ v ∉ S, φ v = ((φ (par v)).1, e v :: (φ (par v)).2) := fun v hv => by
    simp only [φ, h.lev_par v hv, A]
  refine ⟨φ, fun u v huv => ?_, ?_⟩
  · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · rw [hφS u hu, hφS v hv] at huv
      exact hj hu hv (congrArg Prod.fst huv)
    · rw [hφS u hu, hφ v hv] at huv
      simp at huv
    · rw [hφ u hu, hφS v hv] at huv
      simp at huv
    · rw [hφ u hu, hφ v hv] at huv
      simp only [Prod.mk.injEq, List.cons.injEq] at huv
      exact he huv.2.1
  · have key : ∀ v ∉ S, (star R).Adj (φ v) (φ (par v)) := fun v hv => by
      rw [hφ v hv]
      exact Or.inr ⟨rfl, Or.inr ⟨_, rfl⟩⟩
    intro u v huv
    rcases le_total (lev u) (lev v) with hle | hle
    · by_cases hv : v ∈ S
      · have hu : u ∈ S := (h.lev_eq_zero u).1 (by rw [(h.lev_eq_zero v).2 hv] at hle; omega)
        rw [hφS u hu, hφS v hv]
        exact Or.inl ⟨rfl, rfl, hjR u hu v hv huv⟩
      · rw [h.unique v hv u huv.symm hle]
        exact (key v hv).symm
    · by_cases hu : u ∈ S
      · have hv : v ∈ S := (h.lev_eq_zero v).1 (by rw [(h.lev_eq_zero u).2 hu] at hle; omega)
        rw [hφS u hu, hφS v hv]
        exact Or.inl ⟨rfl, rfl, hjR u hu v hv huv⟩
      · rw [h.unique u hu v huv hle]
        exact key u hu

/-- The finite 2-choosable graphs, on the vertex sets `Fin n`. In `coreGraph` they are completed by
isolated vertices to graphs on `ℕ`. -/
def Core : Type :=
  {R : Σ n, SimpleGraph (Fin n) // Choosable R.2 2}

instance : Countable Core := by unfold Core; infer_instance

/-- The graph of a member of `Core`, on the vertex set `ℕ`. -/
def coreGraph (i : Core) : SimpleGraph ℕ := i.1.2.map Fin.valEmbedding

/-- The universal graph for `d = 2`: countably many disjoint copies of `star R` for all finite
2-choosable graphs `R`. -/
def twoGraph : SimpleGraph ((Core × ℕ) × (ℕ × List ℕ)) where
  Adj x y := x.1 = y.1 ∧ (star (coreGraph x.1.1)).Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.1 ▸ h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

lemma twoGraph_choosable : Choosable twoGraph 2 := by
  intro L hL
  choose f hf using fun i : Core × ℕ =>
    star_choosable le_rfl (i.1.2.map one_le_two Fin.valEmbedding) (fun x => L (i, x)) fun x => hL _
  refine ⟨SimpleGraph.Coloring.mk (fun x => f x.1 x.2) ?_, fun x => hf x.1 x.2⟩
  rintro ⟨i, x⟩ ⟨i', y⟩ ⟨h1, h2⟩
  simp only at h1 h2
  subst h1
  exact (f i).valid h2

/-- A connected 2-choosable graph is contained in `star R` for a finite 2-choosable graph `R`. -/
lemma exists_star_embedding [Countable W] (hG : Choosable G 2) (hconn : G.Connected) :
    ∃ (i : Core) (φ : W → ℕ × List ℕ), Function.Injective φ ∧
      ∀ u v, G.Adj u v → (star (coreGraph i)).Adj (φ u) (φ v) := by
  classical
  obtain ⟨S, lev, par, h⟩ := exists_isCore hG hconn
  let e := S.equivFin
  let R : SimpleGraph (Fin #S) := G.comap fun k => (e.symm k : W)
  have hR : Choosable R 2 := hG.of_hom (⟨fun k => (e.symm k : W), fun h => h⟩ : R →g G)
    (Subtype.val_injective.comp e.symm.injective)
  let j : W → ℕ := fun v => if hv : v ∈ S then (e ⟨v, hv⟩ : ℕ) else 0
  have hj : ∀ v (hv : v ∈ S), j v = e ⟨v, hv⟩ := fun v hv => dite_eq_left hv
  refine ⟨⟨⟨#S, R⟩, hR⟩, h.exists_embedding _ j (fun u hu v hv huv => ?_)
    fun u hu v hv huv => ?_⟩
  · rw [hj u hu, hj v hv] at huv
    exact congrArg Subtype.val (e.injective (Fin.ext huv))
  · rw [hj u hu, hj v hv]
    have hadj : R.Adj (e ⟨u, hu⟩) (e ⟨v, hv⟩) := by simpa [R] using huv
    exact (SimpleGraph.map_adj_apply (f := Fin.valEmbedding)).2 hadj

/-- **Section 4 for `d = 2`.** -/
theorem twoGraph_isUniversal : IsUniversal twoGraph 2 := by
  classical
  refine ⟨twoGraph_choosable, fun W _ G hG => ?_⟩
  have hc : ∀ c : G.ConnectedComponent, ∃ (i : Core) (φ : c.supp → ℕ × List ℕ),
      Function.Injective φ ∧
      ∀ u v : c.supp, G.Adj u v → (star (coreGraph i)).Adj (φ u) (φ v) := fun c =>
    exists_star_embedding (G := G.induce c.supp)
      (hG.of_hom (SimpleGraph.Embedding.induce c.supp).toHom Subtype.val_injective)
      c.connected_toSimpleGraph
  choose i φ hφ hφG using hc
  have : Countable G.ConnectedComponent := by
    unfold SimpleGraph.ConnectedComponent
    infer_instance
  obtain ⟨e, he⟩ := Countable.exists_injective_nat G.ConnectedComponent
  let mk := G.connectedComponentMk
  let ψ : W → (Core × ℕ) × (ℕ × List ℕ) := fun w => ((i (mk w), e (mk w)), φ (mk w) ⟨w, rfl⟩)
  have hψ : ∀ c (w : c.supp), ψ w = ((i c, e c), φ c w) := by
    rintro c ⟨w, rfl⟩
    rfl
  refine ⟨⟨⟨ψ, fun {u v} huv => ?_⟩, fun u v huv => ?_⟩⟩
  · have hv : v ∈ (mk u).supp := (SimpleGraph.ConnectedComponent.sound huv.reachable).symm
    rw [hψ (mk u) ⟨u, rfl⟩, hψ (mk u) ⟨v, hv⟩]
    exact ⟨rfl, hφG _ _ _ huv⟩
  · have huv : ψ u = ψ v := huv
    have h1 : mk u = mk v := he (congrArg (fun x => x.1.2) huv)
    rw [hψ (mk u) ⟨u, rfl⟩, hψ (mk u) ⟨v, h1.symm⟩] at huv
    exact congrArg Subtype.val (hφ _ (congrArg Prod.snd huv))

end ListColourUniversal
