import Conjectures.Erdos596EdgeRamsey.Selection
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.WellFounded

/-!
# Countably many colors: three-colorable graphs cannot be avoided

The second fact quoted in Section 1 of `results/erdos-596-edge-ramsey/ordered-lifts.md`, a
consequence of a theorem of Yi Yu: a graph that arrows the triangle for countably many colors
contains every finite three-colorable graph (`contains_of_arrows_triangle`).

The proof is a chain of closed vertex sets as in the work of Erdős and Hajnal. A countable closure
suffices here, because the common neighborhoods that are used are finite.

* `exists_closed_rank`: the chain, given by the rank of the vertices.
* `exists_nat_coloring`: a graph without `K_{t,t}` has a proper coloring by natural numbers.
* `exists_triangle_avoiding`: a graph without `K_{t,t,t}` has an edge coloring by natural numbers
  without monochromatic triangles.
-/

namespace Erdos596EdgeRamsey

open SimpleGraph Cardinal

universe u v

/-! ## The chain -/

lemma mk_finset_le {α : Type u} {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) (hα : #α ≤ τ) :
    #(Finset α) ≤ τ := by
  rcases finite_or_infinite α with h | h
  · have := Fintype.ofFinite α
    exact (lt_aleph0_of_finite _).le.trans hτ
  · rwa [mk_finset_of_infinite]

/-- Closure of a set under finite-valued operations on finite sets does not increase infinite
bounds for the cardinality. -/
lemma exists_closure {V : Type u} (cl : Finset V → Set V) (hcl : ∀ S, (cl S).Finite) (A : Set V)
    {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) (hA : #A ≤ τ) :
    ∃ U : Set V, A ⊆ U ∧ #U ≤ τ ∧ ∀ S : Finset V, (S : Set V) ⊆ U → cl S ⊆ U := by
  classical
  let step : Set V → Set V := fun A => A ∪ ⋃ S : Finset A, cl (S.map (Function.Embedding.subtype _))
  let U : ℕ → Set V := fun n => step^[n] A
  have hU : ∀ n, U (n + 1) = step (U n) := fun n => Function.iterate_succ_apply' _ _ _
  have hmono : Monotone U := monotone_nat_of_le_succ fun n => by
    rw [hU]
    exact Set.subset_union_left
  have hcard : ∀ n, #(U n) ≤ τ := by
    intro n
    induction n with
    | zero => exact hA
    | succ n ih =>
      rw [hU]
      exact mk_union_le_of hτ ih (mk_iUnion_le_of hτ (mk_finset_le hτ ih) _ fun S =>
        ((hcl _).lt_aleph0).le.trans hτ)
  refine ⟨⋃ n : ULift.{u} ℕ, U n.down, fun x hx => Set.mem_iUnion.2 ⟨⟨0⟩, hx⟩,
    mk_iUnion_le_of hτ (by simpa using hτ) _ fun n => hcard _, fun S hS => ?_⟩
  have h1 : ∃ n, (S : Set V) ⊆ U n := by
    choose! n hn using fun x (hx : x ∈ S) => Set.mem_iUnion.1 (hS hx)
    refine ⟨S.sup fun x => (n x).down, fun x hx => hmono (Finset.le_sup (f := fun x => (n x).down) hx)
      (hn x hx)⟩
  obtain ⟨n, hn⟩ := h1
  refine fun x hx => Set.mem_iUnion.2 ⟨⟨n + 1⟩, ?_⟩
  change x ∈ U (n + 1)
  rw [hU]
  refine Or.inr (Set.mem_iUnion.2 ⟨S.subtype (· ∈ U n), ?_⟩)
  rwa [Finset.subtype_map_of_mem fun x hx => hn hx]

/-- The vertices of an uncountable set are ranked such that each rank occurs fewer times than the
size of the set, and no vertex lies in the closure of finitely many vertices of smaller rank. -/
lemma exists_closed_rank {V : Type u} (hV : ℵ₀ < #V) (cl : Finset V → Set V)
    (hcl : ∀ S, (cl S).Finite) :
    ∃ (I : Type u) (_ : LinearOrder I) (_ : WellFoundedLT I) (ρ : V → I),
      (∀ i, #{x // ρ x = i} < #V) ∧
      ∀ (S : Finset V) x, S.Nonempty → (∀ s ∈ S, ρ s < ρ x) → x ∉ cl S := by
  classical
  obtain ⟨κ, e, hκ⟩ := exists_short_order V
  let b : Ini κ → Cardinal.{u} := fun i => max ℵ₀ #(Set.Iic i)
  have hb : ∀ i, b i < #V := fun i => max_lt hV (by
    rcases lt_or_ge #(Set.Iio i) ℵ₀ with h | h
    · refine lt_trans ?_ hV
      have h1 : (Set.Iio i).Finite := lt_aleph0_iff_set_finite.1 h
      have h2 : (Set.Iic i).Finite := (h1.insert i).subset fun x hx => by
        rcases (Set.mem_Iic.1 hx).eq_or_lt with h | h
        · exact Or.inl h
        · exact Or.inr h
      exact h2.lt_aleph0
    · refine lt_of_le_of_lt ?_ ((mk_Iio_ini i).trans_eq hκ)
      have h1 : Set.Iic i ⊆ Set.Iio i ∪ {i} := fun x hx =>
        (Set.mem_Iic.1 hx).lt_or_eq.imp Set.mem_Iio.2 id
      exact (mk_le_mk_of_subset h1).trans (mk_union_le_of h le_rfl
        ((mk_singleton i).le.trans (one_le_aleph0.trans h))))
  have hA : ∀ i : Ini κ, #(e ⁻¹' Set.Iic i) ≤ b i := fun i =>
    (mk_preimage_of_injective _ _ e.injective).trans (le_max_right _ _)
  choose U₀ hU1 hU2 hU3 using fun i => exists_closure cl hcl _ (le_max_left _ _ : ℵ₀ ≤ b i) (hA i)
  -- the smallest closed sets are monotone
  let U : Ini κ → Set V := fun i => ⋂ j : Set.Ici i, U₀ j
  have hUmono : ∀ i j, i ≤ j → U i ⊆ U j := fun i j hij x hx => Set.mem_iInter.2 fun k =>
    Set.mem_iInter.1 hx ⟨k.1, hij.trans k.2⟩
  have hUU : ∀ i, U i ⊆ U₀ i := fun i x hx => Set.mem_iInter.1 hx ⟨i, Set.mem_Ici.2 le_rfl⟩
  have hUmem : ∀ x, x ∈ U (e x) := fun x => Set.mem_iInter.2 fun j => hU1 j.1 j.2
  have hUcl : ∀ i (S : Finset V), (S : Set V) ⊆ U i → cl S ⊆ U i := fun i S hS x hx =>
    Set.mem_iInter.2 fun j => hU3 j.1 S (fun s hs => Set.mem_iInter.1 (hS hs) j) hx
  let ρ : V → Ini κ := fun x => wellFounded_lt.min {i | x ∈ U i} ⟨e x, hUmem x⟩
  have hρ1 : ∀ x, x ∈ U (ρ x) := fun x => wellFounded_lt.min_mem {i | x ∈ U i} ⟨e x, hUmem x⟩
  have hρ2 : ∀ x i, x ∈ U i → ρ x ≤ i := fun x i h => not_lt.1
    (wellFounded_lt.not_lt_min (s := {i | x ∈ U i}) h)
  refine ⟨Ini κ, inferInstance, inferInstance, ρ, fun i => ?_, fun S x hS hlt hx => ?_⟩
  · refine lt_of_le_of_lt ?_ (hb i)
    refine (mk_le_mk_of_subset (s := {x | ρ x = i}) (t := U₀ i) ?_).trans (hU2 i)
    rintro x rfl
    exact hUU _ (hρ1 x)
  · obtain ⟨s, hs, hmax⟩ := S.exists_max_image ρ hS
    have h1 := hUcl (ρ s) S (fun y hy => hUmono _ _ (hmax y hy) (hρ1 y)) hx
    exact absurd (hρ2 x _ h1) (not_le.2 (hlt s hs))

/-! ## Graphs without large bicliques -/

/-- Every member of `P` is adjacent to every member of `Q`. -/
def Complete {V : Type*} (G : SimpleGraph V) (P Q : Finset V) : Prop :=
  ∀ p ∈ P, ∀ q ∈ Q, G.Adj p q

/-- The graph contains no `K_{t,t}`. -/
def NoBiclique {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ P Q : Finset V, P.card = t → Q.card = t → ¬ Complete G P Q

/-- The graph contains no `K_{t,t,t}`. -/
def NoTriclique {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ P Q R : Finset V, P.card = t → Q.card = t → R.card = t → Complete G P Q → Complete G P R →
    ¬ Complete G Q R

lemma Complete.map {V : Type*} {G : SimpleGraph V} {s : Set V} {P Q : Finset s}
    (h : Complete (G.induce s) P Q) : Complete G (P.map (Function.Embedding.subtype _))
      (Q.map (Function.Embedding.subtype _)) := by
  intro p hp q hq
  obtain ⟨p, hp', rfl⟩ := Finset.mem_map.1 hp
  obtain ⟨q, hq', rfl⟩ := Finset.mem_map.1 hq
  exact h p hp' q hq'

lemma NoBiclique.induce {V : Type*} {G : SimpleGraph V} {t : ℕ} (h : NoBiclique G t) (s : Set V) :
    NoBiclique (G.induce s) t := fun P Q hP hQ hPQ => h _ _ (by simpa using hP) (by simpa using hQ)
  hPQ.map

lemma NoTriclique.induce {V : Type*} {G : SimpleGraph V} {t : ℕ} (h : NoTriclique G t)
    (s : Set V) : NoTriclique (G.induce s) t := fun P Q R hP hQ hR h1 h2 h3 =>
  h _ _ _ (by simpa using hP) (by simpa using hQ) (by simpa using hR) h1.map h2.map h3.map

/-- The common neighbors of a finite set, if there are finitely many. -/
noncomputable def common {V : Type*} (G : SimpleGraph V) (S : Finset V) : Set V :=
  open scoped Classical in if {y | ∀ s ∈ S, G.Adj s y}.Finite then {y | ∀ s ∈ S, G.Adj s y} else ∅

lemma common_finite {V : Type*} (G : SimpleGraph V) (S : Finset V) : (common G S).Finite := by
  unfold common
  split_ifs with h
  · exact h
  · exact Set.finite_empty

lemma mem_common {V : Type*} {G : SimpleGraph V} {S : Finset V} {x : V}
    (h : {y | ∀ s ∈ S, G.Adj s y}.Finite) (hx : ∀ s ∈ S, G.Adj s x) : x ∈ common G S := by
  unfold common
  rw [ite_eq_left h]
  exact hx

/-- A graph without `K_{t,t}` has a well-founded orientation with finite indegrees. -/
lemma exists_finite_orientation {t : ℕ} (ht : 1 ≤ t) : ∀ (κ : Cardinal.{u}) (V : Type u)
    (G : SimpleGraph V), #V = κ → NoBiclique G t → ∃ R : V → V → Prop, WellFounded R ∧
      (∀ x y, G.Adj x y → R x y ∨ R y x) ∧ ∀ x, {y | R y x}.Finite := by
  classical
  intro κ
  induction κ using WellFoundedLT.induction with
  | _ κ ih =>
  intro V G hV hG
  rcases le_or_gt #V ℵ₀ with h | h
  · obtain ⟨e, he⟩ := (countable_iff_exists_injective V).1 (mk_le_aleph0_iff.1 h)
    refine ⟨fun x y => e x < e y, InvImage.wf e wellFounded_lt, fun x y hxy =>
      lt_or_gt_of_ne (he.ne hxy.ne), fun x => ?_⟩
    exact (Set.finite_Iio (e x)).preimage he.injOn
  · obtain ⟨I, _, _, ρ, hρ1, hρ2⟩ := exists_closed_rank h (common G) (common_finite G)
    choose R hR1 hR2 hR3 using fun i => ih _ (hV ▸ hρ1 i) {x // ρ x = i}
      (G.induce {x | ρ x = i}) rfl (hG.induce _)
    let R' : V → V → Prop := fun x y => (G.Adj x y ∧ ρ x < ρ y) ∨
      ∃ h : ρ x = ρ y, R (ρ y) ⟨x, h⟩ ⟨y, rfl⟩
    refine ⟨R', ?_, fun x y hxy => ?_, fun x => ?_⟩
    · constructor
      intro x
      have h1 : ∀ i x, ρ x = i → Acc R' x := by
        intro i
        induction i using WellFoundedLT.induction with
        | _ i ihi =>
        have h2 : ∀ x : {x // ρ x = i}, Acc R' x.1 := by
          intro x
          induction x using (hR1 i).induction with
          | _ x ihx =>
          obtain ⟨x, rfl⟩ := x
          refine ⟨_, fun y hy => ?_⟩
          rcases hy with hy | ⟨h3, hy⟩
          · exact ihi _ hy.2 y rfl
          · exact ihx ⟨y, h3⟩ hy
        exact fun x hx => h2 ⟨x, hx⟩
      exact h1 _ x rfl
    · rcases lt_trichotomy (ρ x) (ρ y) with h1 | h1 | h1
      · exact Or.inl (Or.inl ⟨hxy, h1⟩)
      · rcases hR2 (ρ y) ⟨x, h1⟩ ⟨y, rfl⟩ hxy with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · refine Or.inr (Or.inr ⟨h1.symm, ?_⟩)
          have h3 : ∀ i (hx : ρ x = i) (hy : ρ y = i), R i ⟨y, hy⟩ ⟨x, hx⟩ →
              R (ρ x) ⟨y, hy.trans hx.symm⟩ ⟨x, rfl⟩ := by
            rintro i rfl hy h
            exact h
          exact h3 _ h1 rfl h2
      · exact Or.inr (Or.inl ⟨hxy.symm, h1⟩)
    · have h1 : {y | G.Adj y x ∧ ρ y < ρ x}.Finite := by
        by_contra hinf
        obtain ⟨P, hP1, hP2⟩ := Set.Infinite.exists_subset_card_eq hinf t
        refine hρ2 P x (Finset.card_pos.1 (by omega)) (fun s hs => (hP1 hs).2)
          (mem_common ?_ fun s hs => (hP1 hs).1)
        by_contra hinf'
        obtain ⟨Q, hQ1, hQ2⟩ := Set.Infinite.exists_subset_card_eq hinf' t
        exact hG P Q hP2 hQ2 fun p hp q hq => hQ1 hq p hp
      refine (h1.union ((hR3 (ρ x) ⟨x, rfl⟩).image Subtype.val)).subset ?_
      rintro y (hy | ⟨h2, hy⟩)
      · exact Or.inl hy
      · exact Or.inr ⟨⟨y, h2⟩, hy, rfl⟩

/-- A graph without `K_{t,t}` has a proper coloring by natural numbers. -/
theorem exists_nat_coloring {t : ℕ} (ht : 1 ≤ t) {V : Type u} {G : SimpleGraph V}
    (hG : NoBiclique G t) : Nonempty (G.Coloring ℕ) := by
  obtain ⟨R, hR1, hR2, hR3⟩ := exists_finite_orientation ht _ V G rfl hG
  obtain ⟨d, hd⟩ := exists_stages hR1 0 (fun x s n => ∀ y, R y x → s y ≠ n) fun x s => by
    obtain ⟨n, hn⟩ := ((hR3 x).image s).exists_notMem
    exact ⟨n, fun y hy h => hn ⟨y, hy, h⟩⟩
  have h1 : ∀ x y, R y x → d y ≠ d x := fun x y h => by
    have h2 := hd x y h
    rwa [before_of h] at h2
  refine ⟨Coloring.mk d fun {x y} h => ?_⟩
  rcases hR2 x y h with h | h
  · exact h1 y x h
  · exact (h1 x y h).symm

/-- A graph without `K_{t,t,t}` has an edge coloring by natural numbers without monochromatic
triangles. -/
theorem exists_triangle_avoiding {t : ℕ} (ht : 1 ≤ t) : ∀ (κ : Cardinal.{u}) (V : Type u)
    (G : SimpleGraph V), #V = κ → NoTriclique G t → ∃ c : V → V → ℕ, (∀ x y, c x y = c y x) ∧
      ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z) := by
  classical
  intro κ
  induction κ using WellFoundedLT.induction with
  | _ κ ih =>
  intro V G hV hG
  rcases le_or_gt #V ℵ₀ with h | h
  · obtain ⟨e, he⟩ := (countable_iff_exists_injective V).1 (mk_le_aleph0_iff.1 h)
    refine ⟨fun x y => Nat.pair (min (e x) (e y)) (max (e x) (e y)), fun x y => by
      simp only [min_comm (e x), max_comm (e x)], fun x y z _ _ hyz ⟨h1, _⟩ => hyz.ne (he ?_)⟩
    obtain ⟨h2, h3⟩ := Nat.pair_eq_pair.1 h1
    omega
  · obtain ⟨I, _, _, ρ, hρ1, hρ2⟩ := exists_closed_rank h (common G) (common_finite G)
    choose c hc1 hc2 using fun i => ih _ (hV ▸ hρ1 i) {x // ρ x = i}
      (G.induce {x | ρ x = i}) rfl (hG.induce _)
    have hd : ∀ x, Nonempty ((G.induce {y | G.Adj y x ∧ ρ y < ρ x}).Coloring ℕ) := by
      intro x
      refine exists_nat_coloring ht fun P Q hP hQ hPQ => ?_
      let P' := P.map (Function.Embedding.subtype _)
      let Q' := Q.map (Function.Embedding.subtype _)
      have h1 : ∀ s ∈ P' ∪ Q', G.Adj s x ∧ ρ s < ρ x := by
        intro s hs
        rcases Finset.mem_union.1 hs with hs | hs
        · obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hs
          exact s.2
        · obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hs
          exact s.2
      have h2 : P'.card = t := by simpa [P'] using hP
      have h3 : Q'.card = t := by simpa [Q'] using hQ
      refine hρ2 (P' ∪ Q') x ((Finset.card_pos.1 (by omega)).mono Finset.subset_union_left)
        (fun s hs => (h1 s hs).2) (mem_common ?_ fun s hs => (h1 s hs).1)
      by_contra hinf
      obtain ⟨R, hR1, hR2⟩ := Set.Infinite.exists_subset_card_eq hinf t
      exact hG P' Q' R h2 h3 hR2 hPQ.map
        (fun p hp q hq => hR1 hq p (Finset.mem_union_left _ hp))
        fun p hp q hq => hR1 hq p (Finset.mem_union_right _ hp)
    let d : V → V → ℕ := fun x y => if h : G.Adj y x ∧ ρ y < ρ x then (hd x).some ⟨y, h⟩ else 0
    have hd2 : ∀ x y z, G.Adj y x → ρ y < ρ x → G.Adj z x → ρ z < ρ x → G.Adj y z →
        d x y ≠ d x z := by
      intro x y z h1 h2 h3 h4 h5
      simp only [d, dite_eq_left (show G.Adj y x ∧ ρ y < ρ x from ⟨h1, h2⟩),
        dite_eq_left (show G.Adj z x ∧ ρ z < ρ x from ⟨h3, h4⟩)]
      exact (hd x).some.valid h5
    let c' : V → V → ℕ := fun x y => if ρ y < ρ x then 2 * d x y + 1 else
      if ρ x < ρ y then 2 * d y x + 1 else
        if h : ρ x = ρ y then 2 * c (ρ y) ⟨x, h⟩ ⟨y, rfl⟩ else 0
    have e1 : ∀ x y, ρ y < ρ x → c' x y = 2 * d x y + 1 := fun x y h => ite_eq_left h
    have e2 : ∀ x y, ρ y < ρ x → c' y x = 2 * d x y + 1 := fun x y h => by
      simp only [c', ite_eq_right h.not_gt, ite_eq_left h]
    have e3 : ∀ i x y (hx : ρ x = i) (hy : ρ y = i), c' x y = 2 * c i ⟨x, hx⟩ ⟨y, hy⟩ := by
      rintro i x y hx rfl
      simp only [c', ite_eq_right (show ¬ ρ y < ρ x by rw [hx]; exact lt_irrefl _),
        ite_eq_right (show ¬ ρ x < ρ y by rw [hx]; exact lt_irrefl _), dite_eq_left hx]
    have hsymm : ∀ x y, c' x y = c' y x := by
      intro x y
      rcases lt_trichotomy (ρ x) (ρ y) with h | h | h
      · rw [e1 y x h, e2 y x h]
      · rw [e3 (ρ y) x y h rfl, e3 (ρ y) y x rfl h, hc1]
      · rw [e1 x y h, e2 x y h]
    -- a vertex of greatest rank
    have hmain : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ρ y ≤ ρ x → ρ z ≤ ρ x →
        ¬ (c' x y = c' x z ∧ c' x y = c' y z) := by
      intro x y z hxy hxz hyz h1 h2 ⟨h3, h4⟩
      rcases h1.lt_or_eq with h1 | h1 <;> rcases h2.lt_or_eq with h2 | h2
      · rw [e1 x y h1, e1 x z h2] at h3
        exact hd2 x y z hxy.symm h1 hxz.symm h2 hyz (by omega)
      · rw [e1 x y h1, e3 (ρ x) x z rfl h2] at h3
        omega
      · rw [e1 x z h2, e3 (ρ x) x y rfl h1] at h3
        omega
      · rw [e3 (ρ x) x y rfl h1] at h3 h4
        rw [e3 (ρ x) x z rfl h2] at h3
        rw [e3 (ρ x) y z h1 h2] at h4
        exact hc2 (ρ x) ⟨x, rfl⟩ ⟨y, h1⟩ ⟨z, h2⟩ hxy hxz hyz ⟨by omega, by omega⟩
    refine ⟨c', hsymm, fun x y z hxy hxz hyz ⟨h1, h2⟩ => ?_⟩
    have m1 := hmain y x z hxy.symm hyz hxz
    have m2 := hmain z x y hxz.symm hyz.symm hxy
    rw [hsymm y x] at m1
    rw [hsymm z x, hsymm z y] at m2
    rcases le_total (ρ x) (ρ y) with h3 | h3
    · rcases le_total (ρ y) (ρ z) with h4 | h4
      · exact m2 (h3.trans h4) h4 ⟨h1.symm.trans h2, h1.symm⟩
      · exact m1 h3 h4 ⟨h2, h1⟩
    · rcases le_total (ρ x) (ρ z) with h4 | h4
      · exact m2 h4 (h3.trans h4) ⟨h1.symm.trans h2, h1.symm⟩
      · exact hmain x y z hxy hxz hyz h3 h4 ⟨h1, h2⟩

/-- **Three-colorable graphs cannot be avoided.** Every graph that arrows the triangle for
countably many colors contains every finite three-colorable graph. -/
theorem contains_of_arrows_triangle {V : Type u} {G : SimpleGraph V}
    (hG : Arrows G (⊤ : SimpleGraph (Fin 3)) ℕ) {W : Type v} [Finite W] {F : SimpleGraph W}
    (hF : F.Colorable 3) : F ⊑ G := by
  classical
  have := Fintype.ofFinite W
  let t := Fintype.card W + 1
  have h1 : ¬ NoTriclique G t := by
    intro h
    obtain ⟨c, hc1, hc2⟩ := exists_triangle_avoiding (by omega : 1 ≤ t) _ V G rfl h
    obtain ⟨f, d, hf⟩ := hG.exists_pair c hc1
    have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
    have h02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
    have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
    exact hc2 _ _ _ (f.toHom.map_adj h01) (f.toHom.map_adj h02) (f.toHom.map_adj h12)
      ⟨(hf _ _ h01).trans (hf _ _ h02).symm, (hf _ _ h01).trans (hf _ _ h12).symm⟩
  unfold NoTriclique at h1
  push Not at h1
  obtain ⟨P, Q, R, hP, hQ, hR, h1, h2, h3⟩ := h1
  let T : Fin 3 → Finset V := ![P, Q, R]
  have hT : ∀ i, (T i).card = t := by
    intro i
    fin_cases i <;> simp [T, hP, hQ, hR]
  have hTc : ∀ i j, i ≠ j → Complete G (T i) (T j) := by
    have hs : ∀ {A B : Finset V}, Complete G A B → Complete G B A := fun h p hp q hq =>
      (h q hq p hp).symm
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h1
    · exact h2
    · exact hs h1
    · exact absurd rfl hij
    · exact h3
    · exact hs h2
    · exact hs h3
    · exact absurd rfl hij
  have hemb : ∀ i, Nonempty (W ↪ T i) := fun i =>
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, hT i]; omega)
  let e : ∀ i, W ↪ T i := fun i => (hemb i).some
  obtain ⟨C⟩ := hF
  refine ⟨⟨⟨fun w => ((e (C w)) w).1, fun {x y} h => ?_⟩, fun x y h => ?_⟩⟩
  · exact hTc _ _ (C.valid h) _ (e (C x) x).2 _ (e (C y) y).2
  · by_cases hxy : C x = C y
    · have h4 : ((e (C x)) x).1 = ((e (C x)) y).1 := by
        have h5 : ((e (C x)) x).1 = ((e (C y)) y).1 := h
        rw [h5, hxy]
      exact (e (C x)).injective (Subtype.ext h4)
    · have h4 := hTc _ _ hxy _ (e (C x) x).2 _ (e (C y) y).2
      exact absurd h h4.ne

end Erdos596EdgeRamsey
