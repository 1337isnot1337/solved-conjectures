import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The homomorphism threshold of `K_{1,2,3}` is larger than `1/3`

Gishboliner, Huang and Liu conjectured (arXiv 2608.24623, Conjecture 1.2) that the homomorphism
threshold of `K_{1,s,t}` is `max (1/3) (s/(1+s+t))` for all `1 ≤ s ≤ t`. This file proves
`15/44 ≤ δ_hom(K_{1,2,3})`, which refutes the conjecture.

* `homThreshold`, `vcHomThreshold`: the two thresholds, as infima of sets of real numbers.
* `proposition_two`: a `K_{1,s,t}`-free graph `Q` that is not `t`-colourable, with `M` vertex sets
  of induced maximum degree at most `s - 1` that cover every vertex at least `L` times, gives the
  lower bound `L/(L+M)`.
* `known_lower_bound`: the bound `s/(1+s+t)`, from `Q = K_{t+1}` and all `s`-subsets.
* `lemma_three`, `lemma_four`, `lemma_five`: the graph with 21 vertices and its 232 sets.
* `theorem_one`, `conjecture_false`: the bound `15/44` and the refutation.
* `proposition_six`: the same lower bounds when only graphs of bounded VC-dimension count.
-/

namespace K123HomThreshold

open Finset

/-! ## Definitions -/

/-- The complete tripartite graph `K_{1,s,t}`. -/
abbrev K1 (s t : ℕ) : SimpleGraph (Σ i : Fin 3, Fin (![1, s, t] i)) :=
  SimpleGraph.completeMultipartiteGraph fun i : Fin 3 => Fin (![1, s, t] i)

/-- The numbers `α ≥ 0` for which one finite `H`-free graph `F` receives a homomorphism from every
finite `H`-free graph `G` with minimum degree at least `α |G|`. -/
def homSet {W : Type} (H : SimpleGraph W) : Set ℝ :=
  {α | 0 ≤ α ∧ ∃ (X : Type) (_ : Fintype X) (F : SimpleGraph X), H.Free F ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], H.Free G →
      α * Fintype.card V ≤ G.minDegree → Nonempty (G →g F)}

/-- The homomorphism threshold `δ_hom(H)`. -/
noncomputable def homThreshold {W : Type} (H : SimpleGraph W) : ℝ := sInf (homSet H)

open Classical in
/-- The VC-dimension of a finite graph: that of the family of its neighbourhoods. -/
noncomputable def graphVCDim {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (univ.image fun v : V => univ.filter fun u => G.Adj v u).vcDim

/-- The numbers `α ≥ 0` such that for every `D` one finite `H`-free graph `F` receives a
homomorphism from every finite `H`-free graph `G` of VC-dimension at most `D` with minimum degree
at least `α |G|`. -/
def vcHomSet {W : Type} (H : SimpleGraph W) : Set ℝ :=
  {α | 0 ≤ α ∧ ∀ D : ℕ, ∃ (X : Type) (_ : Fintype X) (F : SimpleGraph X), H.Free F ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], H.Free G →
      graphVCDim G ≤ D → α * Fintype.card V ≤ G.minDegree → Nonempty (G →g F)}

/-- The VC-bounded homomorphism threshold of `H`. -/
noncomputable def vcHomThreshold {W : Type} (H : SimpleGraph W) : ℝ := sInf (vcHomSet H)

/-- Conjecture 1.2 of Gishboliner, Huang and Liu. -/
def GishbolinerHuangLiuConjecture : Prop :=
  ∀ s t : ℕ, 1 ≤ s → s ≤ t →
    homThreshold (K1 s t) = max (1 / 3) ((s : ℝ) / (1 + s + t))

/-! ## Basic facts about the thresholds -/

theorem homSet_subset_vcHomSet {W : Type} (H : SimpleGraph W) : homSet H ⊆ vcHomSet H := by
  rintro α ⟨h0, X, iX, F, hF, h⟩
  exact ⟨h0, fun _ => ⟨X, iX, F, hF, fun V _ G _ hG _ hd => h V G hG hd⟩⟩

/-- For a graph `H` with a vertex, the set in the definition of `δ_hom(H)` is not empty. -/
theorem homSet_nonempty {W : Type} [Nonempty W] (H : SimpleGraph W) : (homSet H).Nonempty := by
  refine ⟨2, by norm_num, Empty, inferInstance, ⊥, ?_, ?_⟩
  · rintro ⟨f⟩
    exact (f (Classical.arbitrary W)).elim
  · intro V _ G _ _ hd
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨⟨fun v => (hV.false v).elim, fun {v} => (hV.false v).elim⟩⟩
    · exfalso
      obtain ⟨v⟩ := hV
      have h1 : G.minDegree < Fintype.card V := (G.minDegree_le_degree v).trans_lt
        (G.degree_lt_card_verts v)
      have h2 : (G.minDegree : ℝ) < Fintype.card V := by exact_mod_cast h1
      have h3 : (0 : ℝ) ≤ Fintype.card V := by positivity
      linarith

/-- The VC-bounded threshold is at most the homomorphism threshold. -/
theorem vcHomThreshold_le {W : Type} [Nonempty W] (H : SimpleGraph W) :
    vcHomThreshold H ≤ homThreshold H :=
  csInf_le_csInf ⟨0, fun _ h => h.1⟩ (homSet_nonempty H) (homSet_subset_vcHomSet H)

instance (s t : ℕ) : Nonempty (Σ i : Fin 3, Fin (![1, s, t] i)) := ⟨⟨0, (0 : Fin 1)⟩⟩

/-! ## Copies of `K_{1,s,t}` -/

/-- A vertex `w` and two sets of `s` and `t` neighbours of `w` with all edges between them. -/
def HasK {V : Type*} (G : SimpleGraph V) (s t : ℕ) : Prop :=
  ∃ (w : V) (P R : Finset V), P.card = s ∧ R.card = t ∧ (∀ p ∈ P, G.Adj w p) ∧
    (∀ r ∈ R, G.Adj w r) ∧ ∀ p ∈ P, ∀ r ∈ R, G.Adj p r

theorem hasK_iff {V : Type*} (G : SimpleGraph V) (s t : ℕ) :
    (K1 s t).IsContained G ↔ HasK G s t := by
  classical
  constructor
  · rintro ⟨f⟩
    have hadj : ∀ {a b : Σ i : Fin 3, Fin (![1, s, t] i)}, a.1 ≠ b.1 → G.Adj (f a) (f b) :=
      fun {a b} h => f.toHom.map_adj (show (K1 s t).Adj a b from h)
    let P : Fin s → V := fun i => f ⟨1, i⟩
    let R : Fin t → V := fun i => f ⟨2, i⟩
    have hP : Function.Injective P := fun a b h =>
      eq_of_heq (Sigma.mk.inj (f.injective h)).2
    have hR : Function.Injective R := fun a b h =>
      eq_of_heq (Sigma.mk.inj (f.injective h)).2
    refine ⟨f ⟨0, (0 : Fin 1)⟩, univ.image P, univ.image R, ?_, ?_, ?_, ?_, ?_⟩
    · rw [card_image_of_injective _ hP, card_univ, Fintype.card_fin]
    · rw [card_image_of_injective _ hR, card_univ, Fintype.card_fin]
    · simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
      exact fun i => hadj (by simp)
    · simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
      exact fun i => hadj (by simp)
    · simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
      exact fun i j => hadj (by simp)
  · rintro ⟨w, P, R, hP, hR, hwP, hwR, hPR⟩
    let eP : Fin s ≃ P := (finCongr hP.symm).trans P.equivFin.symm
    let eR : Fin t ≃ R := (finCongr hR.symm).trans R.equivFin.symm
    let g : (Σ i : Fin 3, Fin (![1, s, t] i)) → V := fun x => match x with
      | ⟨0, _⟩ => w
      | ⟨1, i⟩ => (eP i : V)
      | ⟨2, i⟩ => (eR i : V)
    have hg : ∀ {a b}, (K1 s t).Adj a b → G.Adj (g a) (g b) := by
      rintro ⟨a, i⟩ ⟨b, j⟩ hab
      have hab' : a ≠ b := hab
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab'
      · exact hwP _ (eP j).2
      · exact hwR _ (eR j).2
      · exact (hwP _ (eP i).2).symm
      · exact absurd rfl hab'
      · exact hPR _ (eP i).2 _ (eR j).2
      · exact (hwR _ (eR i).2).symm
      · exact (hPR _ (eP j).2 _ (eR i).2).symm
      · exact absurd rfl hab'
    refine ⟨⟨⟨g, hg⟩, ?_⟩⟩
    rintro ⟨a, i⟩ ⟨b, j⟩ hab
    have hab : g ⟨a, i⟩ = g ⟨b, j⟩ := hab
    by_cases h : a = b
    · subst h
      fin_cases a
      · exact congrArg (Sigma.mk (0 : Fin 3)) (Subsingleton.elim (α := Fin 1) i j)
      · exact congrArg (Sigma.mk (1 : Fin 3)) (eP.injective (Subtype.ext hab))
      · exact congrArg (Sigma.mk (2 : Fin 3)) (eR.injective (Subtype.ext hab))
    · exact absurd hab (hg (a := ⟨a, i⟩) (b := ⟨b, j⟩) h).ne

theorem free_iff {V : Type*} (G : SimpleGraph V) (s t : ℕ) : (K1 s t).Free G ↔ ¬ HasK G s t :=
  not_congr (hasK_iff G s t)

/-! ## Greedy colouring -/

/-- A finite graph with all degrees less than `t` is `t`-colourable. -/
theorem colorable_of_degree_lt {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (h : ∀ v, G.degree v < t) : G.Colorable t := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact .of_isEmpty t
  have key : ∀ S : Finset V, ∃ c : V → Fin t, ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0, (Nat.zero_le _).trans_lt (h v₀)⟩, by simp⟩
    | insert a S ha ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨x, hx⟩ : ∃ x, x ∉ (G.neighborFinset a).image c := by
        by_contra! hall
        have h1 : (univ : Finset (Fin t)).card ≤ ((G.neighborFinset a).image c).card :=
          card_le_card fun x _ => hall x
        rw [card_univ, Fintype.card_fin] at h1
        exact absurd (h1.trans card_image_le) (not_le.2 (by simpa using h a))
      have hx' : ∀ b, G.Adj a b → c b ≠ x := fun b hb he =>
        hx (mem_image.2 ⟨b, by simpa using hb, he⟩)
      refine ⟨Function.update c a x, fun u hu v hv huv => ?_⟩
      by_cases hua : u = a
      · subst hua
        rw [Function.update_self, Function.update_of_ne huv.ne']
        exact (hx' v huv).symm
      · rw [Function.update_of_ne hua]
        by_cases hva : v = a
        · subst hva
          rw [Function.update_self]
          exact hx' u huv.symm
        · rw [Function.update_of_ne hva]
          exact hc u ((mem_insert.1 hu).resolve_left hua) v ((mem_insert.1 hv).resolve_left hva) huv
  obtain ⟨c, hc⟩ := key univ
  exact ⟨SimpleGraph.Coloring.mk c fun {a b} hab => hc a (mem_univ _) b (mem_univ _) hab⟩

/-- If `Q` is not `t`-colourable, the image of a homomorphism from `Q` has a vertex with `t`
neighbours in the image. -/
theorem exists_large_star {U X : Type*} [Finite X] {Q : SimpleGraph U} {F : SimpleGraph X} {t : ℕ}
    (hQ : ¬ Q.Colorable t) (g : Q →g F) :
    ∃ (u : U) (R : Finset X), R.card = t ∧ ∀ r ∈ R, r ∈ Set.range g ∧ F.Adj (g u) r := by
  classical
  have := Fintype.ofFinite X
  by_contra! hcon
  let F' := F.induce (Set.range g)
  have hcol : F'.Colorable t := by
    refine colorable_of_degree_lt F' ?_
    rintro ⟨_, u, rfl⟩
    by_contra! hdeg
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
    obtain ⟨R, hR, hRc⟩ := exists_subset_card_eq hdeg
    obtain ⟨r, hr, hr'⟩ := hcon u (R.map (Function.Embedding.subtype _)) (by simpa using hRc)
    obtain ⟨r, hrR, rfl⟩ := mem_map.1 hr
    exact hr' r.2 (by simpa [F'] using hR hrR)
  exact hQ (hcol.of_hom (G := Q) (G' := F')
    ⟨fun u => ⟨g u, u, rfl⟩, fun {a b} hab => g.map_adj hab⟩)

/-! ## The host graph -/

/-- The vertices of the host graph: `k` copies of the vertex set of `Q`, a set of `s` vertices for
each injective matrix `π`, the set `A` with `a` elements, and a set `B_j` with `n` elements for
each `j`. -/
inductive HostV (U ι : Type) (s k a n : ℕ) : Type
  | v (i : U) (c : Fin k)
  | y (π : Fin s × U ↪ Fin k) (h : Fin s)
  | a (x : Fin a)
  | b (j : ι) (x : Fin n)

namespace HostV

variable {U ι : Type} {s k a n : ℕ}

/-- The vertex type as a sum of its four parts. -/
def equivSum : HostV U ι s k a n ≃
    ((U × Fin k) ⊕ ((Fin s × U ↪ Fin k) × Fin s)) ⊕ (Fin a ⊕ (ι × Fin n)) where
  toFun
    | .v i c => .inl (.inl (i, c))
    | .y π h => .inl (.inr (π, h))
    | .a x => .inr (.inl x)
    | .b j x => .inr (.inr (j, x))
  invFun
    | .inl (.inl (i, c)) => .v i c
    | .inl (.inr (π, h)) => .y π h
    | .inr (.inl x) => .a x
    | .inr (.inr (j, x)) => .b j x
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (⟨_, _⟩ | ⟨_, _⟩) | (_ | ⟨_, _⟩) <;> rfl

noncomputable instance [Fintype U] [Fintype ι] : Fintype (HostV U ι s k a n) := by
  classical exact Fintype.ofEquiv _ equivSum.symm

/-- The number of vertices outside `A` and `B` does not depend on `a` and `n`. -/
theorem card_eq [Fintype U] [Fintype ι] : Fintype.card (HostV U ι s k a n) =
    (Fintype.card U * k + Fintype.card (Fin s × U ↪ Fin k) * s) + (a + Fintype.card ι * n) := by
  classical
  rw [Fintype.card_congr equivSum]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

end HostV

section Host

variable {U ι : Type} (Q : SimpleGraph U) (W : ι → Finset U) (s k a n : ℕ)

/-- Adjacency in the host graph. -/
def hostAdj : HostV U ι s k a n → HostV U ι s k a n → Prop
  | .v i c, .v j d => c = d ∧ Q.Adj i j
  | .v i c, .y π h => π (h, i) = c
  | .v _ _, .a _ => False
  | .v i _, .b j _ => i ∈ W j
  | .y π h, .v i c => π (h, i) = c
  | .y π h, .y ρ g => π = ρ ∧ h ≠ g
  | .y _ _, .a _ => True
  | .y _ _, .b _ _ => False
  | .a _, .v _ _ => False
  | .a _, .y _ _ => True
  | .a _, .a _ => False
  | .a _, .b _ _ => True
  | .b j _, .v i _ => i ∈ W j
  | .b _ _, .y _ _ => False
  | .b _ _, .a _ => True
  | .b _ _, .b _ _ => False

/-- The host graph `G` in the proof of Proposition 2. -/
def host : SimpleGraph (HostV U ι s k a n) where
  Adj := hostAdj Q W s k a n
  symm := ⟨by
    rintro (_ | _ | _ | _) (_ | _ | _ | _) h <;> simp only [hostAdj] at h ⊢ <;>
      first
      | exact h
      | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (_ | _ | _ | _) h <;> simp [hostAdj] at h⟩

variable {Q W s k a n}

theorem host_adj (x y : HostV U ι s k a n) : (host Q W s k a n).Adj x y ↔ hostAdj Q W s k a n x y :=
  Iff.rfl

/-- In a copy of `K_{1,s,t}` with `s ≤ t`, central vertex `w` and other classes `P` and `R`, a
vertex `z` with fewer than `s` common neighbours with `w` lies neither in `P` nor in `R`. -/
theorem not_mem_of_few {V : Type*} {G : SimpleGraph V} {s t : ℕ} (hst : s ≤ t) {w : V}
    {P R : Finset V} (hP : P.card = s) (hR : R.card = t) (hwP : ∀ p ∈ P, G.Adj w p)
    (hwR : ∀ r ∈ R, G.Adj w r) (hPR : ∀ p ∈ P, ∀ r ∈ R, G.Adj p r) (z : V) (T : Finset V)
    (hT : T.card < s) (hz : ∀ u, G.Adj w u → G.Adj z u → u ∈ T) : z ∉ P ∧ z ∉ R := by
  constructor
  · intro h
    have := card_le_card fun r hr => hz r (hwR r hr) (hPR z h r hr)
    omega
  · intro h
    have := card_le_card fun p hp => hz p (hwP p hp) (hPR p hp z h).symm
    omega

/-- The host graph is `K_{1,s,t}`-free. -/
theorem host_free [Fintype U] {t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (hQ : ¬ HasK Q s t)
    (hW : ∀ j, ∀ i ∈ W j, ∃ T : Finset U, T.card < s ∧ ∀ u ∈ W j, Q.Adj i u → u ∈ T) :
    ¬ HasK (host Q W s k a n) s t := by
  classical
  rintro ⟨w, P, R, hP, hR, hwP, hwR, hPR⟩
  have few := not_mem_of_few hst hP hR hwP hwR hPR
  have hPne : P.Nonempty := card_pos.1 (by omega)
  have hRne : R.Nonempty := card_pos.1 (by omega)
  obtain ⟨p, hp⟩ := hPne
  have hYcard : ∀ (π : Fin s × U ↪ Fin k) (h : Fin s),
      ((univ.erase h).image (HostV.y π) : Finset (HostV U ι s k a n)).card < s := fun π h =>
    card_image_le.trans_lt (by rw [card_erase_of_mem (mem_univ _)]; simp; omega)
  rcases w with ⟨i, c⟩ | ⟨π, h⟩ | x | ⟨j, x⟩
  · -- the central vertex lies in a copy of `Q`
    have hin : ∀ z, (host Q W s k a n).Adj (.v i c) z → (z ∈ P ∨ z ∈ R) →
        ∃ u, z = .v u c ∧ Q.Adj i u := by
      rintro (⟨u, d⟩ | ⟨π, h⟩ | x | ⟨j, x⟩) hz hzP
      · simp only [host_adj, hostAdj] at hz
        exact ⟨u, by rw [hz.1], hz.2⟩
      · exfalso
        simp only [host_adj, hostAdj] at hz
        refine absurd (few (.y π h) ∅ (by simp; omega) ?_) (by tauto)
        rintro (⟨u, d⟩ | ⟨ρ, g⟩ | x | ⟨j, x⟩) h1 h2 <;> simp only [host_adj, hostAdj] at h1 h2
        · have := π.injective (hz.trans (h1.1.trans h2.symm))
          exact absurd (Prod.ext_iff.1 this).2 h1.2.ne
        · obtain ⟨rfl, hg⟩ := h2
          exact absurd (Prod.ext_iff.1 (π.injective (hz.trans h1.symm))).1 hg
      · simp only [host_adj, hostAdj] at hz
      · exfalso
        simp only [host_adj, hostAdj] at hz
        obtain ⟨T, hT, hT'⟩ := hW j i hz
        refine absurd (few (.b j x) (T.image fun u => .v u c) (card_image_le.trans_lt hT) ?_)
          (by tauto)
        rintro (⟨u, d⟩ | ⟨ρ, g⟩ | x | ⟨j, x⟩) h1 h2 <;> simp only [host_adj, hostAdj] at h1 h2
        exact mem_image.2 ⟨u, hT' u h2 h1.2, by rw [h1.1]⟩
    let q : HostV U ι s k a n → U := fun z => match z with
      | .v u _ => u
      | _ => i
    have hqinj : ∀ S : Finset (HostV U ι s k a n), (∀ z ∈ S, ∃ u, z = .v u c ∧ Q.Adj i u) →
        (S.image q).card = S.card := by
      intro S hS
      refine card_image_of_injOn fun z hz z' hz' h => ?_
      obtain ⟨u, rfl, -⟩ := hS z hz
      obtain ⟨u', rfl, -⟩ := hS z' hz'
      exact congrArg (HostV.v · c) h
    have hP' := fun z hz => hin z (hwP z hz) (.inl hz)
    have hR' := fun z hz => hin z (hwR z hz) (.inr hz)
    refine hQ ⟨i, P.image q, R.image q, (hqinj P hP').trans hP, (hqinj R hR').trans hR, ?_, ?_, ?_⟩
    · intro _ hu
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hu
      obtain ⟨u, rfl, hiu⟩ := hP' z hz
      exact hiu
    · intro _ hu
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hu
      obtain ⟨u, rfl, hiu⟩ := hR' z hz
      exact hiu
    · intro _ hu _ hu'
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hu
      obtain ⟨z', hz', rfl⟩ := mem_image.1 hu'
      have hzz := hPR z hz z' hz'
      obtain ⟨u, rfl, -⟩ := hP' z hz
      obtain ⟨u', rfl, -⟩ := hR' z' hz'
      exact hzz.2
  · -- the central vertex lies in a clique `Y_π`
    have hin : ∀ z ∈ R, z ∈ ((univ.erase h).image (HostV.y π) : Finset (HostV U ι s k a n)) := by
      intro z hzR
      have hz := hwR z hzR
      rcases z with ⟨i, c⟩ | ⟨ρ, g⟩ | x | ⟨j, x⟩ <;> simp only [host_adj, hostAdj] at hz
      · refine absurd hzR (few _ ∅ (by simp; omega) ?_).2
        rintro (⟨u, d⟩ | ⟨ρ, g⟩ | x | ⟨j, x⟩) h1 h2 <;> simp only [host_adj, hostAdj] at h1 h2
        · have := π.injective (hz.trans (h2.1.trans h1.symm))
          exact absurd (Prod.ext_iff.1 this).2 h2.2.ne
        · obtain ⟨rfl, hg⟩ := h1
          exact absurd (Prod.ext_iff.1 (π.injective (hz.trans h2.symm))).1 hg
      · obtain ⟨rfl, hg⟩ := hz
        exact mem_image.2 ⟨g, mem_erase.2 ⟨hg.symm, mem_univ _⟩, rfl⟩
      · refine absurd hzR (few _ _ (hYcard π h) ?_).2
        rintro (⟨u, d⟩ | ⟨ρ, g⟩ | x | ⟨j, x⟩) h1 h2 <;> simp only [host_adj, hostAdj] at h1 h2
        obtain ⟨rfl, hg⟩ := h1
        exact mem_image.2 ⟨g, mem_erase.2 ⟨hg.symm, mem_univ _⟩, rfl⟩
    have := card_le_card hin
    have := hYcard π h
    omega
  · -- the central vertex lies in `A`
    have hz := hwP p hp
    rcases p with ⟨i, c⟩ | ⟨ρ, g⟩ | x | ⟨j, x⟩ <;> simp only [host_adj, hostAdj] at hz
    · refine absurd hp (few _ _ (hYcard ρ g) ?_).1
      rintro (⟨u, d⟩ | ⟨ρ', g'⟩ | x | ⟨j, x⟩) h1 h2 <;> simp only [host_adj, hostAdj] at h1 h2
      obtain ⟨rfl, hg⟩ := h2
      exact mem_image.2 ⟨g', mem_erase.2 ⟨hg.symm, mem_univ _⟩, rfl⟩
    · refine absurd hp (few _ ∅ (by simp; omega) ?_).1
      rintro (⟨u, d⟩ | ⟨ρ', g'⟩ | x | ⟨j, x⟩) h1 h2 <;> simp only [host_adj, hostAdj] at h1 h2
  · -- the central vertex lies in `B_j`
    have hz := hwP p hp
    rcases p with ⟨i, c⟩ | ⟨ρ, g⟩ | x | ⟨j, x⟩ <;> simp only [host_adj, hostAdj] at hz
    · obtain ⟨T, hT, hT'⟩ := hW j i hz
      refine absurd hp (few _ (T.image fun u => .v u c) (card_image_le.trans_lt hT) ?_).1
      rintro (⟨u, d⟩ | ⟨ρ, g⟩ | x | ⟨j, x⟩) h1 h2 <;> simp only [host_adj, hostAdj] at h1 h2
      exact mem_image.2 ⟨u, hT' u h1 h2.2, by rw [h2.1]⟩
    · refine absurd hp (few _ ∅ (by simp; omega) ?_).1
      rintro (⟨u, d⟩ | ⟨ρ', g'⟩ | x | ⟨j, x⟩) h1 h2 <;> simp only [host_adj, hostAdj] at h1 h2

/-- The minimum degree of the host graph with `|A| = L n`. -/
theorem host_minDegree [Fintype U] [Fintype ι] [DecidableEq U] [Nonempty U] {L n : ℕ}
    [DecidableRel (host Q W s k (L * n) n).Adj] [Nonempty (HostV U ι s k (L * n) n)]
    (hL : ∀ i, L ≤ (univ.filter fun j => i ∈ W j).card) :
    L * n ≤ (host Q W s k (L * n) n).minDegree := by
  classical
  refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun w => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hA : (∀ x, (host Q W s k (L * n) n).Adj w (.a x)) →
      L * n ≤ ((host Q W s k (L * n) n).neighborFinset w).card := by
    intro h
    calc L * n = (univ.image (HostV.a : Fin (L * n) → HostV U ι s k (L * n) n)).card := by
          rw [card_image_of_injective _ fun x y h => by injection h, card_univ, Fintype.card_fin]
      _ ≤ _ := card_le_card fun z hz => by
          obtain ⟨x, -, rfl⟩ := mem_image.1 hz
          simpa using h x
  have hB : ∀ J : Finset ι, L ≤ J.card → (∀ j ∈ J, ∀ x, (host Q W s k (L * n) n).Adj w (.b j x)) →
      L * n ≤ ((host Q W s k (L * n) n).neighborFinset w).card := by
    intro J hJ h
    calc L * n ≤ J.card * n := Nat.mul_le_mul_right _ hJ
      _ = ((J ×ˢ (univ : Finset (Fin n))).image
            fun z => (HostV.b z.1 z.2 : HostV U ι s k (L * n) n)).card := by
          rw [card_image_of_injective _ fun x y h => by injection h; ext1 <;> assumption,
            card_product, card_univ, Fintype.card_fin]
      _ ≤ _ := card_le_card fun z hz => by
          obtain ⟨⟨j, x⟩, hj, rfl⟩ := mem_image.1 hz
          simpa using h j (mem_product.1 hj).1 x
  rcases w with ⟨i, c⟩ | ⟨π, h⟩ | x | ⟨j, x⟩
  · exact hB _ (hL i) fun j hj x => (mem_filter.1 hj).2
  · exact hA fun x => trivial
  · exact hB univ ((hL (Classical.arbitrary U)).trans (card_le_card (filter_subset _ _)))
      fun j _ x => trivial
  · exact hA fun x => trivial

/-- A homomorphic image of the host graph with few vertices contains `K_{1,s,t}`. -/
theorem host_image [Fintype U] {t : ℕ} (hs : 1 ≤ s) (hQ : ¬ Q.Colorable t) {X : Type} [Fintype X]
    {F : SimpleGraph X} (hk : s * Fintype.card U * Fintype.card X ^ Fintype.card U < k)
    (f : host Q W s k a n →g F) : HasK F s t := by
  classical
  obtain ⟨g₀, hg₀⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := s * Fintype.card U)
    (fun (c : Fin k) (i : U) => f (.v i c)) (by simpa [mul_comm] using hk)
  obtain ⟨π₀⟩ : Nonempty (Fin s × U ↪ {c : Fin k // (fun i : U => f (.v i c)) = g₀}) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_subtype]
    simpa using hg₀.le
  let π : Fin s × U ↪ Fin k := π₀.trans (Function.Embedding.subtype _)
  have hπ : ∀ h i j, f (.v j (π (h, i))) = g₀ j := fun h i j => congrFun (π₀ (h, i)).2 j
  let h₀ : Fin s := ⟨0, hs⟩
  let g : Q →g F := ⟨g₀, fun {i j} hij => by
    rw [← hπ h₀ i i, ← hπ h₀ i j]
    exact f.map_adj (show (host Q W s k a n).Adj _ _ from ⟨rfl, hij⟩)⟩
  let z : Fin s → X := fun h => f (.y π h)
  have hzz : ∀ {h h'}, h ≠ h' → F.Adj (z h) (z h') := fun {h h'} hne =>
    f.map_adj (show (host Q W s k a n).Adj _ _ from ⟨rfl, hne⟩)
  have hzg : ∀ h i, F.Adj (z h) (g i) := fun h i => by
    rw [show g i = f (.v i (π (h, i))) from (hπ h i i).symm]
    exact f.map_adj (show (host Q W s k a n).Adj _ _ from rfl)
  have hzinj : Function.Injective z := fun h h' he => by
    by_contra hne
    exact (hzz hne).ne he
  obtain ⟨u, R, hR, hRu⟩ := exists_large_star hQ g
  refine ⟨z h₀, insert (g u) ((univ.erase h₀).image z), R, ?_, hR, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem, card_image_of_injective _ hzinj, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    · omega
    · intro hmem
      obtain ⟨h, -, he⟩ := mem_image.1 hmem
      exact (hzg h u).ne he
  · intro p hp
    rcases mem_insert.1 hp with rfl | hp
    · exact hzg h₀ u
    · obtain ⟨h, hh, rfl⟩ := mem_image.1 hp
      exact hzz (mem_erase.1 hh).1.symm
  · intro r hr
    obtain ⟨⟨i, rfl⟩, -⟩ := hRu r hr
    exact hzg h₀ i
  · intro p hp r hr
    obtain ⟨⟨i, rfl⟩, hu⟩ := hRu r hr
    rcases mem_insert.1 hp with rfl | hp
    · exact hu
    · obtain ⟨h, hh, rfl⟩ := mem_image.1 hp
      exact hzg h i

end Host

/-! ## The VC-dimension of the host graph -/

section VC

/-- Every subset of `T` is cut out of `T` by a neighbourhood. -/
def Shat {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ S ⊆ T, ∃ u, ∀ z ∈ T, G.Adj u z ↔ z ∈ S

theorem Shat.mono {V : Type*} {G : SimpleGraph V} {T T' : Finset V} (h : Shat G T) (hT : T' ⊆ T) :
    Shat G T' := fun S hS => by
  obtain ⟨u, hu⟩ := h S (hS.trans hT)
  exact ⟨u, fun z hz => hu z (hT hz)⟩

theorem graphVCDim_le {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (h : ∀ T, Shat G T → T.card ≤ d) : graphVCDim G ≤ d := by
  classical
  unfold graphVCDim Finset.vcDim
  refine Finset.sup_le fun T hT => h T fun S hS => ?_
  obtain ⟨_, hu, hS'⟩ := mem_shatterer.1 hT hS
  obtain ⟨u, -, rfl⟩ := mem_image.1 hu
  refine ⟨u, fun z hz => ?_⟩
  rw [← hS']
  simp [hz]

variable {U ι : Type} {Q : SimpleGraph U} {W : ι → Finset U} {s k a n : ℕ}

theorem shat_a {T : Finset (HostV U ι s k a n)} (hT : Shat (host Q W s k a n) T)
    (h : ∀ z ∈ T, ∃ x, z = .a x) : T.card ≤ 1 := by
  refine card_le_one.2 fun z hz z' hz' => ?_
  obtain ⟨u, hu⟩ := hT {z} (singleton_subset_iff.2 hz)
  have h1 := (hu z hz).2 (mem_singleton_self z)
  obtain ⟨x, rfl⟩ := h z hz
  obtain ⟨x', rfl⟩ := h z' hz'
  have h2 : (host Q W s k a n).Adj u (.a x') := by
    rcases u with _ | _ | _ | _ <;> exact h1
  exact (mem_singleton.1 ((hu _ hz').1 h2)).symm

theorem shat_b [Fintype ι] {T : Finset (HostV U ι s k a n)} (hT : Shat (host Q W s k a n) T)
    (h : ∀ z ∈ T, ∃ j x, z = .b j x) : T.card ≤ Fintype.card ι := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  obtain ⟨j₀, x₀, -⟩ := h z₀ hz₀
  have : Nonempty ι := ⟨j₀⟩
  have : Nonempty (Fin n) := ⟨x₀⟩
  choose! g x hg using h
  rw [← card_univ]
  refine card_le_card_of_injOn g (fun _ _ => mem_coe.2 (mem_univ _)) fun z hz z' hz' hzz => ?_
  obtain ⟨u, hu⟩ := hT {z} (singleton_subset_iff.2 hz)
  have h1 := (hu z hz).2 (mem_singleton_self z)
  have h2 : (host Q W s k a n).Adj u z' := by
    rw [hg z hz] at h1
    rw [hg z' hz', ← hzz]
    rcases u with _ | _ | _ | _ <;> exact h1
  exact (mem_singleton.1 ((hu _ hz').1 h2)).symm

theorem lt_two_pow_aux (c : ℕ) : ∀ d, (d + c + 3) * c + 2 < 2 ^ (d + c + 3) := by
  have h : ∀ e : ℕ, (e + 1) * (e + 2) + 2 ≤ 2 ^ (e + 3) := by
    intro e
    induction e with
    | zero => norm_num
    | succ e ih =>
      rw [show e + 1 + 3 = (e + 3) + 1 by ring, pow_succ]
      nlinarith
  intro d
  refine lt_of_lt_of_le ?_ (h (d + c))
  nlinarith [Nat.zero_le (d * c), Nat.zero_le (d * d)]

theorem shat_y [Fintype U] {T : Finset (HostV U ι s k a n)} (hT : Shat (host Q W s k a n) T)
    (h : ∀ z ∈ T, ∃ π g, z = .y π g) : T.card ≤ Fintype.card U + s + 2 := by
  classical
  let nb : HostV U ι s k a n → Finset (HostV U ι s k a n) := fun z => match z with
    | .y π g => (univ.image fun i => .v i (π (g, i))) ∪ univ.image (HostV.y π)
    | _ => ∅
  have hnb : ∀ z, (nb z).card ≤ Fintype.card U + s := by
    rintro (_ | ⟨π, g⟩ | _ | _)
    · simp [nb]
    · refine (card_union_le _ _).trans (add_le_add ?_ ?_)
      · exact card_image_le.trans card_univ.le
      · exact card_image_le.trans (by simp)
    · simp [nb]
    · simp [nb]
  have hsub : T.powerset ⊆ insert ∅ (insert T
      ((T.biUnion nb).image fun u => T.filter fun z => (host Q W s k a n).Adj u z)) := by
    intro S hS
    have hST := mem_powerset.1 hS
    obtain ⟨u, hu⟩ := hT S hST
    rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · exact mem_insert_self _ _
    refine mem_insert_of_mem ?_
    have huz := (hu z (hST hz)).2 hz
    have hfil : (T.filter fun z => (host Q W s k a n).Adj u z) = S := by
      ext z'
      rw [mem_filter]
      exact ⟨fun h => (hu z' h.1).1 h.2, fun h => ⟨hST h, (hu z' (hST h)).2 h⟩⟩
    have hmem : u ∈ nb z → S ∈ insert T
        ((T.biUnion nb).image fun u => T.filter fun z => (host Q W s k a n).Adj u z) := fun hn =>
      mem_insert_of_mem (mem_image.2 ⟨u, mem_biUnion.2 ⟨z, hST hz, hn⟩, hfil⟩)
    obtain ⟨π, g, rfl⟩ := h z (hST hz)
    rcases u with ⟨i, c⟩ | ⟨ρ, g'⟩ | x | ⟨j, x⟩ <;> simp only [host_adj, hostAdj] at huz
    · exact hmem (mem_union_left _ (mem_image.2 ⟨i, mem_univ _, by rw [huz]⟩))
    · exact hmem (mem_union_right _ (mem_image.2 ⟨g', mem_univ _, by rw [huz.1]⟩))
    · refine mem_insert.2 (.inl (Subset.antisymm hST fun z' hz' => (hu z' hz').1 ?_))
      obtain ⟨_, _, rfl⟩ := h z' hz'
      trivial
  have h1 := card_le_card hsub
  rw [card_powerset] at h1
  have h2 : (T.biUnion nb).card ≤ T.card * (Fintype.card U + s) :=
    card_biUnion_le_card_mul _ _ _ fun z _ => hnb z
  have h3 := h1.trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans h2)))))
  by_contra! hcon
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcon
  have h4 := lt_two_pow_aux (Fintype.card U + s) d
  rw [show d + (Fintype.card U + s) + 3 = T.card by omega] at h4
  omega

theorem shat_v [Fintype U] [Fintype ι] {T : Finset (HostV U ι s k a n)}
    (hT : Shat (host Q W s k a n) T) (h : ∀ z ∈ T, ∃ i c, z = .v i c) :
    T.card ≤ Fintype.card U + Fintype.card ι := by
  classical
  by_contra! hcon
  obtain ⟨T₀, hT₀, hc⟩ := exists_subset_card_eq (s := T) (n := Fintype.card U) (by omega)
  have key : ∀ x ∈ T \ T₀, ∃ j : ι, ∀ i c, HostV.v i c ∈ T → (i ∈ W j ↔ .v i c ∈ insert x T₀) := by
    intro x hx
    obtain ⟨hxT, hx₀⟩ := mem_sdiff.1 hx
    have hsub : insert x T₀ ⊆ T := insert_subset hxT hT₀
    obtain ⟨u, hu⟩ := hT _ hsub
    have hcard : (insert x T₀).card = Fintype.card U + 1 := by rw [card_insert_of_notMem hx₀, hc]
    have hsmall : ∀ g : U → HostV U ι s k a n,
        (∀ z ∈ insert x T₀, ∃ i, z = g i) → False := fun g hg => by
      have : (insert x T₀).card ≤ (univ.image g).card := card_le_card fun z hz => by
        obtain ⟨i, rfl⟩ := hg z hz
        exact mem_image_of_mem _ (mem_univ _)
      have := this.trans card_image_le
      rw [card_univ] at this
      omega
    rcases u with ⟨i, c⟩ | ⟨π, g⟩ | y | ⟨j, y⟩
    · refine (hsmall (fun i => .v i c) fun z hz => ?_).elim
      have h1 := (hu z (hsub hz)).2 hz
      obtain ⟨i', c', rfl⟩ := h z (hsub hz)
      exact ⟨i', by rw [show c = c' from h1.1]⟩
    · refine (hsmall (fun i => .v i (π (g, i))) fun z hz => ?_).elim
      have h1 := (hu z (hsub hz)).2 hz
      obtain ⟨i', c', rfl⟩ := h z (hsub hz)
      exact ⟨i', by rw [show π (g, i') = c' from h1]⟩
    · have h1 := (hu x hxT).2 (mem_insert_self _ _)
      obtain ⟨i', c', rfl⟩ := h x hxT
      exact h1.elim
    · exact ⟨j, fun i c hz => hu _ hz⟩
  obtain ⟨x₀, hx₀⟩ : (T \ T₀).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hT₀]
    omega
  have : Nonempty ι := ⟨(key x₀ hx₀).choose⟩
  choose! g hg using key
  have hcard : (T \ T₀).card ≤ (univ : Finset ι).card := by
    refine card_le_card_of_injOn g (fun _ _ => mem_coe.2 (mem_univ _)) fun x hx x' hx' he => ?_
    have hx := mem_coe.1 hx
    have hx' := mem_coe.1 hx'
    obtain ⟨hxT, hx₀⟩ := mem_sdiff.1 hx
    obtain ⟨i, c, rfl⟩ := h x hxT
    have h1 := (hg _ hx i c hxT).2 (mem_insert_self _ _)
    rw [he] at h1
    exact (mem_insert.1 ((hg _ hx' i c hxT).1 h1)).resolve_right hx₀
  rw [card_sdiff_of_subset hT₀, hc, card_univ] at hcard
  omega

/-- The VC-dimension of the host graph is bounded in terms of `s`, `|Q|` and the number of sets. -/
theorem host_vcDim [Fintype U] [Fintype ι] : graphVCDim (host Q W s k a n) ≤
    2 * Fintype.card U + 2 * Fintype.card ι + s + 3 := by
  classical
  refine graphVCDim_le fun T hT => ?_
  let part : HostV U ι s k a n → Fin 4 := fun z => match z with
    | .a _ => 0
    | .b _ _ => 1
    | .y _ _ => 2
    | .v _ _ => 3
  have hp : ∀ i, Shat (host Q W s k a n) (T.filter fun z => part z = i) := fun i =>
    hT.mono (filter_subset _ _)
  have h0 := shat_a (hp 0) fun z hz => by
    have := (mem_filter.1 hz).2
    rcases z with _ | _ | x | _ <;> simp [part] at this ⊢
  have h1 := shat_b (hp 1) fun z hz => by
    have := (mem_filter.1 hz).2
    rcases z with _ | _ | x | _ <;> simp [part] at this ⊢
  have h2 := shat_y (hp 2) fun z hz => by
    have := (mem_filter.1 hz).2
    rcases z with _ | _ | x | _ <;> simp [part] at this ⊢
  have h3 := shat_v (hp 3) fun z hz => by
    have := (mem_filter.1 hz).2
    rcases z with _ | _ | x | _ <;> simp [part] at this ⊢
  have hsum := card_eq_sum_card_fiberwise (f := part) (s := T) (t := univ)
    fun _ _ => mem_coe.2 (mem_univ _)
  rw [Fin.sum_univ_four] at hsum
  omega

end VC

/-! ## Propositions 2 and 6 -/

/-- The hypotheses of Proposition 2: `Q` is `K_{1,s,t}`-free and not `t`-colourable, each `Q[W_j]`
has maximum degree at most `s - 1`, and every vertex lies in at least `L` of the sets `W_j`. -/
structure Covering {U ι : Type} [Fintype U] [Fintype ι] [DecidableEq U] (Q : SimpleGraph U)
    [DecidableRel Q.Adj] (W : ι → Finset U) (s t L : ℕ) : Prop where
  free : (K1 s t).Free Q
  not_colorable : ¬ Q.Colorable t
  maxDegree_le : ∀ j, (Q.induce (W j : Set U)).maxDegree ≤ s - 1
  cover : ∀ i, L ≤ (univ.filter fun j => i ∈ W j).card

section Main

variable {U ι : Type} [Fintype U] [Fintype ι] [DecidableEq U] {Q : SimpleGraph U}
  [DecidableRel Q.Adj] {W : ι → Finset U} {s t L : ℕ}

/-- For every `α < L/(L+M)` and every `K_{1,s,t}`-free graph `F` there is a `K_{1,s,t}`-free graph
`G` with `δ(G) ≥ α|G|` that has no homomorphism to `F`. The bound on the VC-dimension of `G`
depends only on `s`, `|Q|` and `M`. -/
theorem exists_bad_graph (h : Covering Q W s t L) (hs : 1 ≤ s) (hst : s ≤ t) {α : ℝ} (h0 : 0 ≤ α)
    (hα : α < (L : ℝ) / (L + Fintype.card ι)) {X : Type} [Fintype X] {F : SimpleGraph X}
    (hF : (K1 s t).Free F) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj), (K1 s t).Free G ∧
      graphVCDim G ≤ 2 * Fintype.card U + 2 * Fintype.card ι + s + 3 ∧
      α * Fintype.card V ≤ G.minDegree ∧ IsEmpty (G →g F) := by
  classical
  have hUne : Nonempty U := by
    by_contra hU
    rw [not_nonempty_iff] at hU
    exact h.not_colorable (.of_isEmpty t)
  have hW : ∀ j, ∀ i ∈ W j, ∃ T : Finset U, T.card < s ∧ ∀ u ∈ W j, Q.Adj i u → u ∈ T := by
    intro j i hi
    refine ⟨((Q.induce (W j : Set U)).neighborFinset ⟨i, hi⟩).map (Function.Embedding.subtype _),
      ?_, fun u hu hiu => mem_map.2 ⟨⟨u, hu⟩, by simpa using hiu, rfl⟩⟩
    rw [card_map, SimpleGraph.card_neighborFinset_eq_degree]
    have := ((Q.induce (W j : Set U)).degree_le_maxDegree ⟨i, hi⟩).trans (h.maxDegree_le j)
    omega
  set M := Fintype.card ι
  have hLM : (0 : ℝ) < L + M := by
    by_contra! hcon
    exact absurd (hα.trans_le (div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg L) hcon))
      (not_lt.2 h0)
  have hpos : 0 < L - α * (L + M) := by
    rw [lt_div_iff₀ hLM] at hα
    linarith
  let k := s * Fintype.card U * Fintype.card X ^ Fintype.card U + 1
  let r := Fintype.card U * k + Fintype.card (Fin s × U ↪ Fin k) * s
  obtain ⟨n, hn⟩ := exists_nat_ge (α * r / (L - α * (L + M)))
  rw [div_le_iff₀ hpos] at hn
  have : Nonempty (HostV U ι s k (L * n) n) := ⟨.v (Classical.arbitrary U) ⟨0, Nat.succ_pos _⟩⟩
  refine ⟨HostV U ι s k (L * n) n, inferInstance, host Q W s k (L * n) n, inferInstance,
    (free_iff _ _ _).2 (host_free hs hst ((free_iff _ _ _).1 h.free) hW), host_vcDim, ?_,
    ⟨fun f => (free_iff _ _ _).1 hF (host_image hs h.not_colorable (Nat.lt_succ_self _) f)⟩⟩
  have hmin : ((L * n : ℕ) : ℝ) ≤ (host Q W s k (L * n) n).minDegree := by
    exact_mod_cast host_minDegree h.cover
  refine le_trans ?_ hmin
  rw [HostV.card_eq]
  change α * ((r + (L * n + M * n) : ℕ) : ℝ) ≤ _
  push_cast
  linarith

/-- **Proposition 6.** The bound of Proposition 2 for the VC-bounded threshold. -/
theorem proposition_six (h : Covering Q W s t L) (hs : 1 ≤ s) (hst : s ≤ t) :
    (L : ℝ) / (L + Fintype.card ι) ≤ vcHomThreshold (K1 s t) := by
  refine le_csInf ((homSet_nonempty _).mono (homSet_subset_vcHomSet _)) ?_
  rintro α ⟨h0, hα⟩
  by_contra! hlt
  obtain ⟨X, iX, F, hF, hall⟩ := hα (2 * Fintype.card U + 2 * Fintype.card ι + s + 3)
  obtain ⟨V, iV, G, iG, hG, hvc, hdeg, hno⟩ := exists_bad_graph h hs hst h0 hlt hF
  exact (hall V G hG hvc hdeg).elim hno.false

/-- **Proposition 2.** If `Q` is `K_{1,s,t}`-free and not `t`-colourable, and `M` vertex sets of
induced maximum degree at most `s - 1` cover every vertex at least `L` times, then
`δ_hom(K_{1,s,t}) ≥ L/(L+M)`. -/
theorem proposition_two (h : Covering Q W s t L) (hs : 1 ≤ s) (hst : s ≤ t) :
    (L : ℝ) / (L + Fintype.card ι) ≤ homThreshold (K1 s t) :=
  (proposition_six h hs hst).trans (vcHomThreshold_le _)

end Main

/-! ## The known lower bound from `K_{t+1}` -/

/-- The complete graph on `t + 1` vertices with all its `s`-subsets satisfies the hypotheses of
Proposition 2, with `L = C(t, s-1)`. -/
theorem covering_complete {s t : ℕ} (hs : 1 ≤ s) :
    Covering (⊤ : SimpleGraph (Fin (t + 1)))
      (fun S : {S : Finset (Fin (t + 1)) // S.card = s} => (S : Finset (Fin (t + 1)))) s t
      (t.choose (s - 1)) where
  free := by
    rintro ⟨f⟩
    have := Fintype.card_le_of_injective f f.injective
    rw [Fintype.card_sigma, Fin.sum_univ_three] at this
    have h1 : Fintype.card (Fin (![1, s, t] 0)) = 1 := Fintype.card_fin 1
    have h2 : Fintype.card (Fin (![1, s, t] 1)) = s := Fintype.card_fin s
    have h3 : Fintype.card (Fin (![1, s, t] 2)) = t := Fintype.card_fin t
    rw [h1, h2, h3, Fintype.card_fin] at this
    omega
  not_colorable h := by
    have := (SimpleGraph.isClique_iff _).2 (fun a _ b _ hab => hab) |>.card_le_of_colorable
      (G := (⊤ : SimpleGraph (Fin (t + 1)))) (s := univ) h
    simp at this
  maxDegree_le := by
    rintro ⟨S, hS⟩
    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_
    refine Nat.le_sub_one_of_lt ((SimpleGraph.degree_lt_card_verts v).trans_eq ?_)
    simpa using hS
  cover := by
    intro i
    have h1 : (powersetCard (s - 1) (univ.erase i)).card = t.choose (s - 1) := by
      rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
        Nat.add_sub_cancel]
    rw [← h1]
    have hmem : ∀ S ∈ powersetCard (s - 1) (univ.erase i), i ∉ S ∧ (insert i S).card = s := by
      intro S hS
      obtain ⟨hS, hc⟩ := mem_powersetCard.1 hS
      have hi : i ∉ S := fun h => (mem_erase.1 (hS h)).1 rfl
      exact ⟨hi, by rw [card_insert_of_notMem hi]; omega⟩
    refine card_le_card_of_forall_subsingleton (fun S T => insert i S = T.1) (fun S hS =>
      ⟨⟨insert i S, (hmem S hS).2⟩, by simp, rfl⟩) fun T _ S hS S' hS' => ?_
    have h2 := (hmem S hS.1).1
    have h3 := (hmem S' hS'.1).1
    rw [← erase_insert h2, ← erase_insert h3, hS.2, hS'.2]

/-- The lower bound `s/(1+s+t)` in the conjecture, as the case `Q = K_{t+1}` of Proposition 2. -/
theorem known_lower_bound {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    (s : ℝ) / (1 + s + t) ≤ homThreshold (K1 s t) := by
  refine le_of_eq_of_le ?_ (proposition_two (covering_complete hs) hs hst)
  have h1 : Fintype.card {S : Finset (Fin (t + 1)) // S.card = s} = (t + 1).choose s := by simp
  have h2 : (t + 1) * t.choose (s - 1) = (t + 1).choose s * s := by
    have := Nat.add_one_mul_choose_eq t (s - 1)
    rwa [Nat.sub_add_cancel hs] at this
  have h3 : (0 : ℝ) < t.choose (s - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have h4 : ((t : ℝ) + 1) * t.choose (s - 1) = (t + 1).choose s * s := by exact_mod_cast h2
  rw [h1, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -h4

/-! ## The graph with 21 vertices -/

/-- The vertices of the graph `Q`. The indices `1, 2` of the text are `0, 1` here. -/
inductive QV
  | x | y | d
  | e (i : Fin 2)
  | z (i j : Fin 2)
  | p (i j : Fin 2)
  | q (i j : Fin 2)
  | r (i j : Fin 2)
  deriving DecidableEq, Fintype

/-- The 35 edges of `Q`, each in one direction (the edges `e₁e₂` and `rᵢ₁rᵢ₂` in both). -/
def edgeB : QV → QV → Bool
  | .x, .y => true
  | .x, .d => true
  | .d, .e _ => true
  | .e i, .e j => i != j
  | .z i j, .p i' j' => i == i' && j == j'
  | .z i j, .q i' j' => i == i' && j == j'
  | .p i j, .q i' j' => i == i' && j == j'
  | .p _ _, .x => true
  | .q i _, .e i' => i == i'
  | .r i j, .z i' j' => i == i' && j == j'
  | .y, .r _ _ => true
  | .r i j, .r i' j' => i == i' && j != j'
  | _, _ => false

/-- The graph `Q` of Section 2. -/
def Q21 : SimpleGraph QV where
  Adj a b := (edgeB a b || edgeB b a) = true
  symm := ⟨fun _ _ h => by rwa [Bool.or_comm] at h⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel Q21.Adj := fun _ _ => inferInstanceAs (Decidable (_ = true))

theorem Q21_card : Fintype.card QV = 21 := by decide +kernel

theorem Q21_edges : Q21.edgeFinset.card = 35 := by
  have h := Q21.sum_degrees_eq_twice_card_edges
  have h' : ∑ v, Q21.degree v = 70 := by decide +kernel
  omega

theorem third_colour : ∀ a u v w : Fin 3, u ≠ v → u ≠ w → v ≠ w → u ≠ a → v ≠ a → w = a := by
  intro a u v w
  simp only [ne_eq, Fin.ext_iff]
  omega

/-- **Lemma 3.** `Q` is not 3-colourable. -/
theorem lemma_three : ¬ Q21.Colorable 3 := by
  rintro ⟨c⟩
  have hc : ∀ a b, Q21.Adj a b → c a ≠ c b := fun a b h => c.valid h
  have hpq : ∀ i j, Q21.Adj (.p i j) (.q i j) := by decide
  have hpz : ∀ i j, Q21.Adj (.p i j) (.z i j) := by decide
  have hqz : ∀ i j, Q21.Adj (.q i j) (.z i j) := by decide
  have hpx : ∀ i j, Q21.Adj (.p i j) .x := by decide
  have hqe : ∀ i j, Q21.Adj (.q i j) (.e i) := by decide
  have hrz : ∀ i j, Q21.Adj (.r i j) (.z i j) := by decide
  have hry : ∀ i j, Q21.Adj (.r i j) .y := by decide
  have hrr : ∀ i, Q21.Adj (.r i 0) (.r i 1) := by decide
  have key : ∀ i, c (.e i) ≠ c .x := by
    intro i hi
    have hr : ∀ j, c (.r i j) ≠ c .x := by
      intro j
      have hz : c (.z i j) = c .x := third_colour _ _ _ _ (hc _ _ (hpq i j)) (hc _ _ (hpz i j))
        (hc _ _ (hqz i j)) (hc _ _ (hpx i j)) (hi ▸ hc _ _ (hqe i j))
      exact hz ▸ hc _ _ (hrz i j)
    exact hc .x .y (by decide) (third_colour _ _ _ _ (hc _ _ (hrr i)) (hc _ _ (hry i 0))
      (hc _ _ (hry i 1)) (hr 0) (hr 1)).symm
  exact key 1 (third_colour _ (c .d) (c (.e 0)) _ (hc _ _ (by decide)) (hc _ _ (by decide))
    (hc _ _ (by decide)) (hc _ _ (by decide)) (key 0))

/-- Every edge of `Q` lies in at most one triangle. -/
theorem Q21_codegree : ∀ w p, Q21.Adj w p →
    (univ.filter fun u => Q21.Adj w u ∧ Q21.Adj p u).card ≤ 1 := by
  decide +kernel

/-- **Lemma 4.** `Q` is `K_{1,2,3}`-free. -/
theorem lemma_four : (K1 2 3).Free Q21 := by
  rw [free_iff]
  rintro ⟨w, P, R, hP, hR, hwP, hwR, hPR⟩
  obtain ⟨p, hp⟩ : P.Nonempty := card_pos.1 (by omega)
  have h1 := card_le_card (t := univ.filter fun u => Q21.Adj w u ∧ Q21.Adj p u)
    fun r hr => mem_filter.2 ⟨mem_univ _, hwR r hr, hPR p hp r hr⟩
  have h2 := Q21_codegree w p (hwP p hp)
  omega

/-- The seven sets of the table. -/
def row : Fin 7 → Finset QV := ![
  {.y, .d, .e 1, .z 1 0, .z 1 1, .p 0 0, .p 0 1, .p 1 0, .p 1 1, .q 0 0, .q 0 1, .r 0 0},
  {.y, .d, .e 1, .z 0 1, .z 1 0, .z 1 1, .p 0 0, .p 1 0, .p 1 1, .q 0 0, .q 0 1, .r 0 0},
  {.y, .d, .e 1, .z 0 1, .z 1 0, .z 1 1, .p 0 0, .p 0 1, .p 1 0, .p 1 1, .q 0 0, .r 0 0},
  {.x, .e 1, .p 1 1, .q 0 0, .q 0 1, .q 1 0, .r 0 0, .r 0 1, .r 1 0, .r 1 1},
  {.x, .e 0, .e 1, .z 0 0, .z 0 1, .z 1 0, .z 1 1, .r 0 0, .r 1 0},
  {.x, .d, .z 0 0, .z 0 1, .z 1 0, .z 1 1, .q 0 0, .q 0 1, .q 1 0, .q 1 1},
  {.x, .y, .z 0 0, .z 0 1, .z 1 0, .z 1 1, .q 0 0, .q 0 1, .q 1 0, .q 1 1}]

/-- The weights of the seven sets. -/
def weight : Fin 7 → ℕ := ![2, 6, 6, 10, 3, 1, 1]

/-- The eight elements of `Γ`: exchange the two values of `i` if `g.1 = 1`, and exchange the two
values of `j` for each `i` with `g.2 i = 1`. -/
def act (g : Fin 2 × Fin 2 × Fin 2) : QV → QV
  | .x => .x
  | .y => .y
  | .d => .d
  | .e i => .e (i + g.1)
  | .z i j => .z (i + g.1) (j + if i = 0 then g.2.1 else g.2.2)
  | .p i j => .p (i + g.1) (j + if i = 0 then g.2.1 else g.2.2)
  | .q i j => .q (i + g.1) (j + if i = 0 then g.2.1 else g.2.2)
  | .r i j => .r (i + g.1) (j + if i = 0 then g.2.1 else g.2.2)

/-- The maps `act g` are automorphisms of `Q`. -/
theorem act_adj : ∀ g a b, Q21.Adj (act g a) (act g b) ↔ Q21.Adj a b := by decide +kernel

/-- The index type of the 232 sets: an element of `Γ`, a row, and a copy number. -/
abbrev Idx := (Fin 2 × Fin 2 × Fin 2) × Σ i : Fin 7, Fin (weight i)

/-- The 232 sets of Lemma 5. -/
def sets (j : Idx) : Finset QV := (row j.2.1).image (act j.1)

theorem row_degree : ∀ i, ∀ a ∈ row i, ((row i).filter fun b => Q21.Adj a b).card ≤ 1 := by
  decide +kernel

theorem act_injective : ∀ g, Function.Injective (act g) := by
  have : ∀ g a b, act g a = act g b → a = b := by decide +kernel
  exact this

theorem card_idx : Fintype.card Idx = 232 := by decide +kernel

theorem sets_cover : ∀ a, (univ.filter fun j => a ∈ sets j).card = 120 := by decide +kernel

/-- An injective map that preserves adjacency and non-adjacency carries the bound on the degrees
inside a set to its image. -/
theorem maxDegree_image_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {f : V → V} (hf : Function.Injective f)
    (hfG : ∀ a b, G.Adj (f a) (f b) ↔ G.Adj a b) {S : Finset V} {m : ℕ}
    (hS : ∀ a ∈ S, (S.filter fun b => G.Adj a b).card ≤ m) :
    (G.induce (S.image f : Set V)).maxDegree ≤ m := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ ?_
  rintro ⟨b, hb⟩
  obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hb)
  refine le_trans ?_ (hS a ha)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_map (Function.Embedding.subtype _),
    ← card_image_of_injective (S.filter fun b => G.Adj a b) hf]
  refine card_le_card fun u hu => ?_
  obtain ⟨⟨v, hv⟩, hv', rfl⟩ := mem_map.1 hu
  obtain ⟨w, hw, rfl⟩ := mem_image.1 (mem_coe.1 hv)
  have hadj : (G.induce (S.image f : Set V)).Adj ⟨f a, hb⟩ ⟨f w, hv⟩ :=
    (SimpleGraph.mem_neighborFinset _ _ _).1 hv'
  exact mem_image_of_mem _ (mem_filter.2 ⟨hw, (hfG _ _).1 hadj⟩)

theorem sets_degree (j : Idx) : (Q21.induce (sets j : Set QV)).maxDegree ≤ 1 :=
  maxDegree_image_le Q21 (act_injective j.1) (act_adj j.1) (row_degree j.2.1)

/-- **Lemma 5.** There are 232 sets, counted with multiplicity, such that every induced graph has
maximum degree at most 1 and every vertex lies in exactly 120 of the sets. -/
theorem lemma_five : Fintype.card Idx = 232 ∧
    (∀ j, (Q21.induce (sets j : Set QV)).maxDegree ≤ 1) ∧
    ∀ a, (univ.filter fun j => a ∈ sets j).card = 120 :=
  ⟨card_idx, sets_degree, sets_cover⟩

/-! ## The main results -/

theorem covering_Q21 : Covering Q21 sets 2 3 120 where
  free := lemma_four
  not_colorable := lemma_three
  maxDegree_le := lemma_five.2.1
  cover i := (lemma_five.2.2 i).ge

/-- The VC-bounded threshold of `K_{1,2,3}` is at least `15/44`. -/
theorem proposition_six_K123 : (15 : ℝ) / 44 ≤ vcHomThreshold (K1 2 3) := by
  have h := proposition_six covering_Q21 (by norm_num) (by norm_num)
  rw [lemma_five.1] at h
  norm_num at h
  exact h

/-- **Theorem 1.** `δ_hom(K_{1,2,3}) ≥ 15/44 > 1/3`. -/
theorem theorem_one : (15 : ℝ) / 44 ≤ homThreshold (K1 2 3) ∧ (1 : ℝ) / 3 < 15 / 44 :=
  ⟨proposition_six_K123.trans (vcHomThreshold_le _), by norm_num⟩

/-- Conjecture 1.2 of Gishboliner, Huang and Liu is false. -/
theorem conjecture_false : ¬ GishbolinerHuangLiuConjecture := by
  intro h
  have h1 := h 2 3 (by norm_num) (by norm_num)
  have h2 := theorem_one.1
  rw [h1] at h2
  norm_num at h2

/-- The set in the definition of the threshold is closed upwards. -/
theorem homSet_mono {W : Type} {H : SimpleGraph W} {α β : ℝ} (hα : α ∈ homSet H) (h : α ≤ β) :
    β ∈ homSet H := by
  obtain ⟨h0, X, iX, F, hF, hall⟩ := hα
  exact ⟨h0.trans h, X, iX, F, hF, fun V _ G _ hG hd =>
    hall V G hG ((mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans hd)⟩

/-- Every `α` above the threshold has the property in its definition. -/
theorem mem_homSet_of_lt {W : Type} [Nonempty W] {H : SimpleGraph W} {α : ℝ}
    (h : homThreshold H < α) : α ∈ homSet H := by
  obtain ⟨β, hβ, hlt⟩ := exists_lt_of_csInf_lt (homSet_nonempty H) h
  exact homSet_mono hβ hlt.le

/-- No nonnegative `α` below the threshold has the property in its definition. -/
theorem notMem_homSet_of_lt {W : Type} {H : SimpleGraph W} {α : ℝ}
    (h : α < homThreshold H) : α ∉ homSet H :=
  fun hα => (csInf_le ⟨0, fun _ hx => hx.1⟩ hα).not_gt h

/-- The value `1/3` predicted for `K_{1,2,3}` is strictly below the threshold. -/
theorem one_third_lt : (1 : ℝ) / 3 < homThreshold (K1 2 3) :=
  theorem_one.2.trans_le theorem_one.1

/-- The predicted value also fails for the VC-bounded threshold. -/
theorem one_third_lt_vc : (1 : ℝ) / 3 < vcHomThreshold (K1 2 3) :=
  theorem_one.2.trans_le proposition_six_K123

end K123HomThreshold
