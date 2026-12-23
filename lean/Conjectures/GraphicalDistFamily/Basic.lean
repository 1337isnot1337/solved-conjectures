import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! Definitions for the graphical dist problem, acyclicity by rank functions, and
the orientation sum of two ordered graphs glued at a common first vertex. -/

namespace GraphicalDistFamily

open Polynomial

/-- An elimination order in which every vertex has at most two later neighbours,
the later neighbours are pairwise adjacent, and the graph contains a triangle. -/
def ChordalWidthTwo {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  (∃ o : Equiv.Perm (Fin n), ∀ v : Fin n,
    Set.ncard {u | G.Adj v u ∧ o v < o u} ≤ 2 ∧
    (∀ u w : Fin n, G.Adj v u → G.Adj v w → o v < o u → o v < o w →
      u ≠ w → G.Adj u w)) ∧
  ∃ u v w : Fin n, G.Adj u v ∧ G.Adj v w ∧ G.Adj w u

/-- `E` directs every edge of `G` in exactly one way and has no other arcs. -/
def Oriented {n : ℕ} (G : SimpleGraph (Fin n)) (E : Fin n → Fin n → Bool) : Prop :=
  ∀ u v, (G.Adj u v ↔ (E u v = true ∨ E v u = true)) ∧
    ¬ (E u v = true ∧ E v u = true)

/-- There is no closed directed walk of positive length. -/
def Acyclic {n : ℕ} (E : Fin n → Fin n → Bool) : Prop :=
  ¬ ∃ d : ℕ, 0 < d ∧ ∃ w : Fin (d+1) → Fin n,
    w 0=w (Fin.last d) ∧ ∀ i : Fin d, E (w i.castSucc) (w i.succ)=true

/-- The number of arcs into `v` from smaller vertices. -/
def earlyIndegree {n : ℕ} (E : Fin n → Fin n → Bool) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun u => u < v ∧ E u v=true)).card

/-- The number of distinct positive early indegrees. -/
def distinctPositive {n : ℕ} (E : Fin n → Fin n → Bool) : ℕ :=
  ((Finset.univ.image (earlyIndegree E)).erase 0).card

/-- The graphical dist polynomial, a sum over all acyclic orientations. -/
noncomputable def distPolynomial {n : ℕ} (G : SimpleGraph (Fin n)) : Polynomial ℂ := by
  classical
  exact ∑ E : Fin n → Fin n → Bool,
    if Oriented G E ∧ Acyclic E then Polynomial.X^(distinctPositive E) else 0

/-! ### Orientations on an arbitrary finite linear order -/

section General

variable {V : Type*}

/-- The arcs of `E` are the edges of `G`, each directed once, and some integer
rank increases along every arc. -/
def Good (G : SimpleGraph V) (E : V → V → Bool) : Prop :=
  (∀ u v, (G.Adj u v ↔ (E u v = true ∨ E v u = true)) ∧ ¬ (E u v = true ∧ E v u = true)) ∧
    ∃ rank : V → ℤ, ∀ u v, E u v = true → rank u < rank v

theorem Good.adj {G : SimpleGraph V} {E : V → V → Bool} (h : Good G E) {u v : V}
    (e : E u v = true) : G.Adj u v := (h.1 u v).1.mpr (Or.inl e)

/-- The number of arcs into `v` from smaller vertices, for any finite linear order. -/
def earlyValue [Fintype V] [LinearOrder V] (E : V → V → Bool) (v : V) : ℕ :=
  (Finset.univ.filter (fun u => u < v ∧ E u v=true)).card

/-- The set of positive early indegrees. -/
def positiveValues [Fintype V] [LinearOrder V] (E : V → V → Bool) : Finset ℕ :=
  (Finset.univ.image (earlyValue E)).erase 0

theorem mem_positiveValues [Fintype V] [LinearOrder V] (E : V → V → Bool) (k : ℕ) :
    k ∈ positiveValues E ↔ k ≠ 0 ∧ ∃ v, earlyValue E v = k := by
  simp [positiveValues]

theorem acyclic_iff_rank {n : ℕ} (E : Fin n → Fin n → Bool) :
    Acyclic E ↔ ∃ rank : Fin n → ℤ, ∀ u v, E u v = true → rank u < rank v := by
  classical
  constructor
  · intro ac
    let R : Fin n → Fin n → Prop := fun u v => E u v = true
    have walk : ∀ a b, Relation.TransGen R a b → ∃ d : ℕ, 0 < d ∧ ∃ w : Fin (d+1) → Fin n,
        w 0 = a ∧ w (Fin.last d) = b ∧ ∀ i : Fin d, E (w i.castSucc) (w i.succ) = true := by
      intro a b h
      induction h with
      | @single c e => exact ⟨1, one_pos, ![a,c], rfl, rfl, by intro i; fin_cases i; exact e⟩
      | @tail b c _ e ih =>
        obtain ⟨d,_,w,h0,h1,h2⟩ := ih
        refine ⟨d+1, d.succ_pos, Fin.snoc w c, ?_, by simp, ?_⟩
        · rw [← h0, ← Fin.castSucc_zero, Fin.snoc_castSucc]
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, h1]; exact e
          · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact h2 j
    have irr : ∀ v, ¬ Relation.TransGen R v v := by
      intro v h
      obtain ⟨d,hd,w,h0,h1,h2⟩ := walk v v h
      exact ac ⟨d,hd,w,h0.trans h1.symm,h2⟩
    refine ⟨fun v => ((Finset.univ.filter (fun w => Relation.TransGen R w v)).card : ℤ), ?_⟩
    intro u v e
    have : (Finset.univ.filter (fun w => Relation.TransGen R w u)) ⊂
        (Finset.univ.filter (fun w => Relation.TransGen R w v)) := by
      refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨u, ?_, ?_⟩
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hw.tail e
      · simpa using Relation.TransGen.single (r := R) e
      · simpa using irr u
    exact Nat.cast_lt.mpr (Finset.card_lt_card this)
  · rintro ⟨rank,inc⟩ ⟨d,hd,w,h0,h2⟩
    have mono : StrictMono (fun i => rank (w i)) := Fin.strictMono_iff_lt_succ.mpr
      (fun i => inc _ _ (h2 i))
    have := mono (show (0 : Fin (d+1)) < Fin.last d from by
      rw [Fin.lt_def]; simpa using hd)
    simp [h0] at this

theorem good_iff {n : ℕ} (G : SimpleGraph (Fin n)) (E : Fin n → Fin n → Bool) :
    Good G E ↔ Oriented G E ∧ Acyclic E := by
  rw [acyclic_iff_rank]; rfl

open Classical in
/-- All acyclic orientations of `G`. -/
noncomputable def goodSet [Fintype V] (G : SimpleGraph V) : Finset (V → V → Bool) :=
  Finset.univ.filter (Good G)

theorem mem_goodSet [Fintype V] (G : SimpleGraph V) (E : V → V → Bool) :
    E ∈ goodSet G ↔ Good G E := by simp [goodSet]

theorem distPolynomial_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    distPolynomial G = ∑ E ∈ goodSet G, X^(positiveValues E).card := by
  classical
  rw [distPolynomial, goodSet, Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun E => by simp) fun E _ => ?_
  have key := good_iff G E
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (key.mpr h₁) h₂
  · exact absurd (key.mp h₂) h₁
  · rfl

end General

/-! ### Two graphs with a common first vertex -/

section Wedge

variable {V V₁ V₂ : Type*}

/-- `G` is the union of copies of `G₁` and `G₂` that share only the first vertex. -/
structure IsWedge [LinearOrder V] [LinearOrder V₁] [LinearOrder V₂]
    (G : SimpleGraph V) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (f₁ : V₁ → V) (f₂ : V₂ → V) (u₁ : V₁) (u₂ : V₂) : Prop where
  mono₁ : StrictMono f₁
  mono₂ : StrictMono f₂
  least₁ : ∀ x, u₁ ≤ x
  least₂ : ∀ x, u₂ ≤ x
  root : f₁ u₁ = f₂ u₂
  meet : ∀ a b, f₁ a = f₂ b → a = u₁ ∧ b = u₂
  cover : ∀ x, (∃ a, f₁ a = x) ∨ ∃ b, f₂ b = x
  adj₁ : ∀ a b, G.Adj (f₁ a) (f₁ b) ↔ G₁.Adj a b
  adj₂ : ∀ a b, G.Adj (f₂ a) (f₂ b) ↔ G₂.Adj a b
  cross : ∀ a b, G.Adj (f₁ a) (f₂ b) → a = u₁ ∨ b = u₂

variable [LinearOrder V] [LinearOrder V₁] [LinearOrder V₂]
    {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {f₁ : V₁ → V} {f₂ : V₂ → V} {u₁ : V₁} {u₂ : V₂}

theorem IsWedge.symm (h : IsWedge G G₁ G₂ f₁ f₂ u₁ u₂) : IsWedge G G₂ G₁ f₂ f₁ u₂ u₁ where
  mono₁ := h.mono₂
  mono₂ := h.mono₁
  least₁ := h.least₂
  least₂ := h.least₁
  root := h.root.symm
  meet a b e := (h.meet b a e.symm).symm
  cover x := (h.cover x).symm
  adj₁ := h.adj₂
  adj₂ := h.adj₁
  cross a b e := (h.cross b a e.symm).symm

theorem good_restrict (h : IsWedge G G₁ G₂ f₁ f₂ u₁ u₂) {E : V → V → Bool} (hE : Good G E) :
    Good G₁ (fun a b => E (f₁ a) (f₁ b)) := by
  obtain ⟨o,rank,inc⟩ := hE
  exact ⟨fun a b => ⟨(h.adj₁ a b).symm.trans (o _ _).1, (o _ _).2⟩,
    fun a => rank (f₁ a), fun a b e => inc _ _ e⟩

theorem early_restrict [Fintype V] [Fintype V₁] (h : IsWedge G G₁ G₂ f₁ f₂ u₁ u₂)
    {E : V → V → Bool} (hE : Good G E) (a : V₁) :
    earlyValue E (f₁ a) = earlyValue (fun a b => E (f₁ a) (f₁ b)) a := by
  classical
  unfold earlyValue
  symm
  refine Finset.card_bij (fun b _ => f₁ b) ?_ (fun _ _ _ _ e => h.mono₁.injective e) ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact ⟨h.mono₁ hb.1, hb.2⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨lt,e⟩ := hx
    have key : ∃ b, f₁ b = x := by
      rcases h.cover x with hb | ⟨b,rfl⟩
      · exact hb
      · rcases h.cross a b (hE.adj e).symm with rfl | rfl
        · rw [h.root] at lt
          exact absurd (h.mono₂.lt_iff_lt.mp lt) (not_lt.mpr (h.least₂ b))
        · exact ⟨u₁,h.root⟩
    obtain ⟨b,rfl⟩ := key
    exact ⟨b, by simpa using ⟨h.mono₁.lt_iff_lt.mp lt, e⟩, rfl⟩

theorem values_wedge [Fintype V] [Fintype V₁] [Fintype V₂] (h : IsWedge G G₁ G₂ f₁ f₂ u₁ u₂)
    {E : V → V → Bool} (hE : Good G E) :
    positiveValues E = positiveValues (fun a b => E (f₁ a) (f₁ b)) ∪
      positiveValues (fun a b => E (f₂ a) (f₂ b)) := by
  ext k
  simp only [Finset.mem_union, mem_positiveValues, ← early_restrict h hE,
    ← early_restrict h.symm hE]
  constructor
  · rintro ⟨h0,x,hx⟩
    rcases h.cover x with ⟨a,rfl⟩ | ⟨b,rfl⟩
    · exact Or.inl ⟨h0,a,hx⟩
    · exact Or.inr ⟨h0,b,hx⟩
  · rintro (⟨h0,a,ha⟩ | ⟨h0,a,ha⟩) <;> exact ⟨h0,_,ha⟩

open Classical in
/-- The arcs of two orientations, transported to the glued graph. -/
noncomputable def glue (f₁ : V₁ → V) (f₂ : V₂ → V) (E₁ : V₁ → V₁ → Bool) (E₂ : V₂ → V₂ → Bool)
    (x y : V) : Bool :=
  decide ((∃ a b, f₁ a = x ∧ f₁ b = y ∧ E₁ a b = true) ∨
    ∃ a b, f₂ a = x ∧ f₂ b = y ∧ E₂ a b = true)

theorem glue_left (h : IsWedge G G₁ G₂ f₁ f₂ u₁ u₂) {E₁ : V₁ → V₁ → Bool} {E₂ : V₂ → V₂ → Bool}
    (h₂ : Good G₂ E₂) (a b : V₁) : glue f₁ f₂ E₁ E₂ (f₁ a) (f₁ b) = E₁ a b := by
  rw [Bool.eq_iff_iff]
  simp only [glue, decide_eq_true_eq]
  constructor
  · rintro (⟨c,d,hc,hd,e⟩ | ⟨c,d,hc,hd,e⟩)
    · rwa [h.mono₁.injective hc, h.mono₁.injective hd] at e
    · have c0 := (h.meet _ _ hc.symm).2
      have d0 := (h.meet _ _ hd.symm).2
      subst c0; subst d0
      exact absurd (h₂.adj e) (G₂.loopless.irrefl _)
  · intro e
    exact Or.inl ⟨a,b,rfl,rfl,e⟩

theorem glue_right (h : IsWedge G G₁ G₂ f₁ f₂ u₁ u₂) {E₁ : V₁ → V₁ → Bool}
    {E₂ : V₂ → V₂ → Bool} (h₁ : Good G₁ E₁) (a b : V₂) :
    glue f₁ f₂ E₁ E₂ (f₂ a) (f₂ b) = E₂ a b := by
  rw [← glue_left h.symm h₁ (E₁ := E₂) a b, Bool.eq_iff_iff]
  simp only [glue, decide_eq_true_eq]
  exact Or.comm

theorem good_glue (h : IsWedge G G₁ G₂ f₁ f₂ u₁ u₂) {E₁ : V₁ → V₁ → Bool} {E₂ : V₂ → V₂ → Bool}
    (h₁ : Good G₁ E₁) (h₂ : Good G₂ E₂) : Good G (glue f₁ f₂ E₁ E₂) := by
  classical
  have cr : ∀ a b, glue f₁ f₂ E₁ E₂ (f₁ a) (f₂ b) = true ∨ glue f₁ f₂ E₁ E₂ (f₂ b) (f₁ a) = true →
      a = u₁ ∨ b = u₂ := by
    intro a b
    simp only [glue, decide_eq_true_eq]
    rintro ((⟨c,d,hc,hd,e⟩ | ⟨c,d,hc,hd,e⟩) | (⟨c,d,hc,hd,e⟩ | ⟨c,d,hc,hd,e⟩))
    · exact Or.inr (h.meet _ _ hd).2
    · exact Or.inl (h.meet _ _ hc.symm).1
    · exact Or.inr (h.meet _ _ hc).2
    · exact Or.inl (h.meet _ _ hd.symm).1
  constructor
  · have s1 : ∀ a b, (G.Adj (f₁ a) (f₁ b) ↔ (glue f₁ f₂ E₁ E₂ (f₁ a) (f₁ b) = true ∨
        glue f₁ f₂ E₁ E₂ (f₁ b) (f₁ a) = true)) ∧ ¬ (glue f₁ f₂ E₁ E₂ (f₁ a) (f₁ b) = true ∧
        glue f₁ f₂ E₁ E₂ (f₁ b) (f₁ a) = true) := by
      intro a b
      rw [glue_left h h₂, glue_left h h₂, h.adj₁]
      exact h₁.1 a b
    have s2 : ∀ a b, (G.Adj (f₂ a) (f₂ b) ↔ (glue f₁ f₂ E₁ E₂ (f₂ a) (f₂ b) = true ∨
        glue f₁ f₂ E₁ E₂ (f₂ b) (f₂ a) = true)) ∧ ¬ (glue f₁ f₂ E₁ E₂ (f₂ a) (f₂ b) = true ∧
        glue f₁ f₂ E₁ E₂ (f₂ b) (f₂ a) = true) := by
      intro a b
      rw [glue_right h h₁, glue_right h h₁, h.adj₂]
      exact h₂.1 a b
    have s3 : ∀ a b, (G.Adj (f₁ a) (f₂ b) ↔ (glue f₁ f₂ E₁ E₂ (f₁ a) (f₂ b) = true ∨
        glue f₁ f₂ E₁ E₂ (f₂ b) (f₁ a) = true)) ∧ ¬ (glue f₁ f₂ E₁ E₂ (f₁ a) (f₂ b) = true ∧
        glue f₁ f₂ E₁ E₂ (f₂ b) (f₁ a) = true) := by
      intro a b
      by_cases ha : a = u₁
      · subst ha; rw [h.root]; exact s2 _ _
      by_cases hb : b = u₂
      · subst hb; rw [← h.root]; exact s1 _ _
      have n1 : ¬ G.Adj (f₁ a) (f₂ b) := fun e => (h.cross a b e).elim ha hb
      have n2 := fun e => (cr a b e).elim ha hb
      exact ⟨⟨fun e => (n1 e).elim, fun e => (n2 e).elim⟩, fun e => n2 (Or.inl e.1)⟩
    intro x y
    rcases h.cover x with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> rcases h.cover y with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · exact s1 a b
    · exact s3 a b
    · have := s3 b a
      exact ⟨by rw [G.adj_comm, this.1, or_comm], fun e => this.2 e.symm⟩
    · exact s2 a b
  · obtain ⟨r₁,i₁⟩ := h₁.2
    obtain ⟨r₂,i₂⟩ := h₂.2
    let r : V → ℤ := fun x =>
      if hx : ∃ a, f₁ a = x then r₁ hx.choose - r₁ u₁ else
        if hx : ∃ b, f₂ b = x then r₂ hx.choose - r₂ u₂ else 0
    have e1 : ∀ a, r (f₁ a) = r₁ a - r₁ u₁ := by
      intro a
      have hx : ∃ c, f₁ c = f₁ a := ⟨a,rfl⟩
      simp only [r, dite_eq_left hx]
      rw [h.mono₁.injective hx.choose_spec]
    have e2 : ∀ a, r (f₂ a) = r₂ a - r₂ u₂ := by
      intro a
      by_cases ha : a = u₂
      · subst ha; rw [← h.root, e1]; simp
      have hn : ¬ ∃ c, f₁ c = f₂ a := fun ⟨c,hc⟩ => ha (h.meet _ _ hc).2
      have hx : ∃ c, f₂ c = f₂ a := ⟨a,rfl⟩
      simp only [r, dite_eq_right hn, dite_eq_left hx]
      rw [h.mono₂.injective hx.choose_spec]
    refine ⟨r, fun x y e => ?_⟩
    simp only [glue, decide_eq_true_eq] at e
    rcases e with ⟨a,b,rfl,rfl,e⟩ | ⟨a,b,rfl,rfl,e⟩
    · rw [e1,e1]; linarith [i₁ a b e]
    · rw [e2,e2]; linarith [i₂ a b e]

theorem glue_eq (h : IsWedge G G₁ G₂ f₁ f₂ u₁ u₂) {E : V → V → Bool} (hE : Good G E) :
    glue f₁ f₂ (fun a b => E (f₁ a) (f₁ b)) (fun a b => E (f₂ a) (f₂ b)) = E := by
  funext x y
  rw [Bool.eq_iff_iff]
  simp only [glue, decide_eq_true_eq]
  constructor
  · rintro (⟨a,b,rfl,rfl,e⟩ | ⟨a,b,rfl,rfl,e⟩) <;> exact e
  · intro e
    rcases h.cover x with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> rcases h.cover y with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · exact Or.inl ⟨a,b,rfl,rfl,e⟩
    · rcases h.cross a b (hE.adj e) with rfl | rfl
      · exact Or.inr ⟨u₂,b,h.root.symm,rfl,by rwa [← h.root]⟩
      · exact Or.inl ⟨a,u₁,rfl,h.root,by rwa [h.root]⟩
    · rcases h.cross b a (hE.adj e).symm with rfl | rfl
      · exact Or.inr ⟨a,u₂,rfl,h.root.symm,by rwa [← h.root]⟩
      · exact Or.inl ⟨u₁,b,h.root,rfl,by rwa [h.root]⟩
    · exact Or.inr ⟨a,b,rfl,rfl,e⟩

/-- Acyclic orientations of the glued graph are pairs of acyclic orientations of the
two parts, and the positive early indegrees are the union of those of the parts. -/
theorem sum_wedge [Fintype V] [Fintype V₁] [Fintype V₂] {M : Type*} [AddCommMonoid M]
    (h : IsWedge G G₁ G₂ f₁ f₂ u₁ u₂) (g : Finset ℕ → M) :
    ∑ E ∈ goodSet G, g (positiveValues E) =
      ∑ E₁ ∈ goodSet G₁, ∑ E₂ ∈ goodSet G₂, g (positiveValues E₁ ∪ positiveValues E₂) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun E => (fun a b => E (f₁ a) (f₁ b), fun a b => E (f₂ a) (f₂ b)))
    (fun p => glue f₁ f₂ p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro E hE
    rw [mem_goodSet] at hE
    simp only [Finset.mem_product, mem_goodSet]
    exact ⟨good_restrict h hE, good_restrict h.symm hE⟩
  · rintro ⟨E₁,E₂⟩ hE
    simp only [Finset.mem_product, mem_goodSet] at hE ⊢
    exact good_glue h hE.1 hE.2
  · intro E hE
    exact glue_eq h ((mem_goodSet _ _).mp hE)
  · rintro ⟨E₁,E₂⟩ hE
    simp only [Finset.mem_product, mem_goodSet] at hE
    ext a b
    · simp only [glue_left h hE.2]
    · simp only [glue_right h hE.1]
  · intro E hE
    simp only [values_wedge h ((mem_goodSet _ _).mp hE)]

end Wedge

end GraphicalDistFamily
