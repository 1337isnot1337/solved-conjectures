import Mathlib
import Definitions.Def_Prove2MeAlexanderssonGraphicalDist

set_option maxHeartbeats 2000000

lemma ite_eq_left {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := if_pos h

lemma ite_eq_right {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := if_neg h

lemma dite_eq_left {α : Sort*} {P : Prop} [Decidable P] {a : P → α} {b : α} (h : P) :
    (if h : P then a h else b) = a h := dif_pos h

lemma dite_eq_right {α : Sort*} {P : Prop} [Decidable P] {a : P → α} {b : α} (h : ¬ P) :
    (if h : P then a h else b) = b := dif_neg h

lemma ite_eq_right_of_eq_false {α : Sort*} {P : Prop} [Decidable P] (a b : α) (h : P = False) :
    (if P then a else b) = b := by
  have hn : ¬ P := by rw [h]; exact not_false
  exact if_neg hn

-- ==== from Conjectures.GraphicalDistFamily.Basic ====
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

-- ==== from Conjectures.GraphicalDistFamily.Core ====
/-! The core graph: an edge `u v`, hubs joined to both of its ends, and pages
joined to `u` and to one hub. Its acyclic orientations are described by the
direction of `u v` and one of three choices for every hub and every page. -/

namespace GraphicalDistFamily

/-- Vertices of the core with `r` hubs, where hub `i` carries `M i` pages. -/
inductive Core (r : ℕ) (M : Fin r → ℕ) : Type
  | u : Core r M
  | v : Core r M
  | y (i : Fin r) (j : Fin (M i)) : Core r M
  | h (i : Fin r) : Core r M

namespace Core

variable {r : ℕ} {M : Fin r → ℕ}

/-- The vertex type as a sum type. -/
def equivSum (r : ℕ) (M : Fin r → ℕ) :
    Core r M ≃ (Unit ⊕ Unit) ⊕ ((Σ i, Fin (M i)) ⊕ Fin r) where
  toFun
    | u => .inl (.inl ())
    | v => .inl (.inr ())
    | y i j => .inr (.inl ⟨i,j⟩)
    | h i => .inr (.inr i)
  invFun
    | .inl (.inl _) => u
    | .inl (.inr _) => v
    | .inr (.inl p) => y p.1 p.2
    | .inr (.inr i) => h i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (_|_)|(_|_) <;> rfl

instance : Fintype (Core r M) := Fintype.ofEquiv _ (equivSum r M).symm

theorem sum_eq {N : Type*} [AddCommMonoid N] (f : Core r M → N) :
    ∑ x, f x = f u + f v + (∑ i, ∑ j, f (y i j) + ∑ i, f (h i)) := by
  rw [← (equivSum r M).symm.sum_comp]
  simp [Fintype.sum_sum_type, Fintype.sum_sigma, equivSum]

/-- The vertex order: `u`, `v`, all pages hub by hub, all hubs. -/
def key : Core r M → ℕ ×ₗ (ℕ ×ₗ ℕ)
  | u => toLex (0, toLex (0,0))
  | v => toLex (1, toLex (0,0))
  | y i j => toLex (2, toLex (i.val,j.val))
  | h i => toLex (3, toLex (i.val,0))

theorem key_injective : Function.Injective (key : Core r M → _) := by
  intro a b e
  cases a <;> cases b <;> simp [key, Prod.ext_iff] at e ⊢
  · rename_i i j i' j'
    obtain ⟨h1,h2⟩ := e
    have := Fin.ext h1
    subst this
    exact ⟨rfl, heq_of_eq (Fin.ext h2)⟩
  · exact Fin.ext e

noncomputable instance : LinearOrder (Core r M) := LinearOrder.lift' key key_injective

theorem lt_iff (a b : Core r M) : a < b ↔ key a < key b := Iff.rfl

theorem u_le (x : Core r M) : u ≤ x := by
  change key u ≤ key x
  cases x <;> simp [key, Prod.Lex.toLex_le_toLex]

/-- Edges, written from the smaller to the larger vertex. -/
def edge : Core r M → Core r M → Prop
  | u, v => True
  | u, h _ => True
  | v, h _ => True
  | u, y _ _ => True
  | y i _, h i' => i = i'
  | _, _ => False

/-- The core graph. -/
def graph (r : ℕ) (M : Fin r → ℕ) : SimpleGraph (Core r M) where
  Adj a b := edge a b ∨ edge b a
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨fun a e => by cases a <;> simp [edge] at e⟩

end Core

/-- Whether `u` points into a hub, for the direction `A` of `u v` and choice `c`. -/
def hubB (A : Bool) (c : Fin 3) : Bool := if A then decide (c ≠ 0) else decide (c = 2)

/-- Whether `v` points into a hub. -/
def hubG (A : Bool) (c : Fin 3) : Bool := if A then decide (c = 2) else decide (c ≠ 0)

/-- Whether `u` points into a page, for the direction `B` of its hub edge. -/
def pageD (B : Bool) (d : Fin 3) : Bool := if B then decide (d ≠ 0) else decide (d = 1)

/-- Whether a page points into its hub. -/
def pageH (B : Bool) (d : Fin 3) : Bool := if B then decide (d ≠ 2) else decide (d = 2)

/-- The choices at a hub with `m` pages. -/
abbrev Hub (m : ℕ) := Fin 3 × (Fin m → Fin 3)

/-- The early indegree of a hub. -/
def hubValue {m : ℕ} (A : Bool) (x : Hub m) : ℕ :=
  (hubB A x.1).toNat + (hubG A x.1).toNat + ∑ j, (pageH (hubB A x.1) (x.2 j)).toNat

/-- All choices for the core. -/
abbrev CoreData (r : ℕ) (M : Fin r → ℕ) := Bool × ((i : Fin r) → Hub (M i))

variable {r : ℕ} {M : Fin r → ℕ}

/-- The orientation of the core given by the choices. -/
def coreArc (ω : CoreData r M) : Core r M → Core r M → Bool
  | .u, .v => ω.1
  | .v, .u => !ω.1
  | .u, .h i => hubB ω.1 (ω.2 i).1
  | .h i, .u => !hubB ω.1 (ω.2 i).1
  | .v, .h i => hubG ω.1 (ω.2 i).1
  | .h i, .v => !hubG ω.1 (ω.2 i).1
  | .u, .y i j => pageD (hubB ω.1 (ω.2 i).1) ((ω.2 i).2 j)
  | .y i j, .u => !pageD (hubB ω.1 (ω.2 i).1) ((ω.2 i).2 j)
  | .y i j, .h i' => decide (i = i') && pageH (hubB ω.1 (ω.2 i).1) ((ω.2 i).2 j)
  | .h i', .y i j => decide (i = i') && !pageH (hubB ω.1 (ω.2 i).1) ((ω.2 i).2 j)
  | _, _ => false

/-- A rank for hubs. -/
def hubRank (A : Bool) (c : Fin 3) : ℤ :=
  if hubB A c then (if A && hubG A c then 150 else 50)
  else (if A || hubG A c then -50 else -150)

/-- A rank for pages. -/
def pageRank (B : Bool) (d : Fin 3) : ℤ :=
  if B then ![-10,10,200] d else ![-10,10,-200] d

/-- An explicit rank that increases along every arc. -/
def coreRank (ω : CoreData r M) : Core r M → ℤ
  | .u => 0
  | .v => if ω.1 then 100 else -100
  | .h i => hubRank ω.1 (ω.2 i).1
  | .y i j => pageRank (hubB ω.1 (ω.2 i).1) ((ω.2 i).2 j)

theorem good_coreArc (ω : CoreData r M) : Good (Core.graph r M) (coreArc ω) := by
  constructor
  · intro a b
    cases a <;> cases b <;> simp [Core.graph, Core.edge, coreArc] <;>
      (generalize pageH _ _ = z; cases z <;> simp +contextual [eq_comm])
  · refine ⟨coreRank ω, ?_⟩
    have t1 : ∀ A c, hubB A c = true → 0 < hubRank A c := by decide
    have t2 : ∀ A c, hubB A c = false → hubRank A c < 0 := by decide
    have t3 : ∀ A c, hubG A c = true → (if A then (100:ℤ) else -100) < hubRank A c := by decide
    have t4 : ∀ A c, hubG A c = false → hubRank A c < (if A then (100:ℤ) else -100) := by decide
    have t5 : ∀ B d, pageD B d = true → 0 < pageRank B d := by decide
    have t6 : ∀ B d, pageD B d = false → pageRank B d < 0 := by decide
    have t7 : ∀ A c d, pageH (hubB A c) d = true →
        pageRank (hubB A c) d < hubRank A c := by decide
    have t8 : ∀ A c d, pageH (hubB A c) d = false →
        hubRank A c < pageRank (hubB A c) d := by decide
    intro a b e
    cases a <;> cases b <;> simp only [coreArc, coreRank, Bool.false_eq_true, Bool.not_eq_true',
      Bool.and_eq_true, decide_eq_true_eq] at e ⊢
    · simp [e]
    · exact t5 _ _ e
    · exact t1 _ _ e
    · simp [e]
    · exact t3 _ _ e
    · exact t6 _ _ e
    · obtain ⟨rfl,e⟩ := e
      exact t7 _ _ _ e
    · exact t2 _ _ e
    · exact t4 _ _ e
    · obtain ⟨rfl,e⟩ := e
      exact t8 _ _ _ e

theorem coreArc_injective : Function.Injective (coreArc : CoreData r M → _) := by
  have t1 : ∀ A c c', hubB A c = hubB A c' → hubG A c = hubG A c' → c = c' := by decide
  have t2 : ∀ B d d', pageD B d = pageD B d' → pageH B d = pageH B d' → d = d' := by decide
  rintro ⟨A,x⟩ ⟨A',x'⟩ e
  have ev : ∀ a b, coreArc (A,x) a b = coreArc (A',x') a b := fun a b => by rw [e]
  have hA : A = A' := ev .u .v
  subst hA
  congr 1
  funext i
  have hc : (x i).1 = (x' i).1 := t1 A _ _ (ev .u (.h i)) (ev .v (.h i))
  refine Prod.ext hc (funext fun j => ?_)
  have h1 := ev .u (.y i j)
  have h2 := ev (.y i j) (.h i)
  simp only [coreArc, decide_true, Bool.true_and] at h1 h2
  rw [← hc] at h1 h2
  exact t2 _ _ _ h1 h2

theorem coreArc_surjective {E : Core r M → Core r M → Bool} (hE : Good (Core.graph r M) E) :
    ∃ ω, coreArc ω = E := by
  obtain ⟨o,rank,inc⟩ := hE
  have t1 : ∀ A B G : Bool, ¬ (A = true ∧ G = true ∧ B = false) →
      ¬ (A = false ∧ G = false ∧ B = true) → ∃ c, hubB A c = B ∧ hubG A c = G := by decide
  have t2 : ∀ B D H : Bool, ¬ (B = true ∧ H = false ∧ D = false) →
      ¬ (D = true ∧ H = true ∧ B = false) → ∃ d, pageD B d = D ∧ pageH B d = H := by decide
  have rev : ∀ a b, Core.edge a b → E b a = !E a b := by
    intro a b ab
    obtain ⟨p,q⟩ := o a b
    have := p.mp (Or.inl ab)
    cases h1 : E a b <;> cases h2 : E b a <;> simp_all
  have non : ∀ a b, ¬ Core.edge a b → ¬ Core.edge b a → E a b = false := by
    intro a b n1 n2
    by_contra h
    exact ((o a b).1.mpr (Or.inl (by simpa using h))).elim n1 n2
  have hub : ∀ i : Fin r, ∃ c, hubB (E .u .v) c = E .u (.h i) ∧ hubG (E .u .v) c = E .v (.h i) := by
    intro i
    apply t1
    · rintro ⟨a,g,b⟩
      have b' : E (.h i) .u = true := by rw [rev .u (.h i) trivial, b]; rfl
      linarith [inc _ _ a, inc _ _ g, inc _ _ b']
    · rintro ⟨a,g,b⟩
      have a' : E .v .u = true := by rw [rev .u .v trivial, a]; rfl
      have g' : E (.h i) .v = true := by rw [rev .v (.h i) trivial, g]; rfl
      linarith [inc _ _ a', inc _ _ g', inc _ _ b]
  choose c hc using hub
  have page : ∀ (i : Fin r) (j : Fin (M i)), ∃ d,
      pageD (hubB (E .u .v) (c i)) d = E .u (.y i j) ∧
      pageH (hubB (E .u .v) (c i)) d = E (.y i j) (.h i) := by
    intro i j
    rw [(hc i).1]
    apply t2
    · rintro ⟨b,h,d⟩
      have h' : E (.h i) (.y i j) = true := by rw [rev (.y i j) (.h i) rfl, h]; rfl
      have d' : E (.y i j) .u = true := by rw [rev .u (.y i j) trivial, d]; rfl
      linarith [inc _ _ b, inc _ _ h', inc _ _ d']
    · rintro ⟨d,h,b⟩
      have b' : E (.h i) .u = true := by rw [rev .u (.h i) trivial, b]; rfl
      linarith [inc _ _ d, inc _ _ h, inc _ _ b']
  choose d hd using page
  refine ⟨(E .u .v, fun i => (c i, d i)), ?_⟩
  funext a b
  cases a <;> cases b <;> simp only [coreArc]
  · exact (non _ _ id id).symm
  · exact (hd _ _).1
  · exact (hc _).1
  · exact (rev .u .v trivial).symm
  · exact (non _ _ id id).symm
  · exact (non _ _ id id).symm
  · exact (hc _).2
  · rw [(hd _ _).1]; exact (rev .u (.y _ _) trivial).symm
  · exact (non _ _ id id).symm
  · exact (non _ _ id id).symm
  · rename_i i j i'
    by_cases e : i = i'
    · subst e; simpa using (hd i j).2
    · simpa [e] using (non _ _ (show ¬ Core.edge (.y i j) (.h i') from e) id).symm
  · rw [(hc _).1]; exact (rev .u (.h _) trivial).symm
  · rw [(hc _).2]; exact (rev .v (.h _) trivial).symm
  · rename_i i' i j
    by_cases e : i = i'
    · subst e
      have := rev (.y i j) (.h i) rfl
      rw [this, (hd i j).2]; simp
    · simpa [e] using (non _ _ id (show ¬ Core.edge (.y i j) (.h i') from e)).symm
  · exact (non _ _ id id).symm

theorem earlyValue_eq_sum {V : Type*} [Fintype V] [LinearOrder V] (E : V → V → Bool) (v : V) :
    earlyValue E v = ∑ x, if x < v ∧ E x v = true then 1 else 0 := by
  rw [earlyValue, Finset.card_filter]

theorem early_u (ω : CoreData r M) : earlyValue (coreArc ω) .u = 0 := by
  rw [earlyValue, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun x _ h => absurd h.1 (not_lt.mpr (Core.u_le x))

theorem early_v (ω : CoreData r M) : earlyValue (coreArc ω) .v = ω.1.toNat := by
  rw [earlyValue_eq_sum, Core.sum_eq]
  simp [Core.lt_iff, Core.key, Prod.Lex.toLex_lt_toLex, coreArc, Bool.toNat, Bool.cond_eq_ite]

theorem early_y (ω : CoreData r M) (i : Fin r) (j : Fin (M i)) :
    earlyValue (coreArc ω) (.y i j) = (pageD (hubB ω.1 (ω.2 i).1) ((ω.2 i).2 j)).toNat := by
  rw [earlyValue_eq_sum, Core.sum_eq]
  simp [Core.lt_iff, Core.key, Prod.Lex.toLex_lt_toLex, coreArc, Bool.toNat, Bool.cond_eq_ite]

theorem early_h (ω : CoreData r M) (i : Fin r) :
    earlyValue (coreArc ω) (.h i) = hubValue ω.1 (ω.2 i) := by
  have inner : ∀ k : Fin r, (∑ j : Fin (M k), if k = i ∧
      pageH (hubB ω.1 (ω.2 k).1) ((ω.2 k).2 j) = true then 1 else 0) =
      if k = i then ∑ j : Fin (M k), (if pageH (hubB ω.1 (ω.2 k).1) ((ω.2 k).2 j) = true
        then 1 else 0) else 0 := by
    intro k
    by_cases e : k = i <;> simp [e]
  rw [earlyValue_eq_sum, Core.sum_eq]
  simp only [Core.lt_iff, Core.key, Prod.Lex.toLex_lt_toLex, coreArc, Bool.and_eq_true,
    decide_eq_true_eq]
  simp only [show (0:ℕ) < 3 by norm_num, show (1:ℕ) < 3 by norm_num, show (2:ℕ) < 3 by norm_num,
    true_or, true_and, inner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [hubValue, Bool.toNat, Bool.cond_eq_ite]

/-- The positive early indegrees of the orientation given by the choices. -/
def coreValues (ω : CoreData r M) : Finset ℕ :=
  (insert ω.1.toNat ((Finset.univ.image fun i => hubValue ω.1 (ω.2 i)) ∪
    Finset.univ.biUnion fun i => Finset.univ.image fun j =>
      (pageD (hubB ω.1 (ω.2 i).1) ((ω.2 i).2 j)).toNat)).erase 0

theorem mem_coreValues (ω : CoreData r M) (k : ℕ) : k ∈ coreValues ω ↔ k ≠ 0 ∧
    (k = ω.1.toNat ∨ (∃ i, hubValue ω.1 (ω.2 i) = k) ∨
      ∃ i j, (pageD (hubB ω.1 (ω.2 i).1) ((ω.2 i).2 j)).toNat = k) := by
  simp [coreValues]

theorem values_coreArc (ω : CoreData r M) : positiveValues (coreArc ω) = coreValues ω := by
  ext k
  rw [mem_positiveValues, mem_coreValues]
  refine and_congr_right fun k0 => ⟨?_,?_⟩
  · rintro ⟨x,hx⟩
    cases x with
    | u => rw [early_u] at hx; exact absurd hx.symm k0
    | v => rw [early_v] at hx; exact Or.inl hx.symm
    | y i j => rw [early_y] at hx; exact Or.inr (Or.inr ⟨i,j,hx⟩)
    | h i => rw [early_h] at hx; exact Or.inr (Or.inl ⟨i,hx⟩)
  · rintro (hx | ⟨i,hx⟩ | ⟨i,j,hx⟩)
    · exact ⟨.v, (early_v ω).trans hx.symm⟩
    · exact ⟨.h i, (early_h ω i).trans hx⟩
    · exact ⟨.y i j, (early_y ω i j).trans hx⟩

theorem sum_core {N : Type*} [AddCommMonoid N] (g : Finset ℕ → N) :
    ∑ E ∈ goodSet (Core.graph r M), g (positiveValues E) =
      ∑ ω : CoreData r M, g (coreValues ω) := by
  symm
  refine Finset.sum_nbij coreArc ?_ coreArc_injective.injOn ?_ ?_
  · intro ω _
    exact (mem_goodSet _ _).mpr (good_coreArc ω)
  · intro E hE
    obtain ⟨ω,h⟩ := coreArc_surjective ((mem_goodSet _ _).mp hE)
    exact ⟨ω, by simp, h⟩
  · intro ω _
    rw [values_coreArc]

end GraphicalDistFamily

-- ==== from Conjectures.GraphicalDistFamily.Star ====
/-! The stars at the first vertex, the graphs of the infinite family, and their
elimination order. -/

namespace GraphicalDistFamily

/-- `R` stars. Star `s` has centre `c s`, leaves `l s k`, and one more leaf, the
common vertex `root`. -/
inductive Star (R L : ℕ) : Type
  | root : Star R L
  | l (s : Fin R) (k : Fin L) : Star R L
  | c (s : Fin R) : Star R L

namespace Star

variable {R L : ℕ}

/-- The vertex type as a sum type. -/
def equivSum (R L : ℕ) : Star R L ≃ Unit ⊕ ((Fin R × Fin L) ⊕ Fin R) where
  toFun
    | root => .inl ()
    | l s k => .inr (.inl (s,k))
    | c s => .inr (.inr s)
  invFun
    | .inl _ => root
    | .inr (.inl p) => l p.1 p.2
    | .inr (.inr s) => c s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _|(_|_) <;> rfl

instance : Fintype (Star R L) := Fintype.ofEquiv _ (equivSum R L).symm

theorem sum_eq {N : Type*} [AddCommMonoid N] (f : Star R L → N) :
    ∑ x, f x = f root + (∑ s, ∑ k, f (l s k) + ∑ s, f (c s)) := by
  rw [← (equivSum R L).symm.sum_comp]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, equivSum]

/-- The vertex order: the common vertex, all other leaves, all centres. -/
def key : Star R L → ℕ ×ₗ (ℕ ×ₗ ℕ)
  | root => toLex (0, toLex (0,0))
  | l s k => toLex (4, toLex (s.val,k.val))
  | c s => toLex (5, toLex (s.val,0))

theorem key_injective : Function.Injective (key : Star R L → _) := by
  intro a b e
  cases a <;> cases b <;> simp [key, Prod.ext_iff, Fin.val_inj] at e ⊢ <;> exact e

noncomputable instance : LinearOrder (Star R L) := LinearOrder.lift' key key_injective

theorem lt_iff (a b : Star R L) : a < b ↔ key a < key b := Iff.rfl

theorem root_le (x : Star R L) : root ≤ x := by
  change key root ≤ key x
  cases x <;> simp [key, Prod.Lex.toLex_le_toLex]

/-- Edges, written from the smaller to the larger vertex. -/
def edge : Star R L → Star R L → Prop
  | root, c _ => True
  | l s _, c s' => s = s'
  | _, _ => False

/-- The union of the stars. -/
def graph (R L : ℕ) : SimpleGraph (Star R L) where
  Adj a b := edge a b ∨ edge b a
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨fun a e => by cases a <;> simp [edge] at e⟩

end Star

/-- The directions of the edges of one star. The value at `none` belongs to the edge
at the common vertex. -/
abbrev Pattern (L : ℕ) := Option (Fin L) → Bool

/-- The early indegree of a centre. -/
def patternValue {L : ℕ} (p : Pattern L) : ℕ := ∑ o, (p o).toNat

variable {R L : ℕ}

/-- The orientation of the stars given by the directions. -/
def starArc (σ : Fin R → Pattern L) : Star R L → Star R L → Bool
  | .root, .c s => σ s none
  | .c s, .root => !σ s none
  | .l s k, .c s' => decide (s = s') && σ s (some k)
  | .c s', .l s k => decide (s = s') && !σ s (some k)
  | _, _ => false

/-- An explicit rank that increases along every arc. -/
def starRank (σ : Fin R → Pattern L) : Star R L → ℤ
  | .root => 0
  | .c s => if σ s none then 10 else -10
  | .l s k => (if σ s none then 10 else -10) + if σ s (some k) then -1 else 1

theorem good_starArc (σ : Fin R → Pattern L) : Good (Star.graph R L) (starArc σ) := by
  constructor
  · intro a b
    cases a <;> cases b <;> simp [Star.graph, Star.edge, starArc] <;>
      (generalize σ _ (some _) = z; cases z <;> simp +contextual [eq_comm])
  · refine ⟨starRank σ, ?_⟩
    intro a b e
    cases a <;> cases b <;> simp only [starArc, starRank, Bool.false_eq_true, Bool.not_eq_true',
      Bool.and_eq_true, decide_eq_true_eq] at e ⊢
    · simp [e]
    · obtain ⟨rfl,e⟩ := e
      simp [e]
    · simp [e]
    · obtain ⟨rfl,e⟩ := e
      simp [e]

theorem starArc_injective : Function.Injective (starArc : (Fin R → Pattern L) → _) := by
  intro σ σ' e
  have ev : ∀ a b, starArc σ a b = starArc σ' a b := fun a b => by rw [e]
  funext s o
  cases o with
  | none => exact ev .root (.c s)
  | some k => simpa [starArc] using ev (.l s k) (.c s)

theorem starArc_surjective {E : Star R L → Star R L → Bool} (hE : Good (Star.graph R L) E) :
    ∃ σ, starArc σ = E := by
  obtain ⟨o,-⟩ := hE
  have rev : ∀ a b, Star.edge a b → E b a = !E a b := by
    intro a b ab
    obtain ⟨p,q⟩ := o a b
    have := p.mp (Or.inl ab)
    cases h1 : E a b <;> cases h2 : E b a <;> simp_all
  have non : ∀ a b, ¬ Star.edge a b → ¬ Star.edge b a → E a b = false := by
    intro a b n1 n2
    by_contra h
    exact ((o a b).1.mpr (Or.inl (by simpa using h))).elim n1 n2
  refine ⟨fun s k => k.elim (E .root (.c s)) fun k => E (.l s k) (.c s), ?_⟩
  funext a b
  cases a <;> cases b <;> simp only [starArc, Option.elim]
  · exact (non _ _ id id).symm
  · exact (non _ _ id id).symm
  · exact (non _ _ id id).symm
  · exact (non _ _ id id).symm
  · rename_i s k s'
    by_cases e : s = s'
    · subst e; simp
    · simpa [e] using (non _ _ (show ¬ Star.edge (.l s k) (.c s') from e) id).symm
  · exact (rev .root (.c _) trivial).symm
  · rename_i s' s k
    by_cases e : s = s'
    · subst e; simpa using (rev (.l s k) (.c s) rfl).symm
    · simpa [e] using (non _ _ id (show ¬ Star.edge (.l s k) (.c s') from e)).symm
  · exact (non _ _ id id).symm

theorem early_root (σ : Fin R → Pattern L) : earlyValue (starArc σ) .root = 0 := by
  rw [earlyValue, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun x _ h => absurd h.1 (not_lt.mpr (Star.root_le x))

theorem early_l (σ : Fin R → Pattern L) (s : Fin R) (k : Fin L) :
    earlyValue (starArc σ) (.l s k) = 0 := by
  rw [earlyValue_eq_sum, Star.sum_eq]
  simp [Star.lt_iff, Star.key, Prod.Lex.toLex_lt_toLex, starArc]

theorem early_c (σ : Fin R → Pattern L) (s : Fin R) :
    earlyValue (starArc σ) (.c s) = patternValue (σ s) := by
  have inner : ∀ t : Fin R, (∑ k : Fin L, if t = s ∧ σ t (some k) = true then 1 else 0) =
      if t = s then ∑ k : Fin L, (if σ t (some k) = true then 1 else 0) else 0 := by
    intro t
    by_cases e : t = s <;> simp [e]
  rw [earlyValue_eq_sum, Star.sum_eq]
  simp only [Star.lt_iff, Star.key, Prod.Lex.toLex_lt_toLex, starArc, Bool.and_eq_true,
    decide_eq_true_eq]
  simp only [show (0:ℕ) < 5 by norm_num, show (4:ℕ) < 5 by norm_num,
    true_or, true_and, inner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [patternValue, Fintype.sum_option]
  simp [Bool.toNat, Bool.cond_eq_ite]

/-- The positive early indegrees in the stars. -/
def starValues (σ : Fin R → Pattern L) : Finset ℕ :=
  (Finset.univ.image fun s => patternValue (σ s)).erase 0

theorem mem_starValues (σ : Fin R → Pattern L) (k : ℕ) :
    k ∈ starValues σ ↔ k ≠ 0 ∧ ∃ s, patternValue (σ s) = k := by simp [starValues]

theorem values_starArc (σ : Fin R → Pattern L) : positiveValues (starArc σ) = starValues σ := by
  ext k
  rw [mem_positiveValues, mem_starValues]
  refine and_congr_right fun k0 => ⟨?_,?_⟩
  · rintro ⟨x,hx⟩
    cases x with
    | root => rw [early_root] at hx; exact absurd hx.symm k0
    | l s j => rw [early_l] at hx; exact absurd hx.symm k0
    | c s => rw [early_c] at hx; exact ⟨s,hx⟩
  · rintro ⟨s,hx⟩
    exact ⟨.c s, (early_c σ s).trans hx⟩

theorem sum_star {N : Type*} [AddCommMonoid N] (g : Finset ℕ → N) :
    ∑ E ∈ goodSet (Star.graph R L), g (positiveValues E) =
      ∑ σ : Fin R → Pattern L, g (starValues σ) := by
  symm
  refine Finset.sum_nbij starArc ?_ starArc_injective.injOn ?_ ?_
  · intro σ _
    exact (mem_goodSet _ _).mpr (good_starArc σ)
  · intro E hE
    obtain ⟨σ,h⟩ := starArc_surjective ((mem_goodSet _ _).mp hE)
    exact ⟨σ, by simp, h⟩
  · intro σ _
    rw [values_starArc]

/-! ### The graphs of the family -/

/-- The core followed by the other leaves and the centres of the stars. -/
inductive Fam (r : ℕ) (M : Fin r → ℕ) (R L : ℕ) : Type
  | core (x : Core r M) : Fam r M R L
  | l (s : Fin R) (k : Fin L) : Fam r M R L
  | c (s : Fin R) : Fam r M R L

namespace Fam

variable {r : ℕ} {M : Fin r → ℕ}

/-- The vertex type as a sum type. -/
def equivSum (r : ℕ) (M : Fin r → ℕ) (R L : ℕ) :
    Fam r M R L ≃ Core r M ⊕ ((Fin R × Fin L) ⊕ Fin R) where
  toFun
    | core x => .inl x
    | l s k => .inr (.inl (s,k))
    | c s => .inr (.inr s)
  invFun
    | .inl x => core x
    | .inr (.inl p) => l p.1 p.2
    | .inr (.inr s) => c s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _|(_|_) <;> rfl

instance : Fintype (Fam r M R L) := Fintype.ofEquiv _ (equivSum r M R L).symm

/-- The stars inside the graph, with their common vertex at `u`. -/
def ofStar : Star R L → Fam r M R L
  | .root => core .u
  | .l s k => l s k
  | .c s => c s

/-- The vertex order: the core, then the other leaves, then the centres. -/
def key : Fam r M R L → ℕ ×ₗ (ℕ ×ₗ ℕ)
  | core x => x.key
  | l s k => toLex (4, toLex (s.val,k.val))
  | c s => toLex (5, toLex (s.val,0))

theorem key_ofStar (x : Star R L) : key (ofStar x : Fam r M R L) = x.key := by
  cases x <;> rfl

theorem key_injective : Function.Injective (key : Fam r M R L → _) := by
  intro a b e
  cases a <;> cases b
  · exact congrArg core (Core.key_injective e)
  · rename_i x _ _; cases x <;> simp [key, Core.key] at e
  · rename_i x _; cases x <;> simp [key, Core.key] at e
  · rename_i x; cases x <;> simp [key, Core.key] at e
  · simp [key, Fin.val_inj] at e ⊢; exact e
  · simp [key] at e
  · rename_i x; cases x <;> simp [key, Core.key] at e
  · simp [key] at e
  · simp [key, Fin.val_inj] at e ⊢; exact e

noncomputable instance : LinearOrder (Fam r M R L) := LinearOrder.lift' key key_injective

/-- Edges, written from the smaller to the larger vertex. -/
def edge : Fam r M R L → Fam r M R L → Prop
  | core x, core y => Core.edge x y
  | core .u, c _ => True
  | l s _, c s' => s = s'
  | _, _ => False

/-- The glued graph. -/
def graph (r : ℕ) (M : Fin r → ℕ) (R L : ℕ) : SimpleGraph (Fam r M R L) where
  Adj a b := edge a b ∨ edge b a
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨fun a e => by
    cases a
    · exact (Core.graph r M).loopless.irrefl _ e
    · simp [edge] at e
    · simp [edge] at e⟩

theorem isWedge : IsWedge (graph r M R L) (Core.graph r M) (Star.graph R L) core ofStar
    .u .root where
  mono₁ _ _ h := h
  mono₂ a b h := by
    change key (ofStar a) < key (ofStar b)
    rw [key_ofStar, key_ofStar]; exact h
  least₁ := Core.u_le
  least₂ := Star.root_le
  root := rfl
  meet a b e := by
    cases b <;> simp [ofStar] at e ⊢
    exact e
  cover x := by
    cases x with
    | core x => exact Or.inl ⟨x,rfl⟩
    | l s k => exact Or.inr ⟨.l s k,rfl⟩
    | c s => exact Or.inr ⟨.c s,rfl⟩
  adj₁ _ _ := Iff.rfl
  adj₂ a b := by
    cases a <;> cases b <;> simp [graph, Star.graph, ofStar, edge, Star.edge, Core.edge]
  cross a b e := by
    cases a <;> cases b <;> simp [graph, ofStar, edge, Core.edge] at e ⊢

/-- The elimination position: leaves, centres, pages, hubs, `v`, `u`. -/
def position : Fam r M R L → ℕ
  | l _ _ => 0
  | c _ => 1
  | core (.y _ _) => 2
  | core (.h _) => 3
  | core .v => 4
  | core .u => 5

theorem position_ne (a b : Fam r M R L) (h : (graph r M R L).Adj a b) :
    position a ≠ position b := by
  rcases a with (_|_|_|_)|_|_ <;> rcases b with (_|_|_|_)|_|_ <;>
    simp [graph, edge, Core.edge, position] at h ⊢

/-- The later neighbours of a vertex are at most two adjacent vertices. -/
theorem later (x : Fam r M R L) : ∃ a b, (∀ y, (graph r M R L).Adj x y →
    position x < position y → y = a ∨ y = b) ∧ (a = b ∨ (graph r M R L).Adj a b) := by
  rcases x with (_|_|⟨i,j⟩|i)|⟨s,k⟩|s
  · refine ⟨core .u, core .u, ?_, Or.inl rfl⟩
    rintro ((_|_|_|_)|_|_) <;> simp [graph, edge, Core.edge, position]
  · refine ⟨core .u, core .u, ?_, Or.inl rfl⟩
    rintro ((_|_|_|_)|_|_) <;> simp [graph, edge, Core.edge, position]
  · refine ⟨core .u, core (.h i), ?_, Or.inr (Or.inl trivial)⟩
    rintro ((_|_|_|_)|_|_) <;> simp +contextual [graph, edge, Core.edge, position]
  · refine ⟨core .u, core .v, ?_, Or.inr (Or.inl trivial)⟩
    rintro ((_|_|_|_)|_|_) <;> simp [graph, edge, Core.edge, position]
  · refine ⟨c s, c s, ?_, Or.inl rfl⟩
    rintro ((_|_|_|_)|_|_) <;> simp +contextual [graph, edge, position]
  · refine ⟨core .u, core .u, ?_, Or.inl rfl⟩
    rintro ((_|_|_|_)|_|_) <;> simp [graph, edge, position]

theorem connected : (graph r M R L).Connected := by
  have base : ∀ x, (graph r M R L).Reachable (core .u) x := by
    have hc : ∀ s, (graph r M R L).Reachable (core .u) (c s) := fun s =>
      SimpleGraph.Adj.reachable (Or.inl trivial)
    rintro ((_|_|⟨i,j⟩|i)|⟨s,k⟩|s)
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (Or.inl trivial)
    · exact SimpleGraph.Adj.reachable (Or.inl trivial)
    · exact SimpleGraph.Adj.reachable (Or.inl trivial)
    · exact (hc s).trans (SimpleGraph.Adj.reachable (Or.inr rfl))
    · exact hc s
  have : Nonempty (Fam r M R L) := ⟨core .u⟩
  exact ⟨fun x y => (base x).symm.trans (base y)⟩

end Fam

/-- An elimination position that separates adjacent vertices gives a permutation. -/
theorem chordal_of_position {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → ℕ)
    (ne : ∀ a b, G.Adj a b → p a ≠ p b)
    (later : ∀ x, ∃ a b, (∀ y, G.Adj x y → p x < p y → y = a ∨ y = b) ∧ (a = b ∨ G.Adj a b))
    (tri : ∃ u v w : Fin n, G.Adj u v ∧ G.Adj v w ∧ G.Adj w u) : ChordalWidthTwo G := by
  refine ⟨⟨(Tuple.sort p).symm, fun x => ?_⟩, tri⟩
  have lt : ∀ y, G.Adj x y → (Tuple.sort p).symm x < (Tuple.sort p).symm y → p x < p y := by
    intro y a h
    have := Tuple.monotone_sort p h.le
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    exact lt_of_le_of_ne this (ne x y a)
  obtain ⟨a,b,hab,adj⟩ := later x
  constructor
  · have sub : {u | G.Adj x u ∧ (Tuple.sort p).symm x < (Tuple.sort p).symm u} ⊆
        ({a,b} : Set (Fin n)) := fun y hy => hab y hy.1 (lt y hy.1 hy.2)
    exact (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le _ _).trans (by simp))
  · intro u w xu xw hu hw uw
    rcases hab u xu (lt u xu hu) with rfl | rfl <;> rcases hab w xw (lt w xw hw) with rfl | rfl
    · exact absurd rfl uw
    · exact adj.resolve_left uw
    · exact (adj.resolve_left (Ne.symm uw)).symm
    · exact absurd rfl uw

/-- The number of vertices. -/
def order (r : ℕ) (M : Fin r → ℕ) (R L : ℕ) : ℕ := Fintype.card (Fam r M R L)

/-- The increasing enumeration of the vertices. -/
noncomputable def enum (r : ℕ) (M : Fin r → ℕ) (R L : ℕ) :
    Fin (order r M R L) ≃o Fam r M R L := Fintype.orderIsoFinOfCardEq _ rfl

/-- The graph of the family on an initial segment of the natural numbers. -/
noncomputable def familyGraph (r : ℕ) (M : Fin r → ℕ) (R L : ℕ) : SimpleGraph (Fin (order r M R L)) :=
  (Fam.graph r M R L).comap (enum r M R L)

variable {r : ℕ} {M : Fin r → ℕ}

theorem familyGraph_connected : (familyGraph r M R L).Connected :=
  (SimpleGraph.Iso.comap (enum r M R L).toEquiv (Fam.graph r M R L)).connected_iff.mpr
    Fam.connected

theorem familyGraph_chordal (hr : 0 < r) : ChordalWidthTwo (familyGraph r M R L) := by
  refine chordal_of_position _ (fun x => (enum r M R L x).position)
    (fun a b h => Fam.position_ne _ _ h) (fun x => ?_) ?_
  · obtain ⟨a,b,h,e⟩ := Fam.later (enum r M R L x)
    refine ⟨(enum r M R L).symm a, (enum r M R L).symm b, fun y hy lt => ?_, ?_⟩
    · rw [(enum r M R L).eq_symm_apply, (enum r M R L).eq_symm_apply]
      exact h _ hy lt
    · rcases e with e | e
      · exact Or.inl (by rw [e])
      · refine Or.inr ?_
        simpa [familyGraph] using e
  · refine ⟨(enum r M R L).symm (.core .u), (enum r M R L).symm (.core .v),
      (enum r M R L).symm (.core (.h ⟨0,hr⟩)), ?_, ?_, ?_⟩ <;>
      simp [familyGraph, Fam.graph, Fam.edge, Core.edge]

theorem familyGraph_isWedge : IsWedge (familyGraph r M R L) (Core.graph r M) (Star.graph R L)
    (fun x => (enum r M R L).symm (.core x)) (fun x => (enum r M R L).symm (Fam.ofStar x))
    .u .root where
  mono₁ _ _ h := (enum r M R L).symm.strictMono (Fam.isWedge.mono₁ h)
  mono₂ _ _ h := (enum r M R L).symm.strictMono (Fam.isWedge.mono₂ h)
  least₁ := Core.u_le
  least₂ := Star.root_le
  root := rfl
  meet a b e := Fam.isWedge.meet a b ((enum r M R L).symm.injective e)
  cover x := by
    rcases Fam.isWedge.cover (enum r M R L x) with ⟨a,h⟩ | ⟨a,h⟩
    · exact Or.inl ⟨a, by rw [h]; simp⟩
    · exact Or.inr ⟨a, by rw [h]; simp⟩
  adj₁ a b := by simpa [familyGraph] using Fam.isWedge.adj₁ a b
  adj₂ a b := by simpa [familyGraph] using Fam.isWedge.adj₂ a b
  cross a b e := Fam.isWedge.cross a b (by simpa [familyGraph] using e)

/-- The orientation sum of a graph of the family over independent choices. -/
theorem dist_familyGraph : distPolynomial (familyGraph r M R L) =
    ∑ ω : CoreData r M, ∑ σ : Fin R → Pattern L,
      Polynomial.X^(coreValues ω ∪ starValues σ).card := by
  rw [distPolynomial_eq, sum_wedge familyGraph_isWedge (fun S => Polynomial.X^S.card)]
  rw [sum_core (fun S => ∑ E₂ ∈ goodSet (Star.graph R L),
    (Polynomial.X^(S ∪ positiveValues E₂).card : Polynomial ℂ))]
  exact Finset.sum_congr rfl fun ω _ =>
    sum_star (fun S => (Polynomial.X^(coreValues ω ∪ S).card : Polynomial ℂ))

end GraphicalDistFamily

-- ==== from Conjectures.GraphicalDistFamily.Limit ====
/-! Nonreal roots under coefficientwise limits, and averages of monomials over
finite sets. -/

namespace GraphicalDistFamily

open Polynomial Filter Topology

/-- There are `r` distinct nonreal roots. -/
def NonrealRoots (F : ℂ[X]) (r : ℕ) : Prop :=
  ∃ z : Fin r → ℂ, Function.Injective z ∧ ∀ i, F.eval (z i) = 0 ∧ (z i).im ≠ 0

theorem root_near (F : ℂ[X]) (G : ℕ → ℂ[X]) (hF : F ≠ 0)
    (deg : ∀ k, (G k).natDegree ≤ F.natDegree)
    (lim : ∀ i, Tendsto (fun k => (G k).coeff i) atTop (𝓝 (F.coeff i)))
    (a : ℂ) (ha : F.eval a = 0) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∃ b, (G k).eval b = 0 ∧ ‖a - b‖ < δ := by
  set N := F.natDegree with hN
  set c := F.leadingCoeff with hc
  have c0 : c ≠ 0 := leadingCoeff_ne_zero.mpr hF
  have Npos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · obtain ⟨x,hx⟩ := natDegree_eq_zero.mp h
      rw [← hx, eval_C] at ha
      exact absurd (by rw [← hx, ha, C_0]) hF
    · exact h
  have limN : Tendsto (fun k => (G k).coeff N) atTop (𝓝 c) := lim N
  have top : ∀ᶠ k in atTop, (G k).coeff N ≠ 0 := limN.eventually_ne c0
  set m := max ‖a‖ 1 with hm
  have mpos : 0 < m := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ε : ℝ := (δ/m)^N/(N+1) with hε
  have εpos : 0 < ε := by positivity
  have close : ∀ᶠ k in atTop, ∀ i ∈ Finset.range (N+1),
      ‖((G k).coeff N)⁻¹ * (G k).coeff i - c⁻¹ * F.coeff i‖ < ε := by
    rw [Finset.eventually_all]
    intro i _
    have := (limN.inv₀ c0).mul (lim i)
    have := (tendsto_iff_norm_sub_tendsto_zero.mp this)
    exact this.eventually_lt_const εpos
  filter_upwards [top, close] with k hk hcl
  have dk : (G k).natDegree = N := le_antisymm (deg k) (le_natDegree_of_ne_zero hk)
  have lk : (G k).leadingCoeff = (G k).coeff N := by rw [leadingCoeff, dk]
  have Gk0 : G k ≠ 0 := fun h => hk (by rw [h, coeff_zero])
  let f := C c⁻¹ * F
  let g := C ((G k).coeff N)⁻¹ * G k
  have fm : f.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← hc, inv_mul_cancel₀ c0]
  have gm : g.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, lk, inv_mul_cancel₀ hk]
  have fd : f.natDegree = N := natDegree_C_mul (inv_ne_zero c0)
  have gd : g.natDegree = N := (natDegree_C_mul (inv_ne_zero hk)).trans dk
  obtain ⟨b,hb,hab⟩ := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (f := f) (g := g) εpos
    (a := a) (by simp [f, ha]) fm gm (gd.trans fd.symm) (by
      intro i
      by_cases hi : i < N+1
      · simpa [f,g] using hcl i (Finset.mem_range.mpr hi)
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
        simpa using εpos) (IsAlgClosed.splits g)
  refine ⟨b, ?_, ?_⟩
  · have := (mem_roots'.mp hb).2
    simpa [g, IsRoot, hk] using this
  · rw [fd] at hab
    have e : ((N:ℝ)+1)*ε = (δ/m)^N := by rw [hε]; field_simp
    rw [e, Real.pow_rpow_inv_natCast (by positivity) Npos.ne', ← hm,
      div_mul_cancel₀ _ mpos.ne'] at hab
    exact hab

/-- Distinct nonreal roots persist under coefficientwise limits of bounded degree. -/
theorem NonrealRoots.eventually {F : ℂ[X]} {G : ℕ → ℂ[X]} {r : ℕ} (hF : F ≠ 0)
    (deg : ∀ k, (G k).natDegree ≤ F.natDegree)
    (lim : ∀ i, Tendsto (fun k => (G k).coeff i) atTop (𝓝 (F.coeff i)))
    (h : NonrealRoots F r) : ∀ᶠ k in atTop, NonrealRoots (G k) r := by
  obtain ⟨z,inj,hz⟩ := h
  have sep : ∃ δ > 0, (∀ i, δ ≤ |(z i).im|) ∧ ∀ i j, i ≠ j → 2*δ ≤ ‖z i - z j‖ := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, δ ≤ |(z i).im| := by
      rw [eventually_all]
      intro i
      exact nhdsWithin_le_nhds (eventually_le_nhds (abs_pos.mpr (hz i).2))
    have h2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → 2*δ ≤ ‖z i - z j‖ := by
      rw [eventually_all]
      intro i
      rw [eventually_all]
      intro j
      by_cases e : i = j
      · exact Eventually.of_forall fun _ n => absurd e n
      · have p : 0 < ‖z i - z j‖/2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne e)))
        filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds p)] with δ hd _
        linarith
    obtain ⟨δ,⟨a,b⟩,c⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨δ,c,a,b⟩
  obtain ⟨δ,δpos,him,hsep⟩ := sep
  have ev : ∀ᶠ k in atTop, ∀ i, ∃ b, (G k).eval b = 0 ∧ ‖z i - b‖ < δ := by
    rw [eventually_all]
    exact fun i => root_near F G hF deg lim (z i) (hz i).1 δ δpos
  filter_upwards [ev] with k hk
  choose w hw using hk
  refine ⟨w, ?_, fun i => ⟨(hw i).1, ?_⟩⟩
  · intro i j e
    by_contra ne
    have a := (hw i).2
    have b := (hw j).2
    rw [← e] at b
    have : ‖z i - z j‖ ≤ ‖z i - w i‖ + ‖z j - w i‖ := by
      rw [show z i - z j = (z i - w i) - (z j - w i) by ring]
      exact norm_sub_le _ _
    linarith [hsep i j ne]
  · intro zero
    have a := (hw i).2
    have b := Complex.abs_im_le_norm (z i - w i)
    rw [Complex.sub_im, zero, sub_zero] at b
    linarith [him i]

/-- The average of `X ^ K` over a finite type. -/
noncomputable def avg {Ω : Type*} [Fintype Ω] (K : Ω → ℕ) : ℂ[X] :=
  C ((Fintype.card Ω : ℂ)⁻¹) * ∑ ω, X^(K ω)

theorem avg_natDegree {Ω : Type*} [Fintype Ω] (K : Ω → ℕ) (n : ℕ) (h : ∀ ω, K ω ≤ n) :
    (avg K).natDegree ≤ n := by
  refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun ω _ => ?_)
  simpa using h ω

/-- Two statistics that agree outside a set have averages whose coefficients differ
by at most the proportion of that set. -/
theorem avg_coeff_sub {Ω : Type*} [Fintype Ω] (K K' : Ω → ℕ) (B : Finset Ω)
    (h : ∀ ω ∉ B, K ω = K' ω) (i : ℕ) :
    ‖(avg K).coeff i - (avg K').coeff i‖ ≤ (B.card : ℝ) / Fintype.card Ω := by
  classical
  have e : (avg K).coeff i - (avg K').coeff i = (Fintype.card Ω : ℂ)⁻¹ *
      ∑ ω ∈ B, ((X^(K ω) : ℂ[X]).coeff i - (X^(K' ω) : ℂ[X]).coeff i) := by
    rw [avg, avg, coeff_C_mul, coeff_C_mul, ← mul_sub, finsetSum_coeff, finsetSum_coeff,
      ← Finset.sum_sub_distrib]
    congr 1
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun ω _ hω => ?_
    rw [h ω hω, sub_self]
  rw [e, norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_one, ← Finset.sum_const]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [coeff_X_pow, coeff_X_pow]
  split_ifs <;> simp

theorem avg_limit {Ω : ℕ → Type*} [∀ k, Fintype (Ω k)] (K K' : ∀ k, Ω k → ℕ)
    (B : ∀ k, Finset (Ω k)) (h : ∀ᶠ k in atTop, ∀ ω ∉ B k, K k ω = K' k ω) (F : ℂ[X])
    (hF : ∀ k, avg (K' k) = F)
    (small : Tendsto (fun k => ((B k).card : ℝ) / Fintype.card (Ω k)) atTop (𝓝 0)) (i : ℕ) :
    Tendsto (fun k => (avg (K k)).coeff i) atTop (𝓝 (F.coeff i)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ small
  filter_upwards [h] with k hk
  have := avg_coeff_sub (K k) (K' k) (B k) hk i
  rwa [hF k] at this

theorem avg_prod {Ω S : Type*} [Fintype Ω] [Fintype S] [Nonempty S] (J : Ω → ℕ) (L : ℕ) :
    avg (fun p : Ω × S => L + J p.1) = X^L * avg J := by
  have s0 : (Fintype.card S : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg, avg, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, pow_add, ← Finset.mul_sum,
    Fintype.card_prod, Nat.cast_mul, mul_inv, nsmul_eq_mul]
  rw [C_mul, ← C_eq_natCast]
  calc _ = C ((Fintype.card Ω : ℂ)⁻¹) * (C ((Fintype.card S : ℂ)⁻¹) * C (Fintype.card S : ℂ)) *
        (X^L * ∑ ω, X^(J ω)) := by ring
    _ = _ := by rw [← C_mul, inv_mul_cancel₀ s0, C_1]; ring

/-- Functions into a finite type that miss a value. -/
theorem card_not_surjective_le {ι P : Type*} [Fintype ι] [DecidableEq ι] [Fintype P]
    [DecidableEq P] :
    (Finset.univ.filter (fun f : ι → P => ¬ Function.Surjective f)).card ≤
      Fintype.card P * (Fintype.card P - 1)^Fintype.card ι := by
  have sub : Finset.univ.filter (fun f : ι → P => ¬ Function.Surjective f) ⊆
      Finset.univ.biUnion fun p : P => Fintype.piFinset fun _ : ι => Finset.univ.erase p := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Surjective, not_forall,
      not_exists] at hf
    obtain ⟨p,hp⟩ := hf
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨p, fun i => Finset.mem_erase.mpr ⟨hp i, Finset.mem_univ _⟩⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  simp [Fintype.card_piFinset, Finset.card_erase_of_mem]

/-- As the number of coordinates grows, almost all functions are surjective. -/
theorem miss_tendsto (P : Type*) [Fintype P] [DecidableEq P] [Nonempty P] :
    Tendsto (fun R : ℕ => ((Finset.univ.filter
      (fun f : Fin R → P => ¬ Function.Surjective f)).card : ℝ) / Fintype.card (Fin R → P))
      atTop (𝓝 0) := by
  set p := Fintype.card P with hp
  have p1 : 1 ≤ p := Fintype.card_pos
  have q : (0:ℝ) < p := by exact_mod_cast p1
  have lim : Tendsto (fun R : ℕ => (p:ℝ) * (((p:ℝ)-1)/p)^R) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := ((p:ℝ)-1)/p)
      (div_nonneg (by simpa using p1) q.le) (by rw [div_lt_one q]; linarith)).const_mul (p:ℝ)
    simpa using this
  refine squeeze_zero (fun _ => by positivity) (fun R => ?_) lim
  have c := card_not_surjective_le (ι := Fin R) (P := P)
  rw [Fintype.card_fin, ← hp] at c
  have c' : ((Finset.univ.filter
      (fun f : Fin R → P => ¬ Function.Surjective f)).card : ℝ) ≤ p * ((p:ℝ)-1)^R := by
    have := (Nat.cast_le (α := ℝ)).mpr c
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub p1, Nat.cast_one] at this
  rw [Fintype.card_fun, Fintype.card_fin, ← hp, Nat.cast_pow, div_pow, ← mul_div_assoc]
  gcongr

/-- A statistic that equals `L + J` whenever the second component is surjective has the
law of `L + J` in the limit of many coordinates. -/
theorem cover_limit {Ω P : Type*} [Fintype Ω] [Nonempty Ω] [Fintype P] [DecidableEq P]
    [Nonempty P] (J : Ω → ℕ) (K : ∀ R : ℕ, Ω × (Fin R → P) → ℕ) (L : ℕ)
    (h : ∀ R p, Function.Surjective p.2 → K R p = L + J p.1) (i : ℕ) :
    Tendsto (fun R => (avg (K R)).coeff i) atTop (𝓝 ((X^L * avg J).coeff i)) := by
  refine avg_limit K (fun R p => L + J p.1)
    (fun R => Finset.univ ×ˢ Finset.univ.filter fun σ => ¬ Function.Surjective σ) ?_ _
    (fun R => avg_prod _ _) ?_ i
  · refine Eventually.of_forall fun R p hp => h R p ?_
    by_contra hs
    exact hp (Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩)
  · refine (miss_tendsto P).congr fun R => ?_
    have c0 : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_left _ _ c0]

/-- The second moment of a sum of independent choices with mean zero. -/
theorem second_moment (a : Fin 3 → ℤ) (h0 : ∑ x, a x = 0) (h1 : ∑ x, a x^2 = 6) (m : ℕ) :
    ∑ d : Fin m → Fin 3, (∑ j, a (d j))^2 = 2*m*3^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have lin : ∑ x, ∑ d : Fin m → Fin 3, (a x + ∑ j, a (d j))^2 =
        (∑ x, a x^2) * 3^m + 2 * (∑ x, a x) * (∑ d : Fin m → Fin 3, ∑ j, a (d j)) +
          3 * ∑ d : Fin m → Fin 3, (∑ j, a (d j))^2 := by
      simp only [add_sq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, ← Finset.mul_sum, ← Finset.sum_mul]
      simp only [nsmul_eq_mul, ← Finset.mul_sum]
      push_cast
      ring
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Fin 3)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ (n := m), Fin.cons_zero, Fin.cons_succ]
    rw [lin, h0, h1, ih]
    push_cast
    ring

end GraphicalDistFamily

-- ==== from Conjectures.GraphicalDistMixture ====
/-! The shared-edge limiting polynomial has exactly its degree in distinct
nonreal zeros at every positive even order. -/

namespace GraphicalDist

open Polynomial

noncomputable def mixture (K : Type*) [CommSemiring K] (r : ℕ) : K[X] :=
  (C 2 * X + 1)^r + (X + C 2)^r

theorem mixture_eval {K : Type*} [CommSemiring K] (r : ℕ) (z : K) :
    (mixture K r).eval z = (2*z+1)^r + (z+2)^r := by
  simp [mixture]

theorem mixture_degree (r : ℕ) : (mixture ℝ r).natDegree = r := by
  let a : ℝ[X] := C 2 * X + 1
  let b : ℝ[X] := X + C 2
  have da : a.natDegree ≤ 1 := by dsimp [a]; compute_degree
  have db : b.natDegree ≤ 1 := by dsimp [b]; compute_degree
  have acoeff : (a^r).coeff r = (2:ℝ)^r := by
    simpa [a, coeff_add, coeff_C_mul, coeff_one] using (coeff_pow_of_natDegree_le (m := r) da)
  have bcoeff : (b^r).coeff r = 1 := by
    simpa [b, coeff_add] using (coeff_pow_of_natDegree_le (m := r) db)
  change (a^r+b^r).natDegree=r
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply (natDegree_add_le _ _).trans
    rw [natDegree_pow, natDegree_pow]
    exact max_le (by nlinarith) (by nlinarith)
  · rw [coeff_add,acoeff,bcoeff]
    positivity

theorem mixture_positive (k : ℕ) (x : ℝ) : 0 < (mixture ℝ (2*k)).eval x := by
  rw [mixture_eval, Nat.mul_comm 2 k, pow_mul, pow_mul]
  by_cases zero : 2*x+1=0
  · have pos : 0 < x+2 := by linarith
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (pow_ne_zero _ zero)) (sq_nonneg _)

theorem mixture_map (r : ℕ) : (mixture ℝ r).map Complex.ofRealHom = mixture ℂ r := by
  simp [mixture]

theorem mixture_complex_degree (r : ℕ) : (mixture ℂ r).natDegree = r := by
  rw [← mixture_map, natDegree_map_eq_of_injective Complex.ofReal_injective, mixture_degree]

theorem mixture_derivative_eval (m : ℕ) (z : ℂ) :
    (mixture ℂ (m+1)).derivative.eval z =
      (m+1:ℂ)*(2*(2*z+1)^m+(z+2)^m) := by
  simp [mixture, derivative_pow, derivative_mul, eval_add, eval_mul, eval_pow]
  ring

theorem mixture_derivative_nonzero (m : ℕ) (z : ℂ)
    (root : (mixture ℂ (m+1)).IsRoot z) : (mixture ℂ (m+1)).derivative.eval z ≠ 0 := by
  change (mixture ℂ (m+1)).eval z=0 at root
  rw [mixture_eval] at root
  intro critical
  rw [mixture_derivative_eval] at critical
  have linear := (mul_eq_zero.mp critical).resolve_left (by exact_mod_cast Nat.succ_ne_zero m)
  have h : (-3:ℂ)*(2*z+1)^m=0 := by
    calc
      _ = ((2*z+1)^(m+1)+(z+2)^(m+1)) - (z+2)*(2*(2*z+1)^m+(z+2)^m) := by ring
      _ = 0 := by rw [root,linear]; ring
  have ha := (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hb : (z+2)^m=0 := by rw [ha, mul_zero, zero_add] at linear; exact linear
  have a := eq_zero_of_pow_eq_zero ha
  have b := eq_zero_of_pow_eq_zero hb
  have impossible : (-3:ℂ)=0 := by linear_combination a-2*b
  norm_num at impossible

theorem mixture_roots_nodup (m : ℕ) : (mixture ℂ (m+1)).roots.Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [count_roots]
  by_contra! high
  have hr := isRoot_iterate_derivative_of_lt_rootMultiplicity (t := z) (n := 0) (by omega : 0 < (mixture ℂ (m+1)).rootMultiplicity z)
  have hd := isRoot_iterate_derivative_of_lt_rootMultiplicity (t := z) (n := 1) high
  simp only [Function.iterate_zero, id_eq] at hr
  exact mixture_derivative_nonzero m z hr (by simpa [IsRoot] using hd)

theorem even_mixture_roots (k : ℕ) (hk : 0 < k) :
    (mixture ℂ (2*k)).roots.toFinset.card = 2*k ∧
      ∀ z ∈ (mixture ℂ (2*k)).roots, z.im ≠ 0 := by
  classical
  have order : 2*k = (2*k-1)+1 := by omega
  have simple : (mixture ℂ (2*k)).roots.Nodup := by nth_rw 1 [order]; exact mixture_roots_nodup _
  constructor
  · rw [Multiset.toFinset_card_of_nodup simple, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      mixture_complex_degree]
  · intro z hz im
    have cast : (z.re:ℂ)=z := Complex.ext rfl (by simpa using im.symm)
    have val := (isRoot_of_mem_roots hz).eq_zero
    rw [← cast, ← mixture_map, eval_map] at val
    change eval₂ Complex.ofRealHom (Complex.ofRealHom z.re) _ = 0 at val
    rw [eval₂_at_apply] at val
    exact (mixture_positive k z.re).ne' (Complex.ofReal_injective (by simpa using val))

end GraphicalDist

-- ==== from Conjectures.GraphicalDistFamily.Asymptotics ====
/-! The two limits. First the page numbers grow and the number of distinct hub
values above a threshold approaches a mixture of two binomial laws. Then the number
of stars grows and all values up to the threshold occur. -/

namespace GraphicalDistFamily

open Polynomial Filter Topology

/-- Page numbers `(r+1)m, ..., 2rm` for `m = 3q`. -/
def pages (r q : ℕ) (i : Fin r) : ℕ := (r+i.val+1)*(3*q)

/-- The number of hubs above `u`, that is, the number of true `hubB`. -/
def upper {r : ℕ} {M : Fin r → ℕ} (ω : CoreData r M) : ℕ :=
  (Finset.univ.filter fun i => hubB ω.1 (ω.2 i).1 = true).card

/-- The hub values above `L`. -/
def high {r : ℕ} {M : Fin r → ℕ} (L : ℕ) (ω : CoreData r M) : Finset ℕ :=
  (Finset.univ.image fun i => hubValue ω.1 (ω.2 i)).filter (L < ·)

/-! ### The law of the number of upper hubs -/

theorem sum_upper {r : ℕ} (M : Fin r → ℕ) :
    ∑ ω : CoreData r M, (X^(upper ω) : ℂ[X]) =
      C ((3:ℂ)^(∑ i, M i)) * GraphicalDist.mixture ℂ r := by
  have factor : ∀ (A : Bool) (i : Fin r), ∑ x : Hub (M i),
      (if hubB A x.1 = true then X else 1 : ℂ[X]) =
        C ((3:ℂ)^M i) * (if A then C 2 * X + 1 else X + C 2) := by
    intro A i
    have c2 : (C (2:ℂ) : ℂ[X]) = 2 := map_ofNat C 2
    have c3 : (C (3:ℂ) : ℂ[X]) = 3 := map_ofNat C 3
    rw [Fintype.sum_prod_type, C_pow, c2, c3]
    cases A <;> simp [hubB, Fin.sum_univ_three] <;> ring
  have mono : ∀ ω : CoreData r M, (X^(upper ω) : ℂ[X]) =
      ∏ i, (if hubB ω.1 (ω.2 i).1 = true then X else 1 : ℂ[X]) := by
    intro ω
    rw [Finset.prod_ite]; simp [upper]
  simp only [mono]
  rw [Fintype.sum_prod_type]
  have := fun A : Bool => (Fintype.prod_sum
    (fun (i : Fin r) (x : Hub (M i)) => (if hubB A x.1 = true then X else 1 : ℂ[X]))).symm
  simp only [this, factor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  rw [← map_prod, Finset.prod_pow_eq_pow_sum, GraphicalDist.mixture]
  ring

theorem card_coreData {r : ℕ} (M : Fin r → ℕ) :
    Fintype.card (CoreData r M) = 2 * 3^r * 3^(∑ i, M i) := by
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_pow_eq_pow_sum]
  ring

/-- The limiting law. -/
noncomputable def limitLaw (r : ℕ) : ℂ[X] :=
  C ((2 * 3^r : ℂ)⁻¹) * GraphicalDist.mixture ℂ r

theorem avg_upper {r : ℕ} (M : Fin r → ℕ) : avg (upper : CoreData r M → ℕ) = limitLaw r := by
  rw [avg, sum_upper, card_coreData, limitLaw, ← mul_assoc, ← C_mul]
  congr 2
  push_cast
  field_simp

theorem limitLaw_natDegree (r : ℕ) : (limitLaw r).natDegree = r := by
  rw [limitLaw, natDegree_C_mul
    (inv_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ three_ne_zero))), GraphicalDist.mixture_complex_degree]

theorem limitLaw_ne_zero (r : ℕ) (hr : 0 < r) : limitLaw r ≠ 0 := by
  intro h
  have := limitLaw_natDegree r
  rw [h, natDegree_zero] at this
  omega

theorem limitLaw_roots (r : ℕ) (hr : 2 ≤ r) (he : Even r) : NonrealRoots (limitLaw r) r := by
  obtain ⟨k,rfl⟩ := he
  obtain ⟨hc,him⟩ := GraphicalDist.even_mixture_roots k (by omega)
  rw [← two_mul]
  set S := (GraphicalDist.mixture ℂ (2*k)).roots.toFinset with hS
  have e : Fin (2*k) ≃ S := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
  refine ⟨fun i => (e i : ℂ), Subtype.val_injective.comp e.injective, fun i => ?_⟩
  have m := Multiset.mem_toFinset.mp (e i).2
  refine ⟨?_, him _ m⟩
  have := (mem_roots'.mp m).2
  rw [IsRoot] at this
  rw [limitLaw, eval_mul, this, mul_zero]

/-! ### Hub values are close to their means -/

/-- Three times the deviation of one page from its mean. -/
def pageDev (B : Bool) (d : Fin 3) : ℤ := 3 * ((pageH B d).toNat : ℤ) - if B then 2 else 1

/-- Three times the deviation of the pages of a hub from their mean. -/
def dev {m : ℕ} (A : Bool) (x : Hub m) : ℤ := ∑ j, pageDev (hubB A x.1) (x.2 j)

theorem hub_moment (A : Bool) (m : ℕ) :
    ∑ x : Hub m, dev A x^2 = 2*m*Fintype.card (Hub m) := by
  have h0 : ∀ B, ∑ d, pageDev B d = 0 := by decide
  have h1 : ∀ B, ∑ d, pageDev B d^2 = 6 := by decide
  rw [Fintype.sum_prod_type]
  simp only [dev, second_moment _ (h0 _) (h1 _)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin]
  push_cast
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem sum_coordinate {r : ℕ} {β : Fin r → Type*} [∀ i, Fintype (β i)] (i : Fin r)
    (g : β i → ℤ) (c : ℤ) (h : ∑ x, g x = c * Fintype.card (β i)) :
    ∑ f : ∀ i, β i, g (f i) = c * Fintype.card (∀ i, β i) := by
  rw [Fintype.card_congr (Equiv.piSplitAt i β), ← (Equiv.piSplitAt i β).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [Equiv.piSplitAt, Equiv.coe_fn_symm_mk, dite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, ← Finset.mul_sum, h]
  push_cast
  ring

theorem core_moment {r : ℕ} (M : Fin r → ℕ) :
    ∑ ω : CoreData r M, ∑ i, dev ω.1 (ω.2 i)^2 =
      (∑ i, 2*(M i : ℤ)) * Fintype.card (CoreData r M) := by
  rw [Fintype.sum_prod_type]
  have : ∀ A : Bool, ∑ H : (i : Fin r) → Hub (M i), ∑ i, dev A (H i)^2 =
      (∑ i, 2*(M i : ℤ)) * Fintype.card ((i : Fin r) → Hub (M i)) := by
    intro A
    rw [Finset.sum_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ =>
      sum_coordinate (β := fun i => Hub (M i)) i (fun x => dev A x^2) _ (hub_moment A (M i))
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast
  ring

/-- Choices with some hub far from its mean. -/
def bad (r q : ℕ) : Finset (CoreData r (pages r q)) :=
  Finset.univ.filter fun ω => ∃ i, (q:ℤ) ≤ |dev ω.1 (ω.2 i)|

theorem bad_card (r q : ℕ) (hq : 0 < q) :
    ((bad r q).card : ℝ) / Fintype.card (CoreData r (pages r q)) ≤ 12*r^2/q := by
  have low : ((bad r q).card : ℤ) * q^2 ≤ ∑ ω : CoreData r (pages r q), ∑ i,
      dev ω.1 (ω.2 i)^2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun ω hω => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω _ _ =>
        Finset.sum_nonneg fun i _ => sq_nonneg _)
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hω).2
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => dev ω.1 (ω.2 i)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i))
    exact sq_le_sq' (by linarith [abs_nonneg (dev ω.1 (ω.2 i))]) hi |>.trans (sq_abs _).le
  rw [core_moment] at low
  have up : ∑ i : Fin r, 2*(pages r q i : ℤ) ≤ 12*r^2*q := by
    have : ∀ i ∈ Finset.univ, 2*(pages r q i : ℤ) ≤ 12*r*q := by
      intro i _
      have hi : (i.val:ℤ)+1 ≤ r := by exact_mod_cast i.isLt
      have hq' : (0:ℤ) ≤ q := by positivity
      simp only [pages]
      push_cast
      nlinarith
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
    simp
    ring
  have tot : ((bad r q).card : ℤ) * q^2 ≤ 12*r^2*q * Fintype.card (CoreData r (pages r q)) :=
    low.trans (mul_le_mul_of_nonneg_right up (by positivity))
  have tot' : ((bad r q).card : ℝ) * q^2 ≤ 12*r^2*q * Fintype.card (CoreData r (pages r q)) := by
    exact_mod_cast tot
  have c0 : (0:ℝ) < Fintype.card (CoreData r (pages r q)) := by
    exact_mod_cast Fintype.card_pos
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  rw [div_le_div_iff₀ c0 q0]
  nlinarith

theorem dev_eq {m : ℕ} (A : Bool) (x : Hub m) :
    3 * (hubValue A x : ℤ) = 3 * ((hubB A x.1).toNat + (hubG A x.1).toNat) +
      (if hubB A x.1 then 2 else 1) * m + dev A x := by
  simp only [dev, pageDev, hubValue, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem high_card_of_good {r q : ℕ} (hq : 3 ≤ q) (ω : CoreData r (pages r q))
    (hω : ω ∉ bad r q) : (high ((2*r+1)*q) ω).card = upper ω := by
  have hd : ∀ i, |dev ω.1 (ω.2 i)| < q := by
    intro i
    by_contra h
    exact hω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, not_lt.mp h⟩)
  have q3 : (3:ℤ) ≤ q := by exact_mod_cast hq
  have up : ∀ i, hubB ω.1 (ω.2 i).1 = true →
      6*(r+i.val+1)*q - q < 3 * (hubValue ω.1 (ω.2 i) : ℤ) ∧
      3 * (hubValue ω.1 (ω.2 i) : ℤ) < 6*(r+i.val+1)*q + q + 7 := by
    intro i hi
    have h := dev_eq ω.1 (ω.2 i)
    obtain ⟨h1,h2⟩ := abs_lt.mp (hd i)
    have g1 := Bool.toNat_le (hubG ω.1 (ω.2 i).1)
    have hp : ((pages r q i : ℕ) : ℤ) = (r+i.val+1)*(3*q) := by simp [pages]
    rw [hi, hp] at h
    simp only [Bool.toNat_true, ite_true, Nat.cast_one] at h
    have g0 : (0:ℤ) ≤ ((hubG ω.1 (ω.2 i).1).toNat : ℤ) := Int.natCast_nonneg _
    have g1' : ((hubG ω.1 (ω.2 i).1).toNat : ℤ) ≤ 1 := Nat.cast_le_one.mpr g1
    constructor <;> linarith
  have down : ∀ i, hubB ω.1 (ω.2 i).1 = false →
      hubValue ω.1 (ω.2 i) ≤ (2*r+1)*q := by
    intro i hi
    have h := dev_eq ω.1 (ω.2 i)
    obtain ⟨h1,h2⟩ := abs_lt.mp (hd i)
    have g1 := Bool.toNat_le (hubG ω.1 (ω.2 i).1)
    have hp : ((pages r q i : ℕ) : ℤ) = (r+i.val+1)*(3*q) := by simp [pages]
    rw [hi, hp] at h
    simp only [Bool.toNat_false, Bool.false_eq_true, ite_false, Nat.cast_zero] at h
    have hi' : (i.val:ℤ)+1 ≤ r := by exact_mod_cast i.isLt
    have g1' : ((hubG ω.1 (ω.2 i).1).toNat : ℤ) ≤ 1 := Nat.cast_le_one.mpr g1
    have hm := mul_le_mul_of_nonneg_right hi' (by positivity : (0:ℤ) ≤ q)
    have : (hubValue ω.1 (ω.2 i) : ℤ) ≤ (2*r+1)*q := by linarith
    exact_mod_cast this
  have key : high ((2*r+1)*q) ω = (Finset.univ.filter fun i => hubB ω.1 (ω.2 i).1 = true).image
      fun i => hubValue ω.1 (ω.2 i) := by
    ext k
    simp only [high, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i,rfl⟩,h⟩
      refine ⟨i, ?_, rfl⟩
      by_contra hn
      exact absurd (down i (by simpa using hn)) (not_le.mpr h)
    · rintro ⟨i,hi,rfl⟩
      refine ⟨⟨i,rfl⟩, ?_⟩
      have := (up i hi).1
      have i0 : (0:ℤ) ≤ i.val := by positivity
      have : (((2*r+1)*q : ℕ) : ℤ) < hubValue ω.1 (ω.2 i) := by push_cast; nlinarith
      exact_mod_cast this
  have sep : ∀ i j : Fin r, i < j → hubB ω.1 (ω.2 i).1 = true → hubB ω.1 (ω.2 j).1 = true →
      hubValue ω.1 (ω.2 i) < hubValue ω.1 (ω.2 j) := by
    intro i j ij hi hj
    have a := (up i hi).2
    have b := (up j hj).1
    have ij' : (i.val:ℤ)+1 ≤ j.val := by exact_mod_cast ij
    have : (hubValue ω.1 (ω.2 i) : ℤ) < hubValue ω.1 (ω.2 j) := by nlinarith
    exact_mod_cast this
  rw [key, upper, Finset.card_image_of_injOn]
  intro i hi j hj e
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact absurd e (sep i j h hi hj).ne
  · exact h
  · exact absurd e.symm (sep j i h hj hi).ne

theorem high_card_le {r : ℕ} {M : Fin r → ℕ} (L : ℕ) (ω : CoreData r M) :
    (high L ω).card ≤ r :=
  (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))

theorem first_limit (r i : ℕ) : Tendsto (fun q => (avg fun ω : CoreData r (pages r q) =>
    (high ((2*r+1)*q) ω).card).coeff i) atTop (𝓝 ((limitLaw r).coeff i)) := by
  refine avg_limit _ (fun q => upper) (fun q => bad r q) ?_ (limitLaw r)
    (fun q => avg_upper _) ?_ i
  · filter_upwards [eventually_ge_atTop 3] with q hq ω hω
    exact high_card_of_good hq ω hω
  · refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (12*(r:ℝ)^2))
    filter_upwards [eventually_gt_atTop 0] with q hq
    exact bad_card r q hq

/-! ### Stars supply all lower values -/

theorem patternValue_le {L : ℕ} (p : Pattern L) : patternValue p ≤ L+1 := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun o _ => Bool.toNat_le _).trans ?_
  simp

theorem exists_pattern {L t : ℕ} (ht : t ≤ L+1) : ∃ p : Pattern L, patternValue p = t := by
  classical
  obtain ⟨s,-,hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Option (Fin L))))
    (n := t) (by simpa using ht)
  refine ⟨fun o => decide (o ∈ s), ?_⟩
  simp [patternValue, Bool.toNat, Bool.cond_eq_ite, hs]

theorem union_card {r : ℕ} {M : Fin r → ℕ} {R L : ℕ} (ω : CoreData r M)
    (σ : Fin R → Pattern L) : (coreValues ω ∪ starValues σ).card ≤ L+1 + (high (L+1) ω).card ∧
      (Function.Surjective σ → (coreValues ω ∪ starValues σ).card = L+1 + (high (L+1) ω).card) := by
  have dis : Disjoint (Finset.Icc 1 (L+1)) (high (L+1) ω) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact absurd (Finset.mem_filter.mp hk').2 (not_lt.mpr (Finset.mem_Icc.mp hk).2)
  have card : (Finset.Icc 1 (L+1) ∪ high (L+1) ω).card = L+1 + (high (L+1) ω).card := by
    rw [Finset.card_union_of_disjoint dis]; simp
  have sub : coreValues ω ∪ starValues σ ⊆ Finset.Icc 1 (L+1) ∪ high (L+1) ω := by
    intro k hk
    by_cases kl : k ≤ L+1
    · refine Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ?_, kl⟩)
      rcases Finset.mem_union.mp hk with h | h
      · exact ((mem_coreValues _ _).mp h).1
      · exact ((mem_starValues _ _).mp h).1
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, not_le.mp kl⟩)
      rcases Finset.mem_union.mp hk with h | h
      · rcases ((mem_coreValues _ _).mp h).2 with h | ⟨i,h⟩ | ⟨i,j,h⟩
        · have := Bool.toNat_le ω.1; omega
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩
        · have := Bool.toNat_le (pageD (hubB ω.1 (ω.2 i).1) ((ω.2 i).2 j)); omega
      · obtain ⟨-,s,h⟩ := (mem_starValues _ _).mp h
        have := patternValue_le (σ s); omega
  refine ⟨card ▸ Finset.card_le_card sub, fun surj => ?_⟩
  rw [← card]
  congr 1
  refine subset_antisymm sub fun k hk => ?_
  rcases Finset.mem_union.mp hk with h | h
  · obtain ⟨k1,k2⟩ := Finset.mem_Icc.mp h
    obtain ⟨p,hp⟩ := exists_pattern k2
    obtain ⟨s,rfl⟩ := surj p
    exact Finset.mem_union_right _ ((mem_starValues _ _).mpr ⟨by omega, s, hp⟩)
  · obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
    obtain ⟨i,-,hi⟩ := Finset.mem_image.mp h1
    exact Finset.mem_union_left _ ((mem_coreValues _ _).mpr ⟨by omega, Or.inr (Or.inl ⟨i,hi⟩)⟩)

/-- The normalized polynomial of a graph of the family with `R` stars. -/
noncomputable def starLaw {r : ℕ} (M : Fin r → ℕ) (L R : ℕ) : ℂ[X] :=
  avg fun p : CoreData r M × (Fin R → Pattern L) => (coreValues p.1 ∪ starValues p.2).card

theorem starLaw_natDegree {r : ℕ} (M : Fin r → ℕ) (L R : ℕ) :
    (starLaw M L R).natDegree ≤ L+1+r :=
  avg_natDegree _ _ fun p =>
    (union_card p.1 p.2).1.trans (Nat.add_le_add_left (high_card_le _ _) _)

/-- The law of the number of distinct hub values above `L`. -/
noncomputable def highLaw {r : ℕ} (M : Fin r → ℕ) (L : ℕ) : ℂ[X] :=
  avg fun ω : CoreData r M => (high L ω).card

theorem highLaw_natDegree {r : ℕ} (M : Fin r → ℕ) (L : ℕ) : (highLaw M L).natDegree ≤ r :=
  avg_natDegree _ _ (high_card_le _)

theorem second_limit {r : ℕ} (M : Fin r → ℕ) (L i : ℕ) :
    Tendsto (fun R => (starLaw M L R).coeff i) atTop
      (𝓝 ((X^(L+1) * highLaw M (L+1)).coeff i)) := by
  classical
  exact cover_limit (fun ω : CoreData r M => (high (L+1) ω).card)
    (fun R p => (coreValues p.1 ∪ starValues p.2).card) (L+1)
    (fun R p => (union_card p.1 p.2).2) i

/-! ### The infinite family -/

theorem highLaw_roots (r : ℕ) (hr : 2 ≤ r) (he : Even r) : ∃ (M : Fin r → ℕ) (L : ℕ),
    NonrealRoots (highLaw M (L+1)) r ∧ (highLaw M (L+1)).coeff r ≠ 0 := by
  have pos : 0 < r := by omega
  have e1 := NonrealRoots.eventually (G := fun q => highLaw (pages r q) ((2*r+1)*q))
    (limitLaw_ne_zero r pos)
    (fun q => (highLaw_natDegree _ _).trans (limitLaw_natDegree r).ge) (first_limit r)
    (limitLaw_roots r hr he)
  have top : (limitLaw r).coeff r ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr (limitLaw_ne_zero r pos)
    rwa [leadingCoeff, limitLaw_natDegree] at this
  have e2 := (first_limit r r).eventually_ne top
  obtain ⟨q,⟨h1,h2⟩,q1⟩ := ((e1.and e2).and (eventually_ge_atTop 1)).exists
  obtain ⟨L,hL⟩ : ∃ L, (2*r+1)*q = L+1 :=
    ⟨(2*r+1)*q-1, (Nat.succ_pred_eq_of_pos (Nat.mul_pos (by omega) q1)).symm⟩
  rw [hL] at h1 h2
  exact ⟨pages r q, L, h1, h2⟩

theorem star_roots {r : ℕ} (M : Fin r → ℕ) (L : ℕ) (h1 : NonrealRoots (highLaw M (L+1)) r)
    (h2 : (highLaw M (L+1)).coeff r ≠ 0) :
    ∃ R, NonrealRoots (starLaw M L R) r := by
  have F0 : highLaw M (L+1) ≠ 0 := fun h => h2 (by rw [h, coeff_zero])
  have dF : (highLaw M (L+1)).natDegree = r :=
    le_antisymm (highLaw_natDegree _ _) (le_natDegree_of_ne_zero h2)
  have G0 : X^(L+1) * highLaw M (L+1) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) F0
  have dG : (X^(L+1) * highLaw M (L+1)).natDegree = L+1+r := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) F0, natDegree_X_pow, dF]
  have rG : NonrealRoots (X^(L+1) * highLaw M (L+1)) r := by
    obtain ⟨z,inj,hz⟩ := h1
    exact ⟨z,inj,fun i => ⟨by rw [eval_mul, (hz i).1, mul_zero], (hz i).2⟩⟩
  exact (NonrealRoots.eventually G0 (fun R => (starLaw_natDegree M L R).trans dG.ge)
    (second_limit M L) rG).exists

theorem avg_roots {Ω : Type*} [Fintype Ω] [Nonempty Ω] (K : Ω → ℕ) (r : ℕ)
    (h : NonrealRoots (avg K) r) : NonrealRoots (∑ ω, X^(K ω)) r := by
  obtain ⟨z,inj,hz⟩ := h
  refine ⟨z, inj, fun i => ⟨?_, (hz i).2⟩⟩
  have := (hz i).1
  rw [avg, eval_mul, eval_C] at this
  exact (mul_eq_zero.mp this).resolve_left
    (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero))

theorem family_roots (r : ℕ) (hr : 2 ≤ r) (he : Even r) : ∃ (M : Fin r → ℕ) (R L : ℕ),
    NonrealRoots (distPolynomial (familyGraph r M R L)) r := by
  obtain ⟨M,L,h1,h2⟩ := highLaw_roots r hr he
  obtain ⟨R,hR⟩ := star_roots M L h1 h2
  refine ⟨M, R, L, ?_⟩
  have := avg_roots _ r hR
  rwa [Fintype.sum_prod_type, ← dist_familyGraph] at this

end GraphicalDistFamily

-- ==== from Conjectures.GraphicalDistFamily.Clique ====
/-! Acyclic orientations of an ordered graph in which every vertex is joined to the
first ten vertices. Each is determined by its early indegrees, which are arbitrary
numbers between zero and the number of earlier neighbours. -/

namespace GraphicalDistFamily

/-- Two distinct vertices are adjacent when one of them is among the first ten. -/
def cliqueGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (i.val < 10 ∨ j.val < 10)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {n : ℕ}

/-- The arcs among the first `n` vertices. -/
def restrict (E : Fin (n+1) → Fin (n+1) → Bool) (i j : Fin n) : Bool := E i.castSucc j.castSucc

/-- The number of vertices among the first ten that point into `i`. -/
def score (E : Fin n → Fin n → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n => j.val < 10 ∧ E j i = true).card

theorem restrict_good {E : Fin (n+1) → Fin (n+1) → Bool} (h : Good (cliqueGraph (n+1)) E) :
    Good (cliqueGraph n) (restrict E) := by
  obtain ⟨o,r,inc⟩ := h
  refine ⟨fun i j => ?_, fun i => r i.castSucc, fun i j e => inc _ _ e⟩
  have := o i.castSucc j.castSucc
  simpa [cliqueGraph, restrict] using this

theorem early_castSucc (E : Fin (n+1) → Fin (n+1) → Bool) (i : Fin n) :
    earlyValue E i.castSucc = earlyValue (restrict E) i := by
  unfold earlyValue
  symm
  refine Finset.card_bij (fun j _ => j.castSucc) ?_ (fun _ _ _ _ e => Fin.castSucc_injective _ e) ?_
  · intro j hj
    obtain ⟨-,lt,e⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt, e⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have lt : j.val < n := (Fin.lt_def.mp hj.1).trans i.isLt
    exact ⟨⟨j.val,lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩

theorem early_last (E : Fin (n+1) → Fin (n+1) → Bool) :
    earlyValue E (Fin.last n) =
      (Finset.univ.filter fun i : Fin n => E i.castSucc (Fin.last n) = true).card := by
  unfold earlyValue
  symm
  refine Finset.card_bij (fun j _ => j.castSucc) ?_ (fun _ _ _ _ e => Fin.castSucc_injective _ e) ?_
  · intro j hj
    simpa [Fin.castSucc_lt_last] using hj
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val,hj.1⟩, by simpa using hj.2, rfl⟩

theorem last_arc_iff {E : Fin (n+1) → Fin (n+1) → Bool} (h : Good (cliqueGraph (n+1)) E)
    (i : Fin n) : E i.castSucc (Fin.last n) = true ↔
      i.val < 10 ∧ score (restrict E) i < earlyValue E (Fin.last n) := by
  obtain ⟨o,r,inc⟩ := h
  have adj : ∀ j : Fin n, j.val < 10 →
      E j.castSucc (Fin.last n) = true ∨ E (Fin.last n) j.castSucc = true := fun j hj =>
    (o _ _).1.mp ⟨(Fin.castSucc_lt_last j).ne, Or.inl hj⟩
  rw [early_last]
  constructor
  · intro e
    have i10 : i.val < 10 := by
      have := ((o _ _).1.mpr (Or.inl e)).2
      have := i.isLt
      simp only [Fin.val_castSucc, Fin.val_last] at *
      omega
    refine ⟨i10, Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨i, ?_, ?_⟩)⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine (adj j hj.1).resolve_right fun e' => ?_
      linarith [inc _ _ e, inc _ _ e', inc _ _ hj.2]
    · simpa using e
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      exact fun _ e' => lt_irrefl _ (inc _ _ e')
  · rintro ⟨i10,lt⟩
    by_contra ne
    have back := (adj i i10).resolve_left ne
    refine absurd lt (not_lt.mpr (Finset.card_le_card fun j hj => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have j10 : j.val < 10 := by
      have := ((o _ _).1.mpr (Or.inl hj)).2
      have := j.isLt
      simp only [Fin.val_castSucc, Fin.val_last] at *
      omega
    have r1 := inc _ _ hj
    have r2 := inc _ _ back
    have ij : j ≠ i := by rintro rfl; linarith
    refine ⟨j10, ((o j.castSucc i.castSucc).1.mp
      ⟨fun e => ij (Fin.castSucc_injective _ e), Or.inl j10⟩).resolve_right fun e => ?_⟩
    linarith [inc _ _ e]

/-- Add a last vertex that receives an arc from the `t` lowest of the first ten. -/
def extend (E : Fin n → Fin n → Bool) (t : ℕ) : Fin (n+1) → Fin (n+1) → Bool :=
  Fin.lastCases (Fin.lastCases false fun j => decide (j.val < 10 ∧ ¬ score E j < t))
    fun i => Fin.lastCases (decide (i.val < 10 ∧ score E i < t)) fun j => E i j

@[simp] theorem extend_old (E : Fin n → Fin n → Bool) (t : ℕ) (i j : Fin n) :
    extend E t i.castSucc j.castSucc = E i j := by simp [extend]

@[simp] theorem extend_in (E : Fin n → Fin n → Bool) (t : ℕ) (i : Fin n) :
    extend E t i.castSucc (Fin.last n) = decide (i.val < 10 ∧ score E i < t) := by simp [extend]

@[simp] theorem extend_out (E : Fin n → Fin n → Bool) (t : ℕ) (i : Fin n) :
    extend E t (Fin.last n) i.castSucc = decide (i.val < 10 ∧ ¬ score E i < t) := by
  simp [extend]

@[simp] theorem extend_last (E : Fin n → Fin n → Bool) (t : ℕ) :
    extend E t (Fin.last n) (Fin.last n) = false := by simp [extend]

theorem extend_restrict {E : Fin (n+1) → Fin (n+1) → Bool} (h : Good (cliqueGraph (n+1)) E) :
    extend (restrict E) (earlyValue E (Fin.last n)) = E := by
  have key := last_arc_iff h
  obtain ⟨o,r,inc⟩ := h
  funext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [extend_last]
    by_contra e
    exact lt_irrefl _ (inc _ _ (by simpa using Ne.symm e))
  · rw [extend_out, Bool.eq_iff_iff, decide_eq_true_eq]
    have a := o j.castSucc (Fin.last n)
    rw [key j] at a
    constructor
    · rintro ⟨h1,h2⟩
      exact (a.1.mp ⟨(Fin.castSucc_lt_last j).ne, Or.inl h1⟩).resolve_left fun e => h2 e.2
    · intro e
      have j10 := (a.1.mpr (Or.inr e)).2
      have := j.isLt
      simp only [Fin.val_castSucc, Fin.val_last] at j10
      have j10' : j.val < 10 := by omega
      exact ⟨j10', fun e' => a.2 ⟨⟨j10',e'⟩,e⟩⟩
  · rw [extend_in, Bool.eq_iff_iff, decide_eq_true_eq]
    exact (key i).symm
  · rw [extend_old]; rfl

theorem score_lt {E : Fin n → Fin n → Bool} (h : Good (cliqueGraph n) E) {i j : Fin n}
    (hi : i.val < 10) (e : E i j = true) : score E i < score E j := by
  obtain ⟨o,r,inc⟩ := h
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨i, ?_, ?_⟩)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have a := inc _ _ hk.2
    have b := inc _ _ e
    refine ⟨hk.1, ((o k j).1.mp ⟨?_, Or.inl hk.1⟩).resolve_right fun e' => ?_⟩
    · rintro rfl; linarith
    · linarith [inc _ _ e']
  · simpa using ⟨hi,e⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    exact fun _ e' => lt_irrefl _ (inc _ _ e')

theorem card_first (n : ℕ) :
    (Finset.univ.filter fun i : Fin n => i.val < 10).card = min n 10 := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : (Finset.univ.filter fun i : Fin n => i.val < 10).map Fin.valEmbedding =
      Finset.range (min n 10) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range, lt_min_iff]
    exact ⟨fun ⟨i,h,e⟩ => e ▸ ⟨i.isLt,h⟩, fun h => ⟨⟨k,h.1⟩,h.2,rfl⟩⟩
  rw [this, Finset.card_range]

theorem card_score_lt {E : Fin n → Fin n → Bool} (h : Good (cliqueGraph n) E) {t : ℕ}
    (ht : t ≤ min n 10) :
    (Finset.univ.filter fun i : Fin n => i.val < 10 ∧ score E i < t).card = t := by
  set A := Finset.univ.filter fun i : Fin n => i.val < 10 with hA
  have inj : Set.InjOn (score E) A := by
    intro i hi j hj e
    simp only [hA, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    by_contra ne
    rcases (h.1 i j).1.mp ⟨ne, Or.inl hi⟩ with a | a
    · exact absurd e (score_lt h hi a).ne
    · exact absurd e.symm (score_lt h hj a).ne
  have img : A.image (score E) = Finset.range (min n 10) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_range, ← card_first n]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨i, hi, ?_⟩)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        obtain ⟨r,inc⟩ := h.2
        exact fun _ e' => lt_irrefl _ (inc _ _ e')
    · rw [Finset.card_image_of_injOn inj, Finset.card_range, hA, card_first]
  rw [← Finset.filter_filter, ← hA,
    ← Finset.card_image_of_injOn (inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  have : (A.filter fun i => score E i < t).image (score E) = Finset.range t := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i,⟨-,hi⟩,rfl⟩; exact hi
    · intro hk
      have : k ∈ A.image (score E) := by rw [img, Finset.mem_range]; omega
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp this
      exact ⟨i,⟨hi,hk⟩,rfl⟩
  rw [this, Finset.card_range]

theorem exists_threshold {α : Type*} (r : α → ℤ) (A B : Finset α)
    (h : ∀ a ∈ A, ∀ b ∈ B, r a < r b) : ∃ θ, (∀ a ∈ A, r a < θ) ∧ ∀ b ∈ B, θ ≤ r b := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · rcases A.eq_empty_or_nonempty with rfl | hA
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨a,_,ha⟩ := A.exists_max_image r hA
      exact ⟨r a+1, fun b hb => by linarith [ha b hb], by simp⟩
  · obtain ⟨b,hb,hb'⟩ := B.exists_min_image r hB
    exact ⟨r b, fun a ha => h a ha b hb, hb'⟩

theorem extend_good {E : Fin n → Fin n → Bool} (h : Good (cliqueGraph n) E) (t : ℕ) :
    Good (cliqueGraph (n+1)) (extend E t) := by
  constructor
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [cliqueGraph]
    · have := j.isLt
      have ne := (Fin.castSucc_lt_last j).ne'
      simp only [cliqueGraph, extend_out, extend_in, decide_eq_true_eq, Fin.val_castSucc,
        Fin.val_last, ne, ne_eq, not_false_eq_true, true_and]
      constructor <;> [constructor; skip] <;> omega
    · have := i.isLt
      have ne := (Fin.castSucc_lt_last i).ne
      simp only [cliqueGraph, extend_out, extend_in, decide_eq_true_eq, Fin.val_castSucc,
        Fin.val_last, ne, ne_eq, not_false_eq_true, true_and]
      constructor <;> [constructor; skip] <;> omega
    · simpa [cliqueGraph] using h.1 i j
  · have sc := fun (i j : Fin n) (hi : i.val < 10) (e : E i j = true) => score_lt h hi e
    obtain ⟨o,r,inc⟩ := h
    obtain ⟨θ,h1,h2⟩ := exists_threshold r
      (Finset.univ.filter fun i : Fin n => i.val < 10 ∧ score E i < t)
      (Finset.univ.filter fun i : Fin n => i.val < 10 ∧ ¬ score E i < t) (by
        intro i hi j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        rcases (o i j).1.mp ⟨by rintro rfl; exact hj.2 hi.2, Or.inl hi.1⟩ with e | e
        · exact inc _ _ e
        · have := sc _ _ hj.1 e; omega)
    refine ⟨Fin.lastCases (2*θ) fun i => 2*r i+1, fun i j => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · intro e
      rw [extend_out, decide_eq_true_eq] at e
      have := h2 j (by simpa using e)
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; omega
    · intro e
      rw [extend_in, decide_eq_true_eq] at e
      have := h1 i (by simpa using e)
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; omega
    · intro e
      rw [extend_old] at e
      have := inc _ _ e
      simp only [Fin.lastCases_castSucc]; omega

theorem values_subset_succ (E : Fin (n+1) → Fin (n+1) → Bool) (S : Finset ℕ) :
    positiveValues E ⊆ S ↔ positiveValues (restrict E) ⊆ S ∧
      (earlyValue E (Fin.last n) = 0 ∨ earlyValue E (Fin.last n) ∈ S) := by
  have gen : ∀ {m} (F : Fin m → Fin m → Bool), positiveValues F ⊆ S ↔
      ∀ i, earlyValue F i = 0 ∨ earlyValue F i ∈ S := by
    intro m F
    constructor
    · intro h i
      by_cases z : earlyValue F i = 0
      · exact Or.inl z
      · exact Or.inr (h ((mem_positiveValues _ _).mpr ⟨z,i,rfl⟩))
    · intro h k hk
      obtain ⟨z,i,rfl⟩ := (mem_positiveValues _ _).mp hk
      exact (h i).resolve_left z
  rw [gen, gen, Fin.forall_fin_succ']
  simp only [early_castSucc]

/-- The number of orientations whose positive early indegrees all lie in `S`. -/
theorem clique_count (S : Finset ℕ) (n : ℕ) :
    ((goodSet (cliqueGraph n)).filter fun E => positiveValues E ⊆ S).card =
      ∏ k ∈ Finset.range n, (1 + (S.filter fun a => 1 ≤ a ∧ a ≤ min k 10).card) := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty, Finset.card_eq_one]
    refine ⟨fun i => i.elim0, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · rw [Finset.mem_filter, mem_goodSet]
      exact ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, by simp [positiveValues]⟩
    · exact fun E _ => funext fun i => i.elim0
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    have choices : (Finset.range (min n 10+1)).filter (fun t => t = 0 ∨ t ∈ S) =
        insert 0 (S.filter fun a => 1 ≤ a ∧ a ≤ min n 10) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      by_cases z : t = 0
      · simp [z]
      · simp only [z, false_or]
        constructor <;> rintro ⟨a,b⟩ <;> exact ⟨by first | assumption | omega,
          by first | assumption | omega⟩
    have cc : ((Finset.range (min n 10+1)).filter (fun t => t = 0 ∨ t ∈ S)).card =
        1 + (S.filter fun a => 1 ≤ a ∧ a ≤ min n 10).card := by
      rw [choices, Finset.card_insert_of_notMem (by simp), add_comm]
    rw [← cc, ← Finset.card_product]
    refine Finset.card_nbij' (fun E => (restrict E, earlyValue E (Fin.last n)))
      (fun p => extend p.1 p.2) ?_ ?_ ?_ ?_
    · intro E hE
      simp only [Finset.mem_coe, Finset.mem_filter, mem_goodSet, Finset.mem_product,
        Finset.mem_range] at hE ⊢
      obtain ⟨g,s⟩ := hE
      obtain ⟨s1,s2⟩ := (values_subset_succ E S).mp s
      refine ⟨⟨restrict_good g,s1⟩, Nat.lt_succ_of_le ?_, s2⟩
      rw [early_last, ← card_first n]
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ((last_arc_iff g i).mp hi).1
    · rintro ⟨E,t⟩ hE
      simp only [Finset.mem_coe, Finset.mem_filter, mem_goodSet, Finset.mem_product,
        Finset.mem_range] at hE ⊢
      obtain ⟨⟨g,s1⟩,ht,s2⟩ := hE
      refine ⟨extend_good g t, (values_subset_succ _ S).mpr ⟨?_, ?_⟩⟩
      · rwa [show restrict (extend E t) = E from funext₂ fun i j => extend_old E t i j]
      · rw [early_last]
        simp only [extend_in, decide_eq_true_eq]
        rwa [card_score_lt g (Nat.le_of_lt_succ ht)]
    · intro E hE
      simp only [Finset.mem_coe, Finset.mem_filter, mem_goodSet] at hE
      exact extend_restrict hE.1
    · rintro ⟨E,t⟩ hE
      simp only [Finset.mem_coe, Finset.mem_filter, mem_goodSet, Finset.mem_product,
        Finset.mem_range] at hE
      refine Prod.ext (funext₂ fun i j => extend_old E t i j) ?_
      simp only [early_last, extend_in, decide_eq_true_eq]
      exact card_score_lt hE.1.1 (Nat.le_of_lt_succ hE.2.1)

end GraphicalDistFamily

-- ==== from Conjectures.GraphicalDistFamily.Count ====
/-! The numbers of core choices by hub value, and the finite sums that give the
coefficients for the 71-vertex graph. -/

namespace GraphicalDistFamily

open Polynomial

/-- The numbers of admissible page choices that do not, respectively do, point into
the hub. If `f` is false, no page may receive an arc from `u`. -/
def pageWeights (B f : Bool) : ℕ × ℕ :=
  if f then (if B then (1,2) else (2,1)) else (if B then (0,1) else (1,1))

/-- The part of a hub value that comes from `u` and `v`. -/
def hubBase (A : Bool) (c : Fin 3) : ℕ := (hubB A c).toNat + (hubG A c).toNat

/-- The number of choices at a hub with `n` pages that give the value `a`. If `f`
is false, only choices in which no page has early indegree one are counted. -/
def hubCount (n : ℕ) (A f : Bool) (a : ℕ) : ℕ := ∑ c : Fin 3, if hubBase A c ≤ a then
  Nat.choose n (a - hubBase A c) * (pageWeights (hubB A c) f).1^(n - (a - hubBase A c)) *
    (pageWeights (hubB A c) f).2^(a - hubBase A c) else 0

theorem coeff_linear_pow (p q n k : ℕ) :
    ((C p + C q * X : ℕ[X])^n).coeff k = n.choose k * p^(n-k) * q^k := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have term : ∀ m, ((C q * X)^m * (C p)^(n-m) * (n.choose m : ℕ[X])).coeff k =
      if k = m then q^m * p^(n-m) * n.choose m else 0 := by
    intro m
    rw [show (C q * X)^m * (C p)^(n-m) * (n.choose m : ℕ[X]) =
      C (q^m * p^(n-m) * n.choose m) * X^m by
        rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast, C_mul, C_mul]; simp only [Nat.cast_id]; ring,
      coeff_C_mul_X_pow]
  simp only [term, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- Whether `f` allows the choices at a hub. -/
def Allowed {m : ℕ} (A f : Bool) (x : Hub m) : Prop :=
  ∀ j, f = true ∨ pageD (hubB A x.1) (x.2 j) = false

instance {m : ℕ} (A f : Bool) (x : Hub m) : Decidable (Allowed A f x) :=
  inferInstanceAs (Decidable (∀ _, _))

theorem hub_generating (n : ℕ) (A f : Bool) :
    ∑ x : Hub n, (if Allowed A f x then X^(hubValue A x) else 0 : ℕ[X]) =
      ∑ c : Fin 3, X^(hubBase A c) *
        (C (pageWeights (hubB A c) f).1 + C (pageWeights (hubB A c) f).2 * X)^n := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  have one : ∀ B : Bool, (∑ d : Fin 3, (if f = true ∨ pageD B d = false then
      X^(pageH B d).toNat else 0 : ℕ[X])) =
      C (pageWeights B f).1 + C (pageWeights B f).2 * X := by
    intro B
    cases B <;> cases f <;> simp [Fin.sum_univ_three, pageD, pageH, pageWeights] <;> ring
  rw [← one, Fintype.sum_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.prod_ite_zero]
  simp only [Allowed, Finset.mem_univ, true_imp_iff, hubValue, hubBase, pow_add,
    Finset.prod_pow_eq_pow_sum, mul_ite, mul_zero]

theorem hubCount_eq (n : ℕ) (A f : Bool) (a : ℕ) : hubCount n A f a =
    (Finset.univ.filter fun x : Hub n => Allowed A f x ∧ hubValue A x = a).card := by
  have h := congrArg (fun P : ℕ[X] => P.coeff a) (hub_generating n A f)
  simp only [finsetSum_coeff, coeff_X_pow_mul', coeff_linear_pow] at h
  rw [hubCount, ← h, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases ok : Allowed A f x <;> simp [ok, coeff_X_pow, eq_comm]

theorem hubValue_lt {n : ℕ} (A : Bool) (x : Hub n) : hubValue A x < n+3 := by
  have h1 := Bool.toNat_le (hubB A x.1)
  have h2 := Bool.toNat_le (hubG A x.1)
  have h3 := Finset.sum_le_card_nsmul Finset.univ
    (fun j => (pageH (hubB A x.1) (x.2 j)).toNat) 1 fun _ _ => Bool.toNat_le _
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
  unfold hubValue
  omega

/-- Sums over hub choices are weighted sums over hub values. -/
theorem sum_hub (n : ℕ) (A f : Bool) (g : ℕ → ℂ[X]) :
    ∑ x : Hub n, (if Allowed A f x then g (hubValue A x) else 0) =
      ∑ a ∈ Finset.range (n+3), (hubCount n A f a : ℂ[X]) * g a := by
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.range (n+3)) (g := hubValue A) (fun x _ => Finset.mem_range.mpr (hubValue_lt A x))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const,
    nsmul_eq_mul, hubCount_eq, Finset.filter_filter]

/-! ### The finite sums -/

/-- The possible positive early indegrees of the clique part. -/
def low : Finset ℕ := Finset.Icc 1 10

/-- The number of choices at a hub with twenty pages with value in `T` or zero. -/
def lowCount (A f : Bool) (T : Finset ℕ) : ℕ := hubCount 20 A f 0 + ∑ a ∈ T, hubCount 20 A f a

/-- The number of hub choices with value above ten. -/
def highCount (A f : Bool) : ℕ := ∑ a ∈ Finset.Ico 11 23, hubCount 20 A f a

/-- The number of pairs of hub choices with the same value above ten. -/
def highPairs (A f : Bool) : ℕ := ∑ a ∈ Finset.Ico 11 23, hubCount 20 A f a^2

/-- The sum over the possible directions of `u v` when the values up to ten lie in `T`. -/
def direct (F : Bool → Bool → ℕ) (T : Finset ℕ) : ℕ :=
  if 1 ∈ T then F true true + F false true else F false false

/-- The number of orientations of the clique part with positive values in `T`. -/
def cliqueCount (T : Finset ℕ) : ℕ :=
  (1 + T.card)^18 * ∏ j ∈ Finset.range 9, (1 + (T.filter (· ≤ j+1)).card)

theorem cliqueCount_eq {T : Finset ℕ} (hT : T ⊆ low) :
    ∏ k ∈ Finset.range 28, (1 + (T.filter fun a => 1 ≤ a ∧ a ≤ min k 10).card) =
      cliqueCount T := by
  have b : ∀ a ∈ T, 1 ≤ a ∧ a ≤ 10 := fun a ha => Finset.mem_Icc.mp (hT ha)
  have h0 : T.filter (fun a => 1 ≤ a ∧ a ≤ min 0 10) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun a ha => by have := b a ha; omega
  have h1 : ∀ j ∈ Finset.range 9, 1 + (T.filter fun a => 1 ≤ a ∧ a ≤ min (j+1) 10).card =
      1 + (T.filter (· ≤ j+1)).card := by
    intro j hj
    have := Finset.mem_range.mp hj
    congr 2
    exact Finset.filter_congr fun a ha => by have := b a ha; omega
  have h2 : ∀ j ∈ Finset.range 18, 1 + (T.filter fun a => 1 ≤ a ∧ a ≤ min (10+j) 10).card =
      1 + T.card := by
    intro j _
    rw [Finset.filter_true_of_mem fun a ha => by have := b a ha; omega]
  rw [show (28:ℕ) = 10 + 18 from rfl, Finset.prod_range_add, Finset.prod_congr rfl h2,
    Finset.prod_range_succ', h0, Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_range,
    cliqueCount]
  simp [mul_comm]

/-- The four coefficients that occur in the core sum for `T`. -/
def coreCoeff (T : Finset ℕ) : Fin 4 → ℕ :=
  ![direct (fun A f => lowCount A f T^2) T,
    direct (fun A f => 2*lowCount A f T*highCount A f + highPairs A f) T,
    direct (fun A f => highCount A f^2) T,
    direct highPairs T]

/-- The values of the finite sums, by the size of `T`. -/
def table : Fin 4 → Fin 11 → ℕ := ![
  ![1,
    39107266706368943095808,
    6763936791612297207254653776078,
    82017619726151531778256559501475840,
    82344147829085257426354248046875000000,
    16361133637476589323034406112680214528000,
    981784000608320952871691076060059591632800,
    22234609444186831826725454410548831080939520,
    210842186205930643651159329456176732776596480,
    834448264961189747901701760000000000000000000,
    1121829580852514785010091413943629755379884800],
  ![269131034375,
    1141887419483424444331065344,
    225918990003526982933088957682014,
    1136193129822991573033392148435697664,
    663017410132753193543437316894531250000,
    89641658785367761247422002932420758732800,
    4009709675375367556646515498493667691869360,
    71768099385874301683868696480798946770288640,
    559944931559010553166347248069686489580562560,
    1877322086952892330281793920000000000000000000,
    2185575325198660595037255332367354765977836800],
  ![1099513724929,
    8477033407325258595423748096,
    938191201380579114199654686461970,
    2907397273651513123508578950441861120,
    1180787364643431690712092590332031250000,
    120585719898319697258448470712831820431360,
    4302884369500761867453538982339123188234800,
    63823331685414715914931938277414316015616000,
    424270344483063490197313098110594328154473600,
    1237629911611349650779745920000000000000000000,
    1274281476119526496484046452892928789849056000],
  ![269128937221,
    1107285673874198678161063936,
    122548256995654722697865867554902,
    379769568051214472761745955839016960,
    154236612530237047369749755859375000000,
    15751128014956958945554040423553108541440,
    562050652007647972262497331342397802735440,
    8336720694356033593658188821985349546803200,
    55418970868568777275940036711041916902531200,
    161661489865025906839224960000000000000000000,
    166448984422688247019902803427122486426707200]]

set_option maxRecDepth 100000 in
theorem table_eq_0 : ∀ k : Fin 11,
    ∑ T ∈ Finset.powersetCard k.val low, cliqueCount T * coreCoeff T 0 = table 0 k := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_eq_1 : ∀ k : Fin 11,
    ∑ T ∈ Finset.powersetCard k.val low, cliqueCount T * coreCoeff T 1 = table 1 k := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_eq_2 : ∀ k : Fin 11,
    ∑ T ∈ Finset.powersetCard k.val low, cliqueCount T * coreCoeff T 2 = table 2 k := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_eq_3 : ∀ k : Fin 11,
    ∑ T ∈ Finset.powersetCard k.val low, cliqueCount T * coreCoeff T 3 = table 3 k := by
  decide +kernel

theorem table_eq (i : Fin 4) (k : Fin 11) :
    ∑ T ∈ Finset.powersetCard k.val low, cliqueCount T * coreCoeff T i = table i k := by
  fin_cases i
  · exact table_eq_0 k
  · exact table_eq_1 k
  · exact table_eq_2 k
  · exact table_eq_3 k

end GraphicalDistFamily

-- ==== from Conjectures.TransportationLaguerre ====
/-! The Laguerre inequality for every split real polynomial, including at its
roots. The product identity avoids any division by a polynomial value. -/

namespace TransportationEhrhart

open Polynomial

noncomputable def laguerre (p : ℝ[X]) (x : ℝ) : ℝ :=
  p.derivative.eval x ^ 2 - p.eval x * p.derivative.derivative.eval x

theorem laguerre_mul (p q : ℝ[X]) (x : ℝ) :
    laguerre (p*q) x = laguerre p x * q.eval x ^ 2 + p.eval x ^ 2 * laguerre q x := by
  simp only [laguerre, derivative_mul, map_add, eval_add, eval_mul]
  ring

theorem splits_laguerre_nonneg {p : ℝ[X]} (split : p.Splits) (x : ℝ) : 0 ≤ laguerre p x := by
  have mul_nonneg' {f g : ℝ[X]} (hf : 0 ≤ laguerre f x) (hg : 0 ≤ laguerre g x) :
      0 ≤ laguerre (f*g) x := by
    rw [laguerre_mul]
    exact add_nonneg (mul_nonneg hf (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hg)
  have product (s : Multiset ℝ) : 0 ≤ laguerre (s.map (fun a => X-C a)).prod x := by
    induction s using Multiset.induction_on with
    | empty => simp [laguerre]
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact mul_nonneg' (by simp [laguerre]) ih
  obtain ⟨s,fac⟩ := splits_iff_exists_multiset.mp split
  exact fac ▸ mul_nonneg' (f := C p.leadingCoeff) (by simp [laguerre]) (product s)

end TransportationEhrhart

-- ==== from Conjectures.TransportationPolynomial ====
/-! The closed binomial numerator and the exact rational Laguerre certificate
for the full-support member with margins (1,1,12) and (2,1,...,1). -/

namespace TransportationEhrhart

open Polynomial

noncomputable def numerator (m : ℕ) : ℝ[X] :=
  (∑ j ∈ Finset.range (m+1), C ((m.choose j : ℝ)^2) * X^j) - C (m : ℝ) * X

theorem numerator_twelve : numerator 12 =
  1 + C 132 * X + C 4356 * X^2 + C 48400 * X^3 + C 245025 * X^4 + C 627264 * X^5 + C 853776 * X^6 + C 627264 * X^7 + C 245025 * X^8 + C 48400 * X^9 + C 4356 * X^10 + C 144 * X^11 + X^12 := by
  norm_num [numerator, Finset.sum_range_succ, Nat.choose, C_ofNat]
  ring

theorem certificate_values :
    5^12 * (numerator 12).eval (-1/5) = 41780056 ∧
    5^11 * (numerator 12).derivative.eval (-1/5) = -357481092 ∧
    5^10 * (numerator 12).derivative.derivative.eval (-1/5) = 12374409432 := by
  norm_num [numerator_twelve, map_add, derivative_C_mul_X_pow, derivative_C_mul_X,
    derivative_X_pow, derivative_C_mul, eval_add, eval_mul, eval_pow]

theorem certificate_negative :
    5^22 * laguerre (numerator 12) (-1/5) = -389210787898375728 := by
  obtain ⟨h,d,dd⟩ := certificate_values
  unfold laguerre
  norm_num at h d dd ⊢
  rw [show (numerator 12).eval (-(1/5)) = 41780056/244140625 by linarith,
      show (numerator 12).derivative.eval (-(1/5)) = -357481092/48828125 by linarith,
      show (numerator 12).derivative.derivative.eval (-(1/5)) = 12374409432/9765625 by linarith]
  norm_num

theorem twelve_not_real_rooted : ¬(numerator 12).Splits := by
  intro h
  have pos := splits_laguerre_nonneg h (-1/5)
  have neg := certificate_negative
  have : 0 ≤ (5:ℝ)^22 * laguerre (numerator 12) (-1/5) := mul_nonneg (by positivity) pos
  linarith only [this,neg]

end TransportationEhrhart

-- ==== from Conjectures.TransportationRootCount ====
/-! Two real-root counting lemmas for sign certificates. -/

namespace TransportationEhrhart

open Polynomial

theorem nonsplit_loses_two {p : ℝ[X]} (h : ¬p.Splits) : p.roots.card+2 ≤ p.natDegree := by
  classical
  have hp : p ≠ 0 := fun hp => h (hp ▸ Splits.zero)
  obtain ⟨q,fac⟩ := prod_multiset_X_sub_C_dvd p
  have nz : (p.roots.map (fun a => X-C a)).prod*q ≠ 0 := fac ▸ hp
  have deg := congrArg natDegree fac
  rw [natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),
    natDegree_multiset_prod_X_sub_C_eq_card] at deg
  have nonsmall : ¬q.natDegree ≤ 1 := by
    intro small
    apply h
    rw [fac]
    apply Splits.mul _ (Splits.of_natDegree_le_one small)
    apply Splits.multisetProd
    intro f hf
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_sub_C a
  omega

theorem root_in_sign_interval {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (signs : p.eval a * p.eval b < 0) : ∃ x ∈ Set.Ioo a b, p.eval x=0 := by
  rcases mul_neg_iff.mp signs with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact intermediate_value_Ioo' hab.le p.continuous.continuousOn ⟨hb,ha⟩
  · exact intermediate_value_Ioo hab.le p.continuous.continuousOn ⟨ha,hb⟩

theorem count_sign_intervals {d : ℕ} {p : ℝ[X]} (hp : p ≠ 0) (a : Fin (d+1) → ℝ)
    (mono : StrictMono a) (flip : ∀ i : Fin d,p.eval (a i.castSucc) * p.eval (a i.succ) < 0) :
    d ≤ p.roots.toFinset.card := by
  classical
  have hex (i : Fin d) := root_in_sign_interval (mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) (flip i)
  choose w between root using hex
  have increasing : StrictMono w := by
    intro i j lt
    have order : i.succ ≤ j.castSucc := by change i.val+1 ≤ j.val; omega
    exact lt_trans ((between i).2.trans_le (mono.monotone order)) (between j).1
  let emb : Fin d → ↥p.roots.toFinset := fun i =>
    ⟨w i,Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (root i))⟩
  have inject : Function.Injective emb := fun _ _ eq => increasing.injective (congrArg Subtype.val eq)
  simpa using Fintype.card_le_of_injective emb inject

end TransportationEhrhart

-- ==== from Conjectures.TransportationTwelveRoots ====
/-! Ten disjoint rational sign intervals and the strict Laguerre obstruction
determine the exact number of real roots, with or without multiplicity. -/

namespace TransportationEhrhart

open Polynomial

noncomputable def cut : Fin 11 → ℝ := ![-1000,-107,-19,-7,-3,-2,-1,-1/2,-1/3,-1/29,0]

theorem cut_increasing : StrictMono cut := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> simp [cut, Fin.succ, Fin.castSucc] <;> norm_num

theorem cut_signs (i : Fin 10) :
    (numerator 12).eval (cut i.castSucc) * (numerator 12).eval (cut i.succ) < 0 := by
  fin_cases i <;> simp [cut, Fin.succ, Fin.castSucc, numerator_twelve,
    eval_add, eval_mul, eval_pow] <;> norm_num

theorem twelve_degree : (numerator 12).natDegree=12 := by
  rw [numerator_twelve]
  compute_degree!

theorem twelve_real_roots : (numerator 12).roots.card=10 ∧ (numerator 12).roots.toFinset.card=10 := by
  classical
  have nonzero : numerator 12 ≠ 0 := fun h => by simpa [h] using twelve_degree
  have lower := count_sign_intervals nonzero cut cut_increasing cut_signs
  have upper := nonsplit_loses_two twelve_not_real_rooted
  have distinct := (numerator 12).roots.toFinset_card_le
  rw [twelve_degree] at upper
  omega

end TransportationEhrhart

-- ==== from Conjectures.TransportationComplexRoots ====
/-! Count the complex roots whose imaginary part is nonzero, with multiplicity. -/

namespace TransportationEhrhart

open Polynomial

noncomputable def nonrealRoots (p : ℝ[X]) : Multiset ℂ := by
  classical exact (p.map Complex.ofRealHom).roots.filter (fun z => z.im ≠ 0)

theorem complex_root_accounting (p : ℝ[X]) : p.roots.card+(nonrealRoots p).card=p.natDegree := by
  classical
  let f := Complex.ofRealHom
  have range_eq (z : ℂ) : z ∈ f.range ↔ z.im=0 := by
    constructor
    · rintro ⟨x,rfl⟩
      rfl
    · intro h
      refine ⟨z.re,Complex.ext rfl ?_⟩
      exact h.symm
  have partition := congrArg Multiset.card (Multiset.filter_add_not (fun z : ℂ => z ∈ f.range) (p.map f).roots)
  rw [Multiset.card_add,filter_roots_map_range_eq_map_roots (f := f) Complex.ofReal_injective,
    Multiset.card_map] at partition
  simp only [range_eq] at partition
  have total := (IsAlgClosed.splits (p.map f)).natDegree_eq_card_roots
  rw [p.natDegree_map_eq_of_injective Complex.ofReal_injective] at total
  exact partition.trans total.symm

theorem twelve_nonreal_roots : (nonrealRoots (numerator 12)).card=2 := by
  have h := complex_root_accounting (numerator 12)
  rw [twelve_real_roots.1,twelve_degree] at h
  omega

end TransportationEhrhart

-- ==== from Conjectures.GraphicalDistPolynomial ====
/-! Exact real and nonreal root counts for the polynomial calculated for the
71-vertex graphical dist witness. The combinatorial identification of its
coefficients is established in the accompanying counting proof. -/

namespace GraphicalDist

open Polynomial TransportationEhrhart

noncomputable def countPolynomial : ℝ[X] :=
  1
    + C 39107266706638074130173 * X
    + C 6765078327066380272517571423153 * X^2
    + C 82189424315990980085204618512164057 * X^3
    + C 82905415276856642619730095307189017066 * X^4
    + C 16526382228423021503581556385974052016842 * X^5
    + C 987906906419694779347246455363399916542090 * X^6
    + C 22139575978942228707001530815950789685216826 * X^7
    + C 209711111268296530173910267887037065157275213 * X^8
    + C 884985472776205339176079207358560903412102489 * X^9
    + C 1657899861445561274162132523505912684594788837 * X^10
    + C 1290631004279248342790934233568219551741889357 * X^11
    + C 348865855723500330449582031167081374873504296 * X^12

theorem count_degree : countPolynomial.natDegree = 12 := by
  unfold countPolynomial
  compute_degree!

theorem count_at_one : countPolynomial.eval 1 = 2 * 3^42 * 3628800 * 11^18 := by
  norm_num [countPolynomial, eval_add, eval_mul, eval_pow]

theorem laguerre_data :
    3^12 * countPolynomial.eval (-4/3) = 23181714921472531840851770215208815542627981495429 ∧
    3^11 * countPolynomial.derivative.eval (-4/3) = 2976186985131944285079888746762187947652010805847 ∧
    3^10 * countPolynomial.derivative.derivative.eval (-4/3) = 129363570079344150867377344669190554071573974959914 := by
  norm_num [countPolynomial, map_add, derivative_C_mul_X_pow, derivative_C_mul_X,
    derivative_C_mul, eval_add, eval_mul, eval_pow]

theorem laguerre_negative : laguerre countPolynomial (-4/3) < 0 := by
  obtain ⟨h,d,dd⟩ := laguerre_data
  unfold laguerre
  norm_num at h d dd ⊢
  rw [show countPolynomial.eval (-(4/3)) = 23181714921472531840851770215208815542627981495429 / 531441 by linarith only [h],
      show countPolynomial.derivative.eval (-(4/3)) = 2976186985131944285079888746762187947652010805847 / 177147 by linarith only [d],
      show countPolynomial.derivative.derivative.eval (-(4/3)) = 129363570079344150867377344669190554071573974959914 / 59049 by linarith only [dd]]
  norm_num

theorem count_not_split : ¬countPolynomial.Splits := by
  intro h
  exact (not_lt_of_ge (splits_laguerre_nonneg h _)) laguerre_negative

noncomputable def signCut : Fin 11 → ℝ :=
  ![-1,-1/3,-1/6,-1/12,-1/28,-1/70,-1/300,-1/3000,-1/30000,-1/10000000000,0]

theorem signCut_increasing : StrictMono signCut := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> simp [signCut, Fin.succ, Fin.castSucc] <;> norm_num

theorem signCut_alternates (i : Fin 10) :
    countPolynomial.eval (signCut i.castSucc) * countPolynomial.eval (signCut i.succ) < 0 := by
  fin_cases i <;> simp [signCut, Fin.succ, Fin.castSucc, countPolynomial,
    eval_add, eval_mul, eval_pow] <;> norm_num

theorem count_real_roots :
    countPolynomial.roots.card = 10 ∧ countPolynomial.roots.toFinset.card = 10 := by
  classical
  have nz : countPolynomial ≠ 0 := fun h => by simpa [h] using count_degree
  have lower := count_sign_intervals nz signCut signCut_increasing signCut_alternates
  have upper := nonsplit_loses_two count_not_split
  have distinct := countPolynomial.roots.toFinset_card_le
  rw [count_degree] at upper
  omega

theorem count_nonreal_roots : (nonrealRoots countPolynomial).card = 2 := by
  have account := complex_root_accounting countPolynomial
  rw [count_real_roots.1, count_degree] at account
  omega

end GraphicalDist

-- ==== from Conjectures.GraphicalDistFamily.Witness ====
/-! The 71-vertex graph and its graphical dist polynomial. -/

namespace GraphicalDistFamily

open Polynomial

/-- The edges of the 71-vertex graph, written with `a < b`. The core has hubs 42 and
43 with pages 2 to 21 and 22 to 41. The clique consists of 0 and 44 to 52, and the
vertices 53 to 70 are joined to the whole clique. -/
def witnessEdge (a b : ℕ) : Prop :=
  (a=0 ∧ (b=1 ∨ (2 ≤ b ∧ b ≤ 43) ∨ 44 ≤ b)) ∨
  (a=1 ∧ (b=42 ∨ b=43)) ∨
  (2 ≤ a ∧ a < 22 ∧ b=42) ∨ (22 ≤ a ∧ a < 42 ∧ b=43) ∨
  (44 ≤ a ∧ a ≤ 52 ∧ a < b)

/-- The 71-vertex graph. -/
def witness : SimpleGraph (Fin 71) where
  Adj u v := u ≠ v ∧ witnessEdge (min u.val v.val) (max u.val v.val)
  symm := ⟨by intro u v h; simpa only [ne_comm, min_comm, max_comm] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem witnessEdge_lt {a b : ℕ} (h : witnessEdge a b) : a < b := by
  unfold witnessEdge at h
  omega

theorem witness_adj (u v : Fin 71) :
    witness.Adj u v ↔ witnessEdge u.val v.val ∨ witnessEdge v.val u.val := by
  change (u ≠ v ∧ witnessEdge (min u.val v.val) (max u.val v.val)) ↔ _
  constructor
  · rintro ⟨-,h⟩
    rcases le_total u.val v.val with l | l
    · rw [min_eq_left l, max_eq_right l] at h; exact Or.inl h
    · rw [min_eq_right l, max_eq_left l] at h; exact Or.inr h
  · rintro (h | h)
    · have l := witnessEdge_lt h
      rw [min_eq_left l.le, max_eq_right l.le]
      exact ⟨fun e => l.ne (congrArg Fin.val e), h⟩
    · have l := witnessEdge_lt h
      rw [min_eq_right l.le, max_eq_left l.le]
      exact ⟨fun e => l.ne' (congrArg Fin.val e), h⟩

/-! ### The two parts -/

/-- Twenty pages at each hub. -/
abbrev twenty : Fin 2 → ℕ := fun _ => 20

/-- The label of a core vertex. -/
def coreLabel : Core 2 twenty → ℕ
  | .u => 0
  | .v => 1
  | .y i j => 2 + 20*i.val + j.val
  | .h i => 42 + i.val

theorem coreLabel_lt (x : Core 2 twenty) : coreLabel x < 44 := by
  rcases x with _|_|⟨i,j⟩|i
  · simp [coreLabel]
  · simp [coreLabel]
  · have hi : i.val < 2 := i.isLt
    have hj : j.val < 20 := j.isLt
    simp only [coreLabel]; omega
  · have hi : i.val < 2 := i.isLt
    simp only [coreLabel]; omega

/-- The label of a vertex of the clique part. -/
def cliqueLabel (k : ℕ) : ℕ := if k = 0 then 0 else 43 + k

/-- The core inside the 71-vertex graph. -/
def coreIn (x : Core 2 twenty) : Fin 71 := ⟨coreLabel x, (coreLabel_lt x).trans (by norm_num)⟩

/-- The clique part inside the 71-vertex graph. -/
def cliqueIn (k : Fin 28) : Fin 71 :=
  ⟨cliqueLabel k.val, by have := k.isLt; unfold cliqueLabel; split_ifs <;> omega⟩

theorem coreIn_strictMono : StrictMono coreIn := by
  intro a b h
  rw [Fin.lt_def]
  change coreLabel a < coreLabel b
  rw [Core.lt_iff] at h
  rcases a with _|_|⟨i,j⟩|i <;> rcases b with _|_|⟨i',j'⟩|i' <;>
    simp only [Core.key, Prod.Lex.toLex_lt_toLex, coreLabel] at h ⊢
  all_goals try have hi : i.val < 2 := i.isLt
  all_goals try have hj : j.val < 20 := j.isLt
  all_goals try have hi' : i'.val < 2 := i'.isLt
  all_goals try have hj' : j'.val < 20 := j'.isLt
  all_goals omega

theorem witness_isWedge : IsWedge witness (Core.graph 2 twenty) (cliqueGraph 28)
    coreIn cliqueIn .u 0 where
  mono₁ := coreIn_strictMono
  mono₂ a b h := by
    rw [Fin.lt_def] at h ⊢
    change cliqueLabel a.val < cliqueLabel b.val
    unfold cliqueLabel
    split_ifs <;> omega
  least₁ := Core.u_le
  least₂ := Fin.zero_le
  root := rfl
  meet a b e := by
    have e' : coreLabel a = cliqueLabel b.val := congrArg Fin.val e
    have ha := coreLabel_lt a
    have hb : b = 0 := by
      apply Fin.ext
      by_contra ne
      have ne' : b.val ≠ 0 := ne
      rw [cliqueLabel, ite_eq_right_of_eq_false _ _ (eq_false ne')] at e'
      omega
    refine ⟨?_, hb⟩
    subst hb
    exact coreIn_strictMono.injective e
  cover x := by
    have hx := x.isLt
    by_cases h0 : x.val = 0
    · exact Or.inl ⟨.u, Fin.ext h0.symm⟩
    by_cases h1 : x.val = 1
    · exact Or.inl ⟨.v, Fin.ext h1.symm⟩
    by_cases h2 : x.val < 42
    · exact Or.inl ⟨.y ⟨(x.val-2)/20, by omega⟩ ⟨(x.val-2)%20, Nat.mod_lt _ (by norm_num)⟩,
        Fin.ext (by simp only [coreIn, coreLabel]; omega)⟩
    by_cases h3 : x.val < 44
    · exact Or.inl ⟨.h ⟨x.val-42, by omega⟩, Fin.ext (by simp only [coreIn, coreLabel]; omega)⟩
    · refine Or.inr ⟨⟨x.val-43, by omega⟩, Fin.ext ?_⟩
      simp only [cliqueIn, cliqueLabel]
      split_ifs <;> omega
  adj₁ a b := by
    rw [witness_adj]
    simp only [coreIn, witnessEdge, Core.graph]
    rcases a with _|_|⟨i,j⟩|i <;> rcases b with _|_|⟨i',j'⟩|i' <;>
      simp only [Core.edge, coreLabel, Fin.ext_iff, or_false, false_or, or_true, true_or,
        iff_true, iff_false]
    all_goals try have hi : i.val < 2 := i.isLt
    all_goals try have hj : j.val < 20 := j.isLt
    all_goals try have hi' : i'.val < 2 := i'.isLt
    all_goals try have hj' : j'.val < 20 := j'.isLt
    all_goals first | omega | (simp; done) | (simp; omega)
  adj₂ a b := by
    have ha := a.isLt
    have hb := b.isLt
    rw [witness_adj]
    simp only [ne_eq, Fin.ext_iff, cliqueIn, witnessEdge, cliqueGraph, cliqueLabel]
    split_ifs <;> first | omega | (simp; done) | (simp; omega)
  cross a b e := by
    by_contra h
    obtain ⟨na,nb⟩ := not_or.mp h
    have ha := coreLabel_lt a
    have hb : b.val ≠ 0 := fun h => nb (Fin.ext h)
    have ha0 : coreLabel a ≠ 0 := by
      cases a <;> simp [coreLabel] at na ⊢
    have := (witness_adj _ _).mp e
    simp only [witnessEdge, coreIn, cliqueIn, cliqueLabel, ite_eq_right_of_eq_false _ _ (eq_false hb)]
      at this
    omega

theorem clique_values_low {n : ℕ} {E : Fin n → Fin n → Bool} (h : Good (cliqueGraph n) E) :
    positiveValues E ⊆ low := by
  intro k hk
  obtain ⟨k0,i,rfl⟩ := (mem_positiveValues _ _).mp hk
  refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero k0, ?_⟩
  refine (Finset.card_le_card ?_).trans ((card_first n).le.trans (min_le_right _ _))
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  have a := (h.adj hj.2).2
  have := Fin.lt_def.mp hj.1
  omega

/-! ### Unions of supports -/

theorem sum_supersets {B U : Finset ℕ} (h : B ⊆ U) :
    ∑ T ∈ U.powerset, (if B ⊆ T then (X^T.card * (1-X)^(U.card - T.card) : ℂ[X]) else 0) =
      X^B.card := by
  rw [← Finset.sum_filter]
  have e : ∑ T ∈ U.powerset.filter (B ⊆ ·), (X^T.card * (1-X)^(U.card - T.card) : ℂ[X]) =
      ∑ T ∈ (U \ B).powerset, X^B.card * (X^T.card * (1-X)^((U \ B).card - T.card)) := by
    refine Finset.sum_nbij' (fun T => T \ B) (fun T => B ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      exact Finset.sdiff_subset_sdiff hT.1 subset_rfl
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      exact ⟨Finset.union_subset h (hT.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro T hT
      exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hT).2
    · intro T hT
      have : Disjoint B T := (Finset.disjoint_sdiff).mono_right (Finset.mem_powerset.mp hT)
      exact Finset.union_sdiff_cancel_left this
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      have c1 := Finset.card_sdiff_add_card_eq_card hT.2
      have c2 := Finset.card_sdiff_add_card_eq_card h
      have c3 := Finset.card_le_card hT.1
      rw [← mul_assoc, ← pow_add]
      congr 2 <;> omega
  rw [e, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]
  simp

theorem union_expand (S₁ S₂ : Finset ℕ) (h : S₂ ⊆ low) : (X^(S₁ ∪ S₂).card : ℂ[X]) =
    ∑ T ∈ low.powerset, (X^T.card * (1-X)^(10 - T.card)) *
      ((if S₁ ∩ low ⊆ T then X^(S₁ \ low).card else 0) * (if S₂ ⊆ T then 1 else 0)) := by
  have c : (S₁ ∪ S₂).card = (S₁ \ low).card + ((S₁ ∩ low) ∪ S₂).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext k
      have := @h k
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    · rw [Finset.disjoint_left]
      intro k hk hk'
      rcases Finset.mem_union.mp hk' with a | a
      · exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_inter.mp a).2
      · exact (Finset.mem_sdiff.mp hk).2 (h a)
  rw [c, pow_add, ← sum_supersets (Finset.union_subset Finset.inter_subset_right h),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [show low.card = 10 from rfl]
  simp only [Finset.union_subset_iff]
  by_cases a : S₁ ∩ low ⊆ T <;> by_cases b : S₂ ⊆ T <;> simp [a, b]
  ring

/-- The core sum over choices whose positive values up to ten lie in `T`. -/
noncomputable def coreSum {r : ℕ} (M : Fin r → ℕ) (T : Finset ℕ) : ℂ[X] := ∑ ω : CoreData r M,
  if coreValues ω ∩ low ⊆ T then X^(coreValues ω \ low).card else 0

theorem clique_part (n : ℕ) (S₁ : Finset ℕ) :
    ∑ E ∈ goodSet (cliqueGraph n), (X^(S₁ ∪ positiveValues E).card : ℂ[X]) =
      ∑ T ∈ low.powerset, (X^T.card * (1-X)^(10 - T.card)) *
        (((∏ k ∈ Finset.range n, (1 + (T.filter fun a => 1 ≤ a ∧ a ≤ min k 10).card) : ℕ) : ℂ[X]) *
          (if S₁ ∩ low ⊆ T then X^(S₁ \ low).card else 0)) := by
  rw [Finset.sum_congr rfl fun E hE => union_expand S₁ (positiveValues E)
    (clique_values_low ((mem_goodSet _ _).mp hE)), Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole, clique_count, mul_comm (Nat.cast _)]

theorem dist_expand {N r n : ℕ} {M : Fin r → ℕ} {G : SimpleGraph (Fin N)}
    {f₁ : Core r M → Fin N} {f₂ : Fin n → Fin N} {z : Fin n}
    (h : IsWedge G (Core.graph r M) (cliqueGraph n) f₁ f₂ .u z) :
    distPolynomial G = ∑ T ∈ low.powerset, (X^T.card * (1-X)^(10 - T.card)) *
      (((∏ k ∈ Finset.range n, (1 + (T.filter fun a => 1 ≤ a ∧ a ≤ min k 10).card) : ℕ) : ℂ[X]) *
        coreSum M T) := by
  rw [distPolynomial_eq, sum_wedge h (fun S => (X^S.card : ℂ[X])),
    sum_core (fun S => ∑ E₂ ∈ goodSet (cliqueGraph n), (X^(S ∪ positiveValues E₂).card : ℂ[X])),
    Finset.sum_congr rfl fun ω _ => clique_part n (coreValues ω), Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, coreSum]

/-! ### The core sum -/

/-- The number of admissible choices at one hub with value `a`, for hubs with
`n` pages. -/
def weight (n : ℕ) (T : Finset ℕ) (A : Bool) (a : ℕ) : ℕ :=
  if a = 0 ∨ 10 < a ∨ a ∈ T then hubCount n A (decide (1 ∈ T)) a else 0

theorem sum_weight (n : ℕ) (T : Finset ℕ) (A : Bool) (g : ℕ → ℂ[X]) :
    ∑ x : Hub n, (if Allowed A (decide (1 ∈ T)) x ∧
      (hubValue A x = 0 ∨ 10 < hubValue A x ∨ hubValue A x ∈ T) then g (hubValue A x) else 0) =
      ∑ a ∈ Finset.range (n+3), (weight n T A a : ℂ[X]) * g a := by
  have := sum_hub n A (decide (1 ∈ T)) (fun a => if a = 0 ∨ 10 < a ∨ a ∈ T then g a else 0)
  simp only [ite_and]
  rw [this]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold weight
  split_ifs <;> simp

theorem core_condition {n : ℕ} {T : Finset ℕ} (A : Bool) (H : Fin 2 → Hub n) :
    coreValues (r := 2) (M := fun _ => n) (A,H) ∩ low ⊆ T ↔ (A = true → 1 ∈ T) ∧
      ∀ i, Allowed A (decide (1 ∈ T)) (H i) ∧
        (hubValue A (H i) = 0 ∨ 10 < hubValue A (H i) ∨ hubValue A (H i) ∈ T) := by
  have one : (1:ℕ) ∈ low := by decide
  constructor
  · intro h
    have get : ∀ k, k ∈ low → (k = A.toNat ∨ (∃ i, hubValue A (H i) = k) ∨
        ∃ i j, (pageD (hubB A (H i).1) ((H i).2 j)).toNat = k) → k ∈ T := by
      intro k hk hv
      refine h (Finset.mem_inter.mpr ⟨(mem_coreValues _ _).mpr ⟨?_, hv⟩, hk⟩)
      have := (Finset.mem_Icc.mp hk).1
      omega
    refine ⟨fun a => get 1 one (Or.inl (by simp [a])), fun i => ⟨fun j => ?_, ?_⟩⟩
    · rw [decide_eq_true_eq, or_iff_not_imp_right]
      intro d
      exact get 1 one (Or.inr (Or.inr ⟨i,j,by simp [Bool.eq_true_of_not_eq_false d]⟩))
    · by_cases z : hubValue A (H i) = 0
      · exact Or.inl z
      by_cases l : 10 < hubValue A (H i)
      · exact Or.inr (Or.inl l)
      · exact Or.inr (Or.inr (get _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (Or.inr (Or.inl ⟨i,rfl⟩))))
  · rintro ⟨h1,h2⟩ k hk
    obtain ⟨hv,hk⟩ := Finset.mem_inter.mp hk
    obtain ⟨k0,hv⟩ := (mem_coreValues _ _).mp hv
    have k10 := (Finset.mem_Icc.mp hk).2
    rcases hv with rfl | ⟨i,rfl⟩ | ⟨i,j,rfl⟩
    · cases A
      · exact absurd rfl k0
      · exact h1 rfl
    · have k10' : hubValue A (H i) ≤ 10 := k10
      exact ((h2 i).2.resolve_left k0).resolve_left (by omega)
    · have := (h2 i).1 j
      rw [decide_eq_true_eq] at this
      cases d : pageD (hubB A (H i).1) ((H i).2 j)
      · simp [d] at k0
      · exact this.resolve_right (by simp [d])

theorem core_high {n : ℕ} (A : Bool) (H : Fin 2 → Hub n) :
    coreValues (r := 2) (M := fun _ => n) (A,H) \ low =
      ({hubValue A (H 0), hubValue A (H 1)} : Finset ℕ).filter (10 < ·) := by
  ext k
  simp only [Finset.mem_sdiff, mem_coreValues, low, Finset.mem_Icc, Finset.mem_filter,
    Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_two]
  constructor
  · rintro ⟨⟨k0,h⟩,l⟩
    have k10 : 10 < k := by omega
    refine ⟨?_, k10⟩
    rcases h with h | h | h
    · have := Bool.toNat_le A; omega
    · exact h.imp Eq.symm Eq.symm
    · rcases h with ⟨j,h⟩ | ⟨j,h⟩ <;>
        exact absurd (h ▸ Bool.toNat_le _ : k ≤ 1) (by omega)
  · rintro ⟨h,l⟩
    exact ⟨⟨by omega, Or.inr (Or.inl (h.imp Eq.symm Eq.symm))⟩, by omega⟩

theorem pair_power (a b : ℕ) : (X^(({a,b} : Finset ℕ).filter (10 < ·)).card : ℂ[X]) =
    (if 10 < a then 0 else 1) * (if 10 < b then 0 else 1) +
    ((if 10 < a then 0 else 1) * (if 10 < b then 1 else 0) +
      (if 10 < a then 1 else 0) * (if 10 < b then 0 else 1)) * X +
    (if 10 < a then 1 else 0) * (if 10 < b then 1 else 0) * X^2 +
    (if a = b then (if 10 < a then 1 else 0) else 0) * (X - X^2) := by
  by_cases e : a = b
  · subst e
    by_cases h : 10 < a <;> simp [h, Finset.filter_singleton]
  · by_cases ha : 10 < a <;> by_cases hb : 10 < b <;>
      simp [ha, hb, e, Finset.filter_insert, Finset.filter_singleton]

theorem weight_low {T : Finset ℕ} (hT : T ⊆ low) (A : Bool) :
    ∑ a ∈ Finset.range 23, (weight 20 T A a : ℂ[X]) * (if 10 < a then 0 else 1) =
      (lowCount A (decide (1 ∈ T)) T : ℂ[X]) := by
  have n0 : 0 ∉ T := fun h => by simpa [low] using hT h
  rw [lowCount, ← Finset.sum_insert n0]
  push_cast
  symm
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    · have := (Finset.mem_Icc.mp (hT ha)).2
      exact Finset.mem_range.mpr (by omega)
  · intro a ha
    obtain ⟨-,ha⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨h0,h1⟩ := not_or.mp (mt Finset.mem_insert.mpr ha)
    by_cases l : 10 < a <;> simp [weight, l, h0, h1]
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp [weight]
    · have := (Finset.mem_Icc.mp (hT ha)).2
      simp [weight, ha, not_lt.mpr this]

theorem range_high (g : ℕ → ℂ[X]) :
    ∑ a ∈ Finset.range 23, (if 10 < a then g a else 0) = ∑ a ∈ Finset.Ico 11 23, g a := by
  rw [← Finset.sum_filter]
  congr 1

theorem weight_high (T : Finset ℕ) (A : Bool) :
    ∑ a ∈ Finset.range 23, (weight 20 T A a : ℂ[X]) * (if 10 < a then 1 else 0) =
      (highCount A (decide (1 ∈ T)) : ℂ[X]) := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [range_high, highCount]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  have : 10 < a := (Finset.mem_Ico.mp ha).1
  simp [weight, this]

theorem weight_pairs (T : Finset ℕ) (A : Bool) :
    ∑ a ∈ Finset.range 23, (weight 20 T A a : ℂ[X])^2 * (if 10 < a then 1 else 0) =
      (highPairs A (decide (1 ∈ T)) : ℂ[X]) := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [range_high, highPairs]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  have : 10 < a := (Finset.mem_Ico.mp ha).1
  simp [weight, this]

theorem double_sum (N : Finset ℕ) (w l h : ℕ → ℂ[X]) :
    ∑ a ∈ N, ∑ b ∈ N, w a * (w b * (l a * l b + (l a * h b + h a * l b) * X +
      h a * h b * X^2 + (if a = b then h a else 0) * (X - X^2))) =
    (∑ a ∈ N, w a * l a)^2 + 2 * (∑ a ∈ N, w a * l a) * (∑ a ∈ N, w a * h a) * X +
      (∑ a ∈ N, w a * h a)^2 * X^2 + (∑ a ∈ N, w a^2 * h a) * (X - X^2) := by
  have split : ∀ a ∈ N, ∑ b ∈ N, w a * (w b * (l a * l b + (l a * h b + h a * l b) * X +
      h a * h b * X^2 + (if a = b then h a else 0) * (X - X^2))) =
      w a * l a * (∑ b ∈ N, w b * l b) + (w a * l a * (∑ b ∈ N, w b * h b) +
        w a * h a * (∑ b ∈ N, w b * l b)) * X + w a * h a * (∑ b ∈ N, w b * h b) * X^2 +
        w a^2 * h a * (X - X^2) := by
    intro a ha
    have diag : ∑ b ∈ N, w a * w b * (if a = b then h a else 0) = w a^2 * h a := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, ha, ite_true]; ring
    rw [← diag]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_congr rfl split]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

theorem sum_pair {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (g : α → α → ℂ[X]) : ∑ x, ∑ y, (if P x ∧ P y then g x y else 0) =
      ∑ x, if P x then (∑ y, if P y then g x y else 0) else 0 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [h]

theorem coreSum_direction (n : ℕ) (T : Finset ℕ) (A : Bool) :
    (∑ H : Fin 2 → Hub n, if coreValues (r := 2) (M := fun _ => n) (A,H) ∩ low ⊆ T then
        (X^(coreValues (r := 2) (M := fun _ => n) (A,H) \ low).card : ℂ[X]) else 0) =
      if A = true → 1 ∈ T then ∑ a ∈ Finset.range (n+3), ∑ b ∈ Finset.range (n+3),
        (weight n T A a : ℂ[X]) * ((weight n T A b : ℂ[X]) *
          X^(({a,b} : Finset ℕ).filter (10 < ·)).card) else 0 := by
  simp only [core_condition, core_high]
  by_cases hA : A = true → 1 ∈ T
  · rw [ite_eq_left hA, ← (finTwoArrowEquiv (Hub n)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [eq_true hA, true_and, Fin.forall_fin_two, finTwoArrowEquiv_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sum_pair (fun x : Hub n => Allowed A (decide (1 ∈ T)) x ∧
      (hubValue A x = 0 ∨ 10 < hubValue A x ∨ hubValue A x ∈ T))
      (fun x y => X^(({hubValue A x, hubValue A y} : Finset ℕ).filter (10 < ·)).card)]
    simp only [fun x : Hub n => sum_weight n T A
      (fun b => (X^(({hubValue A x,b} : Finset ℕ).filter (10 < ·)).card : ℂ[X]))]
    rw [sum_weight n T A (fun a => ∑ b ∈ Finset.range (n+3), (weight n T A b : ℂ[X]) *
      X^(({a,b} : Finset ℕ).filter (10 < ·)).card)]
    simp only [Finset.mul_sum]
  · simp [hA]

theorem coreSum_split (n m : ℕ) (hm : m = n+3) (T : Finset ℕ) : coreSum (fun _ : Fin 2 => n) T =
    ∑ A : Bool, if A = true → 1 ∈ T then ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
      (weight n T A a : ℂ[X]) * ((weight n T A b : ℂ[X]) *
        X^(({a,b} : Finset ℕ).filter (10 < ·)).card) else 0 := by
  subst hm
  rw [coreSum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun A _ => coreSum_direction n T A

theorem direct_cast (F : Bool → Bool → ℕ) (T : Finset ℕ) : (direct F T : ℂ[X]) =
    ∑ A : Bool, if A = true → 1 ∈ T then (F A (decide (1 ∈ T)) : ℂ[X]) else 0 := by
  by_cases h : 1 ∈ T <;> simp [direct, h]

theorem coreSum_eq {T : Finset ℕ} (hT : T ⊆ low) : coreSum twenty T =
    (coreCoeff T 0 : ℂ[X]) + (coreCoeff T 1 : ℂ[X]) * X + (coreCoeff T 2 : ℂ[X]) * X^2 -
      (coreCoeff T 3 : ℂ[X]) * X^2 := by
  have quad : ∀ A : Bool, ∑ a ∈ Finset.range 23, ∑ b ∈ Finset.range 23,
      (weight 20 T A a : ℂ[X]) * ((weight 20 T A b : ℂ[X]) *
        X^(({a,b} : Finset ℕ).filter (10 < ·)).card) =
      (lowCount A (decide (1 ∈ T)) T : ℂ[X])^2 +
        2 * (lowCount A (decide (1 ∈ T)) T : ℂ[X]) * (highCount A (decide (1 ∈ T)) : ℂ[X]) * X +
        (highCount A (decide (1 ∈ T)) : ℂ[X])^2 * X^2 +
        (highPairs A (decide (1 ∈ T)) : ℂ[X]) * (X - X^2) := by
    intro A
    simp only [pair_power]
    rw [double_sum (Finset.range 23) (fun a => (weight 20 T A a : ℂ[X]))
      (fun a => if 10 < a then 0 else 1) (fun a => if 10 < a then 1 else 0),
      weight_low hT, weight_high, weight_pairs]
  rw [coreSum_split 20 23 rfl T]
  change _ = ((direct (fun A f => lowCount A f T^2) T : ℕ) : ℂ[X]) +
    ((direct (fun A f => 2*lowCount A f T*highCount A f + highPairs A f) T : ℕ) : ℂ[X]) * X +
    ((direct (fun A f => highCount A f^2) T : ℕ) : ℂ[X]) * X^2 -
    ((direct highPairs T : ℕ) : ℂ[X]) * X^2
  simp only [direct_cast, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [quad]
  split_ifs
  · push_cast
    ring
  · ring

/-! ### The polynomial -/

theorem dist_table : distPolynomial witness = ∑ k ∈ Finset.range 11, (X^k * (1-X)^(10-k)) *
    (∑ T ∈ Finset.powersetCard k low, ((cliqueCount T * coreCoeff T 0 : ℕ) : ℂ[X]) +
      (∑ T ∈ Finset.powersetCard k low, ((cliqueCount T * coreCoeff T 1 : ℕ) : ℂ[X])) * X +
      (∑ T ∈ Finset.powersetCard k low, ((cliqueCount T * coreCoeff T 2 : ℕ) : ℂ[X])) * X^2 -
      (∑ T ∈ Finset.powersetCard k low, ((cliqueCount T * coreCoeff T 3 : ℕ) : ℂ[X])) * X^2) := by
  rw [dist_expand witness_isWedge, Finset.sum_powerset]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hT
  rw [card, coreSum_eq sub, cliqueCount_eq sub]
  push_cast
  ring

theorem table_cast (i : Fin 4) (k : ℕ) (hk : k < 11) :
    ∑ T ∈ Finset.powersetCard k low, ((cliqueCount T * coreCoeff T i : ℕ) : ℂ[X]) =
      ((table i ⟨k,hk⟩ : ℕ) : ℂ[X]) := by
  rw [← Nat.cast_sum]
  exact congrArg _ (table_eq i ⟨k,hk⟩)

/-- The graphical dist polynomial of the 71-vertex graph is the computed polynomial. -/
theorem dist_witness :
    distPolynomial witness = GraphicalDist.countPolynomial.map Complex.ofRealHom := by
  rw [dist_table]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [table_cast _ 0 (by norm_num), table_cast _ 1 (by norm_num),
    table_cast _ 2 (by norm_num), table_cast _ 3 (by norm_num), table_cast _ 4 (by norm_num),
    table_cast _ 5 (by norm_num), table_cast _ 6 (by norm_num), table_cast _ 7 (by norm_num),
    table_cast _ 8 (by norm_num), table_cast _ 9 (by norm_num), table_cast _ 10 (by norm_num)]
  simp only [table, GraphicalDist.countPolynomial]
  simp
  simp only [map_ofNat]
  ring

end GraphicalDistFamily

-- ==== from Conjectures.GraphicalDistGraph ====
/-! The ordered graph, its acyclic orientations, and the distinct positive
earlier-indegree statistic from Alexandersson's conjecture. -/

namespace GraphicalDist

open Polynomial

abbrev Arcs (n : ℕ) := Finset (Fin n × Fin n)

def Directed {n : ℕ} (o : Arcs n) (v w : Fin n) : Prop := (v,w) ∈ o

def Acyclic {n : ℕ} (o : Arcs n) : Prop := ∀ v, ¬Relation.TransGen (Directed o) v v

theorem acyclic_iff_rank {n : ℕ} (o : Arcs n) :
    Acyclic o ↔ ∃ rank : Fin n → ℕ, ∀ a b, Directed o a b → rank a < rank b := by
  classical
  constructor
  · intro ac
    let pred (v : Fin n) := Finset.univ.filter (fun w => Relation.TransGen (Directed o) w v)
    refine ⟨fun v => (pred v).card, ?_⟩
    intro a b edge
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.tail edge⟩
    · intro eq
      have existing : a ∈ pred b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .single edge⟩
      rw [← eq] at existing
      exact ac a (Finset.mem_filter.mp existing).2
  · rintro ⟨rank,inc⟩ a cycle
    have walk {v w} (h : Relation.TransGen (Directed o) v w) : rank v < rank w := by
      induction h with
      | single edge => exact inc _ _ edge
      | tail _ edge ih => exact ih.trans (inc _ _ edge)
    exact (lt_irrefl _) (walk cycle)

def IsOrientation {n : ℕ} (G : SimpleGraph (Fin n)) (o : Arcs n) : Prop :=
  (∀ v w, G.Adj v w ↔ Directed o v w ∨ Directed o w v) ∧ Acyclic o

noncomputable def orientations {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Arcs n) := by
  classical exact Finset.univ.filter (IsOrientation G)

theorem mem_orientations {n : ℕ} (G : SimpleGraph (Fin n)) (o : Arcs n) :
    o ∈ orientations G ↔ IsOrientation G o := by classical simp [orientations]

def earlierIndegree {n : ℕ} (o : Arcs n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w => w < v ∧ (w,v) ∈ o)).card

def support {n : ℕ} (o : Arcs n) : Finset ℕ := (Finset.univ.image (earlierIndegree o)).erase 0

noncomputable def dist {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ[X] :=
  ∑ o ∈ orientations G, X^(support o).card

theorem dist_at_one {n : ℕ} (G : SimpleGraph (Fin n)) :
    (dist G).eval 1 = (orientations G).card := by
  classical simp [dist, eval_finsetSum, eval_pow]

/-- Earlier neighbors in the specified vertex order. The two hubs are 42 and
43. The clique contains 0 and vertices 44 through 52. -/
def earlierNeighbors (v : ℕ) : Finset ℕ :=
  if v = 0 then ∅ else if v < 42 then {0}
  else if v = 42 then {0,1} ∪ Finset.Ico 2 22
  else if v = 43 then {0,1} ∪ Finset.Ico 22 42
  else insert 0 (Finset.Ico 44 (min v 53))

theorem earlierNeighbors_lt {w v : ℕ} (mem : w ∈ earlierNeighbors v) : w < v := by
  unfold earlierNeighbors at mem
  split_ifs at mem <;> simp_all <;> omega

def witnessEdges : Finset (ℕ × ℕ) :=
  (Finset.range 71).biUnion (fun v => (earlierNeighbors v).image (fun w => (w,v)))

theorem mem_witnessEdges (w v : ℕ) : (w,v) ∈ witnessEdges ↔ v < 71 ∧ w ∈ earlierNeighbors v := by
  simp [witnessEdges]

set_option maxRecDepth 5000 in
theorem witness_edges_ordered (w v : ℕ) (mem : (w,v) ∈ witnessEdges) : w < v ∧ v < 71 := by
  obtain ⟨small,h⟩ := (mem_witnessEdges w v).mp mem
  exact ⟨earlierNeighbors_lt h,small⟩

set_option maxRecDepth 5000 in
theorem witness_edge_count : witnessEdges.card = 310 := by
  unfold witnessEdges
  rw [Finset.card_biUnion]
  · have inj (v : ℕ) : Function.Injective (fun w : ℕ => (w,v)) := fun _ _ h => congrArg Prod.fst h
    simp only [Finset.card_image_of_injective _ (inj _)]
    decide
  · intro a _ b _ diff
    apply Finset.disjoint_left.mpr
    intro e ha hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,same⟩ := Finset.mem_image.mp hb
    exact diff (congrArg Prod.snd same).symm

def witnessGraph : SimpleGraph (Fin 71) :=
  SimpleGraph.fromRel (fun a b => (a.val,b.val) ∈ witnessEdges)

theorem witness_adjacency (v w : Fin 71) :
    witnessGraph.Adj v w ↔ v ≠ w ∧ ((v.val,w.val) ∈ witnessEdges ∨ (w.val,v.val) ∈ witnessEdges) := Iff.rfl

end GraphicalDist

-- ==== from Conjectures.GraphicalDistInsertions ====
/-! A vertex attached to an oriented edge has exactly three acyclic placements.
The memoized support calculation uses the four page polynomials below. -/

namespace GraphicalDist

open Polynomial

/-- The two flags place the old endpoints before the new vertex. -/
def triangleExtension {V : Type*} (r : V → V → Prop) (u v : V) (a b : Bool) :
    Option V → Option V → Prop
  | some x,some y => r x y
  | some x,none => (x=u ∧ a=true) ∨ (x=v ∧ b=true)
  | none,some y => (y=u ∧ a=false) ∨ (y=v ∧ b=false)
  | none,none => False

theorem triangle_rank_iff {V : Type*} (r : V → V → Prop) (u v : V) (uv : r u v)
    (old : ∃ rank : V → ℕ, ∀ p q, r p q → rank p < rank q) (a b : Bool) :
    (∃ rank : Option V → ℕ, ∀ p q, triangleExtension r u v a b p q → rank p < rank q) ↔
        (b=true → a=true) := by
  constructor
  · rintro ⟨rank,inc⟩ hb
    by_contra ha
    have e₁ := inc (some u) (some v) uv
    have e₂ := inc (some v) none (Or.inr ⟨rfl,hb⟩)
    have e₃ := inc none (some u) (Or.inl ⟨rfl,by simpa using ha⟩)
    omega
  · rintro compatible
    obtain ⟨rank,inc⟩ := old
    have ordered := inc u v uv
    let newRank : Option V → ℕ :=
      fun p => match p with
      | some x => 2*rank x+2
      | none => if a then (if b then 2*rank v+3 else 2*rank u+3) else 2*rank u+1
    refine ⟨newRank,?_⟩
    intro p q edge
    cases p with
    | some x =>
      cases q with
      | some y => have h := inc x y edge; change 2*rank x+2 < 2*rank y+2; omega
      | none =>
        change (x=u ∧ a=true) ∨ (x=v ∧ b=true) at edge
        rcases edge with ⟨hx,ha⟩ | ⟨hx,hb⟩
        · subst x
          cases b <;> simp [newRank,ha]
          omega
        · subst x
          simp [newRank,compatible hb,hb]
    | none =>
      cases q with
      | none => exact False.elim edge
      | some y =>
        change (y=u ∧ a=false) ∨ (y=v ∧ b=false) at edge
        rcases edge with ⟨hy,ha⟩ | ⟨hy,hb⟩
        · subst y
          simp [newRank,ha]
        · subst y
          cases a <;> simp [newRank,hb] <;> omega

def gapFlags : Fin 3 → Bool × Bool := ![(false,false),(true,false),(true,true)]

theorem gapFlags_injective : Function.Injective gapFlags := by decide

theorem gapFlags_range (a b : Bool) :
    (∃ i : Fin 3, gapFlags i=(a,b)) ↔ (b=true → a=true) := by
  cases a <;> cases b <;> decide

theorem acyclic_edge_placements {n : ℕ} (o : Arcs n) (ac : Acyclic o) (u v : Fin n)
    (uv : Directed o u v) (a b : Bool) :
    (∃ rank : Option (Fin n) → ℕ, ∀ p q, triangleExtension (Directed o) u v a b p q → rank p < rank q) ↔
        ∃ i : Fin 3, gapFlags i=(a,b) :=
  (triangle_rank_iff _ _ _ uv ((acyclic_iff_rank o).mp ac) a b).trans (gapFlags_range a b).symm

/-- The first component is the page contribution to the hub indegree. The
second records whether the lower-labeled vertex u points into the page. -/
def pageData (forward : Bool) (i : Fin 3) : ℕ × Bool :=
  let f := gapFlags i
  if forward then (if f.2 then 0 else 1,f.1) else (if f.1 then 0 else 1,f.2)

noncomputable def pageTerm (forward excludeOne : Bool) (i : Fin 3) : ℕ[X] :=
  if excludeOne && (pageData forward i).2 then 0 else X^(pageData forward i).1

noncomputable def pageFactor (forward excludeOne : Bool) : ℕ[X] :=
  ∑ i : Fin 3, pageTerm forward excludeOne i

theorem page_factors : pageFactor true false = 1+2*X ∧ pageFactor false false = 2+X ∧
    pageFactor true true = X ∧ pageFactor false true = 1+X := by
  norm_num [pageFactor,pageTerm,pageData,gapFlags,Fin.sum_univ_succ]
  repeat' apply And.intro
  all_goals ring

theorem independent_page_weights (m : ℕ) (forward excludeOne : Bool) :
    ∑ f : Fin m → Fin 3, ∏ i, pageTerm forward excludeOne (f i) = (pageFactor forward excludeOne)^m := by
  rw [← Fintype.prod_sum]
  simp [pageFactor]

end GraphicalDist

-- ==== from Conjectures.GraphicalDistTheorems ====
/-! Root certificates and their precise relationship to the ordered-graph
counting problem. The equality to the full orientation sum is the remaining
finite combinatorial obligation. -/

namespace GraphicalDist

open Polynomial TransportationEhrhart

theorem orientation_count_consequences (counts : dist witnessGraph = countPolynomial) :
    (orientations witnessGraph).card = 2*3^42*3628800*11^18 ∧
    (dist witnessGraph).roots.toFinset.card = 10 ∧
    (nonrealRoots (dist witnessGraph)).card = 2 := by
  have total := dist_at_one witnessGraph
  rw [counts,count_at_one] at total
  constructor
  · exact_mod_cast total.symm
  · rw [counts]
    exact ⟨count_real_roots.2,count_nonreal_roots⟩

end GraphicalDist

-- ==== from Conjectures.GraphicalDistFamily ====
/-! Counterexamples to the graphical dist conjecture. For every even `r ≥ 2` some
connected chordal graph of width two with a vertex order has a graphical dist
polynomial with `r` distinct nonreal zeros. The polynomial of an explicit graph on 71
vertices also has a nonreal zero. -/

namespace GraphicalDistFamily

open Polynomial

/-- For every even `r ≥ 2` there is a connected chordal graph of width two on some
`Fin n` whose graphical dist polynomial has at least `r` distinct nonreal zeros. -/
theorem arbitrarily_many_roots (r : ℕ) (hr : 2 ≤ r) (he : Even r) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), G.Connected ∧ ChordalWidthTwo G ∧
      ∃ z : Fin r → ℂ, Function.Injective z ∧
        ∀ i, (distPolynomial G).eval (z i)=0 ∧ (z i).im ≠ 0 := by
  obtain ⟨M,R,L,h⟩ := family_roots r hr he
  exact ⟨_, familyGraph r M R L, familyGraph_connected, familyGraph_chordal (by omega), h⟩

/-- The graphical dist polynomial of the 71-vertex graph has a nonreal zero. -/
theorem explicit_witness :
    ∃ z : ℂ, (distPolynomial witness).eval z=0 ∧ z.im ≠ 0 := by
  classical
  have card := GraphicalDist.count_nonreal_roots
  obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [card]; norm_num :
    0 < (TransportationEhrhart.nonrealRoots GraphicalDist.countPolynomial).card)
  rw [TransportationEhrhart.nonrealRoots, Multiset.mem_filter] at hz
  refine ⟨z, ?_, hz.2⟩
  rw [dist_witness]
  exact (mem_roots'.mp hz.1).2

/-! ### The polynomial over the reals

The module `GraphicalDistGraph` states the orientation sum with sets of arcs and real
coefficients. The two definitions agree, so its conditional counts hold. -/

theorem witness_eq : witness = GraphicalDist.witnessGraph := by
  have key : ∀ a b : ℕ, b < 71 →
      (witnessEdge a b ↔ a ∈ GraphicalDist.earlierNeighbors b) := by
    intro a b hb
    unfold witnessEdge GraphicalDist.earlierNeighbors
    split_ifs <;> simp <;> omega
  ext u v
  rw [witness_adj, GraphicalDist.witness_adjacency, GraphicalDist.mem_witnessEdges,
    GraphicalDist.mem_witnessEdges, key _ _ v.isLt, key _ _ u.isLt]
  constructor
  · intro h
    refine ⟨?_, h.imp (fun h => ⟨v.isLt,h⟩) fun h => ⟨u.isLt,h⟩⟩
    rintro rfl
    exact h.elim (fun h => (GraphicalDist.earlierNeighbors_lt h).ne rfl)
      fun h => (GraphicalDist.earlierNeighbors_lt h).ne rfl
  · exact fun h => h.2.imp And.right And.right

theorem distPolynomial_eq_map {n : ℕ} (G : SimpleGraph (Fin n)) :
    distPolynomial G = (GraphicalDist.dist G).map Complex.ofRealHom := by
  classical
  rw [distPolynomial_eq, GraphicalDist.dist, Polynomial.map_sum]
  simp only [Polynomial.map_pow, Polynomial.map_X]
  symm
  refine Finset.sum_nbij' (fun o a b => decide ((a,b) ∈ o))
    (fun E => Finset.univ.filter fun p => E p.1 p.2 = true) ?_ ?_ ?_ ?_ ?_
  · intro o ho
    obtain ⟨h1,h2⟩ := (GraphicalDist.mem_orientations _ _).mp ho
    obtain ⟨rank,inc⟩ := (GraphicalDist.acyclic_iff_rank o).mp h2
    have arc : ∀ u v, decide ((u,v) ∈ o) = true → GraphicalDist.Directed o u v :=
      fun u v h => (decide_eq_true_eq.mp h : (u,v) ∈ o)
    refine (mem_goodSet _ _).mpr ⟨fun u v => ⟨by simpa [GraphicalDist.Directed] using h1 u v, ?_⟩,
      fun v => (rank v : ℤ), fun u v e => Nat.cast_lt.mpr (inc u v (arc _ _ e))⟩
    rintro ⟨a,b⟩
    exact lt_asymm (inc u v (arc _ _ a)) (inc v u (arc _ _ b))
  · intro E hE
    obtain ⟨h1,rank,inc⟩ := (mem_goodSet _ _).mp hE
    refine (GraphicalDist.mem_orientations _ _).mpr
      ⟨fun u v => by simpa [GraphicalDist.Directed] using (h1 u v).1, ?_⟩
    have walk : ∀ {u v}, Relation.TransGen (GraphicalDist.Directed
        (Finset.univ.filter fun p : Fin n × Fin n => E p.1 p.2 = true)) u v → rank u < rank v := by
      intro u v h
      induction h with
      | single e => exact inc _ _ (by simpa [GraphicalDist.Directed] using e)
      | tail _ e ih => exact ih.trans (inc _ _ (by simpa [GraphicalDist.Directed] using e))
    exact fun v h => lt_irrefl _ (walk h)
  · intro o _
    ext p
    simp
  · intro E _
    funext a b
    simp
  · intro o _
    congr 2
    ext k
    simp [GraphicalDist.support, GraphicalDistFamily.positiveValues,
      GraphicalDist.earlierIndegree, GraphicalDistFamily.earlyValue]

/-- The orientation sum of the 71-vertex graph has the computed coefficients. -/
theorem dist_witnessGraph :
    GraphicalDist.dist GraphicalDist.witnessGraph = GraphicalDist.countPolynomial :=
  Polynomial.map_injective _ Complex.ofReal_injective
    ((distPolynomial_eq_map _).symm.trans (witness_eq ▸ dist_witness))

/-- The number of acyclic orientations of the 71-vertex graph, and the numbers of
distinct real roots and of nonreal roots (with multiplicity) of its polynomial. -/
theorem witness_counts :
    (GraphicalDist.orientations GraphicalDist.witnessGraph).card = 2*3^42*3628800*11^18 ∧
    (GraphicalDist.dist GraphicalDist.witnessGraph).roots.toFinset.card = 10 ∧
    (TransportationEhrhart.nonrealRoots
      (GraphicalDist.dist GraphicalDist.witnessGraph)).card = 2 :=
  GraphicalDist.orientation_count_consequences dist_witnessGraph

end GraphicalDistFamily

open Prove2MeAlexanderssonGraphicalDist

lemma chordal_bridge {n : ℕ} (G : SimpleGraph (Fin n)) :
    GraphicalDistFamily.ChordalWidthTwo G ↔ Prove2MeAlexanderssonGraphicalDist.ChordalWidthTwo G := by
  unfold GraphicalDistFamily.ChordalWidthTwo Prove2MeAlexanderssonGraphicalDist.ChordalWidthTwo
  rfl

lemma dist_poly_bridge {n : ℕ} (G : SimpleGraph (Fin n)) :
    GraphicalDistFamily.distPolynomial G =
      Prove2MeAlexanderssonGraphicalDist.distPolynomial G := by
  unfold GraphicalDistFamily.distPolynomial Prove2MeAlexanderssonGraphicalDist.distPolynomial
  unfold GraphicalDistFamily.Oriented Prove2MeAlexanderssonGraphicalDist.Oriented
  unfold GraphicalDistFamily.Acyclic Prove2MeAlexanderssonGraphicalDist.Acyclic
  unfold GraphicalDistFamily.distinctPositive Prove2MeAlexanderssonGraphicalDist.distinctPositive
  unfold GraphicalDistFamily.earlyIndegree Prove2MeAlexanderssonGraphicalDist.earlyIndegree
  rfl

theorem solution (r : ℕ) (hr : 2 ≤ r) (he : Even r) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), G.Connected ∧
      Prove2MeAlexanderssonGraphicalDist.ChordalWidthTwo G ∧
      ∃ z : Fin r → ℂ, Function.Injective z ∧
        ∀ i, (Prove2MeAlexanderssonGraphicalDist.distPolynomial G).eval (z i) = 0 ∧
          (z i).im ≠ 0 := by
  obtain ⟨n, G, hconn, hchord, z, hinj, hroots⟩ :=
    GraphicalDistFamily.arbitrarily_many_roots r hr he
  refine ⟨n, G, hconn, (chordal_bridge G).1 hchord, z, hinj, ?_⟩
  intro i
  refine ⟨?_, (hroots i).2⟩
  simpa only [dist_poly_bridge G] using (hroots i).1
