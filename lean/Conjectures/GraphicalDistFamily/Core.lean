import Conjectures.GraphicalDistFamily.Basic
import Mathlib.Order.Prod.Lex.Basic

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
