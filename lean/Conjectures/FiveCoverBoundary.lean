/-
Universal cubic boundary replacements for five-cycle double covers, after
`results/five-cycle-double-cover-universal-boundary/PROOF.md`: for every `d ≥ 3` there is
a cubic network with `d` ports and `19 d - 36` vertices which extends exactly the port
labellings of sum zero.
-/
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.FinCases

namespace FiveCoverBoundary

/-- A subset of the five member indices, with symmetric difference as `^^^`. -/
abbrev Word := BitVec 5

/-- The ten two-element subsets: the possible labels of an edge covered twice. -/
def pairs : List Word := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24]

/-- A two-element subset of the five indices. -/
def IsPair (x : Word) : Prop := x ∈ pairs

instance : DecidablePred IsPair := fun x => inferInstanceAs (Decidable (x ∈ pairs))

/-- `IsPair` says that exactly two of the five bits are set. -/
theorem isPair_iff (x : Word) :
    IsPair x ↔ ((List.range 5).filter fun i => x.getLsbD i).length = 2 := by
  revert x; decide

/-! ### Cubic networks -/

/-- A cubic network with ports indexed by `ι`: each vertex carries three half-edges, each
half-edge is joined to another one or is a port, and each port is used once. -/
structure Network (ι : Type) where
  V : Type
  [fintype : Fintype V]
  wire : V × Fin 3 → (V × Fin 3) ⊕ ι
  symm : ∀ d e, wire d = .inl e → wire e = .inl d
  loopless : ∀ d e, wire d = .inl e → d.1 ≠ e.1
  port : ι → V × Fin 3
  wire_port : ∀ i, wire (port i) = .inr i
  port_wire : ∀ d i, wire d = .inr i → d = port i

attribute [instance] Network.fintype

/-- The number of vertices. -/
def Network.size {ι : Type} (N : Network ι) : ℕ := Fintype.card N.V

/-- `N.Extends b`: the port labels `b` extend to a labelling of all half-edges by pairs
which agrees along edges and has symmetric difference zero at every vertex. These are
exactly the five-cycle double covers of the network with the given boundary. -/
def Network.Extends {ι : Type} (N : Network ι) (b : ι → Word) : Prop :=
  ∃ l : N.V × Fin 3 → Word, (∀ d, IsPair (l d)) ∧ (∀ d e, N.wire d = .inl e → l d = l e) ∧
    (∀ i, l (N.port i) = b i) ∧ ∀ v, l (v, 0) ^^^ l (v, 1) ^^^ l (v, 2) = 0

/-- Rename the ports. -/
def Network.relabel {ι κ : Type} (N : Network ι) (e : ι ≃ κ) : Network κ where
  V := N.V
  wire d := Sum.map id e (N.wire d)
  symm d d' h := by
    rcases hd : N.wire d with x | x <;> simp [hd] at h
    subst h; simp [N.symm _ _ hd]
  loopless d d' h := by
    rcases hd : N.wire d with x | x <;> simp [hd] at h
    subst h; exact N.loopless _ _ hd
  port k := N.port (e.symm k)
  wire_port k := by simp [N.wire_port]
  port_wire d k h := by
    rcases hd : N.wire d with x | x <;> simp [hd] at h
    subst h; simpa using N.port_wire _ _ hd

theorem Network.extends_relabel {ι κ : Type} (N : Network ι) (e : ι ≃ κ) (b : κ → Word) :
    (N.relabel e).Extends b ↔ N.Extends (b ∘ e) := by
  have wire : ∀ d d', (N.relabel e).wire d = .inl d' ↔ N.wire d = .inl d' := by
    intro d d'
    change Sum.map id e (N.wire d) = .inl d' ↔ N.wire d = .inl d'
    rcases N.wire d with x | x
    · exact ⟨fun h => congrArg _ (Sum.inl.inj h), fun h => congrArg _ (Sum.inl.inj h)⟩
    · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  constructor
  · rintro ⟨l, h1, h2, h3, h4⟩
    refine ⟨l, h1, fun d d' h => h2 d d' ((wire d d').2 h), fun i => ?_, h4⟩
    have := h3 (e i)
    change l (N.port (e.symm (e i))) = _ at this
    rwa [e.symm_apply_apply] at this
  · rintro ⟨l, h1, h2, h3, h4⟩
    refine ⟨l, h1, fun d d' h => h2 d d' ((wire d d').1 h), fun k => ?_, h4⟩
    change l (N.port (e.symm k)) = _
    simpa using h3 (e.symm k)

/-! ### Gluing -/

section Glue

variable {ι κ μ : Type} (A : Network (ι ⊕ κ)) (B : Network (κ ⊕ μ))

/-- The wiring of the glued network. -/
def glueWire : (A.V ⊕ B.V) × Fin 3 → ((A.V ⊕ B.V) × Fin 3) ⊕ (ι ⊕ μ)
  | (.inl v, i) =>
    match A.wire (v, i) with
    | .inl e => .inl (.inl e.1, e.2)
    | .inr (.inl p) => .inr (.inl p)
    | .inr (.inr k) => .inl (.inr (B.port (.inl k)).1, (B.port (.inl k)).2)
  | (.inr v, i) =>
    match B.wire (v, i) with
    | .inl e => .inl (.inr e.1, e.2)
    | .inr (.inl k) => .inl (.inl (A.port (.inr k)).1, (A.port (.inr k)).2)
    | .inr (.inr q) => .inr (.inr q)

/-- Half-edges of the two parts, seen in the glued network. -/
def inA (d : A.V × Fin 3) : (A.V ⊕ B.V) × Fin 3 := (.inl d.1, d.2)

def inB (d : B.V × Fin 3) : (A.V ⊕ B.V) × Fin 3 := (.inr d.1, d.2)

theorem glueWire_A (d : A.V × Fin 3) : glueWire A B (inA A B d) =
    match A.wire d with
    | .inl e => .inl (inA A B e)
    | .inr (.inl p) => .inr (.inl p)
    | .inr (.inr k) => .inl (inB A B (B.port (.inl k))) := rfl

theorem glueWire_B (d : B.V × Fin 3) : glueWire A B (inB A B d) =
    match B.wire d with
    | .inl e => .inl (inB A B e)
    | .inr (.inl k) => .inl (inA A B (A.port (.inr k)))
    | .inr (.inr q) => .inr (.inr q) := rfl

theorem dart_cases (d : (A.V ⊕ B.V) × Fin 3) : (∃ a, d = inA A B a) ∨ ∃ b, d = inB A B b := by
  rcases d with ⟨v | v, i⟩
  · exact Or.inl ⟨(v, i), rfl⟩
  · exact Or.inr ⟨(v, i), rfl⟩

theorem inA_injective : Function.Injective (inA A B) := fun x y h => by
  simpa [inA, Prod.ext_iff] using h

theorem inB_injective : Function.Injective (inB A B) := fun x y h => by
  simpa [inB, Prod.ext_iff] using h

theorem inA_ne_inB (a : A.V × Fin 3) (b : B.V × Fin 3) : inA A B a ≠ inB A B b := by
  simp [inA, inB, Prod.ext_iff]

/-- The only half-edges of one part joined to the other are the glued ports. -/
theorem glueWire_AA (d e : A.V × Fin 3) :
    glueWire A B (inA A B d) = .inl (inA A B e) ↔ A.wire d = .inl e := by
  rw [glueWire_A]
  rcases A.wire d with x | p | k <;> simp [(inA_injective A B).eq_iff, (inA_ne_inB A B _ _).symm]

theorem glueWire_BB (d e : B.V × Fin 3) :
    glueWire A B (inB A B d) = .inl (inB A B e) ↔ B.wire d = .inl e := by
  rw [glueWire_B]
  rcases B.wire d with x | k | q <;> simp [(inB_injective A B).eq_iff, inA_ne_inB A B]

theorem glueWire_AB (d : A.V × Fin 3) (e : B.V × Fin 3) :
    glueWire A B (inA A B d) = .inl (inB A B e) ↔ ∃ k, d = A.port (.inr k) ∧ e = B.port (.inl k) := by
  rw [glueWire_A]
  constructor
  · intro h
    rcases hw : A.wire d with x | p | k <;> rw [hw] at h <;> simp only at h
    · exact absurd (Sum.inl.inj h) (inA_ne_inB A B _ _)
    · exact absurd h Sum.inr_ne_inl
    · exact ⟨k, A.port_wire _ _ hw, (inB_injective A B (Sum.inl.inj h)).symm⟩
  · rintro ⟨k, rfl, rfl⟩
    rw [A.wire_port]

theorem glueWire_BA (d : B.V × Fin 3) (e : A.V × Fin 3) :
    glueWire A B (inB A B d) = .inl (inA A B e) ↔ ∃ k, d = B.port (.inl k) ∧ e = A.port (.inr k) := by
  rw [glueWire_B]
  constructor
  · intro h
    rcases hw : B.wire d with x | k | q <;> rw [hw] at h <;> simp only at h
    · exact absurd (Sum.inl.inj h).symm (inA_ne_inB A B _ _)
    · exact ⟨k, B.port_wire _ _ hw, (inA_injective A B (Sum.inl.inj h)).symm⟩
    · exact absurd h Sum.inr_ne_inl
  · rintro ⟨k, rfl, rfl⟩
    rw [B.wire_port]

/-- Glue the `κ` ports of two networks. -/
def glue : Network (ι ⊕ μ) where
  V := A.V ⊕ B.V
  wire := glueWire A B
  symm d e h := by
    rcases dart_cases A B d with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases dart_cases A B e with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · rw [glueWire_AA] at h ⊢; exact A.symm _ _ h
    · rw [glueWire_AB] at h
      rw [glueWire_BA]
      obtain ⟨k, h1, h2⟩ := h
      exact ⟨k, h2, h1⟩
    · rw [glueWire_BA] at h
      rw [glueWire_AB]
      obtain ⟨k, h1, h2⟩ := h
      exact ⟨k, h2, h1⟩
    · rw [glueWire_BB] at h ⊢; exact B.symm _ _ h
  loopless d e h := by
    rcases dart_cases A B d with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases dart_cases A B e with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · rw [glueWire_AA] at h
      exact fun c => A.loopless _ _ h (Sum.inl.inj c)
    · exact Sum.inl_ne_inr
    · exact Sum.inr_ne_inl
    · rw [glueWire_BB] at h
      exact fun c => B.loopless _ _ h (Sum.inr.inj c)
  port
    | .inl i => inA A B (A.port (.inl i))
    | .inr j => inB A B (B.port (.inr j))
  wire_port
    | .inl i => by rw [glueWire_A, A.wire_port]
    | .inr j => by rw [glueWire_B, B.wire_port]
  port_wire d p h := by
    rcases dart_cases A B d with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [glueWire_A] at h
      rcases hw : A.wire a with x | i | k <;> rw [hw] at h <;> simp only at h
      · exact absurd h Sum.inl_ne_inr
      · obtain rfl := Sum.inr.inj h
        rw [A.port_wire _ _ hw]
      · exact absurd h Sum.inl_ne_inr
    · rw [glueWire_B] at h
      rcases hw : B.wire b with x | k | j <;> rw [hw] at h <;> simp only at h
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inl_ne_inr
      · obtain rfl := Sum.inr.inj h
        rw [B.port_wire _ _ hw]

theorem size_glue : (glue A B).size = A.size + B.size := Fintype.card_sum

/-- A boundary extends over a glued network exactly when some labels of the glued wires
extend it over both parts. -/
theorem extends_glue (b : ι ⊕ μ → Word) :
    (glue A B).Extends b ↔ ∃ c : κ → Word,
      A.Extends (Sum.elim (b ∘ .inl) c) ∧ B.Extends (Sum.elim c (b ∘ .inr)) := by
  constructor
  · rintro ⟨l, h1, h2, h3, h4⟩
    have glued : ∀ k, l (inA A B (A.port (.inr k))) = l (inB A B (B.port (.inl k))) :=
      fun k => h2 _ _ ((glueWire_AB A B _ _).2 ⟨k, rfl, rfl⟩)
    refine ⟨fun k => l (inA A B (A.port (.inr k))),
      ⟨fun d => l (inA A B d), fun d => h1 _, fun d e h => h2 _ _ ((glueWire_AA A B _ _).2 h),
        ?_, fun v => h4 (.inl v)⟩,
      ⟨fun d => l (inB A B d), fun d => h1 _, fun d e h => h2 _ _ ((glueWire_BB A B _ _).2 h),
        ?_, fun v => h4 (.inr v)⟩⟩
    · rintro (i | k)
      · exact h3 (.inl i)
      · rfl
    · rintro (k | j)
      · exact (glued k).symm
      · exact h3 (.inr j)
  · rintro ⟨c, ⟨la, a1, a2, a3, a4⟩, ⟨lb, b1, b2, b3, b4⟩⟩
    let l : (A.V ⊕ B.V) × Fin 3 → Word :=
      fun d => Sum.elim (fun v => la (v, d.2)) (fun v => lb (v, d.2)) d.1
    have lA : ∀ d, l (inA A B d) = la d := fun _ => rfl
    have lB : ∀ d, l (inB A B d) = lb d := fun _ => rfl
    refine ⟨l, fun d => ?_, fun d e h => ?_, ?_, ?_⟩
    · rcases dart_cases A B d with ⟨a, rfl⟩ | ⟨b', rfl⟩
      · exact a1 _
      · exact b1 _
    · change glueWire A B d = .inl e at h
      rcases dart_cases A B d with ⟨a, rfl⟩ | ⟨b', rfl⟩ <;>
        rcases dart_cases A B e with ⟨a', rfl⟩ | ⟨b'', rfl⟩
      · exact a2 _ _ ((glueWire_AA A B _ _).1 h)
      · obtain ⟨k, rfl, rfl⟩ := (glueWire_AB A B _ _).1 h
        rw [lA, lB, a3, b3]; rfl
      · obtain ⟨k, rfl, rfl⟩ := (glueWire_BA A B _ _).1 h
        rw [lA, lB, a3, b3]; rfl
      · exact b2 _ _ ((glueWire_BB A B _ _).1 h)
    · rintro (i | j)
      · exact a3 (.inl i)
      · exact b3 (.inr j)
    · rintro (v | v)
      · exact a4 v
      · exact b4 v

end Glue

/-! ### Arithmetic of labels -/

theorem bit_zero (i : ℕ) : (0 : Word).getLsbD i = false := BitVec.getLsbD_zero

/-- Exclusive or is addition in `(ℤ/2)⁵`: identities between such sums are checked bitwise. -/
local macro "bits" i:ident hi:ident : tactic =>
  `(tactic| (simp only [BitVec.eq_of_getLsbD_eq_iff, BitVec.getLsbD_xor, bit_zero]
             intro $i:ident $hi:ident
             simp only [BitVec.eq_of_getLsbD_eq_iff, BitVec.getLsbD_xor, bit_zero] at *))

/-- The sums of two pairs: the sixteen subsets of even size. -/
def evens : List Word := [0, 3, 5, 6, 9, 10, 12, 15, 17, 18, 20, 23, 24, 27, 29, 30]

theorem xor_pairs_mem : ∀ a ∈ pairs, ∀ b ∈ pairs, a ^^^ b ∈ evens := by decide

theorem xor_evens_mem : ∀ a ∈ evens, ∀ b ∈ pairs, a ^^^ b ∈ evens ++ pairs.map (· ^^^ 15) ++
    [1, 2, 4, 7, 8, 11, 13, 14, 16, 19, 21, 22, 25, 26, 28, 31] := by decide

theorem xor_evens : ∀ a ∈ evens, ∀ b ∈ evens, a ^^^ b ∈ evens := by decide

/-- Every even subset is a sum of two pairs. -/
theorem exists_xor : ∀ s ∈ evens, ∃ p ∈ pairs, ∃ q ∈ pairs, s = p ^^^ q := by decide

/-- The choice of the internal label on the four-port network. -/
theorem choose_four : ∀ a ∈ pairs, ∀ b ∈ pairs, ∀ c ∈ pairs, a ^^^ b ^^^ c ∈ pairs →
    ∃ x ∈ pairs, x ^^^ a ∈ pairs ∧ x ^^^ a ^^^ b ∈ pairs ∧ ∃ y ∈ pairs, y ^^^ c ∈ pairs ∧
      y ^^^ c ^^^ (a ^^^ b ^^^ c) ∈ pairs ∧ x ^^^ y ∈ pairs := by
  set_option maxRecDepth 100000 in decide

/-- The choice of the first link of the triangle. -/
theorem choose_link : ∀ S ∈ evens, ∀ T ∈ evens, ∃ x ∈ pairs, x ^^^ S ∈ pairs ∧ x ^^^ T ∈ pairs := by
  set_option maxRecDepth 100000 in decide

/-! ### The building blocks -/

/-- A single vertex with two wires and one outer port. -/
def leaf : Network (Fin 2 ⊕ Fin 1) where
  V := Unit
  wire d := .inr (![.inl 0, .inl 1, .inr 0] d.2)
  symm := by rintro _ _ h; cases h
  loopless := by rintro _ _ h; cases h
  port p := ((), Sum.elim ![0, 1] (fun _ => 2) p)
  wire_port p := by
    rcases p with i | i
    · fin_cases i <;> rfl
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
  port_wire d p h := by
    obtain rfl := Sum.inr.inj h
    obtain ⟨_, i⟩ := d
    fin_cases i <;> rfl

theorem extends_leaf (b : Fin 2 ⊕ Fin 1 → Word) : leaf.Extends b ↔
    (∀ p, IsPair (b p)) ∧ b (.inr 0) = b (.inl 0) ^^^ b (.inl 1) := by
  have key : ∀ x y z : Word, x ^^^ y ^^^ z = 0 ↔ z = x ^^^ y := by
    intro x y z
    constructor <;> intro h <;> bits i hi <;> have := h i hi <;> revert this <;>
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> decide
  constructor
  · rintro ⟨l, h1, _, h3, h4⟩
    refine ⟨fun p => h3 p ▸ h1 _, ?_⟩
    have e0 : l ((), 0) = b (.inl 0) := h3 (.inl 0)
    have e1 : l ((), 1) = b (.inl 1) := h3 (.inl 1)
    have e2 : l ((), 2) = b (.inr 0) := h3 (.inr 0)
    have := h4 ()
    rw [e0, e1, e2] at this
    exact (key _ _ _).1 this
  · rintro ⟨hb, h⟩
    refine ⟨fun d => ![b (.inl 0), b (.inl 1), b (.inr 0)] d.2, fun d => ?_,
      fun _ _ h => (by cases h), fun p => ?_, fun _ => (key _ _ _).2 h⟩
    · obtain ⟨_, i⟩ := d
      fin_cases i <;> exact hb _
    · rcases p with i | i
      · fin_cases i <;> rfl
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl

/-- The wiring of the four-port network: the edge `0 – 1` and the two paths `0 – 2 – 3 – 1`
and `0 – 4 – 5 – 1`, with the ports at the inner vertices of the paths. -/
def fourWire : Fin 6 × Fin 3 → (Fin 6 × Fin 3) ⊕ Fin 4 := fun d =>
  ![![.inl (1, 0), .inl (2, 0), .inl (4, 0)],
    ![.inl (0, 0), .inl (3, 1), .inl (5, 1)],
    ![.inl (0, 1), .inl (3, 0), .inr 0],
    ![.inl (2, 1), .inl (1, 1), .inr 1],
    ![.inl (0, 2), .inl (5, 0), .inr 2],
    ![.inl (4, 1), .inl (1, 2), .inr 3]] d.1 d.2

/-- The universal four-port network. -/
def four : Network (Fin 4) where
  V := Fin 6
  wire := fourWire
  symm := by decide
  loopless := by decide
  port i := (![2, 3, 4, 5] i, 2)
  wire_port := by decide
  port_wire := by decide

theorem extends_four (b : Fin 4 → Word) : four.Extends b ↔
    (∀ i, IsPair (b i)) ∧ b 0 ^^^ b 1 ^^^ b 2 ^^^ b 3 = 0 := by
  constructor
  · rintro ⟨l, h1, h2, h3, h4⟩
    change Fin 6 × Fin 3 → Word at l
    refine ⟨fun i => h3 i ▸ h1 _, ?_⟩
    have p0 : l ((2 : Fin 6), 2) = b 0 := h3 0
    have p1 : l ((3 : Fin 6), 2) = b 1 := h3 1
    have p2 : l ((4 : Fin 6), 2) = b 2 := h3 2
    have p3 : l ((5 : Fin 6), 2) = b 3 := h3 3
    have w : ∀ d e, fourWire d = .inl e → l d = l e := h2
    have v : ∀ u : Fin 6, l (u, 0) ^^^ l (u, 1) ^^^ l (u, 2) = 0 := h4
    have v0 := v 0; have v1 := v 1; have v2 := v 2
    have v3 := v 3; have v4 := v 4; have v5 := v 5
    rw [p0] at v2; rw [p1] at v3; rw [p2] at v4; rw [p3] at v5
    rw [w (1, 0) (0, 0) rfl] at v1
    rw [w (2, 0) (0, 1) rfl] at v2
    rw [w (3, 0) (2, 1) rfl, w (3, 1) (1, 1) rfl] at v3
    rw [w (4, 0) (0, 2) rfl] at v4
    rw [w (5, 0) (4, 1) rfl, w (5, 1) (1, 2) rfl] at v5
    bits i hi
    have a0 := v0 i hi; have a1 := v1 i hi; have a2 := v2 i hi
    have a3 := v3 i hi; have a4 := v4 i hi; have a5 := v5 i hi
    revert a0 a1 a2 a3 a4 a5
    generalize (l (0, 0)).getLsbD i = e0
    generalize (l (0, 1)).getLsbD i = e1
    generalize (l (0, 2)).getLsbD i = e2
    generalize (l (1, 1)).getLsbD i = e3
    generalize (l (1, 2)).getLsbD i = e4
    generalize (l (2, 1)).getLsbD i = e5
    generalize (l (4, 1)).getLsbD i = e6
    generalize (b 0).getLsbD i = f0
    generalize (b 1).getLsbD i = f1
    generalize (b 2).getLsbD i = f2
    generalize (b 3).getLsbD i = f3
    revert e0 e1 e2 e3 e4 e5 e6 f0 f1 f2 f3
    decide
  · rintro ⟨hb, h⟩
    have last : b 3 = b 0 ^^^ b 1 ^^^ b 2 := by
      bits i hi
      have := h i hi
      revert this
      cases (b 0).getLsbD i <;> cases (b 1).getLsbD i <;> cases (b 2).getLsbD i <;>
        cases (b 3).getLsbD i <;> decide
    obtain ⟨x, hx, hxa, hxb, y, hy, hyc, hyd, hxy⟩ :=
      choose_four _ (hb 0) _ (hb 1) _ (hb 2) (last ▸ hb 3)
    rw [← last] at hyd
    let t : Fin 6 → Fin 3 → Word :=
      ![![x ^^^ y, x, y],
        ![x ^^^ y, x ^^^ b 0 ^^^ b 1, y ^^^ b 2 ^^^ b 3],
        ![x, x ^^^ b 0, b 0],
        ![x ^^^ b 0, x ^^^ b 0 ^^^ b 1, b 1],
        ![y, y ^^^ b 2, b 2],
        ![y ^^^ b 2, y ^^^ b 2 ^^^ b 3, b 3]]
    refine ⟨fun d => t d.1 d.2, ?_, ?_, ?_, ?_⟩
    · rintro ⟨u, j⟩
      fin_cases u <;> fin_cases j <;>
        first | exact hxy | exact hx | exact hy | exact hxa | exact hxb | exact hyc
              | exact hyd | exact hb _
    · rintro ⟨u, j⟩ e he
      change fourWire (u, j) = .inl e at he
      fin_cases u <;> fin_cases j <;>
        first
          | (obtain rfl := Sum.inl.inj he; rfl)
          | exact absurd he Sum.inr_ne_inl
    · intro i
      fin_cases i <;> rfl
    · intro u
      change Fin 6 at u
      change t u 0 ^^^ t u 1 ^^^ t u 2 = 0
      have zero : ∀ i < 5, ((b 0).getLsbD i ^^ (b 1).getLsbD i ^^ (b 2).getLsbD i ^^
          (b 3).getLsbD i) = false := by
        intro i hi
        have := congrArg (fun w : Word => w.getLsbD i) h
        simpa using this
      fin_cases u <;> simp only [t] <;> (bits i hi; have := zero i hi; revert this) <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
          BitVec.getLsbD_xor] <;>
        cases x.getLsbD i <;> cases y.getLsbD i <;> cases (b 0).getLsbD i <;>
        cases (b 1).getLsbD i <;> cases (b 2).getLsbD i <;> cases (b 3).getLsbD i <;> decide

/-! ### Six ports: a triangle of four-port networks -/

/-- Identities between sums of labels, checked bit by bit. -/
theorem xor_self_cancel (a x : Word) : a ^^^ x ^^^ x = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- The two four-port networks joined along the first link of the triangle. -/
def sixHalf : Network ((Fin 2 ⊕ Fin 1) ⊕ (Fin 2 ⊕ Fin 1)) :=
  glue (ι := Fin 2 ⊕ Fin 1) (κ := Fin 1) (μ := Fin 2 ⊕ Fin 1)
    (four.relabel
      { toFun := ![.inl (.inl 0), .inl (.inl 1), .inr 0, .inl (.inr 0)]
        invFun := Sum.elim (Sum.elim ![0, 1] fun _ => 3) fun _ => 2
        left_inv := by decide
        right_inv := by decide })
    (four.relabel
      { toFun := ![.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inr 0)]
        invFun := Sum.elim (fun _ => 0) (Sum.elim ![1, 2] fun _ => 3)
        left_inv := by decide
        right_inv := by decide })

/-- The universal six-port network with paired ports. -/
def six : Network ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) :=
  glue (ι := Fin 2 ⊕ Fin 2) (κ := Fin 2) (μ := Fin 2)
    (sixHalf.relabel
      { toFun := Sum.elim (Sum.elim (fun i => .inl (.inl i)) fun _ => .inr 0)
          (Sum.elim (fun i => .inl (.inr i)) fun _ => .inr 1)
        invFun := Sum.elim
          (Sum.elim (fun i => .inl (.inl i)) fun i => .inr (.inl i))
          ![.inl (.inr 0), .inr (.inr 0)]
        left_inv := by decide
        right_inv := by decide })
    (four.relabel
      { toFun := ![.inl 0, .inl 1, .inr 0, .inr 1]
        invFun := Sum.elim ![0, 1] ![2, 3]
        left_inv := by decide
        right_inv := by decide })

theorem size_six : six.size = 18 := rfl

/-- The sum of the two labels of a bundle. -/
def bundle (w : Fin 2 → Word) : Word := w 0 ^^^ w 1

theorem extends_six (b : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → Word) : six.Extends b ↔
    (∀ p, IsPair (b p)) ∧ bundle (fun i => b (.inl (.inl i))) ^^^
      bundle (fun i => b (.inl (.inr i))) ^^^ bundle (fun i => b (.inr i)) = 0 := by
  unfold six sixHalf
  simp only [extends_glue, Network.extends_relabel, extends_four]
  constructor
  · rintro ⟨c, ⟨d, ⟨h0, s0⟩, h1, s1⟩, h2, s2⟩
    refine ⟨?_, ?_⟩
    · rintro ((i | i) | i)
      · fin_cases i
        exacts [h0 0, h0 1]
      · fin_cases i
        exacts [h1 1, h1 2]
      · fin_cases i
        exacts [h2 2, h2 3]
    · unfold bundle
      bits i hi
      have e0 := s0 i hi
      have e1 := s1 i hi
      have e2 := s2 i hi
      simp [Sum.elim] at e0 e1 e2
      revert e0 e1 e2
      generalize (b (.inl (.inl 0))).getLsbD i = a0
      generalize (b (.inl (.inl 1))).getLsbD i = a1
      generalize (b (.inl (.inr 0))).getLsbD i = a2
      generalize (b (.inl (.inr 1))).getLsbD i = a3
      generalize (b (.inr 0)).getLsbD i = a4
      generalize (b (.inr 1)).getLsbD i = a5
      generalize (c 0).getLsbD i = y
      generalize (c 1).getLsbD i = z
      generalize (d 0).getLsbD i = x
      revert a0 a1 a2 a3 a4 a5 x y z
      decide
  · rintro ⟨hb, h⟩
    have even : ∀ u v : (Fin 2 ⊕ Fin 2) ⊕ Fin 2, b u ^^^ b v ∈ evens :=
      fun u v => xor_pairs_mem _ (hb u) _ (hb v)
    obtain ⟨x, hx, hxS, hxT⟩ := choose_link _ (even (.inl (.inl 0)) (.inl (.inl 1))) _
      (even (.inl (.inr 0)) (.inl (.inr 1)))
    set y := x ^^^ (b (.inl (.inl 0)) ^^^ b (.inl (.inl 1))) with hy
    set z := x ^^^ (b (.inl (.inr 0)) ^^^ b (.inl (.inr 1))) with hz
    have zero : ∀ i < 5, ((b (.inl (.inl 0))).getLsbD i ^^ (b (.inl (.inl 1))).getLsbD i ^^
        ((b (.inl (.inr 0))).getLsbD i ^^ (b (.inl (.inr 1))).getLsbD i) ^^
        ((b (.inr 0)).getLsbD i ^^ (b (.inr 1)).getLsbD i)) = false := by
      intro i hi
      have := congrArg (fun w : Word => w.getLsbD i) h
      simpa [bundle] using this
    refine ⟨![y, z], ⟨fun _ => x, ⟨fun i => ?_, ?_⟩, fun i => ?_, ?_⟩, fun i => ?_, ?_⟩
    · fin_cases i
      exacts [hb _, hb _, hx, hxS]
    · simp [Sum.elim, hy]
      bits i hi
      cases x.getLsbD i <;> cases (b (.inl (.inl 0))).getLsbD i <;>
        cases (b (.inl (.inl 1))).getLsbD i <;> rfl
    · fin_cases i
      exacts [hx, hb _, hb _, hxT]
    · simp [Sum.elim, hz]
      bits i hi
      cases x.getLsbD i <;> cases (b (.inl (.inr 0))).getLsbD i <;>
        cases (b (.inl (.inr 1))).getLsbD i <;> rfl
    · fin_cases i
      exacts [hxS, hxT, hb _, hb _]
    · simp [Sum.elim, hy, hz]
      bits i hi
      have := zero i hi
      revert this
      cases x.getLsbD i <;> cases (b (.inl (.inl 0))).getLsbD i <;>
        cases (b (.inl (.inl 1))).getLsbD i <;> cases (b (.inl (.inr 0))).getLsbD i <;>
        cases (b (.inl (.inr 1))).getLsbD i <;> cases (b (.inr 0)).getLsbD i <;>
        cases (b (.inr 1)).getLsbD i <;> decide

/-! ### The tree -/

/-- The symmetric difference of `d` labels. -/
def xsum : (d : ℕ) → (Fin d → Word) → Word
  | 0, _ => 0
  | d + 1, f => xsum d (fun i => f i.castSucc) ^^^ f (Fin.last d)

/-- The two pairs of ports of a node which face away from the root. -/
def twoBundles : Fin 2 ⊕ Fin 2 ≃ Fin 2 × Fin 2 where
  toFun := Sum.elim (fun k => (0, k)) fun k => (1, k)
  invFun p := ![.inl p.2, .inr p.2] p.1
  left_inv := by decide
  right_inv := by decide

/-- Split off the last bundle. -/
def lastBundle (m : ℕ) : Fin (m + 1) × Fin 2 ≃ (Fin m × Fin 2) ⊕ Fin 2 :=
  (finSumFinEquiv.symm.prodCongr (Equiv.refl _)).trans <|
    (Equiv.sumProdDistrib _ _ _).trans <|
      (Equiv.refl _).sumCongr (Equiv.uniqueProd (Fin 2) (Fin 1))

/-- The ports after a node has been glued to the last bundle. -/
def grown (m : ℕ) : (Fin m × Fin 2) ⊕ (Fin 2 × Fin 2) ≃ Fin (m + 2) × Fin 2 :=
  (Equiv.sumProdDistrib _ _ _).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl _))

theorem lastBundle_castSucc (m : ℕ) (i : Fin m) (k : Fin 2) :
    lastBundle m (i.castSucc, k) = .inl (i, k) :=
  (lastBundle m).apply_symm_apply (.inl (i, k))

theorem lastBundle_last (m : ℕ) (k : Fin 2) : lastBundle m (Fin.last m, k) = .inr k :=
  (lastBundle m).apply_symm_apply (.inr k)

/-- The six-port network, seen from the bundle which faces the root. -/
def node : Network (Fin 2 ⊕ (Fin 2 × Fin 2)) :=
  six.relabel ((Equiv.sumAssoc _ _ _).trans ((Equiv.refl _).sumCongr twoBundles))

/-- The inner nodes of a tree with `m + 3` leaves, with doubled edges. -/
def core : (m : ℕ) → Network (Fin (m + 3) × Fin 2)
  | 0 => six.relabel
      { toFun := Sum.elim (Sum.elim (fun k => (0, k)) fun k => (1, k)) fun k => (2, k)
        invFun := fun p => ![.inl (.inl p.2), .inl (.inr p.2), .inr p.2] p.1
        left_inv := by decide
        right_inv := by decide }
  | m + 1 => (glue ((core m).relabel (lastBundle (m + 2))) node).relabel (grown (m + 2))

theorem size_core (m : ℕ) : (core m).size = 18 * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (glue ((core m).relabel (lastBundle (m + 2))) node).size = _
    rw [size_glue]
    change (core m).size + 18 = _
    omega

theorem extends_core (m : ℕ) (b : Fin (m + 3) × Fin 2 → Word) : (core m).Extends b ↔
    (∀ p, IsPair (b p)) ∧ xsum (m + 3) (fun i => bundle fun k => b (i, k)) = 0 := by
  induction m with
  | zero =>
    unfold core
    rw [Network.extends_relabel, extends_six]
    refine and_congr ⟨fun h p => ?_, fun h p => h _⟩ ?_
    · obtain ⟨i, k⟩ := p
      fin_cases i
      exacts [h (.inl (.inl k)), h (.inl (.inr k)), h (.inr k)]
    · change bundle (fun k => b (0, k)) ^^^ bundle (fun k => b (1, k)) ^^^
          bundle (fun k => b (2, k)) = 0 ↔
        0 ^^^ bundle (fun k => b (0, k)) ^^^ bundle (fun k => b (1, k)) ^^^
          bundle (fun k => b (2, k)) = 0
      have zero : ∀ a : Word, 0 ^^^ a = a := fun _ => BitVec.zero_xor
      rw [zero]
  | succ m ih =>
    change ((glue ((core m).relabel (lastBundle (m + 2))) node).relabel (grown (m + 2))).Extends b
      ↔ _
    rw [Network.extends_relabel, extends_glue]
    unfold node
    simp only [Network.extends_relabel, ih, extends_six]
    set front : Word := xsum (m + 2) fun i => bundle fun k => b (i.castSucc.castSucc, k)
      with hfront
    set left : Word := bundle fun k => b ((Fin.last (m + 2)).castSucc, k) with hleft
    set right : Word := bundle fun k => b (Fin.last (m + 3), k) with hright
    have total : xsum (m + 1 + 3) (fun i => bundle fun k => b (i, k)) =
        front ^^^ left ^^^ right := rfl
    rw [total]
    have cancel : ∀ c : Word, (front ^^^ c = 0 ∧ c ^^^ left ^^^ right = 0) →
        front ^^^ left ^^^ right = 0 := by
      rintro c ⟨h1, h2⟩
      replace h1 : front = c := BitVec.xor_eq_zero_iff.1 h1
      rw [h1]; exact h2
    have glued : ∀ c : Fin 2 → Word,
        (xsum (m + 3) fun i => bundle fun k =>
          Sum.elim ((b ∘ grown (m + 2)) ∘ Sum.inl) c (lastBundle (m + 2) (i, k))) =
        front ^^^ bundle c := by
      intro c
      change (xsum (m + 2) fun i => bundle fun k => Sum.elim ((b ∘ grown (m + 2)) ∘ Sum.inl) c
          (lastBundle (m + 2) (i.castSucc, k))) ^^^ (bundle fun k =>
          Sum.elim ((b ∘ grown (m + 2)) ∘ Sum.inl) c (lastBundle (m + 2) (Fin.last (m + 2), k))) = _
      simp only [lastBundle_castSucc, lastBundle_last, Sum.elim_inl, Sum.elim_inr]
      rfl
    constructor
    · rintro ⟨c, ⟨h1, s1⟩, h2, s2⟩
      replace s1 := (glued c).symm.trans s1
      refine ⟨fun p => ?_, cancel (bundle c) ⟨s1, s2⟩⟩
      obtain ⟨q, rfl⟩ := (grown (m + 2)).surjective p
      rcases q with q | q
      · have := h1 ((lastBundle (m + 2)).symm (.inl q))
        rwa [Function.comp_apply, (lastBundle (m + 2)).apply_symm_apply] at this
      · obtain ⟨r, rfl⟩ := twoBundles.surjective q
        rcases r with k | k
        · exact h2 (.inl (.inr k))
        · exact h2 (.inr k)
    · rintro ⟨hb, h⟩
      have pair : ∀ i, bundle (fun k => b (i, k)) ∈ evens :=
        fun i => xor_pairs_mem _ (hb _) _ (hb _)
      have even : front ∈ evens := by
        have : ∀ n (f : Fin n → Word), (∀ i, f i ∈ evens) → xsum n f ∈ evens := by
          intro n
          induction n with
          | zero => intro f _; change (0 : Word) ∈ evens; decide
          | succ n ih => intro f hf; exact xor_evens _ (ih _ fun i => hf _) _ (hf _)
        exact this _ _ fun i => pair _
      obtain ⟨p, hp, q, hq, e⟩ := exists_xor _ even
      have c0 : bundle ![p, q] = front := e.symm
      refine ⟨![p, q], ⟨fun r => ?_, ?_⟩, fun r => ?_, ?_⟩
      · change IsPair (Sum.elim _ _ (lastBundle (m + 2) r))
        rcases lastBundle (m + 2) r with x | k
        · exact hb _
        · fin_cases k
          exacts [hp, hq]
      · exact (glued _).trans (by rw [c0]; exact BitVec.xor_self)
      · rcases r with (k | k) | k
        · fin_cases k
          exacts [hp, hq]
        · exact hb _
        · exact hb _
      · change bundle ![p, q] ^^^ left ^^^ right = 0
        rw [c0]; exact h

/-! ### The leaves -/

/-- One more leaf is attached to the last bundle. -/
def capPorts (k m : ℕ) : Fin k ⊕ (Fin (m + 1) × Fin 2) ≃ (Fin k ⊕ (Fin m × Fin 2)) ⊕ Fin 2 :=
  ((Equiv.refl _).sumCongr (lastBundle m)).trans (Equiv.sumAssoc _ _ _).symm

/-- The port names after the leaf is attached. -/
def cappedPorts (k m : ℕ) : (Fin k ⊕ (Fin m × Fin 2)) ⊕ Fin 1 ≃ Fin (k + 1) ⊕ (Fin m × Fin 2) :=
  (Equiv.sumAssoc _ _ _).trans <| ((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans <|
    (Equiv.sumAssoc _ _ _).symm.trans (finSumFinEquiv.sumCongr (Equiv.refl _))

theorem exists_capped (k m : ℕ) (h : 3 ≤ k + m) :
    ∃ N : Network (Fin k ⊕ (Fin m × Fin 2)), N.size + 36 = 19 * k + 18 * m ∧
      ∀ b, N.Extends b ↔ (∀ p, IsPair (b p)) ∧
        xsum k (fun i => b (.inl i)) = xsum m (fun j => bundle fun l => b (.inr (j, l))) := by
  induction k generalizing m with
  | zero =>
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    refine ⟨(core n).relabel (Equiv.emptySum (Fin 0) _).symm, ?_, fun b => ?_⟩
    · change (core n).size + 36 = _
      rw [size_core]
      omega
    · rw [Network.extends_relabel, extends_core]
      refine and_congr ⟨fun h p => ?_, fun h p => h _⟩ eq_comm
      rcases p with x | x
      · exact x.elim0
      · exact h x
  | succ k ih =>
    obtain ⟨N, size, ext⟩ := ih (m + 1) (by omega)
    refine ⟨(glue (N.relabel (capPorts k m)) leaf).relabel (cappedPorts k m), ?_, fun b => ?_⟩
    · change (glue (N.relabel (capPorts k m)) leaf).size + 36 = _
      rw [size_glue]
      change N.size + 1 + 36 = _
      omega
    · rw [Network.extends_relabel, extends_glue]
      simp only [Network.extends_relabel, ext, extends_leaf]
      set front : Word := xsum k fun i => b (.inl i.castSucc) with hfront
      set new : Word := b (.inl (Fin.last k)) with hnew
      set rest : Word := xsum m (fun j => bundle fun l => b (.inr (j, l))) with hrest
      have inner : ∀ c : Fin 2 → Word,
          (xsum k fun i => Sum.elim ((b ∘ cappedPorts k m) ∘ Sum.inl) c
            (capPorts k m (.inl i))) = front := fun _ => rfl
      have outer : ∀ c : Fin 2 → Word,
          (xsum (m + 1) fun j => bundle fun l => Sum.elim ((b ∘ cappedPorts k m) ∘ Sum.inl) c
            (capPorts k m (.inr (j, l)))) = rest ^^^ bundle c := by
        intro c
        have old : ∀ (j : Fin m) l, capPorts k m (.inr (j.castSucc, l)) = .inl (.inr (j, l)) := by
          intro j l
          change (Equiv.sumAssoc _ _ _).symm (.inr (lastBundle m (j.castSucc, l))) = _
          rw [lastBundle_castSucc]; rfl
        have new : ∀ l, capPorts k m (.inr (Fin.last m, l)) = .inr l := by
          intro l
          change (Equiv.sumAssoc _ _ _).symm (.inr (lastBundle m (Fin.last m, l))) = _
          rw [lastBundle_last]; rfl
        change (xsum m fun j => bundle fun l => Sum.elim ((b ∘ cappedPorts k m) ∘ Sum.inl) c
            (capPorts k m (.inr (j.castSucc, l)))) ^^^ (bundle fun l =>
            Sum.elim ((b ∘ cappedPorts k m) ∘ Sum.inl) c (capPorts k m (.inr (Fin.last m, l)))) = _
        simp only [old, new, Sum.elim_inl, Sum.elim_inr]
        rfl
      have leafSum : ∀ c : Fin 2 → Word, Sum.elim c ((b ∘ cappedPorts k m) ∘ Sum.inr) (.inr 0) =
          new := fun _ => rfl
      have total : (xsum (k + 1) fun i => b (.inl i)) = front ^^^ new := rfl
      simp only [Function.comp_apply, inner, outer, leafSum, Sum.elim_inl, total]
      change (∃ c : Fin 2 → Word, ((∀ p, IsPair (Sum.elim
          ((b ∘ cappedPorts k m) ∘ Sum.inl) c (capPorts k m p))) ∧ front = rest ^^^ bundle c) ∧
          (∀ p, IsPair (Sum.elim c ((b ∘ cappedPorts k m) ∘ Sum.inr) p)) ∧ new = bundle c) ↔
        (∀ p, IsPair (b p)) ∧ front ^^^ new = rest
      constructor
      · rintro ⟨c, ⟨h1, s1⟩, h2, s2⟩
        refine ⟨fun p => ?_, ?_⟩
        · obtain ⟨q, rfl⟩ := (cappedPorts k m).surjective p
          rcases q with q | q
          · have := h1 ((capPorts k m).symm (.inl q))
            rwa [(capPorts k m).apply_symm_apply] at this
          · exact h2 (.inr q)
        · rw [s1, s2, xor_self_cancel]
      · rintro ⟨hb, h⟩
        have sub : ∀ x, x ∈ pairs → x ∈ evens := by unfold pairs evens; decide
        obtain ⟨p, hp, q, hq, e⟩ := exists_xor _ (sub _ (hb (.inl (Fin.last k))))
        have c0 : bundle ![p, q] = new := e.symm
        refine ⟨![p, q], ⟨fun r => ?_, ?_⟩, fun r => ?_, c0.symm⟩
        · rcases capPorts k m r with x | x
          · exact hb _
          · fin_cases x
            exacts [hp, hq]
        · rw [c0, ← h, xor_self_cancel]
        · rcases r with x | x
          · fin_cases x
            exacts [hp, hq]
          · exact hb _

/-- **Universal replacements at arbitrary degree.** For every `d ≥ 3` there is a cubic
network with `d` ports and `19 d - 36` vertices which extends exactly the labellings of its
ports by pairs with symmetric difference zero. -/
theorem universal (d : ℕ) (hd : 3 ≤ d) : ∃ N : Network (Fin d), N.size = 19 * d - 36 ∧
    ∀ b : Fin d → Word, N.Extends b ↔ (∀ i, IsPair (b i)) ∧ xsum d b = 0 := by
  obtain ⟨N, size, ext⟩ := exists_capped d 0 (by omega)
  refine ⟨N.relabel (Equiv.sumEmpty (Fin d) (Fin 0 × Fin 2)), ?_, fun b => ?_⟩
  · change N.size = _
    omega
  · rw [Network.extends_relabel, ext]
    refine and_congr ⟨fun h i => h (.inl i), fun h p => ?_⟩ Iff.rfl
    rcases p with i | ⟨j, _⟩
    · exact h i
    · exact j.elim0

end FiveCoverBoundary
