import Definitions.Def_Prove2MeMonophonicProductCounterfamily
import Mathlib.Data.List.OfFn
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

section SolMonoFile0

/-! Independent monophonic colorings use proper color classes meeting every
induced path in at most two vertices. An induced path is an injective vertex
sequence preserving and reflecting precisely the consecutive edges. -/

namespace MonophonicProduct

abbrev Vertex := Fin 45

def consecutive {n : ℕ} (i j : Fin n) : Prop := i.val+1=j.val ∨ j.val+1=i.val

def InducedPath {V : Type*} (G : SimpleGraph V) {n : ℕ} (p : Fin n → V) : Prop :=
  (∀ i j,p i=p j → i=j) ∧ ∀ i j,G.Adj (p i) (p j) ↔ consecutive i j

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (p : Fin n → V) : Decidable (InducedPath G p) := by
  unfold InducedPath consecutive
  infer_instance

def inducedEmbedding {V : Type*} {G : SimpleGraph V} {n : ℕ} {p : Fin n → V}
    (hp : InducedPath G p) : SimpleGraph.pathGraph n ↪g G where
  toFun := p
  inj' := fun _ _ h => hp.1 _ _ h
  map_rel_iff' := (hp.2 _ _).trans SimpleGraph.pathGraph_adj.symm

theorem embedding_induced {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (p : SimpleGraph.pathGraph n ↪g G) : InducedPath G p :=
  ⟨fun _ _ h => p.injective h,fun _ _ => p.map_rel_iff.trans SimpleGraph.pathGraph_adj⟩

structure ValidColoring {V : Type*} (G : SimpleGraph V) {k : ℕ} (col : V → Fin k) : Prop where
  proper : ∀ a b,G.Adj a b → col a≠col b
  monophonic : ∀ {n : ℕ} (p : Fin n → V),InducedPath G p → ∀ i j l,
    i≠j → i≠l → j≠l → col (p i)=col (p j) → col (p i)≠col (p l)

def HasColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop := ∃ c : V → Fin k,ValidColoring G c

def ChromaticNumber {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  HasColoring G k ∧ ∀ m, HasColoring G m → k ≤ m

def sharedMask (a b : ℕ) : List ℕ → ℕ
  | [] => 0
  | m::ms => (if m.testBit a && m.testBit b then m else 0) ||| sharedMask a b ms

theorem sharedMask_mem (a b c : ℕ) (ms : List ℕ) :
    (sharedMask a b ms).testBit c=true ↔
      ∃ m∈ms,m.testBit a=true ∧ m.testBit b=true ∧ m.testBit c=true := by
  induction ms with
  | nil => simp [sharedMask]
  | cons m ms ih =>
    cases ha : m.testBit a <;> cases hb : m.testBit b <;>
      simp [sharedMask,ha,hb,ih]

end MonophonicProduct
end SolMonoFile0

section SolMonoFile1

/-! Triangle-expanded prisms and their single-edge subdivisions. A station
is a vertex of one of the two original rings. Its three ports point forward,
backward and along the rung, in that order. -/

namespace MonophonicProduct

abbrev Station (s : ℕ) := Fin 2 × Fin s
abbrev Port (s : ℕ) := Station s × Fin 3
abbrev PrismEdge (s : ℕ) := Port s ⊕ (Station s ⊕ Fin s)
abbrev PrismVertex (s : ℕ) := Port s ⊕ PrismEdge s

def prismEnds (s : ℕ) : PrismEdge s → Port s × Port s
  | .inl (u,j) => ((u,j),(u,finRotate 3 j))
  | .inr (.inl (r,i)) => (((r,i),0),((r,finRotate s i),1))
  | .inr (.inr i) => (((0,i),2),((1,i),2))

def incident (s : ℕ) (v : Port s) (e : PrismEdge s) := v=(prismEnds s e).1 ∨ v=(prismEnds s e).2

def prismAdj (s : ℕ) : PrismVertex s → PrismVertex s → Prop
  | .inl p,.inr e => incident s p e
  | .inr e,.inl p => incident s p e
  | _,_ => False

def subdivision (s : ℕ) : SimpleGraph (PrismVertex s) where
  Adj := prismAdj s
  symm := ⟨fun a b h => by cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun a => by cases a <;> exact id⟩

instance (s : ℕ) : DecidableRel (subdivision s).Adj := by
  intro a b
  cases a <;> cases b <;> unfold subdivision prismAdj <;> dsimp only
  all_goals first | exact isFalse id | unfold incident; infer_instance

theorem edge_count (s : ℕ) : Fintype.card (PrismEdge s)=9*s := by
  simp only [PrismEdge,Port,Station,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
  omega

theorem vertex_count (s : ℕ) : Fintype.card (PrismVertex s)=15*s := by
  simp only [PrismVertex,Fintype.card_sum,Port,Station,Fintype.card_prod,Fintype.card_fin]
  omega

def dualLabel (s : ℕ) : PrismVertex s → PrismEdge s
  | .inl p => .inl p
  | .inr e => e

theorem dual_label_pair (s : ℕ) (a b : PrismVertex s) (same : dualLabel s a=dualLabel s b) :
    a=b ∨ (subdivision s).Adj a b := by
  cases a with
  | inl p =>
    cases b with
    | inl q => exact Or.inl (congrArg Sum.inl (Sum.inl.inj same))
    | inr e =>
      change Sum.inl p=e at same
      subst e
      exact Or.inr (Or.inl rfl)
  | inr e =>
    cases b with
    | inl q =>
      change e=Sum.inl q at same
      subst e
      exact Or.inr (Or.inl rfl)
    | inr e' => exact Or.inl (congrArg Sum.inr same)

theorem dual_label_at_most_two (s : ℕ) (a b c : PrismVertex s)
    (ab : dualLabel s a=dualLabel s b) (ac : dualLabel s a=dualLabel s c) :
    a=b ∨ a=c ∨ b=c := by
  cases a <;> cases b <;> cases c <;> simp_all [dualLabel]

theorem family_dual_exact (s : ℕ) : ChromaticNumber (subdivision s)ᶜ (9*s) := by
  classical
  let e : PrismEdge s ≃ Fin (9*s) := Fintype.equivFinOfCardEq (edge_count s)
  let col : PrismVertex s → Fin (9*s) := fun v => e (dualLabel s v)
  refine ⟨⟨col,?_⟩,?_⟩
  · constructor
    · intro a b adj same
      have dis := (SimpleGraph.compl_adj _ _ _).1 adj
      exact (dual_label_pair s a b (e.injective same)).elim dis.1 dis.2
    · intro n p hp i j l ij il jl eqj eql
      rcases dual_label_at_most_two s _ _ _ (e.injective eqj) (e.injective eql) with h | h | h
      · exact ij (hp.1 _ _ h)
      · exact il (hp.1 _ _ h)
      · exact jl (hp.1 _ _ h)
  · rintro k ⟨f,valid⟩
    let g (i : PrismEdge s) := f (Sum.inr i)
    have inj : Function.Injective g := by
      intro a b eq
      by_contra ne
      have adj : (subdivision s)ᶜ.Adj (Sum.inr a) (Sum.inr b) :=
        (SimpleGraph.compl_adj _ _ _).2 ⟨fun h => ne (Sum.inr.inj h),id⟩
      exact valid.proper _ _ adj eq
    simpa only [edge_count,Fintype.card_fin] using Fintype.card_le_of_injective g inj

end MonophonicProduct
end SolMonoFile1

section SolMonoFile2

/-! The 18 original cubic vertices are followed by 27 subdivision vertices.
The adjacency rows use bit number j for the edge to vertex j. The two
explicit colorings use the triangle ports of the expanded triangular prism. -/

namespace MonophonicProduct

def adjacencyRows : Array ℕ := #[1835008, 6553600, 11010048, 51380224, 218103808, 369098752, 1614807040, 2818572288, 7516192768, 25778192384, 111669149696, 188978561024, 824902156288, 1443109011456, 3848290697216, 13198434500608, 22127671508992, 28587302322176, 3, 5, 9, 6, 66, 516, 24, 40, 48, 144, 4128, 192, 320, 384, 33024, 1536, 2560, 3072, 9216, 67584, 12288, 20480, 24576, 147456, 98304, 163840, 196608]
def row (v : Vertex) : ℕ := adjacencyRows[v.val]'(by exact v.isLt)

theorem rows_symmetric : ∀ a b : Vertex,(row a).testBit b=(row b).testBit a := by decide +kernel
theorem rows_diagonal : ∀ a : Vertex,(row a).testBit a=false := by decide +kernel

def witnessGraph : SimpleGraph Vertex where
  Adj a b := (row a).testBit b=true
  symm := ⟨fun a b h => (rows_symmetric a b) ▸ h⟩
  loopless := ⟨fun a h => by change (row a).testBit a=true at h;rw [rows_diagonal] at h; contradiction⟩

instance : DecidableRel witnessGraph.Adj := fun a b => inferInstanceAs (Decidable ((row a).testBit b=true))

def original (c : Fin 18) : Vertex := ⟨c.val,by omega⟩
def star (c : Fin 18) : Finset Vertex := Finset.univ.filter fun v => (row (original c)).testBit v=true

theorem mem_star (c : Fin 18) (v : Vertex) : v∈star c ↔ witnessGraph.Adj (original c) v := by
  simp [star,witnessGraph]

def primalColors : Array (Fin 20) := #[6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 0, 0, 0, 15, 2, 15, 1, 16, 1, 1, 16, 2, 2, 17, 17, 3, 18, 3, 3, 5, 18, 4, 4, 4, 5, 19, 5]
def primal (v : Vertex) := primalColors[v.val]'(by exact v.isLt)
def dualColors : Array (Fin 27) := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 0, 2, 18, 1, 19, 20, 3, 5, 4, 21, 22, 6, 8, 7, 23, 9, 11, 10, 24, 25, 12, 14, 13, 26, 15, 17, 16]
def dual (v : Vertex) := dualColors[v.val]'(by exact v.isLt)

def fiber {k : ℕ} (color : Vertex → Fin k) (c : Fin k) : Finset Vertex := Finset.univ.filter (color ·=c)

theorem mem_fiber {k : ℕ} (color : Vertex → Fin k) (c : Fin k) (v : Vertex) :
    v∈fiber color c ↔ color v=c := by simp [fiber]

end MonophonicProduct
end SolMonoFile2

section SolMonoFile3

/-! Relabeling the triangular prism in the port coordinates used by the
all-order construction gives exactly the independently tabulated graph. -/

namespace MonophonicProduct

def stationIndex (u : Station 3) : Fin 6 := ⟨3*u.1.val+u.2.val,by have := u.1.isLt; have := u.2.isLt; omega⟩

def portIndex (v : Port 3) : Fin 18 :=
  ⟨3*(stationIndex v.1).val+v.2.val,by have := (stationIndex v.1).isLt; have := v.2.isLt; omega⟩

def prismEncoding : PrismVertex 3 → Vertex
  | .inl p => (#[0, 1, 2, 4, 3, 5, 6, 7, 8, 10, 11, 9, 14, 13, 12, 16, 17, 15] : Array Vertex)[(portIndex p).val]'((portIndex p).isLt)
  | .inr (.inl p) => (#[18, 21, 19, 24, 25, 26, 29, 31, 30, 35, 34, 33, 40, 38, 39, 44, 43, 42] : Array Vertex)[(portIndex p).val]'((portIndex p).isLt)
  | .inr (.inr (.inl u)) => (#[20, 27, 22, 36, 41, 37] : Array Vertex)[(stationIndex u).val]'((stationIndex u).isLt)
  | .inr (.inr (.inr i)) => (#[23, 28, 32] : Array Vertex)[i.val]'(i.isLt)

theorem encoding_surjective : ∀ b,∃ a,prismEncoding a=b := by decide +kernel
theorem encoding_injective : Function.Injective prismEncoding :=
  ((Fintype.bijective_iff_surjective_and_card prismEncoding).2
    ⟨encoding_surjective,by rw [vertex_count];rfl⟩).1
theorem encoding_adjacency : ∀ a b,witnessGraph.Adj (prismEncoding a) (prismEncoding b) ↔ (subdivision 3).Adj a b :=
  by decide +kernel

noncomputable def prismIso : subdivision 3 ≃g witnessGraph where
  toEquiv := Equiv.ofBijective prismEncoding ⟨encoding_injective,encoding_surjective⟩
  map_rel_iff' := encoding_adjacency _ _

theorem valid_pullback {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {col : W → Fin k} (valid : ValidColoring H col) :
    ValidColoring G (fun v => col (e v)) := by
  constructor
  · intro a b adj
    exact valid.proper _ _ (e.map_rel_iff.2 adj)
  · intro n p hp i j l ij il jl eqj
    have h : InducedPath H (fun v => e (p v)) :=
      ⟨fun a b eq => hp.1 a b (e.injective eq),fun a b => e.map_rel_iff.trans (hp.2 a b)⟩
    exact valid.monophonic _ h i j l ij il jl eqj

theorem number_pullback {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} (h : ChromaticNumber H k) : ChromaticNumber G k := by
  obtain ⟨⟨c,vc⟩,lower⟩:=h
  exact ⟨⟨_,valid_pullback e vc⟩,fun m ⟨_,v⟩ => lower m ⟨_,valid_pullback e.symm v⟩⟩

end MonophonicProduct
end SolMonoFile3

section SolMonoFile4

/-! Explicit chordless vertex sequences and their vertex masks. Each sequence
is checked for injectivity and for both directions of the path adjacency law. -/

namespace MonophonicProduct

def storedPaths : Array (List Vertex) := #[[0, 18, 1, 21, 2, 23, 9, 33, 10, 35, 11, 37, 16, 42, 15, 32, 8, 30, 6, 29, 7, 27, 4, 24, 3, 25, 5, 28, 12, 38, 13, 40, 14, 41, 17],
  [0, 20, 3, 24, 4, 26, 5, 28, 12, 39, 14, 40, 13, 36, 10, 33, 9, 23, 2, 21, 1, 22, 6, 29, 7, 31, 8, 32, 15, 43, 17, 44, 16, 37, 11],
  [0, 19, 2, 21, 1, 22, 6, 30, 8, 31, 7, 27, 4, 24, 3, 25, 5, 28, 12, 38, 13, 36, 10, 33, 9, 34, 11, 37, 16, 42, 15, 43, 17, 41, 14],
  [1, 21, 2, 19, 0, 20, 3, 25, 5, 26, 4, 27, 7, 29, 6, 30, 8, 32, 15, 42, 16, 37, 11, 34, 9, 33, 10, 36, 13, 38, 12, 39, 14, 41, 17],
  [1, 18, 0, 19, 2, 23, 9, 34, 11, 35, 10, 36, 13, 38, 12, 28, 5, 25, 3, 24, 4, 27, 7, 29, 6, 30, 8, 32, 15, 42, 16, 44, 17, 41, 14],
  [0, 20, 3, 25, 5, 26, 4, 27, 7, 31, 8, 30, 6, 22, 1, 21, 2, 23, 9, 33, 10, 35, 11, 37, 16, 42, 15, 43, 17, 41, 14, 39, 12, 38, 13],
  [0, 18, 1, 22, 6, 29, 7, 27, 4, 24, 3, 25, 5, 28, 12, 39, 14, 40, 13, 36, 10, 33, 9, 34, 11, 37, 16, 44, 17, 43, 15, 32, 8],
  [2, 23, 9, 33, 10, 35, 11, 37, 16, 42, 15, 32, 8, 30, 6, 22, 1, 18, 0, 20, 3, 24, 4, 26, 5, 28, 12, 38, 13, 40, 14, 41, 17],
  [1, 18, 0, 19, 2, 23, 9, 33, 10, 35, 11, 37, 16, 42, 15, 32, 8, 31, 7, 27, 4, 24, 3, 25, 5, 28, 12, 38, 13, 40, 14, 41, 17],
  [0, 20, 3, 24, 4, 26, 5, 28, 12, 39, 14, 40, 13, 36, 10, 35, 11, 34, 9, 23, 2, 21, 1, 22, 6, 29, 7, 31, 8, 32, 15, 42, 16, 44, 17],
  [0, 18, 1, 21, 2, 23, 9, 33, 10, 35, 11, 37, 16, 44, 17, 41, 14, 39, 12, 28, 5, 26, 4, 27, 7, 31, 8, 30, 6],
  [0, 18, 1, 21, 2, 23, 9, 34, 11, 35, 10, 36, 13, 38, 12, 39, 14, 41, 17, 43, 15, 32, 8, 30, 6, 29, 7, 27, 4, 26, 5, 25, 3],
  [0, 19, 2, 21, 1, 22, 6, 29, 7, 27, 4, 24, 3, 25, 5, 28, 12, 39, 14, 40, 13, 36, 10, 33, 9, 34, 11, 37, 16, 44, 17, 43, 15, 32, 8],
  [0, 20, 3, 24, 4, 26, 5, 28, 12, 38, 13, 40, 14, 41, 17, 44, 16, 37, 11, 34, 9, 23, 2, 21, 1, 22, 6, 29, 7, 31, 8, 32, 15],
  [1, 18, 0, 19, 2, 23, 9, 33, 10, 35, 11, 37, 16, 42, 15, 43, 17, 41, 14, 39, 12, 28, 5, 25, 3, 24, 4, 27, 7, 29, 6, 30, 8],
  [1, 21, 2, 19, 0, 20, 3, 24, 4, 26, 5, 28, 12, 38, 13, 40, 14, 41, 17, 43, 15, 32, 8, 30, 6, 29, 7],
  [1, 18, 0, 20, 3, 24, 4, 26, 5, 28, 12, 38, 13, 36, 10, 33, 9, 34, 11, 37, 16, 42, 15, 32, 8, 31, 7, 29, 6],
  [0, 18, 1, 21, 2, 23, 9, 34, 11, 35, 10, 36, 13, 40, 14, 39, 12, 28, 5, 25, 3, 24, 4, 27, 7, 29, 6, 30, 8, 32, 15, 43, 17, 44, 16],
  [1, 22, 6, 29, 7, 27, 4, 24, 3, 20, 0, 19, 2, 23, 9, 33, 10, 35, 11, 37, 16, 42, 15, 32, 8],
  [0, 19, 2, 21, 1, 22, 6, 29, 7, 31, 8, 32, 15, 42, 16, 44, 17, 41, 14, 39, 12, 28, 5, 25, 3, 24, 4],
  [0, 20, 3, 25, 5, 26, 4, 27, 7, 29, 6, 22, 1, 21, 2, 23, 9, 33, 10, 35, 11, 37, 16, 42, 15, 43, 17, 41, 14, 40, 13, 38, 12],
  [0, 20, 3, 25, 5, 26, 4, 27, 7, 29, 6, 22, 1, 21, 2, 23, 9, 33, 10, 35, 11, 37, 16, 44, 17, 41, 14, 39, 12, 38, 13],
  [0, 18, 1, 22, 6, 30, 8, 31, 7, 27, 4, 24, 3, 25, 5, 28, 12, 38, 13, 40, 14, 41, 17, 43, 15, 42, 16, 37, 11, 34, 9, 23, 2],
  [0, 19, 2, 21, 1, 22, 6, 29, 7, 27, 4, 26, 5, 28, 12, 38, 13, 36, 10, 35, 11, 34, 9],
  [0, 20, 3, 24, 4, 26, 5, 28, 12, 38, 13, 36, 10, 33, 9, 23, 2, 21, 1, 22, 6, 30, 8, 32, 15, 42, 16, 44, 17, 41, 14],
  [0, 20, 3, 25, 5, 28, 12, 38, 13, 36, 10, 33, 9, 23, 2, 21, 1, 22, 6, 29, 7, 27, 4],
  [1, 18, 0, 19, 2, 23, 9, 33, 10, 35, 11, 37, 16, 42, 15, 32, 8, 30, 6, 29, 7, 27, 4, 26, 5, 25, 3],
  [1, 18, 0, 20, 3, 24, 4, 26, 5, 28, 12, 38, 13, 36, 10, 33, 9, 34, 11, 37, 16, 42, 15, 43, 17, 41, 14],
  [1, 18, 0, 20, 3, 25, 5, 26, 4, 27, 7, 29, 6, 30, 8, 32, 15, 42, 16, 37, 11, 34, 9, 23, 2],
  [1, 21, 2, 19, 0, 20, 3, 24, 4, 26, 5, 28, 12, 38, 13, 36, 10, 33, 9, 34, 11, 37, 16, 42, 15, 32, 8, 31, 7, 29, 6],
  [1, 21, 2, 19, 0, 20, 3, 24, 4, 26, 5, 28, 12, 38, 13, 36, 10, 33, 9, 34, 11, 37, 16, 44, 17, 41, 14],
  [0, 18, 1, 21, 2, 23, 9, 33, 10, 35, 11, 37, 16, 44, 17, 43, 15, 32, 8, 30, 6, 29, 7, 27, 4, 24, 3, 25, 5, 28, 12, 38, 13, 40, 14],
  [0, 18, 1, 21, 2, 23, 9, 33, 10, 36, 13, 38, 12, 39, 14, 41, 17, 43, 15, 32, 8, 30, 6, 29, 7, 27, 4, 24, 3, 25, 5],
  [0, 18, 1, 21, 2, 23, 9, 33, 10, 36, 13, 40, 14, 41, 17, 43, 15, 32, 8, 30, 6, 29, 7, 27, 4, 24, 3, 25, 5, 28, 12],
  [0, 18, 1, 22, 6, 29, 7, 27, 4, 24, 3, 25, 5, 28, 12, 38, 13, 36, 10, 35, 11, 37, 16, 42, 15, 32, 8],
  [1, 18, 0, 20, 3, 24, 4, 26, 5, 28, 12, 38, 13, 36, 10, 33, 9, 34, 11, 37, 16, 44, 17, 41, 14],
  [1, 18, 0, 20, 3, 24, 4, 26, 5, 28, 12, 39, 14, 40, 13, 36, 10, 33, 9, 23, 2],
  [2, 19, 0, 18, 1, 22, 6, 29, 7, 27, 4, 24, 3, 25, 5, 28, 12, 38, 13, 36, 10, 33, 9, 34, 11, 37, 16, 42, 15, 32, 8],
  [2, 21, 1, 18, 0, 20, 3, 24, 4, 26, 5, 28, 12, 38, 13, 36, 10, 33, 9, 34, 11, 37, 16, 42, 15, 32, 8, 30, 6, 29, 7],
  [18, 0, 19, 2, 21],
  [24, 3, 25, 5, 26],
  [29, 6, 30, 8, 31],
  [33, 9, 34, 11, 35],
  [38, 12, 39, 14, 40],
  [42, 15, 43, 17, 44]]
def storedMasks : Array ℕ := #[8158217502719, 28259642507263, 15903650217983, 7659776114687, 24590760804351, 16401657233407, 28274764283899, 8157583114111, 8158752800703, 23767106715647, 20525055696887, 11946160488447, 28274766643199, 21327565290495, 16125380255743, 12375767577087, 4912185720827, 28164175167487, 4583432228831, 24746316780031, 16948728692479, 20797019356927, 16925858462719, 396150456055, 24547180148607, 353176139519, 4584584876031, 15900322823739, 4558815595519, 4912188080127, 20298371661375, 27949426802687, 11903160481791, 12178306824191, 4918731980283, 20298369302075, 1726938904127, 4910142570495, 4911114076159, 2883589, 117440552, 3758096704, 60129544704, 1924145369088, 30786325741568]
def route (i : Fin 45) : List Vertex := storedPaths[i.val]'(by exact i.isLt)
def routeMask (i : Fin 45) : ℕ := storedMasks[i.val]'(by exact i.isLt)
def RouteSound (i : Fin 45) : Prop :=
  InducedPath witnessGraph (route i).get ∧ ∀ v : Vertex,(routeMask i).testBit v=true ↔ v∈route i

instance (i : Fin 45) : Decidable (RouteSound i) := by unfold RouteSound;infer_instance

def pathMasks := (List.finRange 45).map routeMask
def starMasks := (List.finRange 18).map (fun i => row (original i))
def allMasks := pathMasks++starMasks

end MonophonicProduct
end SolMonoFile4

section SolMonoFile5

namespace MonophonicProduct

set_option maxHeartbeats 2000000 in
theorem paths_00 : ∀ i : Fin 5,RouteSound ⟨0+i.val,by omega⟩ := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem coverage_00 : ∀ i : Fin 5,∀ b : Vertex,sharedMask (0+i.val) b allMasks=35184372088831 := by decide +kernel

end MonophonicProduct
end SolMonoFile5

section SolMonoFile6

namespace MonophonicProduct

set_option maxHeartbeats 2000000 in
theorem paths_05 : ∀ i : Fin 5,RouteSound ⟨5+i.val,by omega⟩ := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem coverage_05 : ∀ i : Fin 5,∀ b : Vertex,sharedMask (5+i.val) b allMasks=35184372088831 := by decide +kernel

end MonophonicProduct
end SolMonoFile6

section SolMonoFile7

namespace MonophonicProduct

set_option maxHeartbeats 2000000 in
theorem paths_10 : ∀ i : Fin 5,RouteSound ⟨10+i.val,by omega⟩ := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem coverage_10 : ∀ i : Fin 5,∀ b : Vertex,sharedMask (10+i.val) b allMasks=35184372088831 := by decide +kernel

end MonophonicProduct
end SolMonoFile7

section SolMonoFile8

namespace MonophonicProduct

set_option maxHeartbeats 2000000 in
theorem paths_15 : ∀ i : Fin 5,RouteSound ⟨15+i.val,by omega⟩ := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem coverage_15 : ∀ i : Fin 5,∀ b : Vertex,sharedMask (15+i.val) b allMasks=35184372088831 := by decide +kernel

end MonophonicProduct
end SolMonoFile8

section SolMonoFile9

namespace MonophonicProduct

set_option maxHeartbeats 2000000 in
theorem paths_20 : ∀ i : Fin 5,RouteSound ⟨20+i.val,by omega⟩ := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem coverage_20 : ∀ i : Fin 5,∀ b : Vertex,sharedMask (20+i.val) b allMasks=35184372088831 := by decide +kernel

end MonophonicProduct
end SolMonoFile9

section SolMonoFile10

namespace MonophonicProduct

set_option maxHeartbeats 2000000 in
theorem paths_25 : ∀ i : Fin 5,RouteSound ⟨25+i.val,by omega⟩ := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem coverage_25 : ∀ i : Fin 5,∀ b : Vertex,sharedMask (25+i.val) b allMasks=35184372088831 := by decide +kernel

end MonophonicProduct
end SolMonoFile10

section SolMonoFile11

namespace MonophonicProduct

set_option maxHeartbeats 2000000 in
theorem paths_30 : ∀ i : Fin 5,RouteSound ⟨30+i.val,by omega⟩ := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem coverage_30 : ∀ i : Fin 5,∀ b : Vertex,sharedMask (30+i.val) b allMasks=35184372088831 := by decide +kernel

end MonophonicProduct
end SolMonoFile11

section SolMonoFile12

namespace MonophonicProduct

set_option maxHeartbeats 2000000 in
theorem paths_35 : ∀ i : Fin 5,RouteSound ⟨35+i.val,by omega⟩ := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem coverage_35 : ∀ i : Fin 5,∀ b : Vertex,sharedMask (35+i.val) b allMasks=35184372088831 := by decide +kernel

end MonophonicProduct
end SolMonoFile12

section SolMonoFile13

namespace MonophonicProduct

set_option maxHeartbeats 2000000 in
theorem paths_40 : ∀ i : Fin 5,RouteSound ⟨40+i.val,by omega⟩ := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem coverage_40 : ∀ i : Fin 5,∀ b : Vertex,sharedMask (40+i.val) b allMasks=35184372088831 := by decide +kernel

end MonophonicProduct
end SolMonoFile13

section SolMonoFile14

/-! The 45 checked induced paths cover every triple except possibly a common
subdivision star. The bitwise certificates are translated to actual vertices. -/

namespace MonophonicProduct

theorem routes_sound (i : Fin 45) : RouteSound i := by
  fin_cases i
  · exact paths_00 0
  · exact paths_00 1
  · exact paths_00 2
  · exact paths_00 3
  · exact paths_00 4
  · exact paths_05 0
  · exact paths_05 1
  · exact paths_05 2
  · exact paths_05 3
  · exact paths_05 4
  · exact paths_10 0
  · exact paths_10 1
  · exact paths_10 2
  · exact paths_10 3
  · exact paths_10 4
  · exact paths_15 0
  · exact paths_15 1
  · exact paths_15 2
  · exact paths_15 3
  · exact paths_15 4
  · exact paths_20 0
  · exact paths_20 1
  · exact paths_20 2
  · exact paths_20 3
  · exact paths_20 4
  · exact paths_25 0
  · exact paths_25 1
  · exact paths_25 2
  · exact paths_25 3
  · exact paths_25 4
  · exact paths_30 0
  · exact paths_30 1
  · exact paths_30 2
  · exact paths_30 3
  · exact paths_30 4
  · exact paths_35 0
  · exact paths_35 1
  · exact paths_35 2
  · exact paths_35 3
  · exact paths_35 4
  · exact paths_40 0
  · exact paths_40 1
  · exact paths_40 2
  · exact paths_40 3
  · exact paths_40 4

theorem all_pairs_covered (a b : Vertex) : sharedMask a b allMasks=35184372088831 := by
  fin_cases a
  · exact coverage_00 0 b
  · exact coverage_00 1 b
  · exact coverage_00 2 b
  · exact coverage_00 3 b
  · exact coverage_00 4 b
  · exact coverage_05 0 b
  · exact coverage_05 1 b
  · exact coverage_05 2 b
  · exact coverage_05 3 b
  · exact coverage_05 4 b
  · exact coverage_10 0 b
  · exact coverage_10 1 b
  · exact coverage_10 2 b
  · exact coverage_10 3 b
  · exact coverage_10 4 b
  · exact coverage_15 0 b
  · exact coverage_15 1 b
  · exact coverage_15 2 b
  · exact coverage_15 3 b
  · exact coverage_15 4 b
  · exact coverage_20 0 b
  · exact coverage_20 1 b
  · exact coverage_20 2 b
  · exact coverage_20 3 b
  · exact coverage_20 4 b
  · exact coverage_25 0 b
  · exact coverage_25 1 b
  · exact coverage_25 2 b
  · exact coverage_25 3 b
  · exact coverage_25 4 b
  · exact coverage_30 0 b
  · exact coverage_30 1 b
  · exact coverage_30 2 b
  · exact coverage_30 3 b
  · exact coverage_30 4 b
  · exact coverage_35 0 b
  · exact coverage_35 1 b
  · exact coverage_35 2 b
  · exact coverage_35 3 b
  · exact coverage_35 4 b
  · exact coverage_40 0 b
  · exact coverage_40 1 b
  · exact coverage_40 2 b
  · exact coverage_40 3 b
  · exact coverage_40 4 b

theorem full_bits : ∀ c : Vertex,(35184372088831 : ℕ).testBit c=true := by decide +kernel

theorem triple_support (a b c : Vertex) :
    (∃ i : Fin 45,a∈route i ∧ b∈route i ∧ c∈route i) ∨
    (∃ s : Fin 18,a∈star s ∧ b∈star s ∧ c∈star s) := by
  have covered : (sharedMask a b allMasks).testBit c=true := by rw [all_pairs_covered,full_bits]
  obtain ⟨mask,member,ha,hb,hc⟩ := (sharedMask_mem _ _ _ _).1 covered
  rcases List.mem_append.mp member with left | right
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp left
    exact Or.inl ⟨i,((routes_sound i).2 a).1 ha,((routes_sound i).2 b).1 hb,((routes_sound i).2 c).1 hc⟩
  · obtain ⟨s,_,rfl⟩:=List.mem_map.mp right
    exact Or.inr ⟨s,(mem_star s a).2 ha,(mem_star s b).2 hb,(mem_star s c).2 hc⟩

theorem monochrome_triple {k : ℕ} {col : Vertex → Fin k} (valid : ValidColoring witnessGraph col)
    {a b c : Vertex} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (same1 : col a=col b) (same2 : col a=col c) : ∃ s : Fin 18,a∈star s ∧ b∈star s ∧ c∈star s := by
  rcases triple_support a b c with ⟨u,ha,hb,hc⟩ | h
  · obtain ⟨i,rfl⟩:=List.mem_iff_get.mp ha
    obtain ⟨j,rfl⟩:=List.mem_iff_get.mp hb
    obtain ⟨l,rfl⟩:=List.mem_iff_get.mp hc
    exact False.elim (valid.monophonic (route u).get (routes_sound u).1 i j l
      (fun e => ab (congrArg _ e)) (fun e => ac (congrArg _ e)) (fun e => bc (congrArg _ e)) same1 same2)
  · exact h

end MonophonicProduct
end SolMonoFile14

section SolMonoFile15

/-! Incidence, clique and explicit coloring facts for the 45-vertex graph. -/

namespace MonophonicProduct

theorem star_card : ∀ c : Fin 18,(star c).card=3 := by decide +kernel

theorem star_intersections : ∀ c d : Fin 18,c≠d → (star c ∩ star d).card≤1 := by decide +kernel

theorem triangle_overlap : ∀ c d : Fin 18,c.val/3=d.val/3 → ∃ v : Vertex,v∈star c ∧ v∈star d := by
  decide +kernel

def neighbors (v : Vertex) := Finset.univ.filter (witnessGraph.Adj v)

theorem mem_neighbors (v x : Vertex) : x∈neighbors v ↔ witnessGraph.Adj v x := by simp [neighbors]

theorem subdivision_degrees : ∀ c : Fin 18,∀ v∈star c,(neighbors v).card=2 := by decide +kernel

theorem subdivision_neighbors (c : Fin 18) (v : Vertex) (hv : v∈star c) (a b : Vertex)
    (ha : witnessGraph.Adj v a) (hb : witnessGraph.Adj v b) (ab : a≠b) : a=original c ∨ b=original c := by
  by_contra! h
  have hc := ((mem_star c v).1 hv).symm
  have three : 2<(neighbors v).card := Finset.two_lt_card_iff.mpr
    ⟨a,b,original c,(mem_neighbors ..).2 ha,(mem_neighbors ..).2 hb,(mem_neighbors ..).2 hc,ab,h.1,h.2⟩
  rw [subdivision_degrees c v hv] at three
  omega

theorem primal_proper : ∀ a b : Vertex,witnessGraph.Adj a b → primal a≠primal b := by decide +kernel

theorem primal_fibers : ∀ c : Fin 20,(fiber primal c).card≤2 ∨ ∃ s : Fin 18,fiber primal c⊆star s := by
  decide +kernel

theorem dual_proper : ∀ a b : Vertex,witnessGraphᶜ.Adj a b → dual a≠dual b := by decide +kernel

theorem dual_fibers : ∀ c : Fin 27,(fiber dual c).card≤2 := by decide +kernel

def subdivider (i : Fin 27) : Vertex := ⟨18+i.val,by omega⟩

theorem dual_clique : ∀ a b : Fin 27,a≠b → witnessGraphᶜ.Adj (subdivider a) (subdivider b) := by
  decide +kernel

theorem dual_lower {k : ℕ} {col : Vertex → Fin k} (h : ValidColoring witnessGraphᶜ col) : 27≤k := by
  let f (i : Fin 27) := col (subdivider i)
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact h.proper _ _ (dual_clique i j ne) eq
  simpa using Fintype.card_le_of_injective f inj

end MonophonicProduct
end SolMonoFile15

section SolMonoFile16

/-! The subdivision stars are monophonic sets. Every other color class in
the displayed upper colorings has at most two vertices. -/

namespace MonophonicProduct

theorem center_of_internal {n : ℕ} {p : Fin n → Vertex} (hp : InducedPath witnessGraph p)
    {s : Fin 18} {i : Fin n} (hi : p i∈star s) (left : 0 < i.val) (right : i.val+1 < n) :
    ∃ j : Fin n,p j=original s := by
  let a : Fin n := ⟨i.val-1,by omega⟩
  let b : Fin n := ⟨i.val+1,right⟩
  have ha : witnessGraph.Adj (p i) (p a) := (hp.2 i a).2 (Or.inr (by dsimp [a]; omega))
  have hb : witnessGraph.Adj (p i) (p b) := (hp.2 i b).2 (Or.inl rfl)
  have ne : p a≠p b := by
    intro eq
    have bad:=congrArg Fin.val (hp.1 a b eq)
    dsimp [a,b] at bad
    omega
  rcases subdivision_neighbors s (p i) hi _ _ ha hb ne with h | h
  · exact ⟨a,h⟩
  · exact ⟨b,h⟩

theorem no_three_in_star {n : ℕ} {p : Fin n → Vertex} (hp : InducedPath witnessGraph p)
    {s : Fin 18} {i j k : Fin n} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (si : p i∈star s) (sj : p j∈star s) (sk : p k∈star s) : False := by
  have dij : i.val≠j.val := fun e => ij (Fin.ext e)
  have dik : i.val≠k.val := fun e => ik (Fin.ext e)
  have djk : j.val≠k.val := fun e => jk (Fin.ext e)
  have interior : (0 < i.val ∧ i.val+1 < n) ∨ (0 < j.val ∧ j.val+1 < n) ∨ (0 < k.val ∧ k.val+1 < n) := by omega
  have existsCenter : ∃ a : Fin n,p a=original s := by
    rcases interior with h | h | h
    · exact center_of_internal hp si h.1 h.2
    · exact center_of_internal hp sj h.1 h.2
    · exact center_of_internal hp sk h.1 h.2
  obtain ⟨a,ha⟩:=existsCenter
  have near (b : Fin n) (hb : p b∈star s) : consecutive a b := by
    apply (hp.2 a b).1
    rw [ha]
    exact (mem_star s _).1 hb
  have x:=near i si
  have y:=near j sj
  have z:=near k sk
  unfold consecutive at x y z
  omega

theorem small_fiber_excludes {k n : ℕ} {G : SimpleGraph Vertex} {p : Fin n → Vertex}
    (hp : InducedPath G p) {col : Vertex → Fin k} {i j l : Fin n}
    (ij : i≠j) (il : i≠l) (jl : j≠l) (eqj : col (p i)=col (p j)) (eql : col (p i)=col (p l))
    (small : (fiber col (col (p i))).card≤2) : False := by
  have larger : 2<(fiber col (col (p i))).card := Finset.two_lt_card_iff.mpr
    ⟨p i,p j,p l,(mem_fiber ..).2 rfl,
      (mem_fiber ..).2 eqj.symm,(mem_fiber ..).2 eql.symm,fun e => ij (hp.1 _ _ e),
      fun e => il (hp.1 _ _ e),fun e => jl (hp.1 _ _ e)⟩
  omega

theorem primal_valid : ValidColoring witnessGraph primal := by
  refine ⟨primal_proper,?_⟩
  intro n p hp i j l ij il jl eqj eql
  rcases primal_fibers (primal (p i)) with small | ⟨s,subset⟩
  · exact small_fiber_excludes hp ij il jl eqj eql small
  · exact no_three_in_star hp ij il jl (subset ((mem_fiber ..).2 rfl))
      (subset ((mem_fiber ..).2 eqj.symm)) (subset ((mem_fiber ..).2 eql.symm))

theorem dual_valid : ValidColoring witnessGraphᶜ dual := by
  refine ⟨dual_proper,?_⟩
  intro n p hp i j l ij il jl eqj eql
  exact small_fiber_excludes hp ij il jl eqj eql (dual_fibers _)

theorem dual_exact : ChromaticNumber witnessGraphᶜ 27 := ⟨⟨dual,dual_valid⟩,fun _ ⟨_,h⟩ => dual_lower h⟩

end MonophonicProduct
end SolMonoFile16

section SolMonoFile17

/-! A large color class exhausts a three-edge subdivision star. At most one
such class can meet the three centers of any one of the six port triangles. -/

namespace MonophonicProduct

theorem fiber_is_star {k : ℕ} {col : Vertex → Fin k} (valid : ValidColoring witnessGraph col)
    (color : Fin k) (large : 2<(fiber col color).card) : ∃ s : Fin 18,fiber col color=star s := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩:=Finset.two_lt_card_iff.mp large
  have ea:=(mem_fiber ..).1 ha
  have eb:=(mem_fiber ..).1 hb
  have ec:=(mem_fiber ..).1 hc
  obtain ⟨s,sa,sb,_⟩ := monochrome_triple valid ab ac bc (ea.trans eb.symm) (ea.trans ec.symm)
  have subset : fiber col color⊆star s := by
    intro x hx
    by_cases ax : a=x
    · simpa only [←ax] using sa
    by_cases bx : b=x
    · simpa only [←bx] using sb
    have ex:=(mem_fiber ..).1 hx
    obtain ⟨t,ta,tb,tx⟩:=monochrome_triple valid ab ax bx (ea.trans eb.symm) (ea.trans ex.symm)
    by_cases st : s=t
    · simpa only [st] using tx
    exact False.elim (ab (Finset.card_le_one.mp (star_intersections s t st) a
      (Finset.mem_inter.mpr ⟨sa,ta⟩) b (Finset.mem_inter.mpr ⟨sb,tb⟩)))
  exact ⟨s,Finset.eq_of_subset_of_card_le subset (by rw [star_card]; omega)⟩

def largeColors {k : ℕ} (col : Vertex → Fin k) := Finset.univ.filter fun c => 2<(fiber col c).card

theorem large_colors_le_six {k : ℕ} {col : Vertex → Fin k} (valid : ValidColoring witnessGraph col) :
    (largeColors col).card≤6 := by
  classical
  have existsCenter (i : ↥(largeColors col)) : ∃ s : Fin 18,fiber col i.val=star s :=
    fiber_is_star valid i.val (Finset.mem_filter.mp i.property).2
  choose center eq using existsCenter
  let embed (i : ↥(largeColors col)) : Fin 6 := ⟨(center i).val/3,by have := (center i).isLt; omega⟩
  have inj : Function.Injective embed := by
    intro i j e
    obtain ⟨v,vi,vj⟩:=triangle_overlap (center i) (center j) (congrArg Fin.val e)
    rw [←eq] at vi vj
    exact Subtype.ext (((mem_fiber ..).1 vi).symm.trans ((mem_fiber ..).1 vj))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective embed inj

theorem primal_lower {k : ℕ} {col : Vertex → Fin k} (valid : ValidColoring witnessGraph col) : 20≤k := by
  classical
  let big:=largeColors col
  have each (c : Fin k) : (fiber col c).card≤2+(if c∈big then 1 else 0) := by
    by_cases h : c∈big
    · obtain ⟨s,e⟩:=fiber_is_star valid c (Finset.mem_filter.mp h).2
      rw [e,star_card]
      simp [h]
    · have small : ¬2<(fiber col c).card := by simpa [big,largeColors] using h
      simp [h,le_of_not_gt small]
  have total : 45=∑ c : Fin k,(fiber col c).card := by
    have h:=Finset.card_eq_sum_card_fiberwise (f := col) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [fiber] using h
  have ex : (∑ c : Fin k,if c∈big then 1 else 0 : ℕ)=big.card := by
    rw [←Finset.sum_filter]
    simp
  have count:=Finset.sum_le_sum (s := Finset.univ) (fun c _ => each c)
  rw [←total,Finset.sum_add_distrib,ex] at count
  simp at count
  have cap:=large_colors_le_six valid
  change big.card≤6 at cap
  omega

theorem primal_exact : ChromaticNumber witnessGraph 20 := ⟨⟨primal,primal_valid⟩,fun _ ⟨_,h⟩ => primal_lower h⟩

theorem monophonic_product_counterexample :
    ∃ G : SimpleGraph Vertex,ChromaticNumber G 20 ∧ ChromaticNumber Gᶜ 27 ∧
      ((Fintype.card Vertex+1 : ℝ)/2)^2<(20 : ℝ)*27 :=
  ⟨witnessGraph,primal_exact,dual_exact,by norm_num [Vertex]⟩

theorem universal_product_false :
    ¬∀ (G : SimpleGraph Vertex) (r s : ℕ),ChromaticNumber G r → ChromaticNumber Gᶜ s →
      4*r*s≤(Fintype.card Vertex+1)^2 := by
  intro h
  have bad:=h witnessGraph 20 27 primal_exact dual_exact
  norm_num [Vertex] at bad

end MonophonicProduct
end SolMonoFile17

section SolMonoFile18

/-! Exact counts for the first member of the prism family, with the
complement count and the order proved for every member. -/

namespace MonophonicProduct

theorem expanded_prism_counterexample :
    Fintype.card (PrismVertex 3)=45 ∧ ChromaticNumber (subdivision 3) 20 ∧
    ChromaticNumber (subdivision 3)ᶜ 27 ∧
    ((Fintype.card (PrismVertex 3)+1 : ℝ)/2)^2<(20 : ℝ)*27 := by
  refine ⟨vertex_count 3,number_pullback prismIso primal_exact,family_dual_exact 3,?_⟩
  rw [vertex_count]
  norm_num

theorem expanded_prism_complements (s : ℕ) :
    Fintype.card (PrismVertex s)=15*s ∧ ChromaticNumber (subdivision s)ᶜ (9*s) :=
  ⟨vertex_count s,family_dual_exact s⟩

end MonophonicProduct
end SolMonoFile18

section SolMonoFile19

/-! Every three subdivision-graph vertices of an arbitrary prism either share
a port neighbor or lie on a common induced path. The prism of length three is
an induced subgraph of every longer one after lengthening three edges on each
ring, so its checked paths lift to every length. -/

namespace MonophonicProduct

section Lift

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def liftWalk (f : V → W) (Q : ∀ u v, G.Adj u v → H.Walk (f u) (f v)) :
    ∀ {a b : V}, G.Walk a b → H.Walk (f a) (f b)
  | _, _, .nil => .nil
  | _, _, .cons h w => (Q _ _ h).append (liftWalk f Q w)

theorem walk_step_mem {a b : V} (w : G.Walk a b) (i : ℕ) (hi : i < w.length) :
    s(w.getVert i, w.getVert (i + 1)) ∈ w.edges := by
  induction w generalizing i with
  | nil => simp at hi
  | cons h w ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [SimpleGraph.Walk.length_cons] at hi
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.edges_cons, List.mem_cons]
      exact Or.inr (ih i (by omega))

theorem induced_of_walk {a b : W} (w : H.Walk a b) (path : w.IsPath)
    (chordless : ∀ x ∈ w.support, ∀ y ∈ w.support, H.Adj x y → s(x, y) ∈ w.edges) :
    InducedPath H (fun i : Fin (w.length + 1) => w.getVert i.val) := by
  have inj : ∀ i j : Fin (w.length + 1), w.getVert i.val = w.getVert j.val → i = j := by
    intro i j e
    exact Fin.ext (path.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) e)
  refine ⟨inj, fun i j => ⟨fun adj => ?_, fun c => ?_⟩⟩
  · have mem := chordless _ (w.getVert_mem_support i.val) _ (w.getVert_mem_support j.val) adj
    have key : ∀ {u v : W} (q : H.Walk u v), s(w.getVert i.val, w.getVert j.val) ∈ q.edges →
        ∃ t < q.length, s(w.getVert i.val, w.getVert j.val) = s(q.getVert t, q.getVert (t + 1)) := by
      intro u v q
      induction q with
      | nil => simp
      | cons h q ih =>
        intro m
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at m
        rcases m with m | m
        · exact ⟨0, by simp, by simpa using m⟩
        · obtain ⟨t, ht, e⟩ := ih m
          exact ⟨t + 1, by simpa using ht, by simpa using e⟩
    obtain ⟨t, ht, e⟩ := key w mem
    let t0 : Fin (w.length + 1) := ⟨t, by omega⟩
    let t1 : Fin (w.length + 1) := ⟨t + 1, by omega⟩
    rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have x := congrArg Fin.val (inj i t0 e1)
      have y := congrArg Fin.val (inj j t1 e2)
      exact Or.inl (by dsimp [t0, t1] at x y; omega)
    · have x := congrArg Fin.val (inj i t1 e1)
      have y := congrArg Fin.val (inj j t0 e2)
      exact Or.inr (by dsimp [t0, t1] at x y; omega)
  · change H.Adj (w.getVert i.val) (w.getVert j.val)
    rcases c with c | c
    · rw [← c]
      exact w.adj_getVert_succ (by omega)
    · rw [← c]
      exact (w.adj_getVert_succ (by omega)).symm

theorem walk_of_induced {n : ℕ} (p : Fin (n + 1) → V) (hp : InducedPath G p) :
    ∃ w : G.Walk (p 0) (p (Fin.last n)), w.IsPath ∧ (∀ i, p i ∈ w.support) ∧
      (∀ x ∈ w.support, ∀ y ∈ w.support, G.Adj x y → s(x, y) ∈ w.edges) := by
  have build : ∀ (m : ℕ) (q : Fin (m + 1) → V), (∀ i j : Fin (m + 1), i.val + 1 = j.val → G.Adj (q i) (q j)) →
      ∃ w : G.Walk (q 0) (q (Fin.last m)), w.support = List.ofFn q ∧
        ∀ i j : Fin (m + 1), i.val + 1 = j.val → s(q i, q j) ∈ w.edges := by
    intro m
    induction m with
    | zero =>
      intro q _
      refine ⟨.nil, by simp, fun i j h => ?_⟩
      omega
    | succ m ih =>
      intro q step
      obtain ⟨w, sup, edges⟩ := ih (fun i => q i.succ)
        (fun i j h => step i.succ j.succ (by simp only [Fin.val_succ]; omega))
      have first : G.Adj (q 0) (q (Fin.succ 0)) := step 0 (Fin.succ 0) (by simp)
      refine ⟨.cons first w, ?_, fun i j h => ?_⟩
      · rw [SimpleGraph.Walk.support_cons, sup, List.ofFn_succ (f := q)]
      · change s(q i, q j) ∈ (SimpleGraph.Walk.cons first w).edges
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
        obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero (i := j) (by
          intro e
          rw [e] at h
          simp at h)
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · have : j' = 0 := Fin.ext (by simp at h ⊢; omega)
          subst this
          exact Or.inl rfl
        · exact Or.inr (edges i' j' (by simp only [Fin.val_succ] at h; omega))
  obtain ⟨w, sup, edges⟩ := build n p (fun i j h => (hp.2 i j).2 (Or.inl h))
  refine ⟨w, ?_, fun i => by rw [sup]; exact List.mem_ofFn.2 ⟨i, rfl⟩, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, sup]
    exact List.nodup_ofFn.2 (fun i j h => hp.1 i j h)
  · intro x hx y hy adj
    rw [sup] at hx hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
    rcases (hp.2 i j).1 adj with c | c
    · exact edges i j c
    · rw [Sym2.eq_swap]
      exact edges j i c

variable (f : V → W) (Q : ∀ u v, G.Adj u v → H.Walk (f u) (f v)) (I : Sym2 V → W → Prop)

/-- The hypotheses saying that `H` contains a subdivision of `G` as an induced subgraph. -/
structure InducedSubdivision : Prop where
  inj : Function.Injective f
  path : ∀ u v h, (Q u v h).IsPath
  reverse : ∀ u v h x, x ∈ (Q v u h.symm).edges ↔ x ∈ (Q u v h).edges
  support : ∀ u v h x, x ∈ (Q u v h).support ↔ x = f u ∨ x = f v ∨ I s(u, v) x
  fresh : ∀ e x, I e x → ∀ v, x ≠ f v
  unique : ∀ e e' x, I e x → I e' x → e = e'
  induced : ∀ x y, H.Adj x y → ((∃ v, x = f v) ∨ ∃ u v, G.Adj u v ∧ I s(u, v) x) →
    ((∃ v, y = f v) ∨ ∃ u v, G.Adj u v ∧ I s(u, v) y) →
    ∃ u v, ∃ h : G.Adj u v, s(x, y) ∈ (Q u v h).edges

variable {f Q I}

theorem lift_support (S : InducedSubdivision f Q I) {a b : V} (w : G.Walk a b) (x : W) :
    x ∈ (liftWalk f Q w).support ↔ (∃ u ∈ w.support, x = f u) ∨ ∃ e ∈ w.edges, I e x := by
  induction w with
  | nil => simp [liftWalk]
  | @cons a b c h w ih =>
    simp only [liftWalk, SimpleGraph.Walk.mem_support_append_iff, ih, S.support,
      SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons, List.mem_cons,
      exists_eq_or_imp]
    constructor
    · rintro ((r | r | r) | r | r)
      · exact Or.inl (Or.inl r)
      · exact Or.inl (Or.inr ⟨b, w.start_mem_support, r⟩)
      · exact Or.inr (Or.inl r)
      · exact Or.inl (Or.inr r)
      · exact Or.inr (Or.inr r)
    · rintro ((r | r) | r | r)
      · exact Or.inl (Or.inl r)
      · exact Or.inr (Or.inl r)
      · exact Or.inl (Or.inr (Or.inr r))
      · exact Or.inr (Or.inr r)

theorem lift_edges (S : InducedSubdivision f Q I) {a b : V} (w : G.Walk a b) {u v : V}
    (h : G.Adj u v) (mem : s(u, v) ∈ w.edges) (x : Sym2 W) (hx : x ∈ (Q u v h).edges) :
    x ∈ (liftWalk f Q w).edges := by
  induction w with
  | nil => simp at mem
  | @cons a b c h' w ih =>
    simp only [liftWalk, SimpleGraph.Walk.edges_append, List.mem_append]
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at mem
    rcases mem with e | m
    · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hx
      · exact Or.inl ((S.reverse _ _ h' x).1 hx)
    · exact Or.inr (ih m)

theorem lift_isPath (S : InducedSubdivision f Q I) {a b : V} (w : G.Walk a b) (path : w.IsPath) :
    (liftWalk f Q w).IsPath := by
  induction w with
  | nil => simp [liftWalk]
  | @cons a b c h w ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at path
    obtain ⟨pw, fresh⟩ := path
    have rest := ih pw
    rw [SimpleGraph.Walk.isPath_def] at rest
    rw [SimpleGraph.Walk.isPath_def]
    change ((Q a b h).append (liftWalk f Q w)).support.Nodup
    rw [SimpleGraph.Walk.support_append]
    have split := ((liftWalk f Q w).cons_tail_support).symm
    refine List.nodup_append.2 ⟨(S.path _ _ h).support_nodup, rest.tail, ?_⟩
    rintro x hx y hy rfl
    have inLift : x ∈ (liftWalk f Q w).support := List.mem_of_mem_tail hy
    rw [lift_support S] at inLift
    rcases (S.support _ _ h x).1 hx with rfl | rfl | interior
    · rcases inLift with ⟨u, hu, e⟩ | ⟨e, _, he⟩
      · exact fresh (S.inj e ▸ hu)
      · exact S.fresh _ _ he a rfl
    · rw [split, List.nodup_cons] at rest
      exact rest.1 hy
    · rcases inLift with ⟨u, _, e⟩ | ⟨e, mem, he⟩
      · exact S.fresh _ _ interior u e
      · rw [S.unique _ _ _ he interior] at mem
        exact fresh (w.fst_mem_support_of_mem_edges mem)

theorem lift_chordless (S : InducedSubdivision f Q I) {a b : V} (w : G.Walk a b)
    (small : ∀ x ∈ w.support, ∀ y ∈ w.support, G.Adj x y → s(x, y) ∈ w.edges) :
    ∀ x ∈ (liftWalk f Q w).support, ∀ y ∈ (liftWalk f Q w).support, H.Adj x y →
      s(x, y) ∈ (liftWalk f Q w).edges := by
  intro x hx y hy adj
  rw [lift_support S] at hx hy
  have inU : ∀ z, ((∃ u ∈ w.support, z = f u) ∨ ∃ e ∈ w.edges, I e z) →
      (∃ v, z = f v) ∨ ∃ u v, G.Adj u v ∧ I s(u, v) z := by
    rintro z (⟨u, _, e⟩ | ⟨e, mem, he⟩)
    · exact Or.inl ⟨u, e⟩
    · induction e using Sym2.ind with
      | _ u v => exact Or.inr ⟨u, v, w.adj_of_mem_edges mem, he⟩
  obtain ⟨u, v, h, mem⟩ := S.induced x y adj (inU x hx) (inU y hy)
  have ends : ∀ z, z = x ∨ z = y → z ∈ (Q u v h).support := by
    rintro z (rfl | rfl)
    · exact (Q u v h).fst_mem_support_of_mem_edges mem
    · exact (Q u v h).snd_mem_support_of_mem_edges mem
  have finish : s(u, v) ∈ w.edges → s(x, y) ∈ (liftWalk f Q w).edges :=
    fun m => lift_edges S w h m _ mem
  have interiorCase : ∀ z, z = x ∨ z = y →
      ((∃ u ∈ w.support, z = f u) ∨ ∃ e ∈ w.edges, I e z) →
      (∃ t ∈ w.support, z = f t) ∨ s(u, v) ∈ w.edges := by
    rintro z hz (m | ⟨e, m, he⟩)
    · exact Or.inl m
    · rcases (S.support _ _ h z).1 (ends z hz) with r | r | r
      · exact absurd r (S.fresh _ _ he u)
      · exact absurd r (S.fresh _ _ he v)
      · exact Or.inr (S.unique _ _ _ he r ▸ m)
  rcases interiorCase x (Or.inl rfl) hx with ⟨s', hs, rfl⟩ | m
  swap
  · exact finish m
  rcases interiorCase y (Or.inr rfl) hy with ⟨t, ht, rfl⟩ | m
  swap
  · exact finish m
  have image : ∀ z, f z ∈ (Q u v h).support → z = u ∨ z = v := by
    intro z hz
    rcases (S.support _ _ h _).1 hz with r | r | r
    · exact Or.inl (S.inj r)
    · exact Or.inr (S.inj r)
    · exact absurd rfl (S.fresh _ _ r z)
  have ne : s' ≠ t := fun e => adj.ne (by rw [e])
  have same : s(u, v) = s(s', t) := by
    rcases image s' (ends _ (Or.inl rfl)) with p | p <;>
      rcases image t (ends _ (Or.inr rfl)) with q | q
    · exact absurd (p.trans q.symm) ne
    · rw [p, q]
    · rw [p, q, Sym2.eq_swap]
    · exact absurd (p.trans q.symm) ne
  have adjSmall : G.Adj s' t := by
    rcases Sym2.eq_iff.1 same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.symm
  exact finish (same ▸ small _ hs _ ht adjSmall)

theorem lift_induced (S : InducedSubdivision f Q I) {n : ℕ} (p : Fin (n + 1) → V)
    (hp : InducedPath G p) :
    ∃ (m : ℕ) (q : Fin m → W), InducedPath H q ∧ ∀ i, ∃ j, q j = f (p i) := by
  obtain ⟨w, path, mem, small⟩ := walk_of_induced p hp
  refine ⟨_, _, induced_of_walk _ (lift_isPath S w path) (lift_chordless S w small), fun i => ?_⟩
  have m : f (p i) ∈ (liftWalk f Q w).support :=
    (lift_support S w _).2 (Or.inl ⟨p i, mem i, rfl⟩)
  obtain ⟨j, hj, le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 m
  exact ⟨⟨j, by omega⟩, hj⟩

end Lift

/-- Three marked columns of the long prism, given by a base column and offsets. -/
structure Marking (s : ℕ) where
  a : ℕ
  o : ℕ → ℕ
  zero : o 0 = 0
  step : ∀ k < 3, o k < o (k + 1)
  last : o 3 = s

namespace Marking

variable {s : ℕ} (M : Marking s)

theorem pos (M : Marking s) : 0 < s := by
  have h0 := M.step 0 (by omega)
  have h1 := M.step 1 (by omega)
  have h2 := M.step 2 (by omega)
  have h3 := M.last
  simp only [Nat.reduceAdd] at h0 h1 h2
  omega

theorem lt_of_lt {j k : ℕ} (h : j < k) (hk : k ≤ 3) : M.o j < M.o k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have s1 := M.step k (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
    · exact (ih h' (by omega)).trans s1
    · rwa [h']

theorem le_of_le {j k : ℕ} (h : j ≤ k) (hk : k ≤ 3) : M.o j ≤ M.o k := by
  rcases h.lt_or_eq with h | h
  · exact (M.lt_of_lt h hk).le
  · rw [h]

theorem index_lt {j k : ℕ} (hj : j ≤ 3) (h : M.o j < M.o k) (_hk : k ≤ 3) : j < k := by
  by_contra c
  have := M.le_of_le (Nat.le_of_not_lt c) hj
  omega

theorem o_inj {j k : ℕ} (hj : j ≤ 3) (hk : k ≤ 3) (e : M.o j = M.o k) : j = k := by
  rcases Nat.lt_trichotomy j k with h | h | h
  · exact absurd e (Nat.ne_of_lt (M.lt_of_lt h hk))
  · exact h
  · exact absurd e.symm (Nat.ne_of_lt (M.lt_of_lt h hj))

theorem o_lt (k : Fin 3) : M.o k.val < s := by
  have := M.lt_of_lt k.isLt (le_refl 3)
  rwa [M.last] at this

theorem next_le (k : Fin 3) : M.o (k.val + 1) ≤ s := by
  have := M.le_of_le (j := k.val + 1) (k := 3) k.isLt (le_refl 3)
  rwa [M.last] at this

def col (m : ℕ) : Fin s := ⟨(M.a + m) % s, Nat.mod_lt _ M.pos⟩

theorem col_inj {m n : ℕ} (hm : m < s) (hn : n < s) (e : M.col m = M.col n) : m = n := by
  have h : M.a + m ≡ M.a + n [MOD s] := congrArg Fin.val e
  exact (Nat.ModEq.add_left_cancel' M.a h).eq_of_lt_of_lt hm hn

theorem col_period : M.col s = M.col 0 := by
  apply Fin.ext
  change (M.a + s) % s = (M.a + 0) % s
  rw [Nat.add_mod_right, Nat.add_zero]

theorem col_wrap {m n : ℕ} (hm : m ≤ s) (hn : n < s) (e : M.col m = M.col n) :
    m = n ∨ (m = s ∧ n = 0) := by
  rcases hm.lt_or_eq with h | h
  · exact Or.inl (M.col_inj h hn e)
  · rw [h, M.col_period] at e
    exact Or.inr ⟨h, (M.col_inj M.pos hn e).symm⟩

theorem rotate_col (m : ℕ) : finRotate s (M.col m) = M.col (m + 1) := by
  have : NeZero s := ⟨by have := M.pos; omega⟩
  rw [finRotate_apply]
  apply Fin.ext
  change (M.col m + 1).val = (M.a + (m + 1)) % s
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  change ((M.a + m) % s + 1) % s = _
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- The vertices met going forward around ring `r`, four to a column. -/
def ringSeq (r : Fin 2) (N : ℕ) : PrismVertex s :=
  if N % 4 = 0 then .inl ((r, M.col (N / 4)), 0)
  else if N % 4 = 1 then .inr (.inr (.inl (r, M.col (N / 4))))
  else if N % 4 = 2 then .inl ((r, M.col (N / 4 + 1)), 1)
  else .inr (.inl ((r, M.col (N / 4 + 1)), 0))

theorem seq0 (r : Fin 2) (m : ℕ) : M.ringSeq r (4 * m) = .inl ((r, M.col m), 0) := by
  unfold ringSeq
  rw [if_pos (by omega), show 4 * m / 4 = m by omega]

theorem seq1 (r : Fin 2) (m : ℕ) : M.ringSeq r (4 * m + 1) = .inr (.inr (.inl (r, M.col m))) := by
  unfold ringSeq
  rw [if_neg (by omega), if_pos (by omega), show (4 * m + 1) / 4 = m by omega]

theorem seq2 (r : Fin 2) (m : ℕ) : M.ringSeq r (4 * m + 2) = .inl ((r, M.col (m + 1)), 1) := by
  unfold ringSeq
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show (4 * m + 2) / 4 = m by omega]

theorem seq3 (r : Fin 2) (m : ℕ) :
    M.ringSeq r (4 * m + 3) = .inr (.inl ((r, M.col (m + 1)), 0)) := by
  unfold ringSeq
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show (4 * m + 3) / 4 = m by omega]

theorem residue (N : ℕ) : ∃ m, N = 4 * m ∨ N = 4 * m + 1 ∨ N = 4 * m + 2 ∨ N = 4 * m + 3 :=
  ⟨N / 4, by omega⟩

theorem seq_adj (r : Fin 2) (N : ℕ) : (subdivision s).Adj (M.ringSeq r N) (M.ringSeq r (N + 1)) := by
  obtain ⟨m, h | h | h | h⟩ := residue N <;> subst N
  · rw [seq0, seq1]
    exact Or.inl rfl
  · rw [seq1, show 4 * m + 1 + 1 = 4 * m + 2 from rfl, seq2]
    change incident s _ _
    refine Or.inr ?_
    change _ = ((r, finRotate s (M.col m)), (1 : Fin 3))
    rw [rotate_col]
  · rw [seq2, show 4 * m + 2 + 1 = 4 * m + 3 from rfl, seq3]
    exact Or.inr rfl
  · rw [seq3, show 4 * m + 3 + 1 = 4 * (m + 1) by omega, seq0]
    exact Or.inl rfl

def chain (r : Fin 2) (A : ℕ) :
    (n : ℕ) → (subdivision s).Walk (M.ringSeq r A) (M.ringSeq r (A + n))
  | 0 => .nil
  | n + 1 => (chain r A n).concat (M.seq_adj r (A + n))

theorem chain_support (r : Fin 2) (A n : ℕ) (x : PrismVertex s) :
    x ∈ (M.chain r A n).support ↔ ∃ i ≤ n, x = M.ringSeq r (A + i) := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    change x ∈ ((M.chain r A n).concat (M.seq_adj r (A + n))).support ↔ _
    rw [SimpleGraph.Walk.support_concat, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, hi, e⟩ | e)
      · exact ⟨i, by omega, e⟩
      · exact ⟨n + 1, le_refl _, e⟩
    · rintro ⟨i, hi, e⟩
      rcases hi.lt_or_eq with h | h
      · exact Or.inl ⟨i, by omega, e⟩
      · subst i
        exact Or.inr e

theorem chain_edge (r : Fin 2) (A n i : ℕ) (hi : i < n) :
    s(M.ringSeq r (A + i), M.ringSeq r (A + i + 1)) ∈ (M.chain r A n).edges := by
  induction n with
  | zero => omega
  | succ n ih =>
    change _ ∈ ((M.chain r A n).concat (M.seq_adj r (A + n))).edges
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h | h
    · exact Or.inl (ih h)
    · subst i
      exact Or.inr rfl

theorem seq_inj (r r' : Fin 2) {N N' : ℕ} (hN : N < 4 * s) (hN' : N' < 4 * s)
    (e : M.ringSeq r N = M.ringSeq r' N') : r = r' ∧ N = N' := by
  have shift : ∀ m n, m < s → n < s → M.col (m + 1) = M.col (n + 1) → m = n := by
    intro m n hm hn h
    have h' : M.a + 1 + m ≡ M.a + 1 + n [MOD s] := by
      have := congrArg Fin.val h
      change (M.a + (m + 1)) % s = (M.a + (n + 1)) % s at this
      unfold Nat.ModEq
      rwa [show M.a + 1 + m = M.a + (m + 1) by omega, show M.a + 1 + n = M.a + (n + 1) by omega]
    exact (Nat.ModEq.add_left_cancel' _ h').eq_of_lt_of_lt hm hn
  have three : (0 : Fin 3) ≠ 1 := by decide
  obtain ⟨m, h | h | h | h⟩ := residue N <;> obtain ⟨n, k | k | k | k⟩ := residue N' <;>
    subst N N' <;> simp only [seq0, seq1, seq2, seq3, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, Prod.mk.injEq, three, three.symm, and_false, and_true] at e
  · have := M.col_inj (by omega) (by omega) e.2
    exact ⟨e.1, by omega⟩
  · have := M.col_inj (by omega) (by omega) e.2
    exact ⟨e.1, by omega⟩
  · have := shift m n (by omega) (by omega) e.2
    exact ⟨e.1, by omega⟩
  · have := shift m n (by omega) (by omega) e.2
    exact ⟨e.1, by omega⟩

def emb : PrismVertex 3 → PrismVertex s
  | .inl ((r, k), d) => .inl ((r, M.col (M.o k.val)), d)
  | .inr (.inl ((r, k), j)) => .inr (.inl ((r, M.col (M.o k.val)), j))
  | .inr (.inr (.inl (r, k))) => .inr (.inr (.inl (r, M.col (M.o (k.val + 1) - 1))))
  | .inr (.inr (.inr k)) => .inr (.inr (.inr (M.col (M.o k.val))))

theorem col_o_inj {j k : Fin 3} (e : M.col (M.o j.val) = M.col (M.o k.val)) : j = k :=
  Fin.ext (M.o_inj (by omega) (by omega) (M.col_inj (M.o_lt j) (M.o_lt k) e))

theorem prev_lt (k : Fin 3) : M.o (k.val + 1) - 1 < s ∧ M.o k.val ≤ M.o (k.val + 1) - 1 := by
  have := M.next_le k
  have := M.step k.val k.isLt
  omega

theorem col_prev_inj {j k : Fin 3}
    (e : M.col (M.o (j.val + 1) - 1) = M.col (M.o (k.val + 1) - 1)) : j = k := by
  have h := M.col_inj (M.prev_lt j).1 (M.prev_lt k).1 e
  have := M.step j.val j.isLt
  have := M.step k.val k.isLt
  have := M.o_inj (j := j.val + 1) (k := k.val + 1) j.isLt k.isLt (by omega)
  exact Fin.ext (by omega)

theorem emb_inj : Function.Injective M.emb := by
  intro x y e
  rcases x with ⟨⟨r, k⟩, d⟩ | ⟨⟨r, k⟩, d⟩ | ⟨r, k⟩ | k <;>
    rcases y with ⟨⟨r', k'⟩, d'⟩ | ⟨⟨r', k'⟩, d'⟩ | ⟨r', k'⟩ | k' <;>
    simp only [emb, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at e
  · obtain ⟨⟨rfl, c⟩, rfl⟩ := e
    rw [M.col_o_inj c]
  · obtain ⟨⟨rfl, c⟩, rfl⟩ := e
    rw [M.col_o_inj c]
  · obtain ⟨rfl, c⟩ := e
    rw [M.col_prev_inj c]
  · rw [M.col_o_inj e]

/-- Ring edges leaving the forward port of a marked column: the lengthened ones. -/
def Long (p : Port 3) (e : PrismEdge 3) : Prop := p.2 = 0 ∧ e = .inr (.inl (p.1.1, p.1.2))

instance (p : Port 3) (e : PrismEdge 3) : Decidable (Long p e) := by
  unfold Long
  infer_instance

def Interior (e : Sym2 (PrismVertex 3)) (x : PrismVertex s) : Prop :=
  ∃ (r : Fin 2) (k : Fin 3) (N : ℕ),
    e = s(.inl ((r, k), 0), .inr (.inr (.inl (r, k)))) ∧
    4 * M.o k.val < N ∧ N < 4 * M.o (k.val + 1) - 3 ∧ x = M.ringSeq r N

theorem adj_short (p : Port 3) (e : PrismEdge 3) (h : incident 3 p e) (short : ¬Long p e) :
    (subdivision s).Adj (M.emb (.inl p)) (M.emb (.inr e)) := by
  obtain ⟨⟨r, k⟩, d⟩ := p
  rcases e with ⟨⟨r', k'⟩, j⟩ | ⟨r', k'⟩ | k'
  · change incident s ((r, M.col (M.o k.val)), d) (.inl ((r', M.col (M.o k'.val)), j))
    simp only [incident, prismEnds, Prod.mk.injEq] at h ⊢
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
    · exact Or.inl ⟨⟨rfl, rfl⟩, rfl⟩
    · exact Or.inr ⟨⟨rfl, rfl⟩, rfl⟩
  · change incident s ((r, M.col (M.o k.val)), d) (.inr (.inl (r', M.col (M.o (k'.val + 1) - 1))))
    simp only [incident, prismEnds, Prod.mk.injEq] at h ⊢
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
    · exact absurd ⟨rfl, rfl⟩ short
    · refine Or.inr ⟨⟨rfl, ?_⟩, rfl⟩
      have := M.step k'.val k'.isLt
      rw [rotate_col, show M.o (k'.val + 1) - 1 + 1 = M.o (k'.val + 1) by omega]
      have wrap : ∀ k : Fin 3, M.col (M.o (finRotate 3 k).val) = M.col (M.o (k.val + 1)) := by
        intro k
        fin_cases k
        · rfl
        · rfl
        · change M.col (M.o 0) = M.col (M.o 3)
          rw [M.zero, M.last, col_period]
      exact wrap k'
  · change incident s ((r, M.col (M.o k.val)), d) (.inr (.inr (M.col (M.o k'.val))))
    simp only [incident, prismEnds, Prod.mk.injEq] at h ⊢
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
    · exact Or.inl ⟨⟨rfl, rfl⟩, rfl⟩
    · exact Or.inr ⟨⟨rfl, rfl⟩, rfl⟩

theorem long_start (r : Fin 2) (k : Fin 3) :
    M.ringSeq r (4 * M.o k.val) = M.emb (.inl ((r, k), 0)) := M.seq0 _ _

theorem long_end (r : Fin 2) (k : Fin 3) :
    M.ringSeq r (4 * M.o k.val + (4 * (M.o (k.val + 1) - M.o k.val) - 3)) =
      M.emb (.inr (.inr (.inl (r, k)))) := by
  have := M.step k.val k.isLt
  rw [show 4 * M.o k.val + (4 * (M.o (k.val + 1) - M.o k.val) - 3) =
    4 * (M.o (k.val + 1) - 1) + 1 by omega, seq1]
  rfl

def edgeWalk (p : Port 3) (e : PrismEdge 3) (h : incident 3 p e) :
    (subdivision s).Walk (M.emb (.inl p)) (M.emb (.inr e)) :=
  if long : Long p e then
    (M.chain p.1.1 (4 * M.o p.1.2.val) (4 * (M.o (p.1.2.val + 1) - M.o p.1.2.val) - 3)).copy
      (by
        rw [long_start]
        obtain ⟨⟨r, k⟩, d⟩ := p
        obtain ⟨rfl : d = 0, _⟩ := long
        rfl)
      (by rw [long_end, long.2])
  else (M.adj_short p e h long).toWalk

theorem incident_of_adj {p : Port 3} {e : PrismEdge 3}
    (h : (subdivision 3).Adj (.inr e) (.inl p)) : incident 3 p e := h

def paths : ∀ u v, (subdivision 3).Adj u v → (subdivision s).Walk (M.emb u) (M.emb v)
  | .inl p, .inr e, h => M.edgeWalk p e h
  | .inr e, .inl p, h => (M.edgeWalk p e (incident_of_adj h)).reverse
  | .inl _, .inl _, h => False.elim h
  | .inr _, .inr _, h => False.elim h

theorem seq_ne_emb (r : Fin 2) (k : Fin 3) (N : ℕ) (lo : 4 * M.o k.val < N)
    (hi : N < 4 * M.o (k.val + 1) - 3) (v : PrismVertex 3) : M.ringSeq r N ≠ M.emb v := by
  intro e
  have top := M.next_le k
  have three : (0 : Fin 3) ≠ 1 := by decide
  have between : ∀ j : ℕ, j ≤ 3 → M.o k.val < M.o j → M.o (k.val + 1) ≤ M.o j := by
    intro j hj h
    exact M.le_of_le (M.index_lt (by omega) h hj) hj
  obtain ⟨m, h | h | h | h⟩ := residue N <;> subst N <;>
    rcases v with ⟨⟨r', j⟩, d⟩ | ⟨⟨r', j⟩, d⟩ | ⟨r', j⟩ | j <;>
    simp only [seq0, seq1, seq2, seq3, emb, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      Prod.mk.injEq] at e
  · have := M.col_inj (by omega) (M.o_lt j) e.1.2
    have := between j.val (by omega) (by omega)
    omega
  · have := M.col_inj (by omega) (M.prev_lt j).1 e.2
    have := M.step j.val j.isLt
    have := between (j.val + 1) j.isLt (by omega)
    omega
  · rcases M.col_wrap (by omega) (M.o_lt j) e.1.2 with c | c
    · have := between j.val (by omega) (by omega)
      omega
    · omega
  · rcases M.col_wrap (by omega) (M.o_lt j) e.1.2 with c | c
    · have := between j.val (by omega) (by omega)
      omega
    · omega

theorem adj_reflect (p : Port 3) (e : PrismEdge 3)
    (h : (subdivision s).Adj (M.emb (.inl p)) (M.emb (.inr e))) :
    incident 3 p e ∧ (Long p e → M.o (p.1.2.val + 1) = M.o p.1.2.val + 1) := by
  obtain ⟨⟨r, k⟩, d⟩ := p
  have step := M.step k.val k.isLt
  rcases e with ⟨⟨r', k'⟩, j⟩ | ⟨r', k'⟩ | k'
  · change incident s ((r, M.col (M.o k.val)), d) (.inl ((r', M.col (M.o k'.val)), j)) at h
    simp only [incident, prismEnds, Prod.mk.injEq] at h
    refine ⟨?_, fun l => by simp [Long] at l⟩
    simp only [incident, prismEnds, Prod.mk.injEq]
    rcases h with ⟨⟨rfl, c⟩, rfl⟩ | ⟨⟨rfl, c⟩, rfl⟩
    · exact Or.inl ⟨⟨rfl, M.col_o_inj c⟩, rfl⟩
    · exact Or.inr ⟨⟨rfl, M.col_o_inj c⟩, rfl⟩
  · change incident s ((r, M.col (M.o k.val)), d)
      (.inr (.inl (r', M.col (M.o (k'.val + 1) - 1)))) at h
    simp only [incident, prismEnds, Prod.mk.injEq] at h
    have step' := M.step k'.val k'.isLt
    rcases h with ⟨⟨rfl, c⟩, rfl⟩ | ⟨⟨rfl, c⟩, rfl⟩
    · have v := M.col_inj (M.o_lt k) (M.prev_lt k').1 c
      have kk : k = k' := by
        have a : k.val < k'.val + 1 := M.index_lt (by omega) (by omega) k'.isLt
        have b : k'.val < k.val + 1 := by
          by_contra n
          have := M.le_of_le (j := k.val + 1) (k := k'.val) (by omega) (by omega)
          have : M.o (k'.val + 1) - 1 < M.o (k.val + 1) := by omega
          omega
        exact Fin.ext (by omega)
      subst k'
      exact ⟨Or.inl rfl, fun _ => by change M.o (k.val + 1) = M.o k.val + 1; omega⟩
    · rw [rotate_col, show M.o (k'.val + 1) - 1 + 1 = M.o (k'.val + 1) by omega] at c
      have kk : k = finRotate 3 k' := by
        rcases M.col_wrap (M.next_le k') (M.o_lt k) c.symm with w | w
        · have v := M.o_inj (j := k'.val + 1) (k := k.val) k'.isLt (by omega) w
          have : k'.val < 2 := by omega
          apply Fin.ext
          rw [coe_finRotate, if_neg (by
            intro q
            have := congrArg Fin.val q
            simp at this
            omega)]
          omega
        · have v := M.o_inj (j := k'.val + 1) (k := 3) k'.isLt (le_refl _) (by rw [w.1, M.last])
          have z := M.o_inj (j := k.val) (k := 0) (by omega) (by omega) (by rw [w.2, M.zero])
          have : k' = 2 := Fin.ext (by change k'.val = 2; omega)
          subst k'
          exact Fin.ext z
      refine ⟨?_, fun l => ?_⟩
      · rw [kk]
        exact Or.inr rfl
      · exact absurd l.1 (show (1 : Fin 3) ≠ 0 by decide)
  · change incident s ((r, M.col (M.o k.val)), d) (.inr (.inr (M.col (M.o k'.val)))) at h
    simp only [incident, prismEnds, Prod.mk.injEq] at h
    refine ⟨?_, fun l => by simp [Long] at l⟩
    simp only [incident, prismEnds, Prod.mk.injEq]
    rcases h with ⟨⟨rfl, c⟩, rfl⟩ | ⟨⟨rfl, c⟩, rfl⟩
    · exact Or.inl ⟨⟨rfl, M.col_o_inj c⟩, rfl⟩
    · exact Or.inr ⟨⟨rfl, M.col_o_inj c⟩, rfl⟩

theorem edgeWalk_isPath (p : Port 3) (e : PrismEdge 3) (h : incident 3 p e) :
    (M.edgeWalk p e h).IsPath := by
  unfold edgeWalk
  split
  · rw [SimpleGraph.Walk.isPath_copy]
    have key : ∀ (r : Fin 2) (A n : ℕ), A + n < 4 * s → (M.chain r A n).IsPath := by
      intro r A n
      induction n with
      | zero => intro _; simp [chain]
      | succ n ih =>
        intro lt
        refine (ih (by omega)).concat ?_ (M.seq_adj r (A + n))
        rw [chain_support]
        rintro ⟨i, hi, c⟩
        have := (M.seq_inj r r (by omega) (by omega) c).2
        omega
    apply key
    have := M.step p.1.2.val p.1.2.isLt
    have := M.next_le p.1.2
    omega
  · rename_i short
    exact SimpleGraph.Walk.IsPath.of_adj (M.adj_short p e h short)

theorem edgeWalk_support (p : Port 3) (e : PrismEdge 3) (h : incident 3 p e) (x : PrismVertex s) :
    x ∈ (M.edgeWalk p e h).support ↔
      x = M.emb (.inl p) ∨ x = M.emb (.inr e) ∨ M.Interior s(.inl p, .inr e) x := by
  unfold edgeWalk
  split
  · rename_i long
    obtain ⟨⟨r, k⟩, d⟩ := p
    obtain ⟨d0, rfl⟩ := long
    change d = 0 at d0
    subst d
    have step := M.step k.val k.isLt
    rw [SimpleGraph.Walk.support_copy, chain_support, ← long_start, ← long_end]
    dsimp only
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases i0 : i = 0
      · subst i
        exact Or.inl rfl
      by_cases il : i = 4 * (M.o (k.val + 1) - M.o k.val) - 3
      · subst i
        exact Or.inr (Or.inl rfl)
      exact Or.inr (Or.inr ⟨r, k, _, rfl, by omega, by omega, rfl⟩)
    · rintro (rfl | rfl | ⟨r', k', N, same, lo, hi, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨_, le_refl _, rfl⟩
      · rcases Sym2.eq_iff.1 same with ⟨a, _⟩ | ⟨a, _⟩
        · simp only [Sum.inl.injEq, Prod.mk.injEq] at a
          obtain ⟨⟨rfl, rfl⟩, _⟩ := a
          change 4 * M.o k.val < N at lo
          exact ⟨N - 4 * M.o k.val, by omega,
            by rw [show 4 * M.o k.val + (N - 4 * M.o k.val) = N by omega]⟩
        · simp at a
  · rename_i short
    have none : ¬M.Interior s(.inl p, .inr e) x := by
      rintro ⟨r, k, _, same, _⟩
      rcases Sym2.eq_iff.1 same with ⟨a, b⟩ | ⟨a, _⟩
      · cases a
        cases b
        exact short ⟨rfl, rfl⟩
      · simp at a
    change x ∈ [M.emb (.inl p), M.emb (.inr e)] ↔ _
    simp [none]

theorem long_mem (r : Fin 2) (k : Fin 3) (N : ℕ) (lo : 4 * M.o k.val ≤ N)
    (hi : N + 1 ≤ 4 * M.o (k.val + 1) - 3) :
    ∃ h : (subdivision 3).Adj (.inl ((r, k), 0)) (.inr (.inr (.inl (r, k)))),
      s(M.ringSeq r N, M.ringSeq r (N + 1)) ∈ (M.paths _ _ h).edges := by
  refine ⟨Or.inl rfl, ?_⟩
  change _ ∈ (M.edgeWalk ((r, k), 0) (.inr (.inl (r, k))) (Or.inl rfl)).edges
  unfold edgeWalk
  rw [dif_pos ⟨rfl, rfl⟩, SimpleGraph.Walk.edges_copy]
  have step := M.step k.val k.isLt
  have := M.chain_edge r (4 * M.o k.val) (4 * (M.o (k.val + 1) - M.o k.val) - 3)
    (N - 4 * M.o k.val) (by omega)
  rwa [show 4 * M.o k.val + (N - 4 * M.o k.val) = N by omega] at this

theorem interior_neighbor (r : Fin 2) (k : Fin 3) (N : ℕ) (lo : 4 * M.o k.val < N)
    (hi : N < 4 * M.o (k.val + 1) - 3) (y : PrismVertex s)
    (adj : (subdivision s).Adj (M.ringSeq r N) y)
    (inU : (∃ v, y = M.emb v) ∨ ∃ u v, (subdivision 3).Adj u v ∧ M.Interior s(u, v) y) :
    y = M.ringSeq r (N - 1) ∨ y = M.ringSeq r (N + 1) := by
  have top := M.next_le k
  have unused : ∀ (i : ℕ) (j : Fin 3), M.o k.val < i → i < M.o (k.val + 1) → j ≠ 0 →
      y ≠ .inr (.inl ((r, M.col i), j)) := by
    intro i j h1 h2 j0 e
    rcases inU with ⟨v, hv⟩ | ⟨_, _, _, r', k', N', _, lo', hi', hv⟩
    · rw [e] at hv
      rcases v with ⟨⟨r', k'⟩, d⟩ | ⟨⟨r', k'⟩, d⟩ | ⟨r', k'⟩ | k' <;>
        simp only [emb, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, Prod.mk.injEq] at hv
      have c := M.col_inj (by omega) (M.o_lt k') hv.1.2
      have a : k.val < k'.val := M.index_lt (by omega) (by omega) (by omega)
      have := M.le_of_le (j := k.val + 1) (k := k'.val) a (by omega)
      omega
    · rw [e] at hv
      obtain ⟨m, h | h | h | h⟩ := residue N' <;> subst N' <;>
        simp only [seq0, seq1, seq2, seq3, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq,
          Prod.mk.injEq] at hv
      exact j0 hv.2
  have tri : ∀ (u : Station s) (j : Fin 3) (p : Port s), incident s p (.inl (u, j)) →
      p = (u, j) ∨ p = (u, finRotate 3 j) := fun _ _ _ h => h
  obtain ⟨m, h | h | h | h⟩ := residue N <;> subst N
  · rw [seq0] at adj
    rcases y with p | ⟨u, j⟩ | ⟨r', i⟩ | i
    · exact False.elim adj
    · change incident s _ _ at adj
      simp only [incident, prismEnds, Prod.mk.injEq] at adj
      have m1 : 0 < m := by omega
      have pred : M.ringSeq r (4 * m - 1) = .inr (.inl ((r, M.col m), 0)) := by
        rw [show 4 * m - 1 = 4 * (m - 1) + 3 by omega, seq3, show m - 1 + 1 = m by omega]
      rcases adj with ⟨e, f⟩ | ⟨e, f⟩
      · rcases f
        rcases e
        exact Or.inl pred.symm
      · rcases e
        have j2 : j = 2 := by
          have key : ∀ i : Fin 3, (0 : Fin 3) = finRotate 3 i → i = 2 := by decide
          exact key j f
        exact absurd rfl (unused m j (by omega) (by omega) (by rw [j2]; decide))
    · change incident s _ _ at adj
      simp only [incident, prismEnds, Prod.mk.injEq] at adj
      rcases adj with ⟨⟨rfl, rfl⟩, _⟩ | ⟨_, f⟩
      · exact Or.inr (M.seq1 r m).symm
      · exact absurd f (show (0 : Fin 3) ≠ 1 by decide)
    · change incident s _ _ at adj
      simp only [incident, prismEnds, Prod.mk.injEq] at adj
      rcases adj with ⟨_, f⟩ | ⟨_, f⟩ <;> exact absurd f (show (0 : Fin 3) ≠ 2 by decide)
  · rw [seq1] at adj
    rcases y with p | e
    · change incident s _ _ at adj
      rcases adj with e | e <;> subst p
      · exact Or.inl (M.seq0 r m).symm
      · refine Or.inr ?_
        rw [show 4 * m + 1 + 1 = 4 * m + 2 from rfl, seq2]
        exact congrArg (fun c => (Sum.inl ((r, c), (1 : Fin 3)) : PrismVertex s)) (M.rotate_col m)
    · exact False.elim adj
  · rw [seq2] at adj
    rcases y with p | ⟨u, j⟩ | ⟨r', i⟩ | i
    · exact False.elim adj
    · change incident s _ _ at adj
      simp only [incident, prismEnds, Prod.mk.injEq] at adj
      have succ : M.ringSeq r (4 * m + 2 + 1) = .inr (.inl ((r, M.col (m + 1)), 0)) := M.seq3 r m
      rcases adj with ⟨e, f⟩ | ⟨e, f⟩
      · rcases e
        subst j
        exact absurd rfl (unused (m + 1) 1 (by omega) (by omega) (by decide))
      · rcases e
        have j0 : j = 0 := by
          have key : ∀ i : Fin 3, (1 : Fin 3) = finRotate 3 i → i = 0 := by decide
          exact key j f
        subst j
        exact Or.inr succ.symm
    · change incident s _ _ at adj
      simp only [incident, prismEnds, Prod.mk.injEq] at adj
      rcases adj with ⟨_, f⟩ | ⟨⟨rfl, c⟩, _⟩
      · exact absurd f (show (1 : Fin 3) ≠ 0 by decide)
      · rw [← M.rotate_col] at c
        have := (finRotate s).injective c
        subst i
        exact Or.inl (M.seq1 r m).symm
    · change incident s _ _ at adj
      simp only [incident, prismEnds, Prod.mk.injEq] at adj
      rcases adj with ⟨_, f⟩ | ⟨_, f⟩ <;> exact absurd f (show (1 : Fin 3) ≠ 2 by decide)
  · rw [seq3] at adj
    rcases y with p | e
    · change incident s _ _ at adj
      rcases tri _ _ _ adj with e | e <;> subst p
      · refine Or.inr ?_
        rw [show 4 * m + 3 + 1 = 4 * (m + 1) by omega, seq0]
      · exact Or.inl (M.seq2 r m).symm
    · exact False.elim adj

theorem subdivides : InducedSubdivision (H := subdivision s) M.emb M.paths M.Interior where
  inj := M.emb_inj
  path u v h := by
    rcases u with p | e <;> rcases v with q | e'
    · exact False.elim h
    · exact M.edgeWalk_isPath p e' h
    · exact (M.edgeWalk_isPath q e (incident_of_adj h)).reverse
    · exact False.elim h
  reverse u v h x := by
    rcases u with p | e <;> rcases v with q | e'
    · exact False.elim h
    · change x ∈ (M.edgeWalk p e' h).reverse.edges ↔ x ∈ (M.edgeWalk p e' h).edges
      simp
    · change x ∈ (M.edgeWalk q e (incident_of_adj h)).edges ↔
        x ∈ (M.edgeWalk q e (incident_of_adj h)).reverse.edges
      simp
    · exact False.elim h
  support u v h x := by
    rcases u with p | e <;> rcases v with q | e'
    · exact False.elim h
    · exact M.edgeWalk_support p e' h x
    · have key := M.edgeWalk_support q e (incident_of_adj h) x
      change x ∈ (M.edgeWalk q e (incident_of_adj h)).reverse.support ↔ _
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, Sym2.eq_swap]
      exact key.trans or_left_comm
    · exact False.elim h
  fresh e x := by
    rintro ⟨r, k, N, _, lo, hi, rfl⟩ v
    exact M.seq_ne_emb r k N lo hi v
  unique e e' x := by
    rintro ⟨r, k, N, rfl, lo, hi, rfl⟩ ⟨r', k', N', rfl, lo', hi', same⟩
    have := M.next_le k
    have := M.next_le k'
    obtain ⟨rfl, rfl⟩ := M.seq_inj r r' (by omega) (by omega) same
    have a : M.o k.val < M.o (k'.val + 1) := by omega
    have b : M.o k'.val < M.o (k.val + 1) := by omega
    have c := M.index_lt (by omega) a k'.isLt
    have d := M.index_lt (by omega) b k.isLt
    have : k = k' := Fin.ext (by omega)
    subst k'
    rfl
  induced x y adj hx hy := by
    have interior : ∀ x y, (subdivision s).Adj x y →
        (∃ u v, (subdivision 3).Adj u v ∧ M.Interior s(u, v) x) →
        ((∃ v, y = M.emb v) ∨ ∃ u v, (subdivision 3).Adj u v ∧ M.Interior s(u, v) y) →
        ∃ u v, ∃ h : (subdivision 3).Adj u v, s(x, y) ∈ (M.paths u v h).edges := by
      rintro x y adj ⟨_, _, _, r, k, N, _, lo, hi, rfl⟩ hy
      rcases M.interior_neighbor r k N lo hi y adj hy with rfl | rfl
      · obtain ⟨h, mem⟩ := M.long_mem r k (N - 1) (by omega) (by omega)
        rw [show N - 1 + 1 = N by omega, Sym2.eq_swap] at mem
        exact ⟨_, _, h, mem⟩
      · obtain ⟨h, mem⟩ := M.long_mem r k N (by omega) (by omega)
        exact ⟨_, _, h, mem⟩
    rcases hx with ⟨u, rfl⟩ | hx
    swap
    · exact interior x y adj hx hy
    rcases hy with ⟨v, rfl⟩ | hy
    swap
    · obtain ⟨a, b, h, mem⟩ := interior y _ adj.symm hy (Or.inl ⟨u, rfl⟩)
      exact ⟨a, b, h, by rwa [Sym2.eq_swap]⟩
    have edge : ∀ (p : Port 3) (e : PrismEdge 3),
        (subdivision s).Adj (M.emb (.inl p)) (M.emb (.inr e)) →
        ∃ h : incident 3 p e, s(M.emb (.inl p), M.emb (.inr e)) ∈ (M.edgeWalk p e h).edges := by
      intro p e adj
      obtain ⟨h, short⟩ := M.adj_reflect p e adj
      refine ⟨h, ?_⟩
      unfold edgeWalk
      split
      · rename_i long
        obtain ⟨⟨r, k⟩, d⟩ := p
        obtain ⟨d0, rfl⟩ := long
        change d = 0 at d0
        subst d
        have len : M.o (k.val + 1) = M.o k.val + 1 := short ⟨rfl, rfl⟩
        rw [SimpleGraph.Walk.edges_copy]
        have := M.chain_edge r (4 * M.o k.val) (4 * (M.o (k.val + 1) - M.o k.val) - 3) 0 (by omega)
        rw [← long_start, ← long_end,
          show 4 * (M.o (k.val + 1) - M.o k.val) - 3 = 1 by omega]
        rwa [show 4 * (M.o (k.val + 1) - M.o k.val) - 3 = 1 by omega] at this
      · exact List.mem_singleton.2 rfl
    have port : ∀ p : Port 3, ∃ p', M.emb (.inl p) = .inl p' := fun _ => ⟨_, rfl⟩
    have side : ∀ e : PrismEdge 3, ∃ e', M.emb (.inr e) = .inr e' := by
      intro e
      rcases e with ⟨⟨r, k⟩, j⟩ | ⟨r, k⟩ | k <;> exact ⟨_, rfl⟩
    rcases u with p | e <;> rcases v with q | e'
    · obtain ⟨a, ha⟩ := port p
      obtain ⟨b, hb⟩ := port q
      rw [ha, hb] at adj
      exact False.elim adj
    · obtain ⟨h, mem⟩ := edge p e' adj
      exact ⟨.inl p, .inr e', h, mem⟩
    · obtain ⟨h, mem⟩ := edge q e adj.symm
      have h' : (subdivision 3).Adj (.inl q) (.inr e) := h
      refine ⟨.inl q, .inr e, h', ?_⟩
      change _ ∈ (M.edgeWalk q e h).edges
      rwa [Sym2.eq_swap]
    · obtain ⟨a, ha⟩ := side e
      obtain ⟨b, hb⟩ := side e'
      rw [ha, hb] at adj
      exact False.elim adj

end Marking

/-- The checked length-three case, in port coordinates. -/
theorem base_triple (a b c : PrismVertex 3) :
    (∃ (n : ℕ) (p : Fin (n + 1) → PrismVertex 3), InducedPath (subdivision 3) p ∧
      (∃ i, p i = a) ∧ (∃ i, p i = b) ∧ ∃ i, p i = c) ∨
    ∃ q : Port 3, (subdivision 3).Adj (.inl q) a ∧ (subdivision 3).Adj (.inl q) b ∧
      (subdivision 3).Adj (.inl q) c := by
  have back : ∀ x, prismIso.symm (prismEncoding x) = x := fun x => prismIso.symm_apply_apply x
  rcases triple_support (prismEncoding a) (prismEncoding b) (prismEncoding c) with
    ⟨u, ha, hb, hc⟩ | ⟨t, ha, hb, hc⟩
  · left
    have ne : (route u).length ≠ 0 := by
      intro h
      rw [List.length_eq_zero_iff] at h
      rw [h] at ha
      simp at ha
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ne
    let p (i : Fin (n + 1)) := prismIso.symm ((route u).get (Fin.cast hn.symm i))
    have hp : InducedPath (subdivision 3) p := by
      have base := (routes_sound u).1
      refine ⟨fun i j e => ?_, fun i j => ?_⟩
      · exact Fin.cast_injective _ (base.1 _ _ (prismIso.symm.injective e))
      · exact prismIso.symm.map_adj_iff.trans (base.2 _ _)
    have found : ∀ x, prismEncoding x ∈ route u → ∃ i, p i = x := by
      intro x hx
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
      refine ⟨Fin.cast hn i, ?_⟩
      change prismIso.symm ((route u).get i) = x
      rw [hi, back]
    exact ⟨n, p, hp, found a ha, found b hb, found c hc⟩
  · right
    have port : ∀ c : Fin 18, ∃ q : Port 3, prismEncoding (.inl q) = original c := by decide +kernel
    obtain ⟨q, hq⟩ := port t
    have adj : ∀ x, prismEncoding x ∈ star t → (subdivision 3).Adj (.inl q) x := by
      intro x hx
      rw [← encoding_adjacency, hq]
      exact (mem_star t _).1 hx
    exact ⟨q, adj a ha, adj b hb, adj c hc⟩

def markColumn (s : ℕ) : PrismVertex s → Fin s
  | .inl p => p.1.2
  | .inr (.inl p) => p.1.2
  | .inr (.inr (.inl u)) => finRotate s u.2
  | .inr (.inr (.inr i)) => i

theorem exists_marking {s : ℕ} (C : Finset (Fin s)) (card : C.card = 3) :
    ∃ M : Marking s, ∀ i ∈ C, ∃ k : Fin 3, M.col (M.o k.val) = i := by
  let c := C.orderEmbOfFin card
  have lt01 : (c 0).val < (c 1).val := c.strictMono (show (0 : Fin 3) < 1 by decide)
  have lt12 : (c 1).val < (c 2).val := c.strictMono (show (1 : Fin 3) < 2 by decide)
  have lt2 := (c 2).isLt
  let o (k : ℕ) : ℕ :=
    if k = 0 then 0 else if k = 1 then (c 1).val - (c 0).val
    else if k = 2 then (c 2).val - (c 0).val else s
  have step : ∀ k < 3, o k < o (k + 1) := by
    intro k hk
    interval_cases k <;> simp [o] <;> omega
  let M : Marking s := ⟨(c 0).val, o, by simp [o], step, by simp [o]⟩
  have value : ∀ k : Fin 3, M.col (M.o k.val) = c k := by
    intro k
    apply Fin.ext
    change ((c 0).val + o k.val) % s = (c k).val
    have e : (c 0).val + o k.val = (c k).val := by
      fin_cases k <;> simp [o]
    rw [e, Nat.mod_eq_of_lt (c k).isLt]
  refine ⟨M, fun i hi => ?_⟩
  have : i ∈ Set.range c := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  obtain ⟨k, hk⟩ := this
  exact ⟨k, (value k).trans hk⟩

theorem preimage_of_marked {s : ℕ} (M : Marking s) (x : PrismVertex s)
    (marked : ∃ k : Fin 3, M.col (M.o k.val) = markColumn s x) : ∃ x', M.emb x' = x := by
  obtain ⟨k, hk⟩ := marked
  rcases x with ⟨⟨r, i⟩, d⟩ | ⟨⟨r, i⟩, d⟩ | ⟨r, i⟩ | i
  · refine ⟨.inl ((r, k), d), ?_⟩
    change M.col (M.o k.val) = i at hk
    simp only [Marking.emb, hk]
  · refine ⟨.inr (.inl ((r, k), d)), ?_⟩
    change M.col (M.o k.val) = i at hk
    simp only [Marking.emb, hk]
  · change M.col (M.o k.val) = finRotate s i at hk
    have prev : ∀ k : Fin 3, ∃ j : Fin 3, M.col (M.o (j.val + 1)) = M.col (M.o k.val) := by
      intro k
      fin_cases k
      · refine ⟨2, ?_⟩
        change M.col (M.o 3) = M.col (M.o 0)
        rw [M.zero, M.last, M.col_period]
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    obtain ⟨j, hj⟩ := prev k
    refine ⟨.inr (.inr (.inl (r, j))), ?_⟩
    have step := M.step j.val j.isLt
    have : M.col (M.o (j.val + 1) - 1) = i := by
      apply (finRotate s).injective
      rw [M.rotate_col, show M.o (j.val + 1) - 1 + 1 = M.o (j.val + 1) by omega, hj, hk]
    simp only [Marking.emb, this]
  · refine ⟨.inr (.inr (.inr k)), ?_⟩
    change M.col (M.o k.val) = i at hk
    simp only [Marking.emb, hk]

/-- The extra column needed to keep a port star intact. -/
def Extra {s : ℕ} (x y z : PrismVertex s) (i : Fin s) : Prop :=
  ∃ (r : Fin 2) (t u : Port s), x = .inr (.inr (.inl (r, i))) ∧ y = .inr (.inl t) ∧
    z = .inr (.inl u) ∧ t.1.2 = u.1.2

theorem columns_exist {s : ℕ} (hs : 3 ≤ s) (x y z : PrismVertex s) :
    ∃ C : Finset (Fin s), C.card = 3 ∧ markColumn s x ∈ C ∧ markColumn s y ∈ C ∧
      markColumn s z ∈ C ∧ (∀ i, Extra x y z i → i ∈ C) ∧ (∀ i, Extra y x z i → i ∈ C) ∧
      (∀ i, Extra z x y i → i ∈ C) := by
  classical
  have main : ∃ D : Finset (Fin s), D.card ≤ 3 ∧ markColumn s x ∈ D ∧ markColumn s y ∈ D ∧
      markColumn s z ∈ D ∧ (∀ i, Extra x y z i → i ∈ D) ∧ (∀ i, Extra y x z i → i ∈ D) ∧
      (∀ i, Extra z x y i → i ∈ D) := by
    have special : ∀ (x y z : PrismVertex s) (i : Fin s), Extra x y z i →
        ∃ D : Finset (Fin s), D.card ≤ 3 ∧ markColumn s x ∈ D ∧ markColumn s y ∈ D ∧
          markColumn s z ∈ D ∧ (∀ j, Extra x y z j → j ∈ D) ∧ (∀ j, ¬Extra y x z j) ∧
          (∀ j, ¬Extra z x y j) := by
      rintro x y z i ⟨r, t, u, rfl, rfl, rfl, same⟩
      refine ⟨{i, finRotate s i, t.1.2}, Finset.card_le_three, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [markColumn]
      · simp [markColumn]
      · simp [markColumn, same]
      · rintro j ⟨r', _, _, e, _⟩
        simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at e
        simp [e.2]
      · rintro j ⟨_, _, _, e, _⟩
        simp at e
      · rintro j ⟨_, _, _, e, _⟩
        simp at e
    by_cases h1 : ∃ i, Extra x y z i
    · obtain ⟨i, h⟩ := h1
      obtain ⟨D, c, a, b, d, e, f, g⟩ := special x y z i h
      exact ⟨D, c, a, b, d, e, fun j q => absurd q (f j), fun j q => absurd q (g j)⟩
    by_cases h2 : ∃ i, Extra y x z i
    · obtain ⟨i, h⟩ := h2
      obtain ⟨D, c, a, b, d, e, _, g⟩ := special y x z i h
      refine ⟨D, c, b, a, d, fun j q => absurd ⟨j, q⟩ h1, e, fun j q => ?_⟩
      obtain ⟨r, t, u, q1, q2, q3, same⟩ := q
      exact absurd ⟨r, u, t, q1, q3, q2, same.symm⟩ (g j)
    by_cases h3 : ∃ i, Extra z x y i
    · obtain ⟨i, h⟩ := h3
      obtain ⟨D, c, a, b, d, e, _, _⟩ := special z x y i h
      exact ⟨D, c, b, d, a, fun j q => absurd ⟨j, q⟩ h1, fun j q => absurd ⟨j, q⟩ h2, e⟩
    refine ⟨{markColumn s x, markColumn s y, markColumn s z}, Finset.card_le_three,
      by simp, by simp, by simp, fun j q => absurd ⟨j, q⟩ h1, fun j q => absurd ⟨j, q⟩ h2,
      fun j q => absurd ⟨j, q⟩ h3⟩
  obtain ⟨D, card, a, b, c, d, e, f⟩ := main
  obtain ⟨C, sub, card'⟩ := Finset.exists_superset_card_eq card (by simpa using hs)
  exact ⟨C, card', sub a, sub b, sub c, fun i h => sub (d i h), fun i h => sub (e i h),
    fun i h => sub (f i h)⟩

theorem star_adj {s : ℕ} (M : Marking s) (q : Port 3) (x y z : PrismVertex 3)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : (subdivision 3).Adj (.inl q) x) (hy : (subdivision 3).Adj (.inl q) y)
    (hz : (subdivision 3).Adj (.inl q) z)
    (extra : ∀ i, Extra (M.emb x) (M.emb y) (M.emb z) i →
      ∃ k : Fin 3, M.col (M.o k.val) = i) :
    (subdivision s).Adj (M.emb (.inl q)) (M.emb x) := by
  rcases x with p | e
  · exact False.elim hx
  by_cases long : Marking.Long q e
  swap
  · exact M.adj_short q e hx long
  obtain ⟨⟨r, k⟩, d⟩ := q
  obtain ⟨d0, rfl⟩ := long
  change d = 0 at d0
  subst d
  have other : ∀ w : PrismVertex 3, (subdivision 3).Adj (.inl ((r, k), 0)) w →
      .inr (.inr (.inl (r, k))) ≠ w → ∃ j, w = .inr (.inl ((r, k), j)) := by
    intro w hw ne
    rcases w with p | ⟨u, j⟩ | ⟨r', k'⟩ | k'
    · exact False.elim hw
    · change incident 3 _ _ at hw
      simp only [incident, prismEnds] at hw
      rcases hw with h | h
      · cases h
        exact ⟨_, rfl⟩
      · simp only [Prod.mk.injEq] at h
        exact ⟨j, by rw [h.1]⟩
    · change incident 3 _ _ at hw
      simp only [incident, prismEnds, Prod.mk.injEq] at hw
      rcases hw with ⟨⟨rfl, rfl⟩, _⟩ | ⟨_, f⟩
      · exact absurd rfl ne
      · exact absurd f (show (0 : Fin 3) ≠ 1 by decide)
    · change incident 3 _ _ at hw
      simp only [incident, prismEnds, Prod.mk.injEq] at hw
      rcases hw with ⟨_, f⟩ | ⟨_, f⟩ <;> exact absurd f (show (0 : Fin 3) ≠ 2 by decide)
  obtain ⟨jy, rfl⟩ := other y hy xy
  obtain ⟨jz, rfl⟩ := other z hz xz
  obtain ⟨k', hk⟩ := extra (M.col (M.o (k.val + 1) - 1))
    ⟨r, _, _, rfl, rfl, rfl, rfl⟩
  have v := M.col_inj (M.o_lt k') (M.prev_lt k).1 hk
  have step := M.step k.val k.isLt
  have le : M.o k.val ≤ M.o k'.val := by omega
  have a : k.val ≤ k'.val := by
    by_contra n
    have := M.lt_of_lt (j := k'.val) (k := k.val) (by omega) (by omega)
    omega
  have b : k'.val < k.val + 1 := M.index_lt (by omega) (by omega) k.isLt
  have same : k'.val = k.val := by omega
  rw [same] at v
  change incident s ((r, M.col (M.o k.val)), 0) (.inr (.inl (r, M.col (M.o (k.val + 1) - 1))))
  rw [← v]
  exact Or.inl rfl

/-- Any three vertices of the subdivided expanded prism either share a port
neighbor or lie on a common induced path. -/
theorem family_triple {s : ℕ} (hs : 3 ≤ s) (x y z : PrismVertex s)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (∃ (m : ℕ) (p : Fin m → PrismVertex s), InducedPath (subdivision s) p ∧
      (∃ i, p i = x) ∧ (∃ i, p i = y) ∧ ∃ i, p i = z) ∨
    ∃ q : Port s, (subdivision s).Adj (.inl q) x ∧ (subdivision s).Adj (.inl q) y ∧
      (subdivision s).Adj (.inl q) z := by
  obtain ⟨C, card, cx, cy, cz, ex, ey, ez⟩ := columns_exist hs x y z
  obtain ⟨M, marked⟩ := exists_marking C card
  obtain ⟨a, rfl⟩ := preimage_of_marked M x (marked _ cx)
  obtain ⟨b, rfl⟩ := preimage_of_marked M y (marked _ cy)
  obtain ⟨c, rfl⟩ := preimage_of_marked M z (marked _ cz)
  have ab : a ≠ b := fun e => xy (by rw [e])
  have ac : a ≠ c := fun e => xz (by rw [e])
  have bc : b ≠ c := fun e => yz (by rw [e])
  rcases base_triple a b c with ⟨n, p, hp, ⟨i, hi⟩, ⟨j, hj⟩, ⟨l, hl⟩⟩ | ⟨q, ha, hb, hc⟩
  · left
    obtain ⟨m, w, hw, image⟩ := lift_induced M.subdivides p hp
    refine ⟨m, w, hw, ?_, ?_, ?_⟩
    · rw [← hi]; exact image i
    · rw [← hj]; exact image j
    · rw [← hl]; exact image l
  · right
    refine ⟨((q.1.1, M.col (M.o q.1.2.val)), q.2), ?_, ?_, ?_⟩
    · exact star_adj M q a b c ab ac bc ha hb hc (fun i h => marked i (ex i h))
    · exact star_adj M q b a c ab.symm bc ac hb ha hc (fun i h => marked i (ey i h))
    · exact star_adj M q c a b ac.symm bc.symm ab hc ha hb (fun i h => marked i (ez i h))

end MonophonicProduct
end SolMonoFile19

section SolMonoFile20

/-! The exact independent monophonic chromatic number of every subdivided
expanded prism, and hence the whole counterexample family. -/

namespace MonophonicProduct

variable {s : ℕ}

theorem family_no_three {n : ℕ} {p : Fin n → PrismVertex s} (hp : InducedPath (subdivision s) p)
    {q : Port s} {i j k : Fin n} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (si : (subdivision s).Adj (.inl q) (p i)) (sj : (subdivision s).Adj (.inl q) (p j))
    (sk : (subdivision s).Adj (.inl q) (p k)) : False := by
  have dij : i.val ≠ j.val := fun e => ij (Fin.ext e)
  have dik : i.val ≠ k.val := fun e => ik (Fin.ext e)
  have djk : j.val ≠ k.val := fun e => jk (Fin.ext e)
  have center : ∀ i : Fin n, (subdivision s).Adj (.inl q) (p i) → 0 < i.val → i.val + 1 < n →
      ∃ a : Fin n, p a = .inl q := by
    intro i si left right
    let a : Fin n := ⟨i.val - 1, by omega⟩
    let b : Fin n := ⟨i.val + 1, right⟩
    have ha : (subdivision s).Adj (p i) (p a) := (hp.2 i a).2 (Or.inr (by dsimp [a]; omega))
    have hb : (subdivision s).Adj (p i) (p b) := (hp.2 i b).2 (Or.inl rfl)
    have ne : p a ≠ p b := by
      intro eq
      have bad := congrArg Fin.val (hp.1 a b eq)
      dsimp [a, b] at bad
      omega
    obtain ⟨e, he⟩ : ∃ e, p i = .inr e := by
      rcases h : p i with x | e
      · rw [h] at si
        exact False.elim si
      · exact ⟨e, rfl⟩
    rw [he] at si ha hb
    have port : ∀ x, (subdivision s).Adj (.inr e) x → ∃ t, x = .inl t ∧ incident s t e := by
      intro x h
      rcases x with t | e'
      · exact ⟨t, rfl, h⟩
      · exact False.elim h
    obtain ⟨t, et, it⟩ := port _ ha
    obtain ⟨u, eu, iu⟩ := port _ hb
    have tu : t ≠ u := fun h => ne (by rw [et, eu, h])
    have iq : incident s q e := si
    have : t = q ∨ u = q := by
      unfold incident at it iu iq
      rcases it with h1 | h1 <;> rcases iu with h2 | h2 <;> rcases iq with h3 | h3
      all_goals first
        | exact Or.inl (h1.trans h3.symm)
        | exact Or.inr (h2.trans h3.symm)
        | exact absurd (h1.trans h2.symm) tu
    rcases this with h | h
    · exact ⟨a, by rw [et, h]⟩
    · exact ⟨b, by rw [eu, h]⟩
  have interior : (0 < i.val ∧ i.val + 1 < n) ∨ (0 < j.val ∧ j.val + 1 < n) ∨
      (0 < k.val ∧ k.val + 1 < n) := by omega
  have existsCenter : ∃ a : Fin n, p a = .inl q := by
    rcases interior with h | h | h
    · exact center i si h.1 h.2
    · exact center j sj h.1 h.2
    · exact center k sk h.1 h.2
  obtain ⟨a, ha⟩ := existsCenter
  have near (b : Fin n) (hb : (subdivision s).Adj (.inl q) (p b)) : consecutive a b := by
    apply (hp.2 a b).1
    rw [ha]
    exact hb
  have x := near i si
  have y := near j sj
  have z := near k sk
  unfold consecutive at x y z
  omega

abbrev FamilyColor (s : ℕ) := Station s ⊕ (Fin (3 * s) ⊕ Fin ((3 * s + 1) / 2))

def portNumber (p : Port s) : Fin (2 * s * 3) := finProdFinEquiv (finProdFinEquiv p.1, p.2)

def portPair (p : Port s) : Fin (3 * s) :=
  ⟨(portNumber p).val / 2, by have := (portNumber p).isLt; omega⟩

def restPair (m : ℕ) (h : m < 3 * s) : Fin ((3 * s + 1) / 2) := ⟨m / 2, by omega⟩

def familyLabel : PrismVertex s → FamilyColor s
  | .inl p => .inr (.inl (portPair p))
  | .inr (.inl (u, j)) =>
    if j = 1 then .inr (.inr (restPair (finProdFinEquiv u).val (by
      have := (finProdFinEquiv u).isLt; omega))) else .inl u
  | .inr (.inr (.inl u)) => .inl u
  | .inr (.inr (.inr i)) => .inr (.inr (restPair (2 * s + i.val) (by have := i.isLt; omega)))

def restNumber : PrismEdge s → ℕ
  | .inl (u, _) => (finProdFinEquiv u).val
  | .inr (.inl u) => (finProdFinEquiv u).val
  | .inr (.inr i) => 2 * s + i.val

theorem family_label_star (u : Station s) (x : PrismVertex s) (h : familyLabel x = .inl u) :
    (subdivision s).Adj (.inl (u, 0)) x := by
  rcases x with p | ⟨v, j⟩ | v | i
  · simp [familyLabel] at h
  · simp only [familyLabel] at h
    split at h
    · simp at h
    · rename_i j1
      cases Sum.inl.inj h
      change incident s (u, 0) (.inl (u, j))
      have : ∀ j : Fin 3, j ≠ 1 → (0 : Fin 3) = j ∨ (0 : Fin 3) = finRotate 3 j := by decide
      rcases this j j1 with c | c
      · exact Or.inl (by simp [prismEnds, ← c])
      · exact Or.inr (by simp [prismEnds, ← c])
  · cases Sum.inl.inj h
    exact Or.inl rfl
  · simp [familyLabel] at h

theorem family_label_pairs (a b c : PrismVertex s) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hb : familyLabel a = familyLabel b) (hc : familyLabel a = familyLabel c) :
    ∃ u : Station s, familyLabel a = .inl u := by
  rcases h : familyLabel a with u | w
  · exact ⟨u, rfl⟩
  exfalso
  rw [h] at hb hc
  have portCase : ∀ (x : PrismVertex s) (n : Fin (3 * s)), familyLabel x = .inr (.inl n) →
      ∃ p, x = .inl p ∧ (portNumber p).val / 2 = n.val := by
    intro x n e
    rcases x with p | ⟨v, j⟩ | v | i
    · exact ⟨p, rfl, congrArg Fin.val (Sum.inl.inj (Sum.inr.inj e))⟩
    · simp only [familyLabel] at e
      split at e <;> simp at e
    · simp [familyLabel] at e
    · simp [familyLabel] at e
  have restCase : ∀ (x : PrismVertex s) (n : Fin ((3 * s + 1) / 2)),
      familyLabel x = .inr (.inr n) → ∃ e, x = .inr e ∧ restNumber e / 2 = n.val ∧
        ((∃ u, e = .inl (u, 1)) ∨ ∃ i, e = .inr (.inr i)) := by
    intro x n e
    rcases x with p | ⟨v, j⟩ | v | i
    · simp [familyLabel] at e
    · simp only [familyLabel] at e
      split at e
      · rename_i j1
        subst j1
        exact ⟨_, rfl, congrArg Fin.val (Sum.inr.inj (Sum.inr.inj e)), Or.inl ⟨v, rfl⟩⟩
      · simp at e
    · simp [familyLabel] at e
    · exact ⟨_, rfl, congrArg Fin.val (Sum.inr.inj (Sum.inr.inj e)), Or.inr ⟨i, rfl⟩⟩
  rcases w with n | n
  · obtain ⟨p, rfl, hp⟩ := portCase a n h
    obtain ⟨q, rfl, hq⟩ := portCase b n hb.symm
    obtain ⟨r, rfl, hr⟩ := portCase c n hc.symm
    have inj : ∀ p q : Port s, (portNumber p).val = (portNumber q).val → p = q := by
      intro p q e
      have := finProdFinEquiv.injective (Fin.ext e : portNumber p = portNumber q)
      rw [Prod.mk.injEq] at this
      exact Prod.ext (finProdFinEquiv.injective this.1) this.2
    have d1 : (portNumber p).val ≠ (portNumber q).val := fun e => ab (by rw [inj _ _ e])
    have d2 : (portNumber p).val ≠ (portNumber r).val := fun e => ac (by rw [inj _ _ e])
    have d3 : (portNumber q).val ≠ (portNumber r).val := fun e => bc (by rw [inj _ _ e])
    omega
  · obtain ⟨p, rfl, hp, kp⟩ := restCase a n h
    obtain ⟨q, rfl, hq, kq⟩ := restCase b n hb.symm
    obtain ⟨r, rfl, hr, kr⟩ := restCase c n hc.symm
    have inj : ∀ p q : PrismEdge s, ((∃ u, p = .inl (u, 1)) ∨ ∃ i, p = .inr (.inr i)) →
        ((∃ u, q = .inl (u, 1)) ∨ ∃ i, q = .inr (.inr i)) → restNumber p = restNumber q →
        p = q := by
      rintro p q (⟨u, rfl⟩ | ⟨i, rfl⟩) (⟨v, rfl⟩ | ⟨j, rfl⟩) e <;> simp only [restNumber] at e
      · rw [finProdFinEquiv.injective (Fin.ext e)]
      · have := (finProdFinEquiv u).isLt
        omega
      · have := (finProdFinEquiv v).isLt
        omega
      · rw [show i = j from Fin.ext (by omega)]
    have d1 : restNumber p ≠ restNumber q := fun e => ab (by rw [inj _ _ kp kq e])
    have d2 : restNumber p ≠ restNumber r := fun e => ac (by rw [inj _ _ kp kr e])
    have d3 : restNumber q ≠ restNumber r := fun e => bc (by rw [inj _ _ kq kr e])
    omega

theorem family_label_proper (a b : PrismVertex s) (adj : (subdivision s).Adj a b) :
    familyLabel a ≠ familyLabel b := by
  intro same
  have key : ∀ (p : Port s) (e : PrismEdge s), familyLabel (.inl p) ≠ familyLabel (.inr e) := by
    intro p e h
    rcases e with ⟨v, j⟩ | v | i
    · simp only [familyLabel] at h
      split at h <;> simp at h
    · simp [familyLabel] at h
    · simp [familyLabel] at h
  rcases a with p | e <;> rcases b with q | e'
  · exact adj
  · exact key p e' same
  · exact key q e same.symm
  · exact adj

theorem family_upper (s : ℕ) : HasColoring (subdivision s) ((13 * s + 1) / 2) := by
  have card : Fintype.card (FamilyColor s) = (13 * s + 1) / 2 := by
    simp only [FamilyColor, Station, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  let e := Fintype.equivFinOfCardEq card
  refine ⟨fun v => e (familyLabel v), ?_, ?_⟩
  · intro a b adj same
    exact family_label_proper a b adj (e.injective same)
  · intro n p hp i j l ij il jl eqj eql
    have ne : ∀ {i j : Fin n}, i ≠ j → p i ≠ p j := fun h e => h (hp.1 _ _ e)
    have hj := e.injective eqj
    have hl := e.injective eql
    obtain ⟨u, hu⟩ := family_label_pairs _ _ _ (ne ij) (ne il) (ne jl) hj hl
    exact family_no_three hp ij il jl (family_label_star u _ hu)
      (family_label_star u _ (hj.symm.trans hu)) (family_label_star u _ (hl.symm.trans hu))

def externalEdge : Port s → PrismEdge s
  | ((r, i), d) =>
    if d = 0 then .inr (.inl (r, i))
    else if d = 1 then .inr (.inl (r, (finRotate s).symm i))
    else .inr (.inr i)

def portStar (q : Port s) : Finset (PrismVertex s) :=
  {.inr (.inl q), .inr (.inl (q.1, (finRotate 3).symm q.2)), .inr (externalEdge q)}

theorem mem_portStar (q : Port s) (x : PrismVertex s) (h : (subdivision s).Adj (.inl q) x) :
    x ∈ portStar q := by
  rcases x with p | ⟨v, j⟩ | ⟨r, i⟩ | i
  · exact False.elim h
  · change incident s q (.inl (v, j)) at h
    rcases h with h | h
    · change q = (v, j) at h
      subst q
      simp [portStar]
    · change q = (v, finRotate 3 j) at h
      subst q
      simp only [portStar, Finset.mem_insert, Finset.mem_singleton, Equiv.symm_apply_apply]
      exact Or.inr (Or.inl trivial)
  · change incident s q (.inr (.inl (r, i))) at h
    rcases h with h | h
    · change q = ((r, i), 0) at h
      subst q
      simp [portStar, externalEdge]
    · change q = ((r, finRotate s i), 1) at h
      subst q
      have back : externalEdge (((r, finRotate s i), 1) : Port s) = .inr (.inl (r, i)) := by
        unfold externalEdge
        dsimp only
        rw [if_neg (show (1 : Fin 3) ≠ 0 by decide), if_pos rfl, Equiv.symm_apply_apply]
      simp only [portStar, back, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr (Or.inr trivial)
  · change incident s q (.inr (.inr i)) at h
    have two : (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 := by decide
    rcases h with h | h
    · change q = ((0, i), 2) at h
      subst q
      simp [portStar, externalEdge, two.1, two.2]
    · change q = ((1, i), 2) at h
      subst q
      simp [portStar, externalEdge, two.1, two.2]

def edgeOf (a b : Port s) : PrismEdge s :=
  if a.1 = b.1 then .inl (a.1, if b.2 = finRotate 3 a.2 then a.2 else b.2)
  else if a.2 = 0 then .inr (.inl a.1)
  else if a.2 = 1 then .inr (.inl b.1)
  else .inr (.inr a.1.2)

theorem edgeOf_ends (hs : 3 ≤ s) (e : PrismEdge s) :
    edgeOf (prismEnds s e).1 (prismEnds s e).2 = e ∧
      edgeOf (prismEnds s e).2 (prismEnds s e).1 = e := by
  rcases e with ⟨u, j⟩ | ⟨r, i⟩ | i
  · have h1 : ∀ j : Fin 3, ¬j = finRotate 3 (finRotate 3 j) := by decide
    constructor
    · change edgeOf (u, j) (u, finRotate 3 j) = _
      unfold edgeOf
      dsimp only
      rw [if_pos rfl, if_pos rfl]
    · change edgeOf (u, finRotate 3 j) (u, j) = _
      unfold edgeOf
      dsimp only
      rw [if_pos rfl, if_neg (h1 j)]
  · have moved : finRotate s i ≠ i := by
      have : NeZero s := ⟨by omega⟩
      intro h
      rw [finRotate_apply] at h
      have one : (1 : Fin s) = 0 := add_left_cancel (a := i) (by rw [h, add_zero])
      have := congrArg Fin.val one
      rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
      omega
    have ne : ((r, i) : Station s) ≠ (r, finRotate s i) := fun h => moved (congrArg Prod.snd h).symm
    constructor
    · change edgeOf ((r, i), 0) ((r, finRotate s i), 1) = _
      unfold edgeOf
      dsimp only
      rw [if_neg ne, if_pos rfl]
    · change edgeOf ((r, finRotate s i), 1) ((r, i), 0) = _
      unfold edgeOf
      dsimp only
      rw [if_neg ne.symm, if_neg (show (1 : Fin 3) ≠ 0 by decide), if_pos rfl]
  · have two : (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 := by decide
    have ne : ((0, i) : Station s) ≠ (1, i) := fun h =>
      (show (0 : Fin 2) ≠ 1 by decide) (congrArg Prod.fst h)
    constructor
    · change edgeOf ((0, i), 2) ((1, i), 2) = _
      unfold edgeOf
      dsimp only
      rw [if_neg ne, if_neg two.1, if_neg two.2]
    · change edgeOf ((1, i), 2) ((0, i), 2) = _
      unfold edgeOf
      dsimp only
      rw [if_neg ne.symm, if_neg two.1, if_neg two.2]

theorem common_port (hs : 3 ≤ s) {a b : PrismVertex s} (ab : a ≠ b) {q t : Port s}
    (qa : (subdivision s).Adj (.inl q) a) (qb : (subdivision s).Adj (.inl q) b)
    (ta : (subdivision s).Adj (.inl t) a) (tb : (subdivision s).Adj (.inl t) b) : q = t := by
  by_contra qt
  apply ab
  have ends : ∀ x, (subdivision s).Adj (.inl q) x → (subdivision s).Adj (.inl t) x →
      x = .inr (edgeOf q t) := by
    intro x h1 h2
    rcases x with p | e
    · exact False.elim h1
    change incident s q e at h1
    change incident s t e at h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) qt
    · rw [h1, h2, (edgeOf_ends hs e).1]
    · rw [h1, h2, (edgeOf_ends hs e).2]
    · exact absurd (h1.trans h2.symm) qt
  rw [ends a qa ta, ends b qb tb]

theorem family_lower (hs : 3 ≤ s) {k : ℕ} {col : PrismVertex s → Fin k}
    (valid : ValidColoring (subdivision s) col) : (13 * s + 1) / 2 ≤ k := by
  classical
  let fib (c : Fin k) := Finset.univ.filter (col · = c)
  have mem_fib : ∀ c x, x ∈ fib c ↔ col x = c := fun c x => by simp [fib]
  have triple : ∀ a b c : PrismVertex s, a ≠ b → a ≠ c → b ≠ c → col a = col b → col a = col c →
      ∃ q : Port s, (subdivision s).Adj (.inl q) a ∧ (subdivision s).Adj (.inl q) b ∧
        (subdivision s).Adj (.inl q) c := by
    intro a b c ab ac bc same1 same2
    rcases family_triple hs a b c ab ac bc with ⟨m, p, hp, ⟨i, rfl⟩, ⟨j, rfl⟩, ⟨l, rfl⟩⟩ | h
    · exact False.elim (valid.monophonic p hp i j l (fun e => ab (congrArg _ e))
        (fun e => ac (congrArg _ e)) (fun e => bc (congrArg _ e)) same1 same2)
    · exact h
  have large : ∀ c, 2 < (fib c).card → ∃ q : Port s, fib c = portStar q := by
    intro c big
    obtain ⟨a, b, d, ha, hb, hd, ab, ad, bd⟩ := Finset.two_lt_card_iff.mp big
    have ea := (mem_fib _ _).1 ha
    have eb := (mem_fib _ _).1 hb
    have ed := (mem_fib _ _).1 hd
    obtain ⟨q, qa, qb, _⟩ := triple a b d ab ad bd (ea.trans eb.symm) (ea.trans ed.symm)
    have subset : fib c ⊆ portStar q := by
      intro x hx
      by_cases ax : x = a
      · exact mem_portStar q x (ax ▸ qa)
      by_cases bx : x = b
      · exact mem_portStar q x (bx ▸ qb)
      have ex := (mem_fib _ _).1 hx
      obtain ⟨t, ta, tb, tx⟩ := triple a b x ab (Ne.symm ax) (Ne.symm bx) (ea.trans eb.symm)
        (ea.trans ex.symm)
      exact mem_portStar q x (common_port hs ab qa qb ta tb ▸ tx)
    exact ⟨q, Finset.eq_of_subset_of_card_le subset (Finset.card_le_three.trans big)⟩
  let bigs := Finset.univ.filter fun c => 2 < (fib c).card
  have few : bigs.card ≤ 2 * s := by
    have center (c : ↥bigs) : ∃ q : Port s, fib c.val = portStar q :=
      large c.val (Finset.mem_filter.mp c.property).2
    choose q hq using center
    have inj : Function.Injective fun c => (q c).1 := by
      intro c d e
      have shared : ∀ i j : Fin 3, ∃ l : Fin 3, (i = l ∨ i = finRotate 3 l) ∧
          (j = l ∨ j = finRotate 3 l) := by decide
      obtain ⟨l, h1, h2⟩ := shared (q c).2 (q d).2
      have inStar : ∀ (p : Port s), p.1 = (q c).1 → (p.2 = l ∨ p.2 = finRotate 3 l) →
          (.inr (.inl ((q c).1, l)) : PrismVertex s) ∈ portStar p := by
        intro p hp h
        apply mem_portStar
        change incident s p (.inl ((q c).1, l))
        rcases h with h | h
        · exact Or.inl (Prod.ext hp h)
        · exact Or.inr (Prod.ext hp h)
      have m1 := inStar (q c) rfl h1
      have m2 := inStar (q d) e.symm h2
      rw [← hq] at m1 m2
      exact Subtype.ext (((mem_fib _ _).1 m1).symm.trans ((mem_fib _ _).1 m2))
    have := Fintype.card_le_of_injective _ inj
    simpa only [Fintype.card_coe, Station, Fintype.card_prod, Fintype.card_fin] using this
  have each (c : Fin k) : (fib c).card ≤ 2 + (if c ∈ bigs then 1 else 0) := by
    by_cases h : c ∈ bigs
    · obtain ⟨q, e⟩ := large c (Finset.mem_filter.mp h).2
      have : (portStar q).card ≤ 3 := Finset.card_le_three
      rw [if_pos h, e]
      exact this
    · have small : ¬2 < (fib c).card := by simpa [bigs] using h
      rw [if_neg h]
      omega
  have total : 15 * s = ∑ c : Fin k, (fib c).card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := col) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, vertex_count] at h
    exact h
  have ex : (∑ c : Fin k, if c ∈ bigs then 1 else 0 : ℕ) = bigs.card := by
    rw [← Finset.sum_filter]
    simp
  have count := Finset.sum_le_sum (s := Finset.univ) (fun c _ => each c)
  rw [← total, Finset.sum_add_distrib, ex] at count
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at count
  omega

/-- The independent monophonic chromatic number of the subdivided expanded
prism of length `s` is `⌈13 s / 2⌉`. -/
theorem family_primal_exact (hs : 3 ≤ s) :
    ChromaticNumber (subdivision s) ((13 * s + 1) / 2) :=
  ⟨family_upper s, fun _ ⟨_, h⟩ => family_lower hs h⟩

/-- Every member of the family disproves the monophonic product bound. -/
theorem expanded_prism_family_counterexample (hs : 3 ≤ s) :
    Fintype.card (PrismVertex s) = 15 * s ∧
    ChromaticNumber (subdivision s) ((13 * s + 1) / 2) ∧
    ChromaticNumber (subdivision s)ᶜ (9 * s) ∧
    ((Fintype.card (PrismVertex s) + 1 : ℝ) / 2) ^ 2 <
      (((13 * s + 1) / 2 : ℕ) : ℝ) * ((9 * s : ℕ) : ℝ) := by
  refine ⟨vertex_count s, family_primal_exact hs, family_dual_exact s, ?_⟩
  rw [vertex_count]
  rcases hs.lt_or_eq with h | h
  · have four : (4 : ℝ) ≤ s := by exact_mod_cast h
    have half : 13 * s ≤ 2 * ((13 * s + 1) / 2) := by omega
    have half' : (13 : ℝ) * s ≤ 2 * (((13 * s + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast half
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right half' (show (0 : ℝ) ≤ s by positivity)]
  · subst s
    norm_num

end MonophonicProduct
end SolMonoFile20


open Prove2MeMonophonicProductCounterfamily MonophonicProduct

namespace MonoBridge

-- Convert a target list induced path into a sc function induced path.
lemma scInduced_of_list {N : ℕ} {G : SimpleGraph (Fin N)} {α : Type*} (e : α ≃ Fin N)
    {H : SimpleGraph α} (hG : G = H.comap e.symm)
    {p : List (Fin N)} (hp : Prove2MeMonophonicProductCounterfamily.InducedPath G p) :
    MonophonicProduct.InducedPath H (fun i : Fin p.length => e.symm (p.get i)) := by
  constructor
  · intro i j hij
    have hget : p.get i = p.get j := e.symm.injective hij
    exact List.Nodup.injective_get hp.1 hget
  · intro i j
    have hGadj : H.Adj (e.symm (p.get i)) (e.symm (p.get j)) ↔
        G.Adj (p.get i) (p.get j) := by
      rw [hG]
      simp [SimpleGraph.comap_adj]
    change H.Adj (e.symm (p.get i)) (e.symm (p.get j)) ↔
      MonophonicProduct.consecutive i j
    rw [hGadj]
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · have hlt : i < j := hij
      rw [hp.2 i j hlt]
      unfold MonophonicProduct.consecutive
      omega
    · have hi_eq : i = j := Fin.ext hij
      subst j
      constructor
      · intro h
        exact (G.irrefl h).elim
      · intro hc
        unfold MonophonicProduct.consecutive at hc
        omega
    · have hlt : j < i := hij
      have hsymm : G.Adj (p.get i) (p.get j) ↔ G.Adj (p.get j) (p.get i) :=
        ⟨G.adj_symm, G.adj_symm⟩
      rw [hsymm, hp.2 j i hlt]
      unfold MonophonicProduct.consecutive
      omega

-- Convert a sc function induced path to a target list induced path after transporting by e.
lemma listInduced_of_sc {N : ℕ} {G : SimpleGraph (Fin N)} {α : Type*} (e : α ≃ Fin N)
    {H : SimpleGraph α} (hG : G = H.comap e.symm)
    {n : ℕ} (p : Fin n → α) (hp : MonophonicProduct.InducedPath H p) :
    Prove2MeMonophonicProductCounterfamily.InducedPath G (List.ofFn (fun i => e (p i))) := by
  constructor
  · rw [List.nodup_iff_injective_get]
    intro i j hij
    have hi : i.val < n := by simpa using i.isLt
    have hj : j.val < n := by simpa using j.isLt
    have hget_i : (List.ofFn fun k : Fin n => e (p k)).get i = e (p ⟨i.val, hi⟩) := by
      simp
    have hget_j : (List.ofFn fun k : Fin n => e (p k)).get j = e (p ⟨j.val, hj⟩) := by
      simp
    rw [hget_i, hget_j] at hij
    have hp_eq : p ⟨i.val, hi⟩ = p ⟨j.val, hj⟩ := e.injective hij
    have hval := congrArg Fin.val (hp.1 _ _ hp_eq)
    exact Fin.ext (by simpa using hval)
  · intro i j hij
    have hi : i.val < n := by simpa using i.isLt
    have hj : j.val < n := by simpa using j.isLt
    let ci : Fin n := ⟨i.val, hi⟩
    let cj : Fin n := ⟨j.val, hj⟩
    have hget_i : (List.ofFn fun k : Fin n => e (p k)).get i = e (p ci) := by
      simp [ci]
    have hget_j : (List.ofFn fun k : Fin n => e (p k)).get j = e (p cj) := by
      simp [cj]
    rw [hget_i, hget_j]
    have hGadj : G.Adj (e (p ci)) (e (p cj)) ↔ H.Adj (p ci) (p cj) := by
      rw [hG]
      simp [SimpleGraph.comap_adj]
    rw [hGadj, hp.2 ci cj]
    unfold MonophonicProduct.consecutive
    dsimp [ci, cj]
    omega

lemma good_of_valid {N : ℕ} {G : SimpleGraph (Fin N)} {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin N) {H : SimpleGraph α} (hG : G = H.comap e.symm)
    {k : ℕ} {col : α → Fin k} (hcol : MonophonicProduct.ValidColoring H col) :
    Prove2MeMonophonicProductCounterfamily.GoodColoring G (fun x => col (e.symm x)) := by
  constructor
  · intro x y hxy
    apply hcol.proper
    rw [hG] at hxy
    exact hxy
  · intro p hp x hx y hy z hz hxy hyz hxz heq
    let q : Fin p.length → α := fun i => e.symm (p.get i)
    have hq : MonophonicProduct.InducedPath H q := scInduced_of_list e hG hp
    obtain ⟨ixv, hixv, hix⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨iyv, hiyv, hiy⟩ := List.mem_iff_getElem.mp hy
    obtain ⟨izv, hizv, hiz⟩ := List.mem_iff_getElem.mp hz
    let ix : Fin p.length := ⟨ixv, hixv⟩
    let iy : Fin p.length := ⟨iyv, hiyv⟩
    let iz : Fin p.length := ⟨izv, hizv⟩
    have hix' : p.get ix = x := by
      rw [List.get_eq_getElem]
      exact hix
    have hiy' : p.get iy = y := by
      rw [List.get_eq_getElem]
      exact hiy
    have hiz' : p.get iz = z := by
      rw [List.get_eq_getElem]
      exact hiz
    have hqix : q ix = e.symm x := by
      change e.symm (p.get ix) = e.symm x
      rw [hix']
    have hqiy : q iy = e.symm y := by
      change e.symm (p.get iy) = e.symm y
      rw [hiy']
    have hqiz : q iz = e.symm z := by
      change e.symm (p.get iz) = e.symm z
      rw [hiz']
    have hneq_xy : ix ≠ iy := by
      intro h
      apply hxy
      rw [← hix', ← hiy', h]
    have hneq_yz : iy ≠ iz := by
      intro h
      apply hyz
      rw [← hiy', ← hiz', h]
    have hneq_xz : ix ≠ iz := by
      intro h
      apply hxz
      rw [← hix', ← hiz', h]
    have hcol_eq : col (q ix) = col (q iy) := by
      rw [hqix, hqiy]
      exact heq
    have hne := hcol.monophonic q hq ix iy iz hneq_xy hneq_xz hneq_yz hcol_eq
    have hres : col (q iy) ≠ col (q iz) := by
      rw [hcol_eq] at hne
      exact hne
    show (fun x => col (e.symm x)) y ≠ (fun x => col (e.symm x)) z
    simpa [hqiy, hqiz] using hres

lemma valid_of_good {N : ℕ} {G : SimpleGraph (Fin N)} {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin N) {H : SimpleGraph α} (hG : G = H.comap e.symm)
    {k : ℕ} {f : Fin N → Fin k}
    (hf : Prove2MeMonophonicProductCounterfamily.GoodColoring G f) :
    MonophonicProduct.ValidColoring H (fun v => f (e v)) := by
  subst hG
  constructor
  · intro a b hab
    apply hf.1 (e a) (e b)
    change H.Adj (e.symm (e a)) (e.symm (e b))
    simpa using hab
  · intro n p hp i j l hij hil hjl hcolij
    let q := List.ofFn (fun t : Fin n => e (p t))
    have hq : Prove2MeMonophonicProductCounterfamily.InducedPath
        ((H.comap e.symm)) q := listInduced_of_sc e rfl p hp
    have hmem_i : e (p i) ∈ q := List.mem_ofFn.mpr ⟨i, rfl⟩
    have hmem_j : e (p j) ∈ q := List.mem_ofFn.mpr ⟨j, rfl⟩
    have hmem_l : e (p l) ∈ q := List.mem_ofFn.mpr ⟨l, rfl⟩
    have hne_ij : e (p i) ≠ e (p j) := by
      intro h; exact hij (hp.1 _ _ (e.injective h))
    have hne_jl : e (p j) ≠ e (p l) := by
      intro h; exact hjl (hp.1 _ _ (e.injective h))
    have hne_il : e (p i) ≠ e (p l) := by
      intro h; exact hil (hp.1 _ _ (e.injective h))
    have hcolij' : f (e (p i)) = f (e (p j)) := hcolij
    have hres := hf.2 q hq (e (p i)) hmem_i (e (p j)) hmem_j (e (p l)) hmem_l
      hne_ij hne_jl hne_il hcolij'
    -- hres : f (e (p j)) ≠ f (e (p l))
    intro hcon
    exact hres (hcolij' ▸ hcon)

lemma hasColoring_iff {N : ℕ} {G : SimpleGraph (Fin N)} {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin N) {H : SimpleGraph α} (hG : G = H.comap e.symm) (k : ℕ) :
    (∃ f : Fin N → Fin k, Prove2MeMonophonicProductCounterfamily.GoodColoring G f) ↔
      (∃ col : α → Fin k, MonophonicProduct.ValidColoring H col) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, valid_of_good e hG hf⟩
  · rintro ⟨col, hcol⟩
    exact ⟨_, good_of_valid e hG hcol⟩

lemma monophonic_eq_of_chromatic {N : ℕ} {G : SimpleGraph (Fin N)} {α : Type*}
    [Fintype α] [DecidableEq α] (e : α ≃ Fin N) {H : SimpleGraph α}
    (hG : G = H.comap e.symm) {k : ℕ}
    (hchr : MonophonicProduct.ChromaticNumber H k) :
    Prove2MeMonophonicProductCounterfamily.monophonic G = k := by
  unfold Prove2MeMonophonicProductCounterfamily.monophonic
  apply le_antisymm
  · exact Nat.sInf_le (by
      obtain ⟨col, hcol⟩ := hchr.1
      exact ⟨_, good_of_valid e hG hcol⟩)
  · have hm : sInf {m : ℕ | ∃ f : Fin N → Fin m,
        Prove2MeMonophonicProductCounterfamily.GoodColoring G f} ∈
        {m : ℕ | ∃ f : Fin N → Fin m,
          Prove2MeMonophonicProductCounterfamily.GoodColoring G f} := by
      apply Nat.sInf_mem
      obtain ⟨col, hcol⟩ := hchr.1
      exact ⟨k, _, good_of_valid e hG hcol⟩
    obtain ⟨f, hf⟩ := hm
    exact hchr.2 _ ⟨_, valid_of_good e hG hf⟩

end MonoBridge

open MonoBridge

theorem solution (s : ℕ) (hs : 3 ≤ s) :
    ∃ G : SimpleGraph (Fin (15*s)),
      Prove2MeMonophonicProductCounterfamily.monophonic G = (13*s+1)/2 ∧
      Prove2MeMonophonicProductCounterfamily.monophonic Gᶜ = 9*s ∧
      (15*s+1)^2 < 4 * Prove2MeMonophonicProductCounterfamily.monophonic G *
        Prove2MeMonophonicProductCounterfamily.monophonic Gᶜ := by
  classical
  let e : PrismVertex s ≃ Fin (15*s) :=
    Fintype.equivFinOfCardEq (MonophonicProduct.vertex_count s)
  let H : SimpleGraph (PrismVertex s) := MonophonicProduct.subdivision s
  let G : SimpleGraph (Fin (15*s)) := H.comap e.symm
  have hfam := MonophonicProduct.expanded_prism_family_counterexample hs
  have hpr : Prove2MeMonophonicProductCounterfamily.monophonic G = (13*s+1)/2 := by
    apply monophonic_eq_of_chromatic e (H := H) rfl
    exact hfam.2.1
  have hcomp_eq : Gᶜ = Hᶜ.comap e.symm := by
    ext x y
    simp only [SimpleGraph.compl_adj, G, SimpleGraph.comap_adj]
    constructor
    · rintro ⟨hne, hn⟩
      refine ⟨fun h => hne (e.symm.injective h), hn⟩
    · rintro ⟨hne, hn⟩
      refine ⟨fun h => hne (congrArg e.symm h), hn⟩
  have hdual : Prove2MeMonophonicProductCounterfamily.monophonic Gᶜ = 9*s := by
    rw [hcomp_eq]
    apply monophonic_eq_of_chromatic e (H := Hᶜ) rfl
    exact hfam.2.2.1
  refine ⟨G, hpr, hdual, ?_⟩
  rw [hpr, hdual]
  have hreal := hfam.2.2.2
  rw [hfam.1] at hreal
  have hcast : (((15*s+1)^2 : ℕ) : ℝ) <
      (4 * ((13*s+1)/2) * (9*s) : ℕ) := by
    push_cast
    push_cast at hreal
    nlinarith [hreal]
  exact_mod_cast hcast
