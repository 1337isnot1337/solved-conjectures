import Conjectures.ABSSRowsFresh

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G} {e : V → V → ℝ}
    {B d Q p K : ℝ} {b : ℕ} {i z x y t : V} {X Z : Finset V} {g : V → V}

theorem placed (h : StateInput S B d Q p K e) (hk : 1 ≤ K)
    (budget : Budget B d p K b) (A : Finset V) :
    ∃ g, Placed S e b (A.biUnion (S.part false)) g := by
  induction A using Finset.induction_on with
  | empty =>
    rw [biUnion_empty]
    exact ⟨id,by constructor <;> simp⟩
  | @insert z A out ih =>
    obtain ⟨g,w⟩ := ih
    let X := A.biUnion (S.part false)
    let Y := S.part false z
    rw [biUnion_insert,union_comm]
    rcases Y.eq_empty_or_nonempty with empty|nz
    · change S.part false z = ∅ at empty
      rw [empty,union_empty]
      exact ⟨g,w⟩
    have dis : Disjoint X Y := by
      refine disjoint_left.mpr ?_
      intro x m u
      obtain ⟨i,l,r⟩ := mem_biUnion.mp m
      have same : i = z := (G.mem_pool.mp r).2.symm.trans (G.mem_pool.mp u).2
      exact out (same ▸ l)
    obtain ⟨f,a⟩ := h.single hk budget nz (req G X Y g)
      (req_bound h.sh budget.pb w.kept (fun i m => (w.block i m).hi) Y)
      (req_count h.sh X Y g)
    exact w.join (new_placed a) dis (w.cross a)

theorem Placed.complete (p : Placed S e b S.X g) :
    Label.Rows S g b 1600 e := by
  have all (z) : SafeBlock S e b z (fiber S.X g z) := by
    by_cases h : z ∈ S.X
    · exact p.block z h
    rw [fiber_out p.kept h]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp [vol,column,correlation]
  refine ⟨p.parent,?_,fun z => (all z).lo,fun z => (all z).hi,?_,
    fun z => (all z).col,fun z => (all z).pair⟩
  · intro x m y n edge same
    exact (all (g y)).apart x (mem_fiber.mpr ⟨m,same⟩)
      y (mem_fiber.mpr ⟨n,rfl⟩) edge
  intro z t
  by_cases x : z ∈ S.X
  · by_cases y : t ∈ S.X
    · exact p.pair _ x _ y
    simp [Label.Y,fiber_out p.kept y,pairs]
  simp [Label.Y,fiber_out p.kept x,pairs]

theorem subdivide (ready : Label.Ready S B d Q p K e) (hk : 1 ≤ K)
    (col : ∀ i ∈ S.I, 98/100*((S.line true i).card:ℝ) ≤
      ∑ x ∈ S.line true i, S.w (x,i))
    (correlation : ∀ i ∈ S.I, ∀ j ∈ S.part true (G.g i),
      (∑ x ∈ S.line true i, S.w (x,i)*S.w (x,j)) ≤ ((S.line true i).card:ℝ)*(1+e i j))
    (budget : Budget B d p K b) : ∃ g : V → V, Label.Rows S g b 1600 e := by
  obtain ⟨g,u⟩ := placed ⟨ready,col,correlation⟩ hk budget univ
  have eq : univ.biUnion (S.part false) = S.X := by
    ext i
    constructor
    · intro m
      obtain ⟨_,_,a⟩ := mem_biUnion.mp m
      exact (G.mem_pool.mp a).1
    exact fun h => mem_biUnion.mpr ⟨G.g i,mem_univ _,G.mem_pool.mpr ⟨h,rfl⟩⟩
  rw [eq] at u
  exact ⟨g,u.complete⟩
end
end ABSS.Rows
