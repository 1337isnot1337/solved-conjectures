import Conjectures.ABSSLabelTest
import Conjectures.ABSSFlowConflicts

/-! The total number of positions in neighboring blocks is bounded by the guest degree times a block-size factor. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {g : V → V} {b C B d Q p K : ℝ} {e : V → V → ℝ}

def touches (S : State G) (g : V → V) (z t : V) :=
  0 < pairs G.R (Y S g z) (Y S g t)

def selected (S : State G) (g : V → V) (z : V) :=
  S.X.filter fun y => touches S g z (g y)

theorem contact {z t : V} (h : touches S g z t) :
    ∃ x ∈ Y S g z, ∃ v ∈ Y S g t, G.R x v := by
  obtain ⟨⟨x,v⟩,a⟩ := card_pos.mp h
  obtain ⟨⟨l,u⟩,w⟩ := Flow.mem_cells.mp a
  exact ⟨x,l,v,u,w⟩

theorem Rows.not_self (r : Rows S g b C e) (z) : ¬ touches S g z z := by
  intro h
  obtain ⟨x,hx,v,hv,edge⟩ := contact h
  obtain ⟨a,l⟩ := mem_fiber.mp hx
  obtain ⟨d,u⟩ := mem_fiber.mp hv
  exact r.apart x a v d edge (l.trans u.symm)

theorem Rows.link (r : Rows S g b C e) {z y} (h : y ∈ selected S g z) :
    G.linked (G.g z) (G.g y) := by
  obtain ⟨hy,t⟩ := mem_filter.mp h
  obtain ⟨x,hx,v,hv,edge⟩ := contact t
  exact ⟨x,G.mem_group.mpr (G.mem_pool.mp (r.sub _ hx)).2,v,
    G.mem_group.mpr ((G.mem_pool.mp (r.sub _ hv)).2.trans (r.parent y hy)),edge⟩

omit [Fintype V] in
private theorem bound_union (A : Finset V) (T : V → Finset V) (a : ℝ)
    (bound : ∀ x ∈ A, ((T x).card:ℝ) ≤ a) :
    ((A.biUnion T).card:ℝ) ≤ A.card*a := by
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum bound

theorem count (ready : Ready S B d Q p K e) (r : Rows S g b C e)
    (budget : Budget B d Q p K b C) (z : V) :
    ((selected S g z).card:ℝ) ≤ 8*b^2*p*d := by
  let N (x : V) := S.X.filter (G.R x)
  let Z (x : V) := (N x).biUnion fun v => Y S g (g v)
  have sub : selected S g z ⊆ (Y S g z).biUnion Z := by
    intro y hy
    obtain ⟨a,t⟩ := mem_filter.mp hy
    obtain ⟨x,hx,v,hv,edge⟩ := contact t
    obtain ⟨mem,eq⟩ := mem_fiber.mp hv
    exact mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem,edge⟩,
      mem_fiber.mpr ⟨a,eq.symm⟩⟩⟩
  have bp := budget.pb
  have pp := budget.pp
  have dp := ready.sh.d0
  have bound (x) (hx : x ∈ Y S g z) : ((Z x).card:ℝ) ≤ (2*p*d)*(2*b) :=
    (bound_union (N x) (fun v => Y S g (g v)) (2*b) (fun _ _ => r.small _)).trans
      (mul_le_mul_of_nonneg_right (ready.degree x (mem_fiber.mp hx).1) (by positivity))
  exact ((Nat.cast_le.mpr (card_le_card sub)).trans (bound_union _ _ _ bound)).trans
    ((mul_le_mul_of_nonneg_right (r.small z) (by positivity)).trans_eq (by ring))

end
end ABSS.Label
