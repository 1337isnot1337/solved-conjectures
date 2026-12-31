import WildCircleCount
import WildExchangeForce

/-!
# Two winning continuations from a common failing layout
-/

namespace WildExchange.Cyclic
open WildFour Finset
set_option maxRecDepth 5000

private theorem one_row (m : Point → Point) (ok : allowed m) :
    ∃ h : Block, ∀ i : Block, ∀ s t : Layer, m (some (i,s)) = some (i,t) → i = h := by
  have fixed : ∀ h i : Block, reflect h i = i → i = h := by decide +kernel
  rcases ok with ⟨h,p⟩|⟨a,b,z,_,rfl⟩
  · refine ⟨h,?_⟩
    intro i s t e
    by_contra ne
    obtain ⟨u,hu⟩ := p i ne s
    exact ne (fixed h i (Prod.mk.inj (Option.some.inj (hu.symm.trans e))).1)
  refine ⟨b,?_⟩
  intro i s t e
  rw [splitMate] at e
  split at e
  · contradiction
  rename_i bound
  have eq := fixed _ _ (Prod.mk.inj (Option.some.inj e)).1
  by_cases hs : s = z
  · rw [ite_eq_left hs] at eq
    exact (bound ⟨hs,eq⟩).elim
  rwa [ite_eq_right hs] at eq

variable {C : Type*} [Fintype C] (F : Factorization Point C)

omit [Fintype C] in
private theorem injection (ok : fits F) (g : Action) (P : Line)
    (free : ∀ i ∈ anchors, setAside P i) :
    Set.InjOn (edgeAt F (P.trans (relabel g))) ↑anchors := by
  let L := P.trans (relabel g)
  have home (i) (hi : i ∈ anchors) (d : C) (eq : edgeAt F L i = d)
      (h) (only : ∀ a : Block, ∀ s t : Layer, F.mate d (some (a,s)) = some (a,t) → a = h) :
      row g i = h := by
    obtain ⟨r,t,hx,hy⟩ := free i hi
    have claim := (F.edge d _ _ (L.injective.ne (show some (i,0) ≠ some (i,1) by simp))).mp eq
    simp only [L,Equiv.trans_apply,hx,hy,relabel_some] at claim
    exact only _ _ _ claim
  intro i hi j hj eq
  obtain ⟨h,only⟩ := one_row _ (ok (edgeAt F L j))
  exact (row g).injective ((home i hi _ eq h only).trans (home j hj _ rfl h only).symm)
/-- A common failing start, a first repair and two distinct winning
partitions after a second exchange. In each path all four points
and both unordered pairs of triples are distinct. -/
theorem repairs (nc : Fintype.card C = 33) (ok : fits F) :
    ∃ (P : Line) (u s t : Move), P none = none ∧ bad F P ≠ ∅ ∧
      simple u ∧ simple s ∧ simple t ∧ Separate u s ∧ Separate u t ∧
      let Q := change (change P u) s
      let R := change (change P u) t
      bad F Q = ∅ ∧ bad F R = ∅ ∧ ∃ x y, name Q x = name Q y ∧ name R x ≠ name R y := by
  obtain ⟨g,i,j,lt,wi,wj⟩ := winners F nc ok
  obtain ⟨root,h₁,h₂,keep⟩ := middle_ok i j lt
  let P := (middle i j).trans (relabel g)
  have wins := nearby F (relabel g) lt wi wj
  have different := injection F ok g (middle i j) (fun b hb => (keep b hb).2.2)
  obtain ⟨u,simpleU,left,right,failed⟩ :=
    force F P (s := firstStep i j) (t := seat j) wins.1
      (fun b hb => ⟨(keep b hb).1,(keep b hb).2.1⟩) different
  refine ⟨change P u,u,firstStep i j,seat j,?_,failed,simpleU,h₁,h₂,left,right,?_⟩
  · rw [change_root]
    exact (congrArg (relabel g) root).trans (relabel_none _)
  rw [undo]
  exact wins
end WildExchange.Cyclic
