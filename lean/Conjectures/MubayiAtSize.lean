import Conjectures.MubayiStart
import Conjectures.MubayiGeneral

/-! A gap above x would prevent a chain from crossing x. Having enough
tree blocks lets us add one triple and start the chain over. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

variable {D b a d : ℕ} {x δ ε : ℝ} {S T : Tree}

theorem Gap.path (h : Gap x ε) (he : 0 ≤ ε)
    (big : 100000 ≤ D) (size : D = 2*b+3*a+d)
    (p : Relation.ReflTransGen (Step ε) S T)
    (lo : ∀ s : Profile b a d, s.Optimal S → s.score ≤ x) :
    ∀ t : Profile b a d, t.Optimal T → t.score ≤ x := by
  induction p with
  | refl => exact lo
  | @tail B C _ k ih =>
    intro t ht
    obtain ⟨s,hs,_⟩ := profile_opt B b a d
    by_contra! above
    have high := h _ ht.realized above
    linarith only [ih s hs,high,hs.step ht size big he k]

theorem Gap.fixed (h : Gap x ε) (he : 0 ≤ ε) (hd : 0 ≤ δ) (nb : Enough δ b)
    (big : 100000 ≤ D) (base : entry b D ≤ x)
    (p : Relation.ReflTransGen (Step ε) S T)
    (cmp : ∀ κ : ℝ, 3/4 ≤ κ → δ ≤ W T κ - W S κ)
    (size : D = 2*b+3*a+d) :
    ∀ t : Profile b a d, t.Optimal T → t.score ≤ x := by
  induction a generalizing d with
  | zero => exact h.path he big size p (fun _ hs => (hs.upper size big).trans base)
  | succ a ih =>
    have prev : D = 2*b + 3*a + (d+3) := by omega
    obtain ⟨s,hs,_⟩ := profile_opt S b a (d+3)
    obtain ⟨t,ht,_⟩ := profile_opt T b a (d+3)
    have cover := (nb.pays (show 0 < D by omega)).trans (hs.gain ht prev big hd cmp)
    apply h.path he big size p
    intro q hq
    exact (hq.adjacent hs size big).trans (by linarith only [cover,ih prev t ht])

theorem Gap.next (h : Gap x ε) (he : 0 < ε) (hd : 0 < δ) (nb : Enough δ b)
    (hf : Flexible δ) (big : 100000 ≤ D) (many : 40000*(b+1) ≤ D)
    (base : entry b D ≤ x) : entry b (D+1) ≤ x := by
  obtain ⟨S,T,cmp,p⟩ := hf ε he
  let a := (D-2*b)/3
  let d := (D-2*b)%3
  have size : D = 2*b+3*a+d := by unfold a d; omega
  obtain ⟨t,ht,_⟩ := profile_opt T b a d
  exact (consecutive many size (by unfold d; omega)).trans
    ((ht.lower size big).trans (h.fixed he.le hd.le nb big base p cmp size t ht))

end
end LiuMubayiNonjump.Canopy
