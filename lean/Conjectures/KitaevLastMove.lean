import Conjectures.KitaevLastVisit

/-! After a full visit, take the coordinatewise maximum with the
upper rows of group members, in increasing predecessor order. -/

namespace KitaevTours.Last
open Finset Surplus SemiTransitive Costs OpenList
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : SemiTransitive G}
    {X : Finset V} {i j x y z : V} {k : ℕ}

def post (D : SemiTransitive G) (X : Finset V) (i : V) (k : ℕ) (x : V) :=
  max (high D i x) ((univ.filter fun y => Group D X i y ∧ number D X y < k).sup
    fun y => high D y x)

theorem post_zero (D : SemiTransitive G) (X : Finset V) (i : V) :
    post D X i 0 = high D i := by
  funext x
  simp [post]

theorem post_le {m : ℕ} (base : high D i x ≤ m)
    (each : ∀ y, Group D X i y → number D X y < k → high D y x ≤ m) :
    post D X i k x ≤ m := by
  refine max_le base (Finset.sup_le fun y hy => ?_)
  obtain ⟨_,h,e⟩ := mem_filter.mp hy
  exact each y h e

theorem low_post (D : SemiTransitive G) (X : Finset V) (i : V) (k : ℕ) (x : V) :
    high D i x ≤ post D X i k x := le_max_left _ _

theorem group_post (g : Group D X i y) (e : number D X y < k) (x : V) :
    high D y x ≤ post D X i k x := by
  apply le_trans _ (le_max_right _ _)
  exact Finset.le_sup (f:=fun v => high D v x) (mem_filter.mpr ⟨mem_univ _,g,e⟩)

theorem post_legal (D : SemiTransitive G) (X : Finset V) (i : V) (k : ℕ) :
    Legal D (post D X i k) := by
  intro x y e
  apply post_le
  · exact (high_legal D i x y e).trans (Nat.add_le_add_right (low_post D X i k y) _)
  exact fun z hz l => (high_legal D z x y e).trans (Nat.add_le_add_right (group_post hz l y) _)

theorem post_mono (D : SemiTransitive G) (X : Finset V) (i : V) (k : ℕ) (x : V) :
    post D X i k x ≤ post D X i (k+1) x :=
  post_le (low_post D X _ _ _) (fun _ h l => group_post h (by omega) _)

theorem post_bound (D : SemiTransitive G) (X : Finset V) (i : V) (k : ℕ) (x : V) :
    post D X i k x ≤ 2 :=
  post_le (Nat.sub_le _ _) (fun _ _ _ => Nat.sub_le _ _)

theorem post_self (h : Group D X i x) : post D X i (number D X x+1) x = 2 := by
  have a := group_post h (Nat.lt_succ_self _) x
  rw [high,D.costs.diag] at a
  exact (post_bound _ _ _ _ _).antisymm a

theorem post_next (hi : i ∈ neighbors G X) (nj : j ∉ X)
    (no : ∀ a ∈ neighbors G X, number D univ a ≤ number D univ i → ¬D.Reach j a)
    (k : ℕ) (x : V) : post D X i k x ≤ D.costs.c x j + 1 := by
  refine post_le (high_next (no i hi le_rfl) x) ?_
  intro y gy _
  apply high_next
  intro r
  obtain ⟨a,ja,ay,e⟩ := penultimate r (fun h => nj (h ▸ gy.mem))
  have ha := (mem_neighbors (X:=X)).mpr ⟨y,gy.mem,e.symm⟩
  exact no a ha (gy.last _ ha ay) ja

variable [DecidableEq V]

theorem post_other (none : NoTwoTwo D X) (disj : Disjoint X (neighbors G X))
    (gx : Group D X i x) (hz : z ∈ X) (no : ¬D.Reach z x)
    (early : Group D X i z → number D X x ≤ number D X z) :
    post D X i (number D X x+1) z ≤ 1 := by
  have pos (v : V) (h : ¬D.Reach z v) : high D v z ≤ 1 := by
    have := mt zero.mp h
    unfold high
    omega
  refine post_le (pos i (fun h => no (h.trans gx.reach))) ?_
  intro y gy low
  apply pos
  intro r
  by_cases eq : y = x
  · exact no (eq ▸ r)
  have ne : z ≠ y := by
    rintro rfl
    have le := early gy
    have := (unique D X).ne eq
    omega
  have less := nested none gy.mem gx.mem (gy.antichain gx disj eq)
    (gx.antichain gy disj (Ne.symm eq)) (by omega)
  exact no (mem_before.mp (less (mem_before.mpr ⟨hz,r,ne⟩))).2.1

end
end KitaevTours.Last
