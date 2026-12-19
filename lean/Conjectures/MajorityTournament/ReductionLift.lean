module

public import Conjectures.MajorityTournament.ReductionLocal

/-!
# Lifting a certified local proposal

Vertices outside the local set beat both restored vertices. A single local
recoloring to the spare color can add a match only for an exterior vertex
that gains no matches from restoring the pair.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament.Reduction
open Finset
open scoped Classical
variable {α : Type*} {W : Finset α} {G : α → α → Prop} {x y : α} {h : ℕ}

theorem hits_move {c d : α → Color} {m : α} {k : Color}
    (move : ∀ v ∈ W, d v = c v ∨ (v = m ∧ d v = k)) (G : α → α → Prop)
    (u : α) (j : Color) :
    hits W G d u j ≤ hits W G c u j + if j = k then 1 else 0 := by
  let A := (wins W G u).filter fun v => d v = j
  let B := (wins W G u).filter fun v => c v = j
  have sub : ∀ v ∈ A, v ∈ B ∨ v = m ∧ j = k := by
    intro v hv
    obtain ⟨hw,hj⟩ := mem_filter.mp hv
    rcases move v (mem_filter.mp hw).1 with he|⟨he,hk⟩
    · exact Or.inl (mem_filter.mpr ⟨hw,he.symm.trans hj⟩)
    exact Or.inr ⟨he,hj.symm.trans hk⟩
  change A.card ≤ B.card + _
  split
  · apply le_trans _ (card_insert_le m B)
    apply card_le_card
    intro v hv
    exact mem_insert.mpr ((sub v hv).elim Or.inr fun a => Or.inl a.1)
  next ne =>
    rw [Nat.add_zero]
    exact card_le_card fun v hv => (sub v hv).resolve_right fun a => ne a.2

theorem bal_no_wins {u : α} (no : ∀ v ∈ W, ¬ G u v) (c : α → Color) (j : Color) :
    bal W G c u j = 0 := by
  have he : wins W G u = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v hv
    exact no _ (mem_filter.mp hv).1 (mem_filter.mp hv).2
  simp [bal,hits,deg,he]

theorem PairSetup.outside (P : PairSetup W G x y) {c d : α → Color} {u m : α} {p : ℕ}
    (hx : G u x) (hy : G u y) (old : ValidAt W G c u)
    (du : d u = c u) (dx : d x = cx p) (dy : d y = cy p)
    (move : ∀ v ∈ W, d v = c v ∨ (v = m ∧ d v = spare p))
    (hxy : cx p ≠ cy p) (hsx : spare p ≠ cx p) (hsy : spare p ≠ cy p) :
    ValidAt (insert y (insert x W)) G d u := by
  have hb := hits_move move G u (c u)
  unfold ValidAt at old
  rw [valid_iff,du,bal_ins P.ny,bal_ins P.nx,dx,dy]
  unfold bal
  by_cases hk : c u = spare p
  · simp [hk,hx,hy,point,hsx.symm,hsy.symm] at hb old ⊢
    omega
  rw [ite_eq_right hk] at hb
  by_cases ha : cx p = c u
  · have hbc : cy p ≠ c u := fun he => hxy (ha.trans he.symm)
    simp only [point,hx,hy,ite_true,ite_eq_left ha,ite_eq_right hbc]
    omega
  simp only [point,hx,hy,ite_true,ite_eq_right ha]
  split <;> omega

namespace Layout
variable (L : Layout W G x y h)

/-- Extend the old colors using the two new colors and at most one change
within the enumerated set. -/
def assign (c : α → Color) (p : ℕ) (u : α) : Color :=
  if u = y then cy p else if u = x then cx p
  else if L.idx u < width h ∧ L.idx u = changed p then spare p else c u

theorem assign_x (P : PairSetup W G x y) (c : α → Color) (p : ℕ) :
    L.assign c p x = cx p := by simp [assign,P.ne.symm]

theorem assign_y (c : α → Color) (p : ℕ) : L.assign c p y = cy p := by simp [assign]

theorem assign_local (P : PairSetup W G x y) {c : α → Color} {z : ℕ}
    (pc : ∀ i < width h, paint z i = c (L.v i)) (p i : ℕ) (hi : i < width h) :
    L.assign c p (L.v i) = after (paint z) p i := by
  simp [assign,P.avoidX (L.mem i hi),P.avoidY (L.mem i hi),L.idx_v i hi,
    hi,after,pc i hi]

theorem assign_ext (P : PairSetup W G x y) (c : α → Color) (p : ℕ)
    (u : α) (hu : u ∈ L.exterior) : L.assign c p u = c u := by
  obtain ⟨hm,hi⟩ := mem_filter.mp hu
  simp [assign,P.avoidX hm,P.avoidY hm,not_lt.mpr hi]

theorem assign_move (P : PairSetup W G x y) (c : α → Color) (p : ℕ)
    (u : α) (hu : u ∈ W) :
    L.assign c p u = c u ∨ (u = L.v (changed p) ∧ L.assign c p u = spare p) := by
  simp only [assign,ite_eq_right (P.avoidX hu),ite_eq_right (P.avoidY hu)]
  split
  next e =>
    right
    rw [← e.2,L.v_idx e.1]
    exact ⟨rfl,rfl⟩
  exact Or.inl rfl

theorem valid_x (P : PairSetup W G x y) {c : α → Color} {z p : ℕ}
    (pc : ∀ i < width h, paint z i = c (L.v i)) (row : 0 ≤ xBal h (paint z) p) :
    ValidAt (insert y (insert x W)) G (L.assign c p) x := by
  have rx : ∀ i < width h, G x (L.v i) ↔ (!beatX h i) = true := by
    intro i hi
    have hm := L.mem i hi
    rw [P.ht.pair x P.xin _ (P.prev hm) (P.avoidX hm).symm,L.typeX i hi]
    simp
  have no : ∀ v ∈ L.exterior, ¬ G x v := fun v hv =>
    (P.oppX (mem_filter.mp hv).1).mp (L.exterior_dominates P hv).1
  rw [valid_iff,L.assign_x P,bal_ins P.ny,bal_ins P.nx,L.assign_y,L.assign_x P,
    L.balance (cx p) rx (L.assign_local P pc p),bal_no_wins no]
  simpa [xBal,point,pt,P.xy,P.ht.loopless x P.xin] using row

theorem valid_y (P : PairSetup W G x y) {c : α → Color} {z p : ℕ}
    (pc : ∀ i < width h, paint z i = c (L.v i)) (row : 0 ≤ yBal h (paint z) p) :
    ValidAt (insert y (insert x W)) G (L.assign c p) y := by
  have ry : ∀ i < width h, G y (L.v i) ↔ (!beatY h i) = true := by
    intro i hi
    have hm := L.mem i hi
    rw [P.ht.pair y P.yin _ (P.prev hm) (P.avoidY hm).symm,L.typeY i hi]
    simp
  have no : ∀ v ∈ L.exterior, ¬ G y v := fun v hv =>
    (P.oppY (mem_filter.mp hv).1).mp (L.exterior_dominates P hv).2
  rw [valid_iff,L.assign_y,bal_ins P.ny,bal_ins P.nx,L.assign_y,L.assign_x P,
    L.balance (cy p) ry (L.assign_local P pc p),bal_no_wins no]
  simpa [yBal,point,pt,P.yx,P.ht.loopless y P.yin] using row

theorem valid_local (P : PairSetup W G x y) {a z p : ℕ} {c : α → Color}
    (arcs : ∀ i < width h, ∀ k < width h, G (L.v i) (L.v k) ↔ arc a i k = true)
    (pc : ∀ i < width h, paint z i = c (L.v i)) (i : ℕ) (hi : i < width h)
    (row : L.excess c i (after (paint z) p i) ≤ target h a (paint z) p i) :
    ValidAt (insert y (insert x W)) G (L.assign c p) (L.v i) := by
  have ext : ∀ j, bal L.exterior G (L.assign c p) (L.v i) j =
      bal L.exterior G c (L.v i) j := by
    intro j
    exact bal_congr (fun _ _ => Iff.rfl) (fun v hv _ => L.assign_ext P c p v hv)
  rw [valid_iff,L.assign_local P pc p i hi,bal_ins P.ny,bal_ins P.nx,L.assign_y,L.assign_x P,
    point_eq (L.typeY i hi),point_eq (L.typeX i hi),
    L.balance _ (arcs i hi) (L.assign_local P pc p),ext]
  simp only [excess,target,inside] at row
  omega

/-- Soundness of the lift on the two restored vertices, the local rows
and all exterior rows. -/
theorem lift (P : PairSetup W G x y) {a b z p : ℕ} {c : α → Color}
    (arcs : ∀ i < width h, ∀ k < width h, G (L.v i) (L.v k) ↔ arc a i k = true)
    (ok : Valid W (L.replacement b) c)
    (pc : ∀ i < width h, paint z i = c (L.v i))
    (proposal : safe h a (paint z) (L.excess c) p) :
    Valid (insert y (insert x W)) G (L.assign c p) := by
  obtain ⟨hxy,hsx,hsy,hx,hy,rows⟩ := proposal
  intro u hu
  rcases mem_insert.mp hu with rfl|hu
  · exact L.valid_y P pc hy
  rcases mem_insert.mp hu with rfl|hu
  · exact L.valid_x P pc hx
  by_cases hi : L.idx u < width h
  · have valid := L.valid_local P arcs pc _ hi (rows _ hi)
    rwa [L.v_idx hi] at valid
  have he : u ∈ L.exterior := mem_filter.mpr ⟨hu,le_of_not_gt hi⟩
  obtain ⟨hux,huy⟩ := L.exterior_dominates P he
  have old : ValidAt W G c u := by
    rw [valid_iff,← bal_congr (S := W) (fun v _ => L.replacement_exterior b he v)
      (c := c) (fun _ _ _ => rfl)]
    exact (valid_iff _ _ _ _).mp (ok u hu)
  exact P.outside hux huy old (L.assign_ext P c p u he) (L.assign_x P c p) (L.assign_y c p)
    (L.assign_move P c p) hxy hsx hsy

/-- Normalize a given coloring, apply its script and undo the permutation.
A changed successor, if any, takes the third color. -/
theorem lift_any (P : PairSetup W G x y) (hh : h ≤ 2) {a b : ℕ}
    (arcs : ∀ i < width h, ∀ k < width h, G (L.v i) (L.v k) ↔ arc a i k = true)
    (board : BoardOk h a b) (c : α → Color) (hc : Valid W (L.replacement b) c) :
    ∃ d : α → Color, Valid (insert y (insert x W)) G d ∧ d x ≠ d y ∧
      let D := W.filter fun u => d u ≠ c u
      D.card ≤ 1 ∧ D ⊆ wins W G x ∪ wins W G y ∧
        ∀ u ∈ D, d u ≠ d x ∧ d u ≠ d y := by
  obtain ⟨f,hf,z,hz,pc⟩ := pack_colors hh L.v hc
  obtain ⟨ps,ok⟩ := board.2 z hz
  obtain ⟨p,proposal⟩ := scripts_sound ok (L.excess_pair _) (L.excess_old hf pc)
  let g := L.assign (f ∘ c) p
  let d := f.symm ∘ g
  have dx : g x = cx p := L.assign_x P _ _
  have dy : g y = cy p := L.assign_y _ _
  have diff (u v : α) (ne : g u ≠ g v) : d u ≠ d v := fun e => ne (f.symm.injective e)
  refine ⟨d,valid_permute (L.lift P arcs hf pc proposal) f.symm,
    diff x y (by rw [dx,dy]; exact proposal.1),?_⟩
  intro D
  have moved : ∀ u ∈ D, u = L.v (changed p) ∧
      u ∈ wins W G x ∪ wins W G y ∧ g u = spare p := by
    intro u hu
    obtain ⟨hw,ne⟩ := mem_filter.mp hu
    have changedColor : g u ≠ (f ∘ c) u := by
      intro e
      apply ne
      change f.symm (g u) = c u
      rw [e,Function.comp_apply,f.symm_apply_apply]
    obtain ⟨eq,sp⟩ := (L.assign_move P (f ∘ c) p u hw).resolve_left changedColor
    refine ⟨eq,L.successor P hw ?_,sp⟩
    by_contra outside
    exact changedColor (L.assign_ext P _ p u (mem_filter.mpr ⟨hw,le_of_not_gt outside⟩))
  refine ⟨card_le_one.mpr (fun u hu v hv => (moved u hu).1.trans (moved v hv).1.symm),
    fun u hu => (moved u hu).2.1,?_⟩
  intro u hu
  have sp := (moved u hu).2.2
  exact ⟨diff u x (by rw [sp,dx]; exact proposal.2.1),
         diff u y (by rw [sp,dy]; exact proposal.2.2.1)⟩

end Layout
end MajorityTournament.Reduction
