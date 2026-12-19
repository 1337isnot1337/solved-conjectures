module

public import Conjectures.MajorityTournament.ReductionPartition
public import Mathlib.Data.Finset.Prod

/-!
# The smaller tournament and exterior balances

Only arcs within the enumerated set change in the smaller tournament.
Splitting the original balance at the end of this enumeration identifies
the exterior excesses to which the local certificate applies.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament.Reduction
open Finset
open scoped Classical
variable {α : Type*} {W : Finset α} {G : α → α → Prop} {x y : α} {h : ℕ}

theorem point_eq {p : Prop} {b : Bool} (hp : p ↔ b = true) (i j : Color) :
    point p i j = pt b i j := by simp [point,pt,hp]

namespace Layout
variable (L : Layout W G x y h)

/-- A vertex outside the enumerated local set has index equal to its width. -/
def idx (u : α) : ℕ :=
  if e : ∃ i < width h, L.v i = u then e.choose else width h

theorem idx_v (i : ℕ) (hi : i < width h) : L.idx (L.v i) = i := by
  have ex : ∃ k < width h, L.v k = L.v i := ⟨i,hi,rfl⟩
  rw [idx,dite_eq_left ex]
  exact L.inj _ ex.choose_spec.1 _ hi ex.choose_spec.2

theorem v_idx {u : α} (hu : L.idx u < width h) : L.v (L.idx u) = u := by
  unfold idx at *
  split at hu
  next e => rw [dite_eq_left e]; exact e.choose_spec.2
  next => omega

/-- At step n, delete the first n local vertices from W. -/
def remaining (n : ℕ) : Finset α := W.filter fun u => n ≤ L.idx u

def exterior : Finset α := L.remaining (width h)

theorem remaining_step {n : ℕ} (hn : n < width h) :
    L.v n ∉ L.remaining (n+1) ∧ L.remaining n = insert (L.v n) (L.remaining (n+1)) := by
  constructor
  · simp [remaining,L.idx_v n hn]
  ext u
  simp only [remaining,mem_filter,mem_insert]
  constructor
  · rintro ⟨hu,hi⟩
    by_cases e : L.idx u = n
    · left
      rw [← e]
      exact (L.v_idx (by omega : L.idx u < width h)).symm
    exact Or.inr ⟨hu,by omega⟩
  rintro (rfl | ⟨hu,hi⟩)
  · exact ⟨L.mem n hn,(L.idx_v n hn).ge⟩
  exact ⟨hu,by omega⟩

theorem balance {H : α → α → Prop} {u : α} {c : α → Color}
    {r : ℕ → Bool} {d : ℕ → Color} (j : Color)
    (row : ∀ i < width h, H u (L.v i) ↔ r i = true)
    (col : ∀ i < width h, c (L.v i) = d i) :
    bal W H c u j = total (fun i => pt (r i) (d i) j) (width h) +
      bal L.exterior H c u j := by
  suffices step : ∀ n ≤ width h,
      bal W H c u j = total (fun i => pt (r i) (d i) j) n + bal (L.remaining n) H c u j from
    step (width h) le_rfl
  intro n hn
  induction n with
  | zero => simp [remaining,total]
  | succ n ih =>
    obtain ⟨hne,he⟩ := L.remaining_step hn
    have ih' := ih (Nat.le_of_succ_le hn)
    rw [he,bal_ins hne,col n hn,point_eq (row n hn)] at ih'
    rw [total]
    omega

theorem exterior_dominates (P : PairSetup W G x y) {u : α} (hu : u ∈ L.exterior) :
    G u x ∧ G u y := by
  obtain ⟨hu,hi⟩ := mem_filter.mp hu
  have no : ¬ (G x u ∨ G y u) := by
    intro hg
    obtain ⟨i,hi',rfl⟩ := L.covers u hu hg
    rw [L.idx_v i hi'] at hi
    omega
  exact ⟨(P.oppX hu).mpr fun hx => no (Or.inl hx),(P.oppY hu).mpr fun hy => no (Or.inr hy)⟩

/-- The reversal pattern affects only arcs with both endpoints local. -/
def replacement (b : ℕ) (u v : α) : Prop :=
  if L.idx u < width h ∧ L.idx v < width h then arc b (L.idx u) (L.idx v) = true
  else G u v

theorem replacement_local (b : ℕ) (i : ℕ) (hi : i < width h) (k : ℕ) (hk : k < width h) :
    L.replacement b (L.v i) (L.v k) ↔ arc b i k = true := by
  simp [replacement,L.idx_v i hi,L.idx_v k hk,hi,hk]

theorem replacement_exterior (b : ℕ) {u : α} (hu : u ∈ L.exterior) (v : α) :
    L.replacement b u v ↔ G u v := by
  have hi : width h ≤ L.idx u := (mem_filter.mp hu).2
  simp [replacement,not_lt.mpr hi]

theorem replacement_tournament (hw : Tournament W G) (b : ℕ) :
    Tournament W (L.replacement b) := by
  constructor
  · intro u hu
    unfold replacement
    split
    · simp [arc_self]
    exact hw.loopless u hu
  intro u hu v hv ne
  by_cases hboth : L.idx u < width h ∧ L.idx v < width h
  · have hn : L.idx u ≠ L.idx v := by
      intro e
      apply ne
      exact (L.v_idx hboth.1).symm.trans ((congrArg L.v e).trans (L.v_idx hboth.2))
    rw [replacement, replacement, ite_eq_left hboth, ite_eq_left (And.symm hboth)]
    exact arc_opp _ hn
  have alt : ¬ (L.idx v < width h ∧ L.idx u < width h) := fun g => hboth g.symm
  simpa only [replacement,ite_eq_right hboth,ite_eq_right alt] using hw.pair u hu v hv ne

/-- A local index always represents a successor of at least one member
of the pair. -/
theorem successor (P : PairSetup W G x y) {u : α} (hu : u ∈ W) (hi : L.idx u < width h) :
    u ∈ wins W G x ∪ wins W G y := by
  have hx := L.typeX _ hi
  have hy := L.typeY _ hi
  rw [L.v_idx hi,beatX,decide_eq_true_eq,P.oppX hu] at hx
  rw [L.v_idx hi,beatY,decide_eq_true_eq,P.oppY hu] at hy
  by_cases g : G x u
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hu,g⟩))
  have gy : G y u := by
    by_contra n
    exact (not_lt.mpr (hy.mp n).1) (hx.mp g)
  exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hu,gy⟩))

/-- Each original arc removed in W comes from the certificate's list
of changed local arcs, with both endpoints among the successors. -/
theorem reversals (P : PairSetup W G x y) {a b : ℕ}
    (arcs : ∀ i < width h, ∀ k < width h, G (L.v i) (L.v k) ↔ arc a i k = true)
    (few : (lost a b (width h)).length ≤ 3) :
    let S := wins W G x ∪ wins W G y
    let R := (W ×ˢ W).filter fun e => G e.1 e.2 ∧ ¬ L.replacement b e.1 e.2
    R.card ≤ 3 ∧ R ⊆ S ×ˢ S := by
  intro S R
  have local_ends : ∀ e ∈ R, L.idx e.1 < width h ∧ L.idx e.2 < width h := by
    intro e he
    obtain ⟨_,old,new⟩ := mem_filter.mp he
    by_contra no
    exact new (by rwa [replacement,ite_eq_right no])
  constructor
  · let f := fun q : ℕ × ℕ => (L.v q.1,L.v q.2)
    have sub : R ⊆ (lost a b (width h)).toFinset.image f := by
      intro e he
      obtain ⟨hi,hj⟩ := local_ends e he
      obtain ⟨_,old,new⟩ := mem_filter.mp he
      rw [replacement,ite_eq_left (And.intro hi hj)] at new
      refine mem_image.mpr ⟨(L.idx e.1,L.idx e.2),List.mem_toFinset.mpr ?_,?_⟩
      · apply mem_lost hi hj _ new
        rw [← arcs _ hi _ hj,L.v_idx hi,L.v_idx hj]
        exact old
      simp only [f,L.v_idx hi,L.v_idx hj]
    exact (card_le_card sub).trans (card_image_le.trans
      ((List.toFinset_card_le _).trans few))
  intro e he
  obtain ⟨hi,hj⟩ := local_ends e he
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp he).1
  exact mem_product.mpr ⟨L.successor P hu hi,L.successor P hv hj⟩

/-- Twice the matching wins in the exterior minus the exterior degree. -/
def excess (c : α → Color) (i : ℕ) (j : Color) : ℤ :=
  -bal L.exterior G c (L.v i) j

theorem excess_pair (c : α → Color) (i : ℕ) (_ : i < width h)
    (j k : Color) (ne : j ≠ k) : L.excess c i j + L.excess c i k ≤ 0 := by
  have hk := hits_pair L.exterior G c (L.v i) ne
  unfold excess bal
  omega

theorem excess_old {b z : ℕ} {c : α → Color} (ok : Valid W (L.replacement b) c)
    (pc : ∀ i < width h, paint z i = c (L.v i)) (i : ℕ) (hi : i < width h) :
    L.excess c i (paint z i) ≤ inside b (paint z) (width h) i (paint z i) := by
  have valid := (valid_iff _ _ _ _).mp (ok _ (L.mem i hi))
  have ext : bal L.exterior (L.replacement b) c (L.v i) (paint z i) =
      bal L.exterior G c (L.v i) (paint z i) := by
    apply bal_congr
    · intro u hu
      have hn : width h ≤ L.idx u := (mem_filter.mp hu).2
      simp [replacement,not_lt.mpr hn]
    · exact fun _ _ _ => rfl
  rw [← pc i hi,L.balance (paint z i) (L.replacement_local b i hi)
    (fun k hk => (pc k hk).symm),ext] at valid
  unfold excess inside
  omega

end Layout
end MajorityTournament.Reduction
