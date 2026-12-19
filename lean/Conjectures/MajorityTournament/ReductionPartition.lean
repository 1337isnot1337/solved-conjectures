module

public import Conjectures.MajorityTournament.ReductionLayout

/-!
# Partition around a pair of vertices of outdegree three

Write the original tournament as W with x and y inserted, where x beats y.
Concatenate three directed paths to give the ordered local set used by the
finite certificate.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament.Reduction
open Finset
open scoped Classical
variable {α : Type*} {W : Finset α} {G : α → α → Prop} {x y : α}

structure PairSetup (W : Finset α) (G : α → α → Prop) (x y : α) : Prop where
  ht : Tournament (insert y (insert x W)) G
  nx : x ∉ W
  ny : y ∉ insert x W
  xy : G x y

namespace PairSetup

theorem xin (_ : PairSetup W G x y) : x ∈ insert y (insert x W) :=
  mem_insert_of_mem (mem_insert_self _ _)

theorem yin (_ : PairSetup W G x y) : y ∈ insert y (insert x W) := mem_insert_self _ _

theorem prev (_ : PairSetup W G x y) {u : α} (hu : u ∈ W) : u ∈ insert y (insert x W) :=
  mem_insert_of_mem (mem_insert_of_mem hu)

variable (P : PairSetup W G x y)
include P

theorem ne : y ≠ x := fun e => P.ny (mem_insert.mpr (Or.inl e))
theorem yx : ¬ G y x := (P.ht.pair _ P.xin _ P.yin P.ne.symm).mp P.xy

theorem avoidX {u : α} (hu : u ∈ W) : u ≠ x := fun e => P.nx (e ▸ hu)
theorem avoidY {u : α} (hu : u ∈ W) : u ≠ y :=
  fun e => P.ny (mem_insert_of_mem (e ▸ hu))

theorem oppX {u : α} (hu : u ∈ W) : G u x ↔ ¬ G x u :=
  P.ht.pair _ (P.prev hu) _ P.xin (P.avoidX hu)

theorem oppY {u : α} (hu : u ∈ W) : G u y ↔ ¬ G y u :=
  P.ht.pair _ (P.prev hu) _ P.yin (P.avoidY hu)

theorem rest : Tournament W G :=
  ⟨fun _ hu => P.ht.loopless _ (P.prev hu),
    fun _ hu _ hv => P.ht.pair _ (P.prev hu) _ (P.prev hv)⟩

theorem degrees (dx : deg (insert y (insert x W)) G x = 3)
    (dy : deg (insert y (insert x W)) G y = 3) :
    deg W G x = 2 ∧ deg W G y = 3 := by
  rw [deg_ins P.ny,deg_ins P.nx] at dx dy
  simp [P.xy,P.yx,P.ht.loopless x P.xin,P.ht.loopless y P.yin] at dx dy
  omega

/-- Enumerate the three disjoint blocks with their path orders. -/
theorem arrange {X Y : Finset α} {h : ℕ} (hh : h ≤ 2)
    (ex : X = wins W G x) (ey : Y = wins W G y)
    (ca : (Y \ X).card = 3-h) (cb : (X \ Y).card = 2-h) (cc : (X ∩ Y).card = h)
    (a : Block (Y \ X) G) (b : Block (X \ Y) G) (c : Block (X ∩ Y) G) :
    Nonempty (Layout W G x y h) := by
  let v := fun i : ℕ =>
    if i < 3-h then a.entry i
    else if i < 5-2*h then b.entry (i-(3-h))
    else c.entry (i-(5-2*h))
  have va (i : ℕ) (hi : i < 3-h) : v i = a.entry i := by simp [v,hi]
  have vb (i : ℕ) (lo : 3-h ≤ i) (hi : i < 5-2*h) :
      v i = b.entry (i-(3-h)) := by simp [v,hi,not_lt.mpr lo]
  have vc (i : ℕ) (lo : 5-2*h ≤ i) : v i = c.entry (i-(5-2*h)) := by
    simp [v,show ¬ i < 3-h by omega,not_lt.mpr lo]
  have mx : ∀ u, u ∈ X ↔ u ∈ W ∧ G x u := by simp [ex,wins]
  have my : ∀ u, u ∈ Y ↔ u ∈ W ∧ G y u := by simp [ey,wins]
  have parts : ∀ i < width h, v i ∈ W ∧ (v i ∉ X ↔ i < 3-h) ∧
      (v i ∉ Y ↔ 3-h ≤ i ∧ i < 5-2*h) := by
    intro i hi
    unfold width at hi
    by_cases ia : i < 3-h
    · rw [va i ia]
      obtain ⟨hy,hx⟩ := mem_sdiff.mp (a.mem i (by omega))
      exact ⟨((my _).mp hy).1,iff_of_true hx ia,iff_of_false (not_not.mpr hy) (by omega)⟩
    by_cases ib : i < 5-2*h
    · rw [vb i (by omega) ib]
      obtain ⟨hx,hy⟩ := mem_sdiff.mp (b.mem (i-(3-h)) (by omega))
      exact ⟨((mx _).mp hx).1,iff_of_false (not_not.mpr hx) ia,iff_of_true hy (by omega)⟩
    rw [vc i (by omega)]
    obtain ⟨hx,hy⟩ := mem_inter.mp (c.mem (i-(5-2*h)) (by omega))
    exact ⟨((mx _).mp hx).1,iff_of_false (not_not.mpr hx) ia,iff_of_false (not_not.mpr hy) (by omega)⟩
  refine ⟨⟨v,fun i hi => (parts i hi).1,?_,?_,?_,?_,?_⟩⟩
  · intro i hi j hj eq
    have pi := (parts i hi).2
    have pj := (parts j hj).2
    rw [eq] at pi
    have ha := pi.1.symm.trans pj.1
    have hb := pi.2.symm.trans pj.2
    unfold width at hi hj
    by_cases ia : i < 3-h
    · rw [va i ia,va j (ha.mp ia)] at eq
      exact a.inj _ (by omega) _ (by omega) eq
    by_cases ib : i < 5-2*h
    · rw [vb i (by omega) ib,vb j (by omega) (by omega)] at eq
      have := b.inj _ (by omega) _ (by omega) eq
      omega
    rw [vc i (by omega),vc j (by omega)] at eq
    have := c.inj _ (by omega) _ (by omega) eq
    omega
  · intro i hi
    have hiw := (parts i hi).1
    rw [P.oppX hiw,beatX,decide_eq_true_eq,← (parts i hi).2.1]
    simp [mx,hiw]
  · intro i hi
    have hiw := (parts i hi).1
    rw [P.oppY hiw,beatY,decide_eq_true_eq,← (parts i hi).2.2]
    simp [my,hiw]
  · intro u hu hg
    have hxy : u ∈ X ∨ u ∈ Y := by simpa [mx,my,hu] using hg
    by_cases hx : u ∈ X
    · by_cases hy : u ∈ Y
      · obtain ⟨i,hi,e⟩ := c.covers (mem_inter.mpr ⟨hx,hy⟩)
        refine ⟨5-2*h+i,by unfold width; omega,?_⟩
        rw [vc _ (by omega),Nat.add_sub_cancel_left,e]
      obtain ⟨i,hi,e⟩ := b.covers (mem_sdiff.mpr ⟨hx,hy⟩)
      refine ⟨3-h+i,by unfold width; omega,?_⟩
      rw [vb _ (by omega) (by omega),Nat.add_sub_cancel_left,e]
    obtain ⟨i,hi,e⟩ := a.covers (mem_sdiff.mpr ⟨hxy.resolve_left hx,hx⟩)
    refine ⟨i,by unfold width; omega,?_⟩
    rw [va i (by omega),e]
  constructor
  · intro e
    rw [va 0 (by omega),va 1 (by omega),va 2 (by omega),vb 3 (by omega) (by omega),
        vb 4 (by omega) (by omega),e]
    exact ⟨a.path 0 (by omega),a.path 1 (by omega),b.path 0 (by omega)⟩
  constructor
  · intro e
    rw [va 0 (by omega),va 1 (by omega)]
    exact a.path 0 (by omega)
  intro e
  rw [vc 1 (by omega),vc 2 (by omega),e]
  exact c.path 0 (by omega)

theorem layout (dx : deg (insert y (insert x W)) G x = 3)
    (dy : deg (insert y (insert x W)) G y = 3) :
    ∃ h : ℕ, h ≤ 2 ∧ Nonempty (Layout W G x y h) := by
  let X := wins W G x
  let Y := wins W G y
  let h := (X ∩ Y).card
  obtain ⟨hx,hy⟩ := P.degrees dx dy
  change X.card = 2 at hx
  change Y.card = 3 at hy
  have hh : h ≤ 2 := le_trans (card_le_card inter_subset_left) hx.le
  have ca : (Y \ X).card = 3-h := by rw [card_sdiff,hy]
  have cb : (X \ Y).card = 2-h := by rw [card_sdiff,hx,inter_comm]
  have sx : X ⊆ W := filter_subset _ _
  have sy : Y ⊆ W := filter_subset _ _
  obtain ⟨a⟩ := small_block P.rest (Subset.trans (sdiff_subset (t := X)) sy) (by omega) x
  obtain ⟨b⟩ := small_block P.rest (Subset.trans (sdiff_subset (t := Y)) sx) (by omega) x
  obtain ⟨c⟩ := small_block P.rest
    (show X ∩ Y ⊆ W from Subset.trans inter_subset_left sx) (by omega) x
  exact ⟨h,hh,P.arrange hh rfl rfl ca cb rfl a b c⟩

end PairSetup
end MajorityTournament.Reduction
