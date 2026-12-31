import WildDensityPlant
import WildDensitySlots
import Mathlib.Data.Finset.Sum

/-! # First exit from layouts allowing an immediate win -/

noncomputable section
namespace WildExchange.Double.Density
open Finset WildFour
open scoped Classical

variable {V C : Type*} [Fintype C] (F : Factorization V C)

def rest (H : Finset Block) (p : Port × Port) :=
  (insert (left p.1) (available H p.1)).erase p.2

/-- At the first step store y,u. At the second store y,v and u. -/
def receipt (w : Entry V) :=
  let H := zone w.2
  let E := locked F w.1 \ H
  (bridge H E).disjSum (band (active F w.1 H E) (rest H))

def read (w : Entry V) : ((Port × Port) ⊕ (Port × Port) × Port) → Entry V × Port × Port
  | .inl (y,u) => ((change w.1 (first y u),w.2),y,u)
  | .inr ((y,v),u) => ((change (change w.1 (last y v)) (first y u),w.2),y,u)

variable {F} {Q : Layout V} {g : Guard}

omit [Fintype C] in
theorem receipt_size (m : g ∈ marks F Q) (hi : number F Q ≤ 4)
    {P : Layout V} {j : ℕ} (cap : limit F P j) (root : Q none = P none) :
    (receipt F (Q,g)).card ≤ b (number F Q) + 24*bound j (number F Q) := by
  let H := zone g
  let E := locked F Q \ H
  have lim := reverse_bridge m hi
  have count (p) (h : p ∈ active F Q H E) : (rest H p).card = 24 := by
    obtain ⟨y,v⟩ := p
    obtain ⟨a,u,n,_⟩ := bridge_iff.mp (mem_filter.mp (mem_filter.mp h).1).1
    have off : left y ∉ available H y := fun h => (available_iff.mp h).2 rfl
    have on : v ∈ insert (left y) (available H y) :=
      mem_insert_of_mem (available_iff.mpr ⟨u,n⟩)
    exact (card_erase_of_mem on).trans (by
      rw [card_insert_of_notMem off,room_count (marked m).1 a])
  have eq : (band (active F Q H E) (rest H)).card = (active F Q H E).card * 24 := by
    rw [size,sum_congr rfl count,sum_const,Nat.nsmul_eq_mul]
  rw [receipt,card_disjSum]
  exact Nat.add_le_add lim (eq.trans_le (by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (active_cost m hi cap root)))

variable [Fintype V] {P : Layout V}

theorem transfer (w : Entry V) (h : w ∈ band (near F P) (marks F))
    (d : Port × Port) (p : d ∈ plans F w) :
    ∃ a ∈ band (distant F P) (marks F), ∃ r ∈ receipt F a, read a r = (w,d) := by
  obtain ⟨Q,g⟩ := w
  obtain ⟨q,m⟩ := member.mp h
  obtain ⟨root,yes⟩ := (at_near _).mp q
  obtain ⟨y,u⟩ := d
  let H := zone g
  obtain ⟨w,z⟩ := member.mp p
  have a : y.1 ∉ H := mem_compl.mp ((at_port _ _).mp w)
  let v := other F Q y u
  obtain ⟨d,e,n,k⟩ := partners F Q H y u z
  have b1 : u.1 ∉ H ∧ (u = left y ∨ y.1 ≠ u.1) := by
    rcases mem_insert.mp d with w|w
    · exact ⟨by rw [w]; exact a,.inl w⟩
    exact ⟨(available_iff.mp w).1,.inr (available_iff.mp w).2⟩
  have b2 : v.1 ∉ H ∧ (v = right y ∨ y.1 ≠ v.1) := by
    rcases mem_insert.mp e with w|w
    · exact ⟨by unfold v; rw [w]; exact a,.inl w⟩
    exact ⟨(available_iff.mp w).1,.inr (available_iff.mp w).2⟩
  let U := change Q (first y u)
  let R := change U (last y v)
  have o : outside H (first y u) := ⟨a,b1.1⟩
  have o' : outside H (last y v) := ⟨a,b2.1⟩
  have m1 : g ∈ marks F U := stay m o
  by_cases done : immediate F U
  · have m2 : g ∈ marks F R := stay m1 o'
    have hit : frozen F R y (hue F Q y) := plant F Q b1.2 b2.2 n k
    have no : ¬immediate F R := blocked F R H (guard m2) a hit
    have d2 : y.1 ≠ v.1 := b2.2.resolve_left fun eq => no (by
      have r : R = U := by simp [R,last,eq,change]
      rw [r]; exact done)
    have atTwo := transition F P U H ((change_root _ _).trans root) (guard m1) o' d2 done no
    refine ⟨(R,g),member.mpr ⟨tag_two atTwo m2,m2⟩,.inr ((y,v),u),?_,?_⟩
    · apply inr_mem_disjSum.mpr
      exact member.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨bridge_iff.mpr
        ⟨a,b2.1,d2,struck m1 done (last y v)⟩,mem_sdiff.mpr ⟨pins _ _ hit,a⟩⟩,slot _ _ hit⟩,
          mem_erase.mpr ⟨n,d⟩⟩
    · change ((change (change R (last y v)) (first y u),g),y,u) = _
      rw [show change R (last y v) = U from undo _ _,show change U (first y u) = Q from undo _ _]
  · have d1 : y.1 ≠ u.1 := b1.2.resolve_left fun eq => done (by
      have r : U = Q := by simp [U,first,eq,change]
      rw [r]; exact yes)
    have atTwo := transition F P Q H root (guard m) o d1 yes done
    refine ⟨(U,g),member.mpr ⟨tag_two atTwo m1,m1⟩,.inl (y,u),?_,?_⟩
    · apply inl_mem_disjSum.mpr
      exact bridge_iff.mpr ⟨a,b1.1,d1,struck m yes (first y u)⟩
    · change ((change U (first y u),g),y,u) = _
      rw [show change U (first y u) = Q from undo _ _]

theorem second_bound (F : Factorization V C) (P : Layout V) {j : ℕ}
    (cap : limit F P j) :
    486 * (band (near F P) (marks F)).card ≤
      ∑ Q ∈ distant F P, (marks F Q).card * (b (number F Q) + 24*bound j (number F Q)) := by
  let L := band (near F P) (marks F)
  let R := band (distant F P) (marks F)
  have low : 486 * L.card ≤ ∑ x ∈ L, (plans F x).card := by
    rw [Nat.mul_comm,← Nat.nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    rintro ⟨Q,g⟩ h
    exact plans_count F Q (member.mp h).2
  refine low.trans ((flow L R (plans F) (receipt F) read transfer).trans ?_)
  rw [← band_sum (distant F P) (marks F) (fun Q => b (number F Q) + 24*bound j (number F Q))]
  apply sum_le_sum
  rintro ⟨Q,g⟩ h
  obtain ⟨hQ,m⟩ := member.mp h
  exact receipt_size m (four ((at_two _).mp hQ).1) cap ((at_two _).mp hQ).1.1

end WildExchange.Double.Density
