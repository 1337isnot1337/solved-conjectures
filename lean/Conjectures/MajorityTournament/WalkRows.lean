module

public import Conjectures.MajorityTournament.WalkIntervals

/-!
# The two walks of a tournament row

Use the actual three edge directions in every visited triple. At the end
the walks cover the first 28 triples except the row's own triple, which
has no prize. Their counts are bounded by the full row counts.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament.Charge
open Finset
open scoped Classical
variable {m x : ℕ} {G : ℕ → ℕ → Prop} {W : ℕ → ℕ → ℕ} {T : ℕ → ℕ → ℕ → ℕ}

namespace WalkRow

def points (G : ℕ → ℕ → Prop) (x i : ℕ) :=
  2 * other G x i 2 + 5 * other G x i 3

def value (W : ℕ → ℕ → ℕ) (G : ℕ → ℕ → Prop) (x i : ℕ) :=
  (read G x i).price W x i

theorem read_q {i : ℕ} (h : i ≠ x/3) :
    points G x i = (read G x i).q := by
  simp only [points,other,Pattern.q,read_k]
  split_ifs <;> omega

theorem build (ho : Ordered (3*m) G) (hm : 28 ≤ m) (hx : x < 3*m)
    (W : ℕ → ℕ → ℕ) (left : Bool) {t : ℕ} (ht : t ≤ steps x left) :
    Walk W x (internal G x) (isTie G x) left t (collected G x left t)
      (∑ i ∈ visited x left t, points G x i)
      (∑ i ∈ visited x left t, value W G x i) := by
  induction t with
  | zero => simpa [collected,visited] using
      (Walk.start (W := W) (x := x) (c := internal G x) (tie := isTie G x) (left := left))
  | succ t ih =>
    have h : t < steps x left := ht
    have hn : block x left t ≠ x/3 := by
      cases left <;> simp [block,steps] at * <;> omega
    unfold collected
    rw [sum_step h,sum_step h,sum_step h,read_q hn]
    apply Walk.step _ (ih h.le)
    cases left
    · exact want_right ho hm hx h
    exact want_left ho hx h

theorem partition (hx : x < 84) (f : ℕ → ℕ) :
    (∑ i ∈ visited x true (steps x true), f i) +
    (∑ i ∈ visited x false (steps x false), f i) + f (x/3) =
      ∑ i ∈ range 28, f i := by
  let L := visited x true (steps x true)
  let R := visited x false (steps x false)
  have hd : Disjoint L R := by
    rw [disjoint_left]
    intro i hi hi'
    simp [L,R,visited,steps] at hi hi'
    omega
  have hn : x/3 ∉ L ∪ R := by simp [L,R,visited,steps]
  have he : insert (x/3) (L ∪ R) = range 28 := by
    ext i
    simp [L,R,visited,steps]
    omega
  rw [← sum_union hd,← he,sum_insert hn,Nat.add_comm]

theorem wins_bound (hm : 28 ≤ m) (hx : x < 84) :
    collected G x true (steps x true) + collected G x false (steps x false) ≤
      deg (range (3*m)) G x - internal G x := by
  have h := partition hx (fun i => (read G x i).k)
  have hv : ∑ i ∈ range 28, (read G x i).k = deg (range (3*28)) G x := by
    rw [slot_size_sum,Fin.sum_univ_eq_sum_range (fun i => (slots G x i).card)]
    simp_rw [read_k]
  rw [hv,read_k] at h
  have hle : deg (range (3*28)) G x ≤ deg (range (3*m)) G x :=
    card_le_card (filter_subset_filter _ (range_mono (Nat.mul_le_mul_left 3 hm)))
  unfold collected internal
  omega

theorem points_bound (hm : 28 ≤ m) (hx : x < 84) :
    (∑ i ∈ visited x true (steps x true), points G x i) +
    (∑ i ∈ visited x false (steps x false), points G x i) ≤
      2*freq m G x 2 + 5*freq m G x 3 := by
  have h := partition hx (points G x)
  have hv : ∑ i ∈ range 28, points G x i = 2*freq 28 G x 2 + 5*freq 28 G x 3 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [points,freq,sum_add_distrib,mul_sum]
  rw [hv] at h
  have h₂ := Tail.freq_mono G x 2 hm
  have h₃ := Tail.freq_mono G x 3 hm
  omega

theorem value_sum (W : ℕ → ℕ → ℕ) (G : ℕ → ℕ → Prop) (x : ℕ) :
    (∑ i ∈ range 28, value W G x i) = prize W G x := by
  unfold prize
  rw [show 84 = 3*28 by rfl,sum_triples,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_three]
  simp only [value,read,Pattern.price,bit,ite_mul,one_mul,zero_mul]
  rfl

theorem prize_eq (hw : WeightsOK W T) (hx : x < 84) :
    (∑ i ∈ visited x true (steps x true), value W G x i) +
    (∑ i ∈ visited x false (steps x false), value W G x i) = prize W G x := by
  have hz : value W G x (x/3) = 0 := by
    unfold value Pattern.price
    rw [hw.within _ hx _ (by omega) (by omega),hw.within _ hx _ (by omega) (by omega),
      hw.within _ hx _ (by omega) (by omega)]
    simp
  have h := partition hx (value W G x)
  rwa [hz,Nat.add_zero,value_sum] at h

end WalkRow

open WalkRow in
theorem exists_walks (ho : Ordered (3*m) G) (hm : 160 ≤ m) (hw : WeightsOK W T)
    (hx : x < 84) :
    let c := internal G x
    let t := isTie G x
    ∃ gl ql vl gr qr vr,
      Walk W x c t true (steps x true) gl ql vl ∧
      Walk W x c t false (steps x false) gr qr vr ∧
      gl+gr ≤ deg (range (3*m)) G x - c ∧
      ql+qr ≤ 2*freq m G x 2+5*freq m G x 3 ∧ vl+vr = prize W G x := by
  have hn : 28 ≤ m := by omega
  have h : x < 3*m := by omega
  exact ⟨_,_,_,_,_,_,build ho hn h W true le_rfl,build ho hn h W false le_rfl,
    wins_bound hn hx,points_bound hn hx,prize_eq hw hx⟩

end MajorityTournament.Charge
