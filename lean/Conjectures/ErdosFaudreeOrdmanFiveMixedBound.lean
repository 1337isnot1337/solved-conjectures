import Conjectures.ErdosFaudreeOrdmanFiveMixedSmall
import Conjectures.ErdosFaudreeOrdmanFiveMixedLarge
import Conjectures.ErdosFaudreeOrdmanFivePair

/-! The mixed-neighbor inequality from (7) and (8). The high charge U
and slack V obey U times the positive gap at most R times V. This
form of the ratio bound avoids division when a charge vanishes. -/

namespace ErdosFaudreeOrdmanRectangle.Five.Mixed
open Lift
noncomputable section

private theorem high_cost {t : Kind} {q h k : ℝ} (hq : 501/1000 < q)
    (hp : 0 < t.high q) (hm : minimum q ≤ h) (hk : minimum q ≤ k)
    (hs : 4*q-1 ≤ h+k) (hg : 0 < gap t q h) :
    let U := t.cost q h k
    U ≤ 2*q ∧ U * gap t q h ≤ t.high q * (k-U) := by
  let H := min h (2*q)
  let K := min k (2*q)
  have hh : 2*q-1 ≤ h := (le_max_left _ _).trans hm
  have kk : 2*q-1 ≤ k := (le_max_left _ _).trans hk
  have ha : 0 < H := lt_min (by linarith) (by linarith)
  have hb : 0 < K := lt_min (by linarith) (by linarith)
  have small : product q h ≤ H*K := by
    unfold product
    apply mul_le_mul_of_nonneg_left _ ha.le
    exact max_le (le_min hk (max_le (by linarith) (by linarith)))
      (le_min (by linarith) (by linarith))
  let U := t.cost q h k
  have eq : U = t.high q * Real.sqrt (K/H) := by
    rw [show U = t.cost q h k from rfl,Kind.cost,ite_eq_right hq.not_ge,
      Kind.demand,ite_eq_right hq.not_ge]
  have hu : 0 ≤ U := eq.symm ▸ mul_nonneg hp.le (Real.sqrt_nonneg _)
  have ev : U * Real.sqrt (H*K) = t.high q * K := by
    rw [eq,mul_assoc,← Real.sqrt_mul (by positivity : 0 ≤ K/H),
      show K/H*(H*K) = K^2 by field_simp,Real.sqrt_sq hb.le]
  have upper := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt small) hu
  rw [ev] at upper
  have hu' : U ≤ K := by
    apply le_of_mul_le_mul_left _ hp
    unfold gap at hg
    linarith only [upper,mul_nonneg hu hg.le]
  refine ⟨hu'.trans (min_le_right _ _),?_⟩
  unfold gap
  change U * _ ≤ t.high q * (k-U)
  linarith only [upper,mul_le_mul_of_nonneg_left (show K ≤ k from min_le_left _ _) hp.le]

private theorem convert_budget {U V G R T d A : ℝ}
    (hg : 0 < G) (hv : 0 ≤ V) (ht : 0 ≤ T)
    (cost : U * G ≤ R * V) (est : R * T ≤ d^2 * G * A) :
    U * T ≤ d^2 * V * A := by
  apply le_of_mul_le_mul_left _ hg
  linarith only [mul_le_mul_of_nonneg_right cost ht,mul_le_mul_of_nonneg_left est hv]

theorem bound {Y : Face → Face → ℝ} {i j k : Face} (h : Dual (masks 5) Y)
    (hm : meet (masks 5) j k) (hj : requested Y i j) (hk : requested Y i k)
    (a : i.card = 3) (b : k.card = 3) (hq : 501/1000 < Y i j) (hp : Y i k ≤ 501/1000)
    (hc : Estimates) :
    Real.sqrt (bill Y i j) * Real.sqrt (bill Y i k) ≤ 153/100 * negative Y j k +
      rate i.card (penalty Y i) j.card k.card *
        (Real.sqrt (penalty Y j - bill Y i j) * Real.sqrt (penalty Y k - bill Y i k)) := by
  let t := kind i.card j.card
  have size : j.card = 2 ∨ j.card = 3 := by
    have s := (edge_sizes hj.1).2
    omega
  have typ : t = .cross ∨ t = .triple := by
    rcases size with e|e <;> simp [t,kind,a,e]
  have pr : 0 < t.high (Y i j) := by
    have hd := hj.2.2
    rw [demand,Kind.demand,ite_eq_right hq.not_ge] at hd
    exact hd
  obtain ⟨h₁,h₂,h₃⟩ := profile_penalty h hj.2.1
  have hh : 1/6 ≤ penalty Y i := by linarith only [h₂,hq]
  have min_i : minimum (Y i j) ≤ penalty Y i := max_le h₁ h₂
  have min_j : minimum (Y i j) ≤ penalty Y j := by
    have rev := profile_penalty h (requested_sym h hj).2.1
    rw [h.sym j i] at rev
    exact max_le rev.1 rev.2.1
  obtain ⟨hg,small,large⟩ := hc t _ _ typ hq.le (h.entry i j) hh min_i (penalty_le _ _)
  obtain ⟨hu,hcost⟩ := high_cost hq pr min_i min_j h₃ hg
  have ev : rate i.card (penalty Y i) j.card k.card = error t := by
    rw [rate,a,ite_eq_left rfl,ite_eq_right hh.not_gt]
    rcases size with e|e <;> simp [error,t,kind,a,b,e]
  have de : 0 ≤ error t := ev ▸ rate_nn _ _ _ _
  have hu' := t.on_pair h hj.2.1
  have hv := sub_nonneg.mpr hu'.2
  have he : 0 ≤ min (2*(1-Y i j)) ((1-2*Y i j+penalty Y i)/2) :=
    le_min (by linarith only [h.entry i j]) (by linarith only [h₁])
  have hn : 0 ≤ negative Y j k := le_max_left _ _
  have low_eq : bill Y i k = low (Y i k) (penalty Y i) (penalty Y k) := by
    simp [bill,Kind.cost,hp,kind,a,b]
  rw [ev,low_eq,low,ite_eq_left hh]
  split
  · obtain ⟨x,y⟩ := max_le_iff.mp (off h hm hj.2.1 hk.2.1)
    exact large_bound hh (penalty_nn _ _) (penalty_le _ _) hk.2.1.le hp hj.2.1
      (h.entry _ _) h₁ hn hu'.1 hu hv de x y
      (convert_budget hg hv (cap_nn hj.2.1 (h.entry _ _) (penalty_pos h hj.2.1) h₁)
        hcost large)
  next lt =>
    refine small_bound hh (penalty_nn _ _) hk.2.1.le hn he hu'.1
      (hu.trans (by linarith only [h.entry i j])) hv de (penalty_product h hk.2.1)
      (small_profile h hm hq hk.2.1 (lt_of_not_ge lt)) ?_
    have s := convert_budget hg hv
      (mul_nonneg (sq_nonneg (42/1000)) he) hcost (A:=penalty Y i*(3/10-(42/1000)^2))
      (d:=error t) (by linarith only [small])
    simpa only [bill,t,mul_assoc] using s

end
end ErdosFaudreeOrdmanRectangle.Five.Mixed
