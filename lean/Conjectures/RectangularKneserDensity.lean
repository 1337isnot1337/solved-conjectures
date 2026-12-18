import Conjectures.RectangularKneserGaps
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Prod

/-! Rectangular density with independent side lengths via the product order. -/

namespace RectangularKneser
open Finset Filter Classical
noncomputable section

def ratio (E : Set Point) (p : Point) : ℝ :=
  (points E p.1 p.2).card / ((p.1 : ℝ) * p.2)

def lower (E : Set Point) := liminf (ratio E) atTop

def upper (E : Set Point) := limsup (ratio E) atTop

theorem nonneg (E : Set Point) (p : Point) : 0 ≤ ratio E p := by
  unfold ratio
  positivity

theorem le_one (E : Set Point) (p : Point) : ratio E p ≤ 1 := by
  unfold ratio
  by_cases z : (p.1 : ℝ) * p.2 = 0
  · simp [z]
  apply (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm z))).mpr
  rw [one_mul]
  exact_mod_cast (card_filter_le (box p.1 p.2) (· ∈ E)).trans_eq (box_card p.1 p.2)

theorem above (E : Set Point) : IsBoundedUnder (· ≤ ·) atTop (ratio E) :=
  isBoundedUnder_of_eventually_le (Eventually.of_forall (le_one E))

theorem below (E : Set Point) : IsBoundedUnder (· ≥ ·) atTop (ratio E) :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall (nonneg E))

theorem upper_bound (E : Set Point) : upper E ≤ 1 :=
  limsup_le_of_le (below E).isCoboundedUnder_le (Eventually.of_forall (le_one E))

theorem lower_bound (E : Set Point) : lower E ≤ 1 :=
  (liminf_le_limsup (above E) (below E)).trans (upper_bound E)

theorem lower_A : 65472/65536 ≤ 2 * lower A := by
  suffices 1023/2048 ≤ lower A by linarith
  apply (le_liminf_iff' (above A).isCoboundedUnder_ge (below A)).mpr
  intro y hy
  have h : 0 < 1023-2048*y := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (1023/(1023-2048*y))
  refine eventually_atTop.mpr ⟨(N+1,1),fun p hp => ?_⟩
  have hx : N+1 ≤ p.1 := hp.1
  have hu : (0:ℝ) < p.1 := by exact_mod_cast (show 0 < p.1 by omega)
  have hv : (0:ℝ) < p.2 := by exact_mod_cast (show 1 ≤ p.2 from hp.2)
  have hn : (N:ℝ) ≤ p.1 := by exact_mod_cast (show N ≤ p.1 by omega)
  have h' := mul_le_mul_of_nonneg_right ((div_lt_iff₀ h).mp (hN.trans_le hn)).le hv.le
  have z : 1023*((p.1:ℝ)*p.2) ≤ 2048*(points A p.1 p.2).card + 1023*p.2 := by
    exact_mod_cast count_bound p.1 p.2
  exact (le_div_iff₀ (mul_pos hu hv)).mpr (by linarith)

theorem lower_sums : lower (sums A A) ≤ 65340/65536 := by
  apply liminf_le_of_frequently_le _ (below _)
  apply frequently_atTop.mpr
  intro p
  let n := p.1+p.2
  let u := 1024 * scale n
  have := large n
  refine ⟨(u,u),⟨by dsimp [u,n] at *; omega,by dsimp [u,n] at *; omega⟩,?_⟩
  have h : (0:ℝ) < u := by exact_mod_cast (show 0 < u by unfold u; omega)
  have e : 65536 * ((points (sums A A) u u).card:ℝ) ≤ 65340 * ((u:ℝ)*u) := by
    exact_mod_cast (show 65536 * (points (sums A A) u u).card ≤ 65340*(u*u) from missing n)
  exact (div_le_iff₀ (mul_pos h h)).mpr (by linarith)

theorem corner_count {E : Set Point} {b u v : ℕ}
    (h : ∀ p : Point, b < p.1 → p.1 ≤ u → b < p.2 → p.2 ≤ v → p ∈ E) :
    u*v ≤ (points E u v).card + b*v + b*u := by
  have ht : Icc (b+1) u ×ˢ Icc (b+1) v ⊆ points E u v := by
    intro p hp
    simp only [mem_product,mem_Icc] at hp
    exact mem_points.mpr ⟨⟨by omega,hp.1.2⟩,⟨by omega,hp.2.2⟩,h p hp.1.1 hp.1.2 hp.2.1 hp.2.2⟩
  have hc := card_le_card ht
  simp only [card_product,Nat.card_Icc,Nat.add_sub_add_right] at hc
  have h1 := Nat.mul_le_mul_right v (show u ≤ u-b+b by omega)
  have h2 := Nat.mul_le_mul_left (u-b) (show v ≤ v-b+b by omega)
  have h3 := Nat.mul_le_mul_right b (Nat.sub_le u b)
  rw [Nat.mul_comm u b] at h3
  rw [Nat.add_mul] at h1
  rw [Nat.mul_add] at h2
  omega

theorem corner_ratio {E : Set Point} {b u v N : ℕ} {y : ℝ} (hy : y < 1)
    (hN : 2/(1-y) < N) (hu : 0 < u) (hv : 0 < v) (h1 : N*b ≤ u) (h2 : N*b ≤ v)
    (h : ∀ p : Point, b < p.1 → p.1 ≤ u → b < p.2 → p.2 ≤ v → p ∈ E) :
    y ≤ ratio E (u,v) := by
  have t : 2 < (N:ℝ)*(1-y) := (div_lt_iff₀ (by linarith : 0 < 1-y)).mp hN
  have ha : 0 < (N:ℝ) := lt_trans (by positivity) hN
  have h' : N*(b*v) + N*(b*u) ≤ u*v + u*v := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ h1)
      ((Nat.mul_le_mul_right _ h2).trans_eq (Nat.mul_comm _ _))
  have ar : (u:ℝ)*v ≤ (points E u v).card + (b:ℝ)*v + (b:ℝ)*u := by
    exact_mod_cast corner_count h
  have br : (N:ℝ)*(b*v:ℝ) + (N:ℝ)*(b*u:ℝ) ≤ u*v + u*v :=
    by exact_mod_cast h'
  have pu : (0:ℝ) < u := by exact_mod_cast hu
  have pv : (0:ℝ) < v := by exact_mod_cast hv
  apply (le_div_iff₀ (mul_pos pu pv)).mpr
  apply le_of_mul_le_mul_left _ ha
  linarith [mul_le_mul_of_nonneg_right t.le (mul_pos pu pv).le,
    mul_le_mul_of_nonneg_left ar ha.le]

theorem upper_sums : upper (sums A A) = 1 := by
  refine le_antisymm (upper_bound _) ?_
  apply (le_limsup_iff' (below _).isCoboundedUnder_le (above _)).mpr
  intro y hy
  obtain ⟨N,hN⟩ := exists_nat_gt (2/(1-y))
  apply frequently_atTop.mpr
  intro p
  obtain ⟨b,u,a,_,c,h⟩ := big_gaps (N + p.1 + p.2 + 1)
  have k := (Nat.mul_le_mul_right b (show N ≤ N+p.1+p.2+1 by omega)).trans c
  exact ⟨(u,u),⟨by dsimp; omega,by dsimp; omega⟩,
    corner_ratio hy hN (by omega) (by omega) k k (fun q hx hu hv _ => h q hx hu hv)⟩

theorem lower_full {E : Set Point} {b : ℕ}
    (h : ∀ p : Point, b < p.1 → b < p.2 → p ∈ E) : lower E = 1 := by
  refine le_antisymm (lower_bound _) ?_
  apply (le_liminf_iff' (above E).isCoboundedUnder_ge (below E)).mpr
  intro y hy
  obtain ⟨N,hN⟩ := exists_nat_gt (2/(1-y))
  refine eventually_atTop.mpr ⟨(N*b+1,N*b+1),fun p hp => ?_⟩
  have h1 : N*b+1 ≤ p.1 := hp.1
  have h2 : N*b+1 ≤ p.2 := hp.2
  exact corner_ratio (u := p.1) (v := p.2) (b := b) hy hN
    (by omega) (by omega) (by omega) (by omega) (fun q hx _ hv _ => h q hx hv)

end
end RectangularKneser
