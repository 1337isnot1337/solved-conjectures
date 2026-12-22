import Conjectures.ErdosFaudreeOrdmanSlopeScore

/-! Grouping residual masses on the two sides of a positive-weight
matching edge. The normalized group penalty includes the threshold κ. -/

namespace ErdosFaudreeOrdmanRectangle.Slope
open Finset Matching
open scoped Classical
noncomputable section

variable {I C : Type} [Fintype I] {S : C → Finset I} {Y p : I → I → ℝ}
    {s : Finset I} {r : I → ℝ} {i j k : I}

def zone (Y : I → I → ℝ) (r : I → ℝ) (i k : I) := if 0 < weight Y i k then r k else 0

def amount (Y : I → I → ℝ) (r : I → ℝ) (i : I) := ∑ k, zone Y r i k

def rate (Y : I → I → ℝ) (r : I → ℝ) (i : I) :=
  ∑ k, Matching.norm (zone Y r i) k * weight Y i k

omit [Fintype I] in
private theorem zone_pos (h : 0 < zone Y r i k) : 0 < weight Y i k ∧ 0 < r k := by
  unfold zone at h
  split at h
  · exact ⟨by assumption,h⟩
  exact (lt_irrefl _ h).elim

omit [Fintype I] in
private theorem zone_on (hr : On s r) (Y : I → I → ℝ) (i : I) : On s (zone Y r i) := by
  refine ⟨fun k => ?_,fun k hk => hr.mem k (zone_pos hk).2⟩
  unfold zone
  split
  · exact hr.nn k
  exact le_rfl

theorem amount_nn (hr : On s r) (Y : I → I → ℝ) (i : I) : 0 ≤ amount Y r i :=
  (zone_on hr Y i).total

theorem rate_nn (hr : On s r) (Y : I → I → ℝ) (i : I) : 0 ≤ rate Y r i :=
  sum_nonneg fun k _ => mul_nonneg (div_nonneg ((zone_on hr Y i).nn k) (amount_nn hr Y i))
    (nn Y i k)

private theorem norm_pos (hr : On s r) (h : 0 < Matching.norm (zone Y r i) k) :
    0 < weight Y i k ∧ 0 < r k := by
  rcases ((zone_on hr Y i).nn k).eq_or_lt with hz|hz
  · simp [Matching.norm,← hz] at h
  exact zone_pos hz

theorem amount_rate (hr : On s r) (Y : I → I → ℝ) (i : I) :
    amount Y r i * rate Y r i = mass (weight Y) r i := by
  unfold amount rate mass
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have he := congrFun (zone_on hr Y i).recover k
  rw [Pi.smul_apply,smul_eq_mul] at he
  rw [← mul_assoc,he,mul_comm]
  rcases (nn Y i k).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_mul]
  rw [zone,ite_eq_left hp]

private theorem rate_max (hr : On s r) (hn : ∃ k, 0 < r k) (Y : I → I → ℝ) (i : I) :
    ∃ k, 0 < r k ∧ rate Y r i ≤ weight Y i k := by
  let t := univ.filter fun k => 0 < r k
  obtain ⟨l,hl⟩ := hn
  obtain ⟨k,hk,top⟩ := exists_max_image t (weight Y i) ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩
  refine ⟨k,(mem_filter.mp hk).2,?_⟩
  rcases (zone_on hr Y i).norm_law with hu|hu
  · calc
      _ ≤ ∑ j, Matching.norm (zone Y r i) j * weight Y i k := by
        refine sum_le_sum fun j _ => ?_
        rcases (hu.nn j).eq_or_lt with hz|hp
        · simp [← hz]
        exact mul_le_mul_of_nonneg_left (top j (mem_filter.mpr
          ⟨mem_univ _,(norm_pos hr hp).2⟩)) hp.le
      _ = _ := by rw [← sum_mul,hu.one,one_mul]
  simp [rate,hu,nn]

theorem rate_sum (hm : MatchingLaw s (weight Y) p r) (he : 0 < p i j) :
    rate Y r i + rate Y r j ≤ weight Y i j := by
  by_cases hn : ∃ k, 0 < r k
  · obtain ⟨k,hk,h₁⟩ := rate_max hm.rest hn Y i
    obtain ⟨l,hl,h₂⟩ := rate_max hm.rest hn Y j
    exact (add_le_add h₁ h₂).trans (hm.spare i j k l he hk hl)
  push Not at hn
  have hz : r = 0 := funext fun k => (hn k).antisymm (hm.rest.nn k)
  simp [rate,Matching.norm,zone,hz,nn]

private theorem zone_score (h : Dual S Y) (cl : Clique S s) (hr : On s r)
    (i : I) {a : ℝ} (_ha : 0 ≤ a) :
    gain (a * amount Y r i) * (κ+rate Y r i) ≤ gift Y (zone Y r i) a := by
  let u := Matching.norm (zone Y r i)
  rcases (zone_on hr Y i).norm_law with hu|hu
  · have law : Law s u := hu
    let F (k l : I) := weight Y i k + weight Y i l + 2*κ + 2*Y k l
    have hs : (∑ k, u k * ∑ l, u l * F k l) ≤ 0 := by
      refine sum_nonpos fun k _ => ?_
      rcases (law.nn k).eq_or_lt with h₀|hk
      · simp [← h₀]
      refine mul_nonpos_of_nonneg_of_nonpos hk.le (sum_nonpos fun l _ => ?_)
      rcases (law.nn l).eq_or_lt with h₀|hl
      · simp [← h₀]
      exact mul_nonpos_of_nonneg_of_nonpos hl.le
        (neighbors h (norm_pos hr hk).1 (norm_pos hr hl).1 (cl _ (law.mem k hk) _ (law.mem l hl)))
    have aux (k : I) : (∑ l, u l * F k l) =
        weight Y i k + rate Y r i + 2*κ + 2 * ∑ l, u l * Y k l := by
      simp only [F,mul_add,sum_add_distrib,← sum_mul,law.one,one_mul,
        mul_left_comm (u _) (2:ℝ),← mul_sum]
      rfl
    simp only [aux,mul_add,sum_add_distrib,← sum_mul,law.one,one_mul,
      mul_left_comm (u _) (2:ℝ),← mul_sum] at hs
    change rate Y r i + rate Y r i + 2*κ + 2 * bilinear u Y u ≤ 0 at hs
    exact mul_le_mul_of_nonneg_left (by linarith only [hs] : κ+rate Y r i ≤ -bilinear u Y u)
      (gain_nn _)
  have eq := (zone_on hr Y i).recover
  rw [hu,smul_zero] at eq
  simp [amount,gift,← eq,gain]

omit [Fintype I] in
private theorem remainder (h : Dual S Y) (cl : Clique S s) (hr : On s r)
    (hi : i ∈ s) (hj : j ∈ s) (hij : 0 < weight Y i j) :
    On s (r - (zone Y r i + zone Y r j)) := by
  have aux (k : I) : 0 ≤ (r - (zone Y r i + zone Y r j)) k := by
    simp only [Pi.sub_apply,Pi.add_apply,zone]
    by_cases h₁ : 0 < weight Y i k
    · by_cases h₂ : 0 < weight Y j k
      · rw [sym h i k] at h₁
        rw [sym h j k] at h₂
        exact (hij.ne' (triangle h h₁ h₂ (cl _ hi _ hj))).elim
      simp [h₁,h₂]
    simp only [ite_eq_right h₁,zero_add]
    split <;> linarith [hr.nn k]
  refine ⟨aux,fun k hk => hr.mem k ?_⟩
  simp only [Pi.sub_apply,Pi.add_apply] at hk
  linarith [(zone_on hr Y i).nn k,(zone_on hr Y j).nn k]

def reward (A b d e t : ℝ) := gain (t*A) * (κ+d) + gain (t*b) * (κ+e)

theorem lists (h : Dual S Y) (cl : Clique S s) (hm : MatchingLaw s (weight Y) p r)
    (he : 0 < p i j) {a : ℝ} (ha : 0 ≤ a) :
    Realized s Y (a • r) (reward (amount Y r i) (amount Y r j) (rate Y r i) (rate Y r j) a) := by
  obtain ⟨hi,hj,hij⟩ := hm.edge i j he
  have h₁ := (realized_zero h cl).group h.sym (zone_on hm.rest Y i) ha
  have h₂ := h₁.group h.sym (zone_on hm.rest Y j) ha
  have h₃ := h₂.free h cl (remainder h cl hm.rest hi hj hij) ha
  rw [zero_add,← smul_add,← smul_add,add_sub_cancel] at h₃
  intro n f hf
  have bound := add_le_add (zone_score h cl hm.rest i ha) (zone_score h cl hm.rest j ha)
  unfold gift at bound
  unfold reward
  linarith only [h₃ n f hf,bound]

end
end ErdosFaudreeOrdmanRectangle.Slope
