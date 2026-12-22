import Conjectures.ErdosFaudreeOrdmanSixCenter

/-! Penalties obtained from two repeated positions in the profile
inequality, and the directed allocation when the tilt is one. -/

namespace ErdosFaudreeOrdmanRectangle.Allocation.Six
open Finset Packing
open scoped Classical
noncomputable section

variable {I C D : Type} {S : C → Finset I} {Y : I → I → ℝ}
    {i j k : I}

private theorem penalties (h : Dual S Y) (hw : 0 < excess Y i j) :
    excess Y i j ≤ negative Y i i ∧ excess Y i j ≤ negative Y j j ∧
      1+2*excess Y i j ≤ negative Y i i + negative Y j j := by
  obtain ⟨c,hi,hj⟩ := high_meet h hw
  have hi' := h.high_pair (show meet S i i from ⟨c,hi,hi⟩) hw hw
  have hv : 0 < excess Y j i := by rw [excess_sym h j i]; exact hw
  have hj' := h.high_pair (show meet S j j from ⟨c,hj,hj⟩) hv hv
  rw [excess_sym h j i] at hj'
  refine ⟨by linarith,by linarith,?_⟩
  have hf (a : Fin 4) : ![i,i,j,j] a ∈ S c := by fin_cases a <;> assumption
  have four := h.profile (Fin 4) ![i,i,j,j] (fun a b _ => ⟨c,hf a,hf b⟩)
  simp [Fin.sum_univ_succ] at four
  have hp : 0 < 2*Y i j-1 := by simpa [excess] using hw
  rw [excess,max_eq_right hp.le]
  linarith [h.sym i j,show -Y i i ≤ negative Y i i from le_max_right _ _,
    show -Y j j ≤ negative Y j j from le_max_right _ _]

theorem off_pay (h : Dual S Y) (hm : meet S j k)
    (hj : 0 < excess Y i j) (hk : 0 < excess Y i k) :
    max ((excess Y i j+excess Y i k)/2)
      (1+excess Y i j+excess Y i k-negative Y i i) ≤ negative Y j k := by
  have hj' : 0 < excess Y j i := by rw [excess_sym h j i]; exact hj
  have hk' : 0 < excess Y k i := by rw [excess_sym h k i]; exact hk
  refine max_le ?_ ?_
  · simpa only [excess_sym h j i,excess_sym h k i] using h.high_pair hm hj' hk'
  have ij := high_meet h hj
  have ik := high_meet h hk
  have ji := high_meet h hj'
  have ki := high_meet h hk'
  have ii : meet S i i := by obtain ⟨c,hi,_⟩ := ij; exact ⟨c,hi,hi⟩
  have kj : meet S k j := by obtain ⟨c,a,b⟩ := hm; exact ⟨c,b,a⟩
  have four := h.profile (Fin 4) ![i,i,j,k] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | assumption | exact (hab rfl).elim)
  simp [Fin.sum_univ_succ] at four
  have ej : 0 < 2*Y i j-1 := by simpa [excess] using hj
  have ek : 0 < 2*Y i k-1 := by simpa [excess] using hk
  rw [excess,excess,max_eq_right ej.le,max_eq_right ek.le]
  linarith [h.sym i j,h.sym i k,h.sym j k,show -Y i i ≤ negative Y i i from le_max_right _ _,
    show -Y j k ≤ negative Y j k from le_max_right _ _]

def directed (s R a b : ℝ) := R * Real.sqrt (2 * min b (1+s) / min a (1+s))

variable {s R a b : ℝ}

theorem directed_le (hs : 0 < s) (hr : 0 ≤ R) (hz : 2*R^2 ≤ s*(1+s))
    (ha : s ≤ a) (hb : s ≤ b) (hp : 1+2*s ≤ a+b) :
    0 ≤ directed s R a b ∧ directed s R a b ≤ b ∧ directed s R a b ≤ large 1 R s a := by
  have ap : 0 < min a (1+s) := lt_min (hs.trans_le ha) (by linarith)
  have bp : 0 < min b (1+s) := lt_min (hs.trans_le hb) (by linarith)
  have key : 2*R^2 ≤ min a (1+s) * min b (1+s) := by
    refine hz.trans ?_
    have ca : s ≤ min a (1+s) := le_min ha (by linarith)
    have cb : s ≤ min b (1+s) := le_min hb (by linarith)
    have sum : 1+2*s ≤ min a (1+s) + min b (1+s) := by
      rw [min_def,min_def]
      split_ifs <;> linarith
    linarith only [mul_nonneg (sub_nonneg.mpr ca) (sub_nonneg.mpr cb),
      mul_le_mul_of_nonneg_left sum hs.le]
  refine ⟨mul_nonneg hr (Real.sqrt_nonneg _),?_,?_⟩
  · refine le_trans ?_ (min_le_left b (1+s))
    have bound : (directed s R a b)^2 ≤ (min b (1+s))^2 := by
      rw [directed,mul_pow,Real.sq_sqrt (by positivity)]
      field_simp
      linarith only [key]
    nlinarith only [bound,bp]
  rw [directed,large,one_mul]
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (min_le_right _ _) (by norm_num)) ap.le)) hr

theorem directed_mul (hs : 0 < s) (ha : s ≤ a) (hb : s ≤ b) (R : ℝ) :
    directed s R a b * directed s R b a = 2*R^2 := by
  have ap : 0 < min a (1+s) := lt_min (hs.trans_le ha) (by linarith)
  have bp : 0 < min b (1+s) := lt_min (hs.trans_le hb) (by linarith)
  have e : (2 * min b (1+s) / min a (1+s)) * (2 * min a (1+s) / min b (1+s)) = 2^2 :=
    by field_simp
  calc
    _ = R^2 * Real.sqrt ((2 * min b (1+s) / min a (1+s)) *
        (2 * min a (1+s) / min b (1+s))) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * min b (1+s) / min a (1+s))]
      unfold directed
      ring
    _ = _ := by rw [e,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2),mul_comm]

variable [Fintype I] [Fintype C] [Fintype D]
    {v : I → D → ℝ} {H : I → ℝ} {L G B : I → I → ℝ}
    {θ : I → C → ℝ} {vec : I → C → I → ℝ}

abbrev Uniform (S : C → Finset I) (v : I → D → ℝ) (H : I → ℝ) (L G B : I → I → ℝ)
    (θ : I → C → ℝ) (vec : I → C → I → ℝ) :=
  Data S v H L (fun _ _ => 1) G B θ (fun _ _ _ _ => 0) vec

theorem coordinates (d : Uniform S v H L G B θ vec) : Coordinates S v :=
  ⟨d.nn,d.clique,fun i => by linarith [d.diag i,d.pos i]⟩

def request (G B Y : I → I → ℝ) (i j : I) := demand (G i j) (B i j) (excess Y i j)

structure Active (S : C → Finset I) (G B Y : I → I → ℝ) (i j : I) : Prop where
  ne : i ≠ j
  meet : ErdosFaudreeOrdmanRectangle.meet S i j
  last : 0 < demand (G i j) (B i j) 1
  lo : 1/25 < excess Y i j
  hi : excess Y i j ≤ 1
  nn : 0 ≤ request G B Y i j
  sq : 2*request G B Y i j^2 ≤ excess Y i j*(1+excess Y i j)
  left : excess Y i j ≤ negative Y i i
  right : excess Y i j ≤ negative Y j j
  both : 1+2*excess Y i j ≤ negative Y i i + negative Y j j

theorem active (d : Uniform S v H L G B θ vec) (h : Dual S Y)
    (hp : 0 < need v Y K i j) :
    Active S G B Y i j ∧ need v Y K i j ≤ request G B Y i j * B i j := by
  have hp' : 0 < Y i j := by
    by_contra! hn
    have zero : line 0 = 0 := by unfold line; norm_num
    simp [need,cut,max_eq_left hn,zero] at hp
  have ne : i ≠ j := by rintro rfl; exact hp'.not_ge (h.diagonal _)
  have hm := h.present i j hp'.ne'
  have hg := d.gram_lo _ _ ne hm
  have hf := d.gram_hi _ _ ne hm
  have hb := d.den_pos _ _ ne hm
  have hl : Y i j ≤ line (Y i j) := le_max_left _ _
  have nonneg := hp'.le.trans hl
  have e : 1 < 2*Y i j := by
    by_contra! hn
    have key := mul_le_mul hl (hg.trans hf) (by norm_num) nonneg
    rw [need,cut,max_eq_right hp'.le,min_eq_right hn,K] at hp
    linarith only [key,hp]
  have es : 0 < excess Y i j := by simp [excess]; linarith
  have hi : excess Y i j ≤ 1 := max_le zero_le_one (by linarith [h.entry i j])
  obtain ⟨ha,hb',hc⟩ := penalties h es
  obtain ⟨hz,hr,hs⟩ := demand_bounds hb hg es.le hi (d.zero _ _ ne hm)
    (d.mid _ _ ne hm) (d.order _ _ ne hm) (d.last _ _ ne hm)
  have pay : need v Y K i j ≤ request G B Y i j * B i j := by
    have ey : (1 + excess Y i j)/2 = Y i j := by
      rw [excess,max_eq_right (by linarith)]
      ring
    rw [need,cut,max_eq_right hp'.le,min_eq_left e.le,request,demand,div_mul_cancel₀ _ hb.ne',ey]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hf nonneg]) (le_max_right _ _)
  have pos := pos_of_mul_pos_left (hp.trans_le pay) hb.le
  have hlo : 1/25 < excess Y i j := lt_of_not_ge fun hu => pos.ne' (hz hu)
  exact ⟨⟨ne,hm,pos.trans_le hr,hlo,hi,pos.le,hs,ha,hb',hc⟩,pay⟩

end
end ErdosFaudreeOrdmanRectangle.Allocation.Six
