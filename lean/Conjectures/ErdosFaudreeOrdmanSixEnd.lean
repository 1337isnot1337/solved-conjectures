import Conjectures.ErdosFaudreeOrdmanSixLocal

/-! The six-label bound from a certificate with unit tilts and zero
off-diagonal errors. The masses may vanish on arbitrary types. -/

namespace ErdosFaudreeOrdmanRectangle.Allocation.Six
open Finset Packing
open scoped Classical
noncomputable section

variable {I C D : Type} [Fintype I] [Fintype C] [Fintype D]
    {S : C → Finset I} {v : I → D → ℝ} {H x : I → ℝ}
    {L G B Y : I → I → ℝ} {θ : I → C → ℝ} {vec : I → C → I → ℝ}
    {i j k : I} {c : C}

def piece (v : I → D → ℝ) (H : I → ℝ) (G B Y : I → I → ℝ) (i j : I) :=
  if 0 < need v Y K i j then
    H j * directed (excess Y i j) (request G B Y i j) (negative Y i i) (negative Y j j)
  else 0

private theorem piece_bounds (d : Uniform S v H L G B θ vec) (h : Dual S Y) (i j : I) :
    0 ≤ piece v H G B Y i j ∧ piece v H G B Y i j ≤ remaining v Y j j := by
  unfold piece
  split
  · next hp =>
      have e := (active d h hp).1
      have hs : 0 < excess Y i j := lt_trans (by norm_num) e.lo
      have l := directed_le hs e.nn e.sq e.left e.right e.both
      exact ⟨mul_nonneg (d.pos j).le l.1,
        mul_le_mul (by linarith [d.diag j] : H j ≤ 1-gram v j j) l.2.1 l.1
          (sub_nonneg.mpr ((coordinates d).norm j))⟩
  exact ⟨le_rfl,((coordinates d).cost h).nn j j⟩

private theorem pair (d : Uniform S v H L G B θ vec) (h : Dual S Y) (hc : 0 < θ i c)
    (hj : j ∈ neighbors S G B i c) (hk : k ∈ neighbors S G B i c) (hne : j ≠ k) :
    Real.sqrt (piece v H G B Y i j) * Real.sqrt (piece v H G B Y i k) ≤ remaining v Y j k := by
  have nn := ((coordinates d).cost h).nn j k
  by_cases aj : 0 < need v Y K i j
  swap
  · simpa only [piece,ite_eq_right aj,Real.sqrt_zero,zero_mul] using nn
  by_cases ak : 0 < need v Y K i k
  swap
  · simpa only [piece,ite_eq_right ak,Real.sqrt_zero,mul_zero] using nn
  have a := (active d h aj).1
  have b := (active d h ak).1
  have hs : 0 < excess Y i j := lt_trans (by norm_num) a.lo
  have ht : 0 < excess Y i k := lt_trans (by norm_num) b.lo
  have hm : meet S j k := ⟨c,(mem_filter.mp hj).1,(mem_filter.mp hk).1⟩
  have ha := d.cost _ _ hne hm
  have ha' : 1 ≤ adjusted v H j k := le_trans (by unfold T; norm_num) ha
  have hbox := d.boxes i c hc j hj k hk hne _ _ a.lo.le a.hi b.lo.le b.hi
  have hl := center hs ht a.hi b.hi a.sq b.sq ha' a.left b.left hbox
  have hl' := hl.trans (mul_le_mul_of_nonneg_left (off_pay h hm hs ht) (zero_le_one.trans ha'))
  have p := directed_le hs a.nn a.sq a.left a.right a.both
  have q := directed_le ht b.nn b.sq b.left b.right b.both
  have key := (Real.sqrt_le_sqrt (mul_le_mul p.2.2 q.2.2 q.1 (large_nn a.nn _ _))).trans hl'
  have hp := mul_pos (d.pos j) (d.pos k)
  have hval := mul_le_mul_of_nonneg_left key (Real.sqrt_nonneg (H j * H k))
  rw [adjusted,← mul_assoc,mul_div_cancel₀ _ (Real.sqrt_pos_of_pos hp).ne'] at hval
  rw [← Real.sqrt_mul (piece_bounds d h i j).1,piece,piece,ite_eq_left aj,ite_eq_left ak,
    mul_mul_mul_comm,Real.sqrt_mul hp.le]
  exact hval

private theorem project (d : Uniform S v H L G B θ vec) (h : Dual S Y) (hc : 0 < θ i c) :
    Projection (remaining v Y) (neighbors S G B i c) (piece v H G B Y i) := by
  apply (d.error i c hc).slack (w:=fun _ => 0) (d.vec_nn i c hc) (d.check i c hc)
  · exact fun j _ => (piece_bounds d h i j).1
  · exact fun _ _ => le_rfl
  · exact fun j _ => by simpa using (piece_bounds d h i j).2
  intro j hj k hk hne
  simpa using pair d h hc hj hk hne

def inclusion (S : C → Finset I) (G B : I → I → ℝ) (θ : I → C → ℝ) (i j : I) :=
  ∑ c, if j ∈ neighbors S G B i c then θ i c else 0

private theorem incl (d : Uniform S v H L G B θ vec) (h : Dual S Y)
    (hp : 0 < need v Y K i j) : L i j ≤ inclusion S G B θ i j := by
  have a := (active d h hp).1
  simpa [inclusion,neighbors,a.ne,a.meet,a.last] using d.cover i j a.ne a.meet

private theorem budget (d : Uniform S v H L G B θ vec) (h : Dual S Y) (i : I) :
    Budget (remaining v Y) (fun j => inclusion S G B θ i j * piece v H G B Y i j) :=
  ((coordinates d).cost h).mix (neighbors S G B i) (θ i) (d.prob i) (d.total i)
    (fun j => (piece_bounds d h i j).1) (fun j => (piece_bounds d h i j).2)
    (fun _ hc => project d h hc)

private theorem pair_cost (d : Uniform S v H L G B θ vec) (h : Dual S Y)
    (hp : 0 < need v Y K i j) :
    need v Y K i j ^ 2 ≤ (inclusion S G B θ i j * piece v H G B Y i j) *
      (inclusion S G B θ j i * piece v H G B Y j i) := by
  obtain ⟨a,pay⟩ := active d h hp
  have hs : 0 < excess Y i j := lt_trans (by norm_num) a.lo
  have flip : 0 < need v Y K j i := by
    have he : gram v j i = gram v i j := sum_congr rfl fun _ _ => mul_comm _ _
    simpa only [need,cut,he,h.sym j i] using hp
  have req : request G B Y j i = request G B Y i j := by
    simp only [request,d.gram_sym i j a.ne a.meet,d.den_sym i j a.ne a.meet,excess_sym h j i]
  have cost : piece v H G B Y i j * piece v H G B Y j i =
      (H j * H i) * (2*request G B Y i j^2) := by
    rw [piece,piece,ite_eq_left hp,ite_eq_left flip,req,excess_sym h j i,
      mul_mul_mul_comm,directed_mul hs a.left a.right]
  calc
    _ ≤ (request G B Y i j * B i j)^2 := pow_le_pow_left₀ hp.le pay 2
    _ = (request G B Y i j)^2 * (B i j)^2 := mul_pow _ _ _
    _ ≤ (request G B Y i j)^2 * (2*H i*H j*L i j*L j i) :=
      mul_le_mul_of_nonneg_left (d.den_sq _ _ a.ne a.meet) (sq_nonneg _)
    _ = (L i j * L j i) * (piece v H G B Y i j * piece v H G B Y j i) := by rw [cost]; ring
    _ ≤ _ := by
      rw [mul_mul_mul_comm (inclusion S G B θ i j)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (incl d h hp) (incl d h flip) (d.price j i)
          ((d.price i j).trans (incl d h hp)))
        (mul_nonneg (piece_bounds d h _ _).1 (piece_bounds d h _ _).1)

/-- The quantitative six-label estimate from the untilted certificate. -/
theorem six_gap (d : Uniform S v H L G B θ vec) (h : Dual S Y)
    (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) :
    bilinear x Y x / 2 ≤ 857/8000 := by
  refine le_trans ((coordinates d).bound h hx sx (by unfold K; norm_num : 0 ≤ K)
    (B:=fun i j => inclusion S G B θ i j * piece v H G B Y i j)
    (budget d h) (fun _ _ => pair_cost d h)) ?_
  unfold K
  norm_num

theorem six_labels (d : Uniform S v H L G B θ vec) (h : Dual S Y)
    (hq : Fintype.card C = 6) (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) :
    bilinear x Y x / 2 < (Fintype.card C:ℝ)/56 := by
  refine lt_of_le_of_lt (six_gap d h hx sx) ?_
  rw [hq]
  norm_num

end
end ErdosFaudreeOrdmanRectangle.Allocation.Six
