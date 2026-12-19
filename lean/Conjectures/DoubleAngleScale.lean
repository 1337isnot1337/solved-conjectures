import Conjectures.DoubleAngleGrid

/-! Recover a basic triangle by rescaling a measured piece. -/

namespace DoubleAngle
noncomputable section

def lengths (x y z : ℝ) : Multiset ℝ := x^2 ::ₘ y^2 ::ₘ z^2 ::ₘ 0

theorem big {s : Tile} {p q r : P} {n : ℕ} {x y z : ℝ} (hn : 0 < n)
    (hs : lengths x y z = s.sizes) (hx : sideSq p q = (n*x)^2)
    (hy : sideSq q r = (n*y)^2) (hz : sideSq r p = (n*z)^2)
    (hd : det p q r = (n:ℝ)^2 * s.area) :
    Pieces s (tri p q r) := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let u := sm (n:ℝ)⁻¹ (q-p)
  let v := sm (n:ℝ)⁻¹ (r-p)
  have hu : sq u = x^2 := by
    have e : sq u = ((n:ℝ)⁻¹)^2 * sideSq p q := by simp only [u,sq,sm,sideSq]; ring
    rw [e,hx]
    field_simp
  have hw : sq (v-u) = y^2 := by
    have e : sq (v-u) = ((n:ℝ)⁻¹)^2 * sideSq q r := by
      simp only [u,v,sm,sq,sideSq,Prod.fst_sub,Prod.snd_sub]
      ring
    rw [e,hy]
    field_simp
  have hv : sq v = z^2 := by
    have e : sq v = ((n:ℝ)⁻¹)^2 * sideSq r p := by
      simp only [v,sm,sq,sideSq,Prod.fst_sub,Prod.snd_sub]
      ring
    rw [e,hz]
    field_simp
  have hb : Basic s u v := by
    refine ⟨by rw [hu,hw,hv]; exact hs,?_⟩
    have e : cross u v = ((n:ℝ)⁻¹)^2 * det p q r := by
      simp only [u,v,sm,cross,det,Prod.fst_sub,Prod.snd_sub]
      ring
    rw [e,hd]
    field_simp
  simpa only [u,v,sm_mul,mul_inv_cancel₀ h,sm_one,add_sub_cancel] using similar hb n p

theorem swap (a b c : ℝ) : lengths b a c = lengths a b c := by
  exact Multiset.cons_swap (b^2) (a^2) (c^2 ::ₘ 0)

theorem cycL (a b c : ℝ) : lengths b c a = lengths a b c := by
  rw [← swap a b c]
  exact congrArg (fun m : Multiset ℝ => b^2 ::ₘ m) (Multiset.cons_swap (c^2) (a^2) 0)

theorem from_grid {s : Tile} {x y : P} {a b : ℝ}
    (h : Basic s (sm a x) (sm b y))
    (g : Basic s (sm b x) (sm a y))
    (r t m n : ℕ) (hm : (m:ℝ) = a) (hn : (n:ℝ) = b) (p : P) :
    Pieces s (cell p (sm (r*a+t*b) x) (sm (a*b) y)) := by
  have H := grid h r m p
  rw [sm_mul,sm_mul,hm] at H
  have G := grid g t n (p+sm (r*a) x)
  rw [sm_mul,sm_mul,hn,mul_comm b a] at G
  exact (H.join G).congr (split_h p x (sm (a*b) y) _ _)

end
end DoubleAngle
