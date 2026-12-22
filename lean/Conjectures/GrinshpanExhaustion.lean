import Conjectures.GrinshpanRadialCut
import Conjectures.GrinshpanElementary

/-!
# Exhaustion by finite compositions of elementary slit maps

As long as the derivative at zero exceeds the target by a fixed margin,
one can insert a slit with a fixed contraction factor while retaining
the target image. Repeating this finitely many times forces the margin
to become arbitrarily small.
-/

namespace Grinshpan.Flow.Radial.Loewner
open Metric Set
noncomputable section

inductive SlitWord : (ℂ → ℂ) → ℝ → Prop
  | empty : SlitWord id 1
  | extend {f : ℂ → ℂ} {a b : ℝ} {l : ℂ} (h : SlitWord f a)
      (hl : ‖l‖ = 1) (hb : b ∈ Ioo (0:ℝ) 1) : SlitWord (elementary l b ∘ f) (b*a)

namespace SlitWord
variable {f g : ℂ → ℂ} {a b R ε : ℝ} {l : ℂ}

theorem insert (h : SlitWord f a) (hl : ‖l‖ = 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    SlitWord (f ∘ elementary l b) (a*b) := by
  induction h with
  | empty =>
    rw [one_mul]
    simpa only [Function.comp_id,mul_one,Function.id_comp] using SlitWord.empty.extend hl hb
  | @extend f a c u _ hu hc ih =>
    rw [mul_assoc,Function.comp_assoc]
    exact ih.extend hu hc

theorem scale (h : SlitWord f a) : a ∈ Ioc (0:ℝ) 1 := by
  induction h with
  | empty => exact ⟨one_pos,le_rfl⟩
  | extend _ _ hb ih =>
    exact ⟨mul_pos hb.1 ih.1,(mul_le_of_le_one_right hb.1.le ih.2).trans hb.2.le⟩

theorem center (h : SlitWord f a) : f 0 = 0 := by
  induction h with
  | empty => rfl
  | extend _ _ _ ih => rw [Function.comp_apply,ih,elementary_zero]

theorem maps (h : SlitWord f a) : MapsTo f (ball 0 1) (ball 0 1) := by
  induction h with
  | empty => exact mapsTo_id _
  | extend _ hl hb ih =>
    exact fun _ hz => (elementary_spec hl (Ioo_subset_Ioc_self hb) (ih hz)).1

theorem disk (h : SlitWord f a) : DiskMap f 1 := by
  induction h with
  | empty => exact ⟨differentiableOn_id,injOn_id _⟩
  | extend h hl hb ih =>
    have he := elementary_disk hl (Ioo_subset_Ioc_self hb)
    exact ⟨he.hol.comp ih.hol h.maps,he.inj.comp ih.inj h.maps⟩

theorem linear (h : SlitWord f a) : deriv f 0 = (a:ℂ) := by
  induction h with
  | empty => simp
  | extend h hl hb ih =>
    have ha := Ioo_subset_Ioc_self hb
    have hf := (elementary_disk hl ha).hol.differentiableAt (ball_mem_nhds 0 zero_lt_one)
    rw [deriv_comp _ (by rwa [h.center]) (h.disk.hol.differentiableAt
      (ball_mem_nhds 0 zero_lt_one)),h.center,elementary_linear hl ha,ih,Complex.ofReal_mul]

theorem linear_norm (h : SlitWord f a) : ‖deriv f 0‖ = a := by
  rw [h.linear,Complex.norm_real,Real.norm_of_nonneg h.scale.1.le]

private theorem radii (hb : 0 < b) (hR : 1 < R) (hε : 0 < ε) :
    ∃ S ∈ Ioo 1 R, ∃ r ∈ Ioo (0:ℝ) 1, b*S < (b+ε)*r := by
  obtain ⟨S,hs,hS⟩ := exists_between (lt_min hR
    (show 1 < (b+ε)/b by rw [lt_div_iff₀ hb]; linarith))
  obtain ⟨hu,hv⟩ := lt_min_iff.mp hS
  rw [lt_div_iff₀ hb] at hv
  have hS' := zero_lt_one.trans hs
  have h₀ : 0 < b+ε := by positivity
  obtain ⟨r,hr,hr'⟩ := exists_between (show b*S/(b+ε) < 1 by rw [div_lt_iff₀ h₀]; linarith)
  exact ⟨S,⟨hs,hu⟩,r,⟨lt_trans (by positivity) hr,hr'⟩,(div_lt_iff₀' h₀).mp hr⟩

theorem exhaustion (h : DiskMap g R) (hR : 1 < R) (hg : MapsTo g (ball 0 1) (ball 0 1))
    (hg₀ : g 0 = 0) (hε : 0 < ε) :
    ∃ f a, SlitWord f a ∧ g '' ball 0 1 ⊆ f '' ball 0 1 ∧ a < ‖deriv g 0‖ + ε := by
  have hb := norm_pos_iff.mpr (h.regular (mem_ball_self (zero_lt_one.trans hR)))
  obtain ⟨S,hS,r,hr,hgap⟩ := radii hb hR hε
  obtain ⟨s,hs,hcut⟩ := (h.mono hS.2.le).radial_cut hS.1 hr
  have ha := contraction_mem hs
  by_contra hbad
  have grow (n : ℕ) : ∃ f, SlitWord f (contraction s ^ n) ∧
      g '' ball 0 1 ⊆ f '' ball 0 1 := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact ⟨id,.empty,by rw [image_id]; exact hg.image_subset⟩
    | succ n ih =>
      obtain ⟨f,hf,hi⟩ := ih
      have hn : ‖deriv g 0‖ + ε ≤ contraction s ^ n :=
        le_of_not_gt fun hn => hbad ⟨f,_,hf,hi,hn⟩
      have hu : ‖deriv g 0‖ * S < ‖deriv f 0‖ * r := by
        rw [hf.linear_norm]
        exact hgap.trans_le (mul_le_mul_of_nonneg_right hn hr.1.le)
      obtain ⟨θ,_,ht⟩ := hcut f hf.disk hf.maps (hf.center.trans hg₀.symm) hu
      obtain ⟨l,hl,hmiss⟩ := elementary_cover hs θ
      rw [pow_succ]
      refine ⟨_,hf.insert hl ha,?_⟩
      intro w hw
      obtain ⟨z,hz,rfl⟩ := hi hw
      have hz' : z ∈ elementary l (contraction s) '' ball 0 1 := by
        by_contra he
        obtain ⟨t,htt,rfl⟩ := hmiss z hz he
        exact ht t htt hw
      obtain ⟨u,hu,rfl⟩ := hz'
      exact ⟨u,hu,rfl⟩
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (add_pos hb hε) ha.2
  obtain ⟨f,hf,hi⟩ := grow n
  exact hbad ⟨f,_,hf,hi,hn⟩

end SlitWord
end
end Grinshpan.Flow.Radial.Loewner
