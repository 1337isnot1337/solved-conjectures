import Mathlib
import Definitions.Def_Prove2MeRestrictedBases
import Theorems.Thm_U425_kern1
import Theorems.Thm_U425_kern2

set_option autoImplicit false

namespace U425
/-- alternating Taylor bounds for cosine and sine on the nonnegative axis -/
theorem tay (n : ℕ) : ∀ z : ℝ, 0 ≤ z →
    0 ≤ (-1 : ℝ)^(n+1) * (Real.cos z - ∑ i ∈ Finset.range (n+1), (-1 : ℝ)^i * z^(2*i) / (Nat.factorial (2*i) : ℝ)) ∧
    0 ≤ (-1 : ℝ)^(n+1) * (Real.sin z - ∑ i ∈ Finset.range (n+1), (-1 : ℝ)^i * z^(2*i+1) / (Nat.factorial (2*i+1) : ℝ)) := by
  -- the sine bound follows from the cosine bound
  have step : ∀ m : ℕ, (∀ z : ℝ, 0 ≤ z → 0 ≤ (-1 : ℝ)^(m+1) * (Real.cos z -
      ∑ i ∈ Finset.range (m+1), (-1 : ℝ)^i * z^(2*i) / (Nat.factorial (2*i) : ℝ))) →
      ∀ z : ℝ, 0 ≤ z → 0 ≤ (-1 : ℝ)^(m+1) * (Real.sin z -
      ∑ i ∈ Finset.range (m+1), (-1 : ℝ)^i * z^(2*i+1) / (Nat.factorial (2*i+1) : ℝ)) := by
    intro m hm z hz
    have hd : ∀ x : ℝ, HasDerivAt (fun z : ℝ => (-1 : ℝ)^(m+1) * (Real.sin z -
        ∑ i ∈ Finset.range (m+1), (-1 : ℝ)^i * z^(2*i+1) / (Nat.factorial (2*i+1) : ℝ)))
        ((-1 : ℝ)^(m+1) * (Real.cos x -
        ∑ i ∈ Finset.range (m+1), (-1 : ℝ)^i * x^(2*i) / (Nat.factorial (2*i) : ℝ))) x := by
      intro x
      refine HasDerivAt.const_mul _ ((Real.hasDerivAt_sin x).sub (HasDerivAt.fun_sum fun i _ => ?_))
      have h := ((hasDerivAt_pow (2*i+1) x).const_mul ((-1 : ℝ)^i)).div_const (Nat.factorial (2*i+1) : ℝ)
      refine h.congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      have h1 : (Nat.factorial (2*i) : ℝ) ≠ 0 := by positivity
      have h2 : (2*(i:ℝ)+1) ≠ 0 := by positivity
      field_simp
    have mono := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hd x).deriv]
        rw [interior_Ici] at hx
        exact hm x (le_of_lt hx))
    have := mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hz) hz
    simpa using this
  induction n with
  | zero =>
    have h0 : ∀ z : ℝ, 0 ≤ z → 0 ≤ (-1 : ℝ)^(0+1) * (Real.cos z -
        ∑ i ∈ Finset.range (0+1), (-1 : ℝ)^i * z^(2*i) / (Nat.factorial (2*i) : ℝ)) := by
      intro z _
      simp
      exact Real.cos_le_one z
    exact fun z hz => ⟨h0 z hz, step 0 h0 z hz⟩
  | succ m ih =>
    have h0 : ∀ z : ℝ, 0 ≤ z → 0 ≤ (-1 : ℝ)^(m+1+1) * (Real.cos z -
        ∑ i ∈ Finset.range (m+1+1), (-1 : ℝ)^i * z^(2*i) / (Nat.factorial (2*i) : ℝ)) := by
      intro z hz
      have hd : ∀ x : ℝ, HasDerivAt (fun z : ℝ => (-1 : ℝ)^(m+1+1) * (Real.cos z -
          ∑ i ∈ Finset.range (m+1+1), (-1 : ℝ)^i * z^(2*i) / (Nat.factorial (2*i) : ℝ)))
          ((-1 : ℝ)^(m+1) * (Real.sin x -
          ∑ i ∈ Finset.range (m+1), (-1 : ℝ)^i * x^(2*i+1) / (Nat.factorial (2*i+1) : ℝ))) x := by
        intro x
        have hs : HasDerivAt (fun z : ℝ => ∑ i ∈ Finset.range (m+1+1),
            (-1 : ℝ)^i * z^(2*i) / (Nat.factorial (2*i) : ℝ))
            (-∑ i ∈ Finset.range (m+1), (-1 : ℝ)^i * x^(2*i+1) / (Nat.factorial (2*i+1) : ℝ)) x := by
          have h1 : (fun z : ℝ => ∑ i ∈ Finset.range (m+1+1),
              (-1 : ℝ)^i * z^(2*i) / (Nat.factorial (2*i) : ℝ)) = fun z : ℝ =>
              (∑ i ∈ Finset.range (m+1), (-1 : ℝ)^(i+1) * z^(2*i+2) / (Nat.factorial (2*i+2) : ℝ)) + 1 := by
            funext z
            rw [Finset.sum_range_succ']
            simp [mul_add]
          rw [h1, ← Finset.sum_neg_distrib]
          refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun i _ => ?_)
          have h := ((hasDerivAt_pow (2*i+2) x).const_mul ((-1 : ℝ)^(i+1))).div_const (Nat.factorial (2*i+2) : ℝ)
          refine h.congr_deriv ?_
          rw [Nat.factorial_succ (2*i+1)]
          push_cast
          have h1 : (Nat.factorial (2*i+1) : ℝ) ≠ 0 := by positivity
          have h2 : (2*(i:ℝ)+1+1) ≠ 0 := by positivity
          rw [pow_succ (-1 : ℝ) i]
          field_simp
          ring
        have h := ((Real.hasDerivAt_cos x).sub hs).const_mul ((-1 : ℝ)^(m+1+1))
        refine h.congr_deriv ?_
        rw [pow_succ (-1 : ℝ) (m+1)]
        ring
      have mono := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hd x).deriv]
          rw [interior_Ici] at hx
          exact (ih x (le_of_lt hx)).2)
      have := mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hz) hz
      have e : (-1 : ℝ)^(m+1+1) * (Real.cos 0 -
          ∑ i ∈ Finset.range (m+1+1), (-1 : ℝ)^i * (0:ℝ)^(2*i) / (Nat.factorial (2*i) : ℝ)) = 0 := by
        rw [Finset.sum_range_succ']
        simp
      simp only [e] at this
      exact this
    exact fun z hz => ⟨h0 z hz, step (m+1) h0 z hz⟩

theorem cosT3 (z : ℝ) (hz : 0 ≤ z) : Real.cos z ≤ (1*z^0 - (1/2)*z^2 + (1/24)*z^4) := by
  have h := (tay 2 z hz).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem cosT4 (z : ℝ) (hz : 0 ≤ z) : (1*z^0 - (1/2)*z^2 + (1/24)*z^4 - (1/720)*z^6) ≤ Real.cos z := by
  have h := (tay 3 z hz).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem sinT3 (z : ℝ) (hz : 0 ≤ z) : Real.sin z ≤ (1*z^1 - (1/6)*z^3 + (1/120)*z^5) := by
  have h := (tay 2 z hz).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem sinT4 (z : ℝ) (hz : 0 ≤ z) : (1*z^1 - (1/6)*z^3 + (1/120)*z^5 - (1/5040)*z^7) ≤ Real.sin z := by
  have h := (tay 3 z hz).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem sinT6 (z : ℝ) (hz : 0 ≤ z) : (1*z^1 - (1/6)*z^3 + (1/120)*z^5 - (1/5040)*z^7 + (1/362880)*z^9 - (1/39916800)*z^11) ≤ Real.sin z := by
  have h := (tay 5 z hz).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem p_G_0 (c : ℝ) (h0 : (1829/2500) ≤ c) (h1 : c ≤ (4329/5000)) :
    0 ≤ 4*(4*c^3-3*c)^3 - 3*(4*c^3-3*c) + 22/15*(2*(2*c^2-1)^2-1) - 3/4*(2*(4*c^3-3*c)^2-1) + 41/100 := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (4210388288826468123045735563264/7520232212131345750068663)*u^0*v^9
      + (1011416957060966571716673177714688/7520232212131345750068663)*u^1*v^8
      + (7477766111808077080140465090789376/7520232212131345750068663)*u^2*v^7
      + (23948157976706309439150895797174272/7520232212131345750068663)*u^3*v^6
      + (14272265919727059277420990913773568/2506744070710448583356221)*u^4*v^5
      + (4216951921923816647857286801580032/683657473830122340915333)*u^5*v^4
      + (30921877245661577168365530421366784/7520232212131345750068663)*u^6*v^3
      + (12259219598705199031903556836487168/7520232212131345750068663)*u^7*v^2
      + (870941641934115196891692762373632/2506744070710448583356221)*u^8*v^1
      + (228212682286992275990323664982272/7520232212131345750068663)*u^9*v^0 := by
    intro u v hu hv
    positivity
  have h := key (c - (1829/2500)) ((4329/5000) - c) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem p_G_1 (c : ℝ) (h0 : (4329/5000) ≤ c) (h1 : c ≤ (9329/10000)) :
    0 ≤ 4*(4*c^3-3*c)^3 - 3*(4*c^3-3*c) + 22/15*(2*(2*c^2-1)^2-1) - 3/4*(2*(4*c^3-3*c)^2-1) + 41/100 := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (116844893330940045307045716470923264/7520232212131345750068663)*u^0*v^9
      + (302840959654096713477432376951504896/2506744070710448583356221)*u^1*v^8
      + (3007018296375603491400517811179749376/7520232212131345750068663)*u^2*v^7
      + (4119667808353658691392024377229312/5650061767191093726573)*u^3*v^6
      + (5930641039437851097028729728356040704/7520232212131345750068663)*u^4*v^5
      + (1259669007648953299347946877690486784/2506744070710448583356221)*u^5*v^4
      + (1292104475608307647975207824654966784/7520232212131345750068663)*u^6*v^3
      + (174684239409250502865418956204167168/7520232212131345750068663)*u^7*v^2
      + (2996204762276836192238556890640896/7520232212131345750068663)*u^8*v^1
      + (4112917203038304625022983347542272/7520232212131345750068663)*u^9*v^0 := by
    intro u v hu hv
    positivity
  have h := key (c - (4329/5000)) ((9329/10000) - c) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem p_G_2 (c : ℝ) (h0 : (9329/10000) ≤ c) (h1 : c ≤ 1) :
    0 ≤ 4*(4*c^3-3*c)^3 - 3*(4*c^3-3*c) + 22/15*(2*(2*c^2-1)^2-1) - 3/4*(2*(4*c^3-3*c)^2-1) + 41/100 := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (4112917203038304625022983347542272/7520232212131345750068663)*u^0*v^9
      + (71036304892412647058175143365120000/7520232212131345750068663)*u^1*v^8
      + (239668346816778996597637216000000000/2506744070710448583356221)*u^2*v^7
      + (3581780303187934446625384000000000000/7520232212131345750068663)*u^3*v^6
      + (9896570773849409872960000000000000000/7520232212131345750068663)*u^4*v^5
      + (1497480047002074320000000000000000000/683657473830122340915333)*u^5*v^4
      + (17026732376675200000000000000000000000/7520232212131345750068663)*u^6*v^3
      + (3581227995000000000000000000000000000/2506744070710448583356221)*u^7*v^2
      + (3802360000000000000000000000000000000/7520232212131345750068663)*u^8*v^1
      + (580000000000000000000000000000000000/7520232212131345750068663)*u^9*v^0 := by
    intro u v hu hv
    positivity
  have h := key (c - (9329/10000)) (1 - c) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem p_G (c : ℝ) (h0 : (1829/2500) ≤ c) (h1 : c ≤ 1) :
    0 ≤ 4*(4*c^3-3*c)^3 - 3*(4*c^3-3*c) + 22/15*(2*(2*c^2-1)^2-1) - 3/4*(2*(4*c^3-3*c)^2-1) + 41/100 := by
  rcases le_total c (4329/5000) with h2 | h2
  · exact p_G_0 c (by linarith) h2
  rcases le_total c (9329/10000) with h3 | h3
  · exact p_G_1 c (by linarith) h3
  exact p_G_2 c (by linarith) h1

theorem p_F (w : ℝ) (h0 : (1/4) ≤ w) (h1 : w ≤ (1253/500)) :
    0 ≤ (194/1000 - 1/1000000)*(w + 10995/1000) - 806/1000*(1 - 1/2*w^2 + 1/24*w^4) - 19/1000*(4/81)*(w + 10996/1000)^3 - 1/1000 := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (10540054286603/4196347024637952)*u^0*v^4
      + (13957521738659/1049086756159488)*u^1*v^3
      + (66673623057659/699391170772992)*u^2*v^2
      + (152635096478483/1049086756159488)*u^3*v^1
      + (14357669915656639/524543378079744000)*u^4*v^0 := by
    intro u v hu hv
    positivity
  have h := key (w - (1/4)) ((1253/500) - w) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem kernG (x : ℝ) (h : |x| ≤ 1/2) :
    -(41/100) ≤ Real.cos (27/2*x) + 22/15 * Real.cos (6*x) - 3/4 * Real.cos (9*x) := by
  have hc : (1829/2500:ℝ) ≤ Real.cos (3/2*x) := by
    have h1 : 3/2*|x| ≤ 3/4 := by linarith
    have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ 3/2*|x|)
      (by linarith [Real.pi_gt_three]) h1
    have h3 := cosT4 (3/4) (by norm_num)
    have h4 : Real.cos (3/2*|x|) = Real.cos (3/2*x) := by
      rw [← Real.cos_abs (3/2*x), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
    rw [h4] at h2
    refine le_trans ?_ (h3.trans h2)
    norm_num
  have h1 := Real.cos_le_one (3/2*x)
  have p := p_G _ hc h1
  have e3 : Real.cos (9/2*x) = 4 * Real.cos (3/2*x)^3 - 3 * Real.cos (3/2*x) := by
    rw [← Real.cos_three_mul]; ring_nf
  have e9 : Real.cos (27/2*x) = 4 * Real.cos (9/2*x)^3 - 3 * Real.cos (9/2*x) := by
    rw [← Real.cos_three_mul]; ring_nf
  have e6 : Real.cos (9*x) = 2 * Real.cos (9/2*x)^2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  have e2 : Real.cos (3*x) = 2 * Real.cos (3/2*x)^2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  have e4 : Real.cos (6*x) = 2 * Real.cos (3*x)^2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  rw [e9, e6, e4, e2, e3]
  linarith

theorem kern3 (x : ℝ) (h : |x| ≤ 1/2) : Real.cos (6*x) ≤ 2 * Real.cos (3*x) - 1 := by
  have e4 : Real.cos (6*x) = 2 * Real.cos (3*x)^2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  have h' := abs_le.1 h
  have h0 : 0 ≤ Real.cos (3*x) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have h1 := Real.cos_le_one (3*x)
  rw [e4]; nlinarith

/-! special values -/

theorem sin3 : Real.sin 3 ≤ 142/1000 ∧ 0 ≤ Real.sin 3 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  rw [← Real.sin_pi_sub 3]
  exact ⟨(Real.sin_le (by linarith)).trans (by linarith),
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)⟩

theorem sin9 : Real.sin 9 ≤ 4122/10000 ∧ 0 ≤ Real.sin 9 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have e : Real.sin 9 = Real.sin (3*Real.pi - 9) := by
    rw [show 3*Real.pi - 9 = (Real.pi - 9) + 2*Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi_sub]
  rw [e]
  have h := Real.sin_le_sin_of_le_of_le_pi_div_two (x := 3*Real.pi - 9) (y := 424779/1000000)
    (by linarith) (by linarith) (by linarith)
  have h2 := sinT3 (424779/1000000) (by norm_num)
  exact ⟨h.trans (h2.trans (by norm_num)),
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)⟩

theorem sin6 : -(27943/100000) ≤ Real.sin 6 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have e : Real.sin 6 = -Real.sin (2*Real.pi - 6) := by
    rw [Real.sin_two_pi_sub, neg_neg]
  rw [e]
  have h := Real.sin_le_sin_of_le_of_le_pi_div_two (x := 2*Real.pi - 6) (y := 283187/1000000)
    (by linarith) (by linarith) (by linarith)
  have h2 := sinT3 (283187/1000000) (by norm_num)
  refine neg_le_neg (h.trans (h2.trans (by norm_num)))

theorem sin45 : Real.sin (9/2) ≤ -(97752/100000) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have e : Real.sin (9/2) = -Real.sin (9/2 - Real.pi) := by
    rw [Real.sin_sub_pi, neg_neg]
  rw [e]
  have h := Real.sin_le_sin_of_le_of_le_pi_div_two (x := 1358407/1000000) (y := 9/2 - Real.pi)
    (by linarith) (by linarith) (by linarith)
  have h2 := sinT6 (1358407/1000000) (by norm_num)
  refine neg_le_neg (le_trans (by norm_num) (h2.trans h))

theorem sin135 : 803/1000 ≤ Real.sin (27/2) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have e : Real.sin (27/2) = Real.sin (27/2 - 4*Real.pi) := by
    rw [show 27/2 - 4*Real.pi = (27/2 - 2*Real.pi) - 2*Real.pi by ring, Real.sin_sub_two_pi,
      Real.sin_sub_two_pi]
  rw [e]
  have h := Real.sin_le_sin_of_le_of_le_pi_div_two (x := 933628/1000000) (y := 27/2 - 4*Real.pi)
    (by linarith) (by linarith) (by linarith)
  have h2 := sinT4 (933628/1000000) (by norm_num)
  exact le_trans (by norm_num) (h2.trans h)

/-- the function F stays positive on the whole window -/
theorem Fpos (t : ℝ) (h6 : 6 ≤ t) (h13 : t ≤ 27/2) :
    1/1000000 < 194/1000 + 806/1000 * Real.sin t / t - 19/1000 * (t/(9/2))^2 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have ht : 0 < t := by linarith
  have e : Real.sin t = -Real.cos (t - 7*Real.pi/2) := by
    rw [show t - 7*Real.pi/2 = ((t + Real.pi/2) - 2*Real.pi) - 2*Real.pi by ring, Real.cos_sub_two_pi,
      Real.cos_sub_two_pi, Real.cos_add_pi_div_two, neg_neg]
  have key : 0 < 194/1000*t + 806/1000 * Real.sin t - 19/1000*(4/81)*t^3 - t/1000000 := by
    rw [e]
    rcases le_total t (45/4) with h | h
    · have := Real.cos_le_one (t - 7*Real.pi/2)
      linarith [mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 h), mul_nonneg (mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 h)) ht.le]
    · set w := t - 7*Real.pi/2 with hw
      have w0 : 0 ≤ w := by rw [hw]; linarith
      have hc := cosT3 w w0
      have w1 : t - 10996/1000 ≤ w := by rw [hw]; linarith
      have w2 : w ≤ t - 10995/1000 := by rw [hw]; linarith
      have w3 : w ≤ 2506/1000 := by linarith
      have tw : t ≤ w + 10996/1000 := by linarith
      have t3 : t^3 ≤ (w + 10996/1000)^3 := pow_le_pow_left₀ ht.le tw 3
      have q := p_F w (by linarith) (by linarith)
      linarith
  have e2 : 194/1000 + 806/1000 * Real.sin t / t - 19/1000 * (t/(9/2))^2 - 1/1000000 =
      (194/1000*t + 806/1000 * Real.sin t - 19/1000*(4/81)*t^3 - t/1000000) / t := by
    field_simp
    ring
  have := div_pos key ht
  linarith

/-! averages over the clipped, centred set -/

noncomputable def M (A : Finset ℕ) (y : ℕ → ℝ) (f : ℝ → ℝ) : ℝ := (∑ i ∈ A, f (y i)) / (A.card : ℝ)

theorem M_mono (A : Finset ℕ) (y : ℕ → ℝ) (hy : ∀ i ∈ A, |y i| ≤ 1/2) (f g : ℝ → ℝ)
    (h : ∀ z, |z| ≤ 1/2 → f z ≤ g z) : M A y f ≤ M A y g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi => h _ (hy i hi)) (Nat.cast_nonneg _)

theorem M_add (A : Finset ℕ) (y : ℕ → ℝ) (f g : ℝ → ℝ) :
    M A y (fun z => f z + g z) = M A y f + M A y g := by
  unfold M; rw [Finset.sum_add_distrib, add_div]

theorem M_smul (A : Finset ℕ) (y : ℕ → ℝ) (c : ℝ) (f : ℝ → ℝ) :
    M A y (fun z => c * f z) = c * M A y f := by
  unfold M; rw [← Finset.mul_sum, mul_div_assoc]

theorem M_const (A : Finset ℕ) (y : ℕ → ℝ) (hA : 0 < A.card) (c : ℝ) : M A y (fun _ => c) = c := by
  unfold M
  have : (A.card : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const, nsmul_eq_mul]; field_simp

theorem M_abs (A : Finset ℕ) (y : ℕ → ℝ) (f : ℝ → ℝ) : |M A y f| ≤ M A y (fun z => |f z|) := by
  unfold M
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg A.card : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem M_mul (A : Finset ℕ) (y : ℕ → ℝ) (f g : ℝ → ℝ) :
    M A y f * M A y g = (∑ i ∈ A, ∑ k ∈ A, f (y i) * g (y k)) / (A.card : ℝ)^2 := by
  unfold M
  rw [div_mul_div_comm, Finset.sum_mul_sum, sq]

theorem Lbound (A : Finset ℕ) (y : ℕ → ℝ) (hA : 0 < A.card) (hy : ∀ i ∈ A, |y i| ≤ 1/2)
    (hY : |M A y (fun z => z)| ≤ 98/1000) :
    0 < M A y (fun z => z * Real.sin (9/2*z)) + 2/9 * M A y (fun z => Real.cos (9/2*z)) ∧
    29/1000 + (M A y (fun z => z * Real.cos (9/2*z)))^2 ≤
      (M A y (fun z => z * Real.sin (9/2*z)) + 2/9 * M A y (fun z => Real.cos (9/2*z)))^2 := by
  set W := M A y (fun z => 833/25000 + |z * (Real.cos (9/2*z) + 17/50)|) with hW
  have hWe : W = 833/25000 + M A y (fun z => |z * (Real.cos (9/2*z) + 17/50)|) := by
    rw [hW, M_add, M_const A y hA]
  have hC : |M A y (fun z => z * Real.cos (9/2*z))| ≤ W := by
    have e : M A y (fun z => z * (Real.cos (9/2*z) + 17/50)) =
        M A y (fun z => z * Real.cos (9/2*z)) + 17/50 * M A y (fun z => z) := by
      rw [← M_smul, ← M_add]; congr 1; funext z; ring
    have h := M_abs A y (fun z => z * (Real.cos (9/2*z) + 17/50))
    rw [e] at h
    have h1 := abs_le.1 h
    have h2 := abs_le.1 hY
    rw [hWe]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hW0 : 0 ≤ W := (abs_nonneg _).trans hC
  set s := Real.sqrt (29/1000 + W^2) with hs
  have hs2 : s^2 = 29/1000 + W^2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have e : M A y (fun z => z * Real.sin (9/2*z)) + 2/9 * M A y (fun z => Real.cos (9/2*z)) =
      M A y (fun z => z * Real.sin (9/2*z) + 2/9 * Real.cos (9/2*z)) := by
    rw [← M_smul, ← M_add]
  rw [e]
  have key : 29/1000 + W * W ≤ s * M A y (fun z => z * Real.sin (9/2*z) + 2/9 * Real.cos (9/2*z)) := by
    have e2 : 29/1000 + W * W = M A y (fun z => 29/1000 + W * (833/25000 + |z * (Real.cos (9/2*z) + 17/50)|)) := by
      rw [M_add, M_const A y hA, M_smul]
    rw [e2, ← M_smul]
    refine M_mono A y hy _ _ fun z hz => ?_
    obtain ⟨k1, k2⟩ := kern1 z hz
    set a := z * Real.sin (9/2*z) + 2/9 * Real.cos (9/2*z)
    set v := 833/25000 + |z * (Real.cos (9/2*z) + 17/50)| with hv
    have hv0 : 0 ≤ v := by positivity
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, hs2]
    linarith [sq_nonneg (W - v), mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ 29/1000 + W^2)]
  have hge : s ≤ M A y (fun z => z * Real.sin (9/2*z) + 2/9 * Real.cos (9/2*z)) := by
    refine le_of_mul_le_mul_left ?_ hs0
    linarith
  refine ⟨hs0.trans_le hge, ?_⟩
  have h1 := pow_le_pow_left₀ hs0.le hge 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hC 2
  rw [sq_abs] at h2
  linarith

theorem ctrl (C S C1 S1 F X : ℝ) (h1 : 2*(C1*C - S1*S) - 2/9*(2*S*C) = F)
    (h2 : F^2 ≤ 1092/10000 * X) (h4 : 0 < S1 + 2/9*C) (h3 : 29/1000 + C1^2 ≤ (S1 + 2/9*C)^2) :
    S^2 ≤ C^2 + X := by
  have hX : 0 ≤ X := by linarith [sq_nonneg F]
  have hq : (F/2)^2 ≤ 29/1000 * X := by linarith
  have e : (S1 + 2/9*C) * S = C * C1 - F/2 := by linarith
  have a : ((S1 + 2/9*C) * S)^2 ≤ (29/1000 + C1^2) * (C^2 + X) := by
    rw [e]
    linarith [mul_nonneg (sq_nonneg C1) (sub_nonneg.2 hq), sq_nonneg (C1*(F/2) + 29/1000*C)]
  have b : (29/1000 + C1^2) * (C^2 + X) ≤ (S1 + 2/9*C)^2 * (C^2 + X) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  rw [mul_pow] at a
  exact le_of_mul_le_mul_left (a.trans b) (by positivity)

theorem phase (J : Finset ℕ) (e x : ℕ → ℝ) (t : ℝ) :
    (∑ j ∈ J, e j * Real.cos (t * x j))^2 + (∑ j ∈ J, e j * Real.sin (t * x j))^2 ≤
      (∑ j ∈ J, |e j|)^2 := by
  set p := ∑ j ∈ J, e j * Real.cos (t * x j)
  set q := ∑ j ∈ J, e j * Real.sin (t * x j)
  set s := Real.sqrt (p^2 + q^2)
  have hs2 : s^2 = p^2 + q^2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h : p^2 + q^2 ≤ s * ∑ j ∈ J, |e j| := by
    have e1 : p^2 + q^2 = ∑ j ∈ J, e j * (p * Real.cos (t * x j) + q * Real.sin (t * x j)) := by
      have : ∑ j ∈ J, e j * (p * Real.cos (t * x j) + q * Real.sin (t * x j)) = p * p + q * q := by
        conv_rhs => rw [show p * p + q * q = p * (∑ j ∈ J, e j * Real.cos (t * x j)) +
          q * (∑ j ∈ J, e j * Real.sin (t * x j)) from rfl]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]; ring
    rw [e1, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : |p * Real.cos (t * x j) + q * Real.sin (t * x j)| ≤ s := by
      refine Real.abs_le_sqrt ?_
      have h2 : p^2 + q^2 = (p^2 + q^2) * (Real.sin (t * x j)^2 + Real.cos (t * x j)^2) := by
        rw [Real.sin_sq_add_cos_sq, mul_one]
      rw [h2]
      linarith [sq_nonneg (p * Real.sin (t * x j) - q * Real.cos (t * x j))]
    calc _ ≤ |e j * (p * Real.cos (t * x j) + q * Real.sin (t * x j))| := le_abs_self _
      _ = |e j| * |p * Real.cos (t * x j) + q * Real.sin (t * x j)| := abs_mul _ _
      _ ≤ |e j| * s := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = _ := mul_comm _ _
  have hT : 0 ≤ ∑ j ∈ J, |e j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h5 : s ≤ ∑ j ∈ J, |e j| := by
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0]; exact hT
    · refine le_of_mul_le_mul_left ?_ h0
      rw [← sq, hs2]; exact h
  rw [← hs2]
  exact pow_le_pow_left₀ hs0 h5 2

set_option maxHeartbeats 1000000 in
theorem core_aux (A : Finset ℕ) (y : ℕ → ℝ) (hA : 0 < A.card) (hy : ∀ i ∈ A, |y i| ≤ 1/2)
    (J : Finset ℕ) (x e : ℕ → ℝ) (hx : ∀ j ∈ J, |x j| ≤ 1) (δ : ℝ)
    (hconv : ∀ g : ℝ → ℝ, (∑ i ∈ A, ∑ k ∈ A, g (y i + y k)) / (A.card : ℝ)^2 =
      δ * ∑ j ∈ J, g (x j) + ∑ j ∈ J, e j * g (x j))
    (hodd : ∀ g : ℝ → ℝ, (∀ z, g (-z) = - g z) → ∑ j ∈ J, g (x j) = 0)
    (hcos : ∀ t : ℝ, 3 ≤ t → t ≤ 27/2 →
      |δ * ∑ j ∈ J, Real.cos (t * x j) - 806/1000 * Real.sin t / t| ≤ 1/10000000)
    (he : ∑ j ∈ J, e j = 194/1000)
    (hlam : ∑ j ∈ J, (|e j| - e j) ≤ 4/100000) : False := by
  have hXi : ∑ j ∈ J, |e j| ≤ 19404/100000 := by
    rw [Finset.sum_sub_distrib] at hlam; linarith
  -- the transforms
  set C : ℝ → ℝ := fun t => M A y (fun z => Real.cos (t*z)) with hCdef
  set S : ℝ → ℝ := fun t => M A y (fun z => Real.sin (t*z)) with hSdef
  set d : ℝ → ℝ := fun t => δ * ∑ j ∈ J, Real.cos (t * x j) with hddef
  have cC : ∀ t, C t ^2 - S t ^2 = d t + ∑ j ∈ J, e j * Real.cos (t * x j) := by
    intro t
    have h := hconv (fun z => Real.cos (t*z))
    rw [← h, sq, sq, hCdef, hSdef]
    simp only
    rw [M_mul, M_mul, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, Real.cos_add]
  have cS : ∀ t, 2 * S t * C t = ∑ j ∈ J, e j * Real.sin (t * x j) := by
    intro t
    have h := hconv (fun z => Real.sin (t*z))
    rw [hodd (fun z => Real.sin (t*z)) (fun z => by rw [mul_neg, Real.sin_neg]), mul_zero, zero_add] at h
    rw [← h, show 2 * S t * C t = S t * C t + C t * S t by ring, hCdef, hSdef]
    simp only
    rw [M_mul, M_mul, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, Real.sin_add]
  set C1 := M A y (fun z => z * Real.cos (9/2*z)) with hC1
  set S1 := M A y (fun z => z * Real.sin (9/2*z)) with hS1
  have cD : 2 * (C1 * C (9/2) - S1 * S (9/2)) = ∑ j ∈ J, e j * (x j * Real.cos (9/2 * x j)) := by
    have h := hconv (fun z => z * Real.cos (9/2*z))
    rw [hodd (fun z => z * Real.cos (9/2*z)) (fun z => by rw [mul_neg, Real.cos_neg]; ring),
      mul_zero, zero_add] at h
    rw [← h, show 2 * (C1 * C (9/2) - S1 * S (9/2)) =
      (C1 * C (9/2) + C (9/2) * C1) - (S1 * S (9/2) + S (9/2) * S1) by ring, hCdef, hSdef, hC1, hS1]
    simp only
    rw [M_mul, M_mul, M_mul, M_mul, ← add_div, ← add_div, ← sub_div, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, Real.cos_add]
    ring
  have cY : 2 * M A y (fun z => z) = ∑ j ∈ J, e j * x j := by
    have h := hconv (fun z => z)
    rw [hodd (fun z => z) (fun z => rfl), mul_zero, zero_add] at h
    have h1 := M_const A y hA 1
    rw [← h, show 2 * M A y (fun z => z) = M A y (fun z => z) * M A y (fun _ => 1) +
      M A y (fun _ => 1) * M A y (fun z => z) by rw [h1]; ring, M_mul, M_mul, ← add_div,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hY : |M A y (fun z => z)| ≤ 98/1000 := by
    have h : |∑ j ∈ J, e j * x j| ≤ ∑ j ∈ J, |e j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hx j hj)
    rw [← cY, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    linarith
  obtain ⟨L0, L1⟩ := Lbound A y hA hy hY
  -- upper bounds at 3 and 9
  have up : ∀ t, C t ^2 ≤ |d t| + 19404/100000 := by
    intro t
    have h := phase J e x t
    rw [← cS t] at h
    have h1 := cC t
    set p := ∑ j ∈ J, e j * Real.cos (t * x j)
    set T := ∑ j ∈ J, |e j|
    have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hp : |p| ≤ T := abs_le_of_sq_le_sq (by linarith [sq_nonneg (2 * S t * C t)]) hT
    have h2 : d t * p ≤ |d t| * T := by
      calc d t * p ≤ |d t * p| := le_abs_self _
        _ = |d t| * |p| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    have h3 : (C t^2 + S t^2)^2 ≤ (|d t| + T)^2 := by
      have e1 : (C t^2 + S t^2)^2 = (C t^2 - S t^2)^2 + (2 * S t * C t)^2 := by ring
      rw [e1, h1]
      linarith [sq_abs (d t)]
    have h4 := (sq_le_sq₀ (by positivity) (by positivity)).1 h3
    linarith [sq_nonneg (S t)]
  -- lower bound on the window
  have low : ∀ t, 6 ≤ t → t ≤ 27/2 →
      194/1000 + 806/1000 * Real.sin t / t - 1/10000000 - 19/1000 * (t/(9/2))^2 ≤ C t ^2 := by
    intro t h6 h13
    have ht : 0 < t := by linarith
    have hsum : ∀ s : ℝ, ∑ j ∈ J, e j * Real.cos (s * x j) =
        194/1000 - ∑ j ∈ J, e j * (1 - Real.cos (s * x j)) := by
      intro s
      rw [← he, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hXE : ∀ s : ℝ, 0 ≤ ∑ j ∈ J, |e j| * (1 - Real.cos (s * x j)) - ∑ j ∈ J, e j * (1 - Real.cos (s * x j)) ∧
        ∑ j ∈ J, |e j| * (1 - Real.cos (s * x j)) - ∑ j ∈ J, e j * (1 - Real.cos (s * x j)) ≤ 8/100000 := by
      intro s
      rw [← Finset.sum_sub_distrib]
      constructor
      · refine Finset.sum_nonneg fun j _ => ?_
        have h1 := le_abs_self (e j)
        have h2 := Real.cos_le_one (s * x j)
        linarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
      · have : ∑ j ∈ J, (|e j| * (1 - Real.cos (s * x j)) - e j * (1 - Real.cos (s * x j))) ≤
            ∑ j ∈ J, 2 * (|e j| - e j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 := le_abs_self (e j)
          have h2 := Real.neg_one_le_cos (s * x j)
          linarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : 0 ≤ 1 + Real.cos (s * x j))]
        rw [← Finset.mul_sum] at this
        linarith
    set X := ∑ j ∈ J, |e j| * ((1 - Real.cos (9/2 * x j)) - (9/2/t)^2 * (1 - Real.cos (t * x j))) with hXdef
    have hX : X = ∑ j ∈ J, |e j| * (1 - Real.cos (9/2 * x j)) -
        (9/2/t)^2 * ∑ j ∈ J, |e j| * (1 - Real.cos (t * x j)) := by
      rw [hXdef, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hF : (∑ j ∈ J, e j * (x j * Real.cos (9/2 * x j) - 2/9 * Real.sin (9/2 * x j)))^2 ≤
        1092/10000 * X := by
      have cs := Finset.sum_mul_sq_le_sq_mul_sq J (fun j => Real.sqrt |e j|)
        (fun j => Real.sqrt |e j| * |x j * Real.cos (9/2 * x j) - 2/9 * Real.sin (9/2 * x j)|)
      have a1 : ∑ j ∈ J, Real.sqrt |e j| ^2 = ∑ j ∈ J, |e j| :=
        Finset.sum_congr rfl fun j _ => Real.sq_sqrt (abs_nonneg _)
      have a2 : ∑ j ∈ J, (Real.sqrt |e j| * |x j * Real.cos (9/2 * x j) - 2/9 * Real.sin (9/2 * x j)|)^2
          ≤ 14/25 * X := by
        rw [hXdef, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
        have k := mul_le_mul_of_nonneg_left (kern2 (x j) t (hx j hj) h6) (abs_nonneg (e j))
        linarith
      have a3 : ∑ j ∈ J, Real.sqrt |e j| * (Real.sqrt |e j| * |x j * Real.cos (9/2 * x j) - 2/9 * Real.sin (9/2 * x j)|)
          = ∑ j ∈ J, |e j * (x j * Real.cos (9/2 * x j) - 2/9 * Real.sin (9/2 * x j))| :=
        Finset.sum_congr rfl fun j _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), abs_mul]
      rw [a1, a3] at cs
      have a4 := pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs
        (fun j => e j * (x j * Real.cos (9/2 * x j) - 2/9 * Real.sin (9/2 * x j))) J) 2
      rw [sq_abs] at a4
      have hT : 0 ≤ ∑ j ∈ J, |e j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hN : 0 ≤ ∑ j ∈ J, (Real.sqrt |e j| * |x j * Real.cos (9/2 * x j) - 2/9 * Real.sin (9/2 * x j)|)^2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have a5 := mul_le_mul hXi a2 hN (by norm_num)
      have hX0 : 0 ≤ X := by linarith
      linarith
    have hS := ctrl (C (9/2)) (S (9/2)) C1 S1 _ X (by
      rw [cS, cD, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring) hF L0 L1
    have b1 := cC (9/2)
    have b2 := cC t
    rw [hsum] at b1 b2
    have b3 := hXE (9/2)
    have b4 := hXE t
    have b5 := abs_le.1 (hcos (9/2) (by norm_num) (by norm_num))
    have b6 := abs_le.1 (hcos t (by linarith) h13)
    have b7 := sin45
    set Xt := ∑ j ∈ J, |e j| * (1 - Real.cos (t * x j))
    have b8 : (9/2/t)^2 * Xt ≤ 19/1000 := by
      have : 806/1000 * Real.sin (9/2) / (9/2) ≤ 806/1000 * (-(97752/100000)) / (9/2) := by
        linarith
      have b9 : d (9/2) ≤ 806/1000 * Real.sin (9/2) / (9/2) + 1/10000000 := by
        have := b5.2; simp only [hddef]; linarith
      linarith [b3.2]
    have b10 : Xt ≤ 19/1000 * (t/(9/2))^2 := by
      have e1 : Xt = (t/(9/2))^2 * ((9/2/t)^2 * Xt) := by field_simp
      rw [e1, mul_comm (19/1000 : ℝ)]
      exact mul_le_mul_of_nonneg_left b8 (sq_nonneg _)
    have b11 : 806/1000 * Real.sin t / t - 1/10000000 ≤ d t := by
      have := b6.1; simp only [hddef]; linarith
    linarith [sq_nonneg (S t), b4.1]
  -- signs
  have hcont : Continuous C := by
    simp only [hCdef, M]
    fun_prop
  have n3 : C 3 < 1/2 := by
    have h := up 3
    have h1 := abs_le.1 (hcos 3 le_rfl (by norm_num))
    have h2 := sin3
    have h3 : |d 3| ≤ 806/1000 * (142/1000) / 3 + 1/10000000 := by
      simp only [hddef]
      exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith)
  have n9 : -(481/1000) < C 9 := by
    have h := up 9
    have h1 := abs_le.1 (hcos 9 (by norm_num) (by norm_num))
    have h2 := sin9
    have h3 : |d 9| ≤ 806/1000 * (4122/10000) / 9 + 1/10000000 := by
      simp only [hddef]
      exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have h4 : -C 9 < 481/1000 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith)
    linarith
  have n6 : C 6 < 0 := by
    have h : C 6 ≤ M A y (fun z => 2 * Real.cos (3*z) + -1) :=
      M_mono A y hy _ _ fun z hz => by linarith [kern3 z hz]
    rw [M_add, M_smul, M_const A y hA] at h
    have : M A y (fun z => Real.cos (3*z)) = C 3 := rfl
    linarith
  have n6' : C 6 < -(35/100) := by
    have h := low 6 le_rfl (by norm_num)
    have h1 := sin6
    have h2 : (35/100:ℝ)^2 < (-C 6)^2 := by linarith
    have h3 := lt_of_pow_lt_pow_left₀ 2 (by linarith) h2
    linarith
  have n13 : C (27/2) < 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨t, ht, h0⟩ := intermediate_value_Icc (by norm_num : (6:ℝ) ≤ 27/2) hcont.continuousOn
      (Set.mem_Icc.2 ⟨n6.le, hc⟩)
    have h := low t ht.1 ht.2
    have h1 := Fpos t ht.1 ht.2
    rw [h0] at h
    linarith
  have n13' : C (27/2) < -(266/1000) := by
    have h := low (27/2) (by norm_num) le_rfl
    have h1 := sin135
    have h2 : (266/1000:ℝ)^2 < (-C (27/2))^2 := by linarith
    have h3 := lt_of_pow_lt_pow_left₀ 2 (by linarith) h2
    linarith
  have hG : -(41/100) ≤ M A y (fun z => Real.cos (27/2*z) + (22/15 * Real.cos (6*z) + -(3/4) * Real.cos (9*z))) := by
    rw [← M_const A y hA (-(41/100))]
    exact M_mono A y hy _ _ fun z hz => by linarith [kernG z hz]
  rw [M_add, M_add, M_smul, M_smul] at hG
  have r1 : M A y (fun z => Real.cos (27/2*z)) = C (27/2) := rfl
  have r2 : M A y (fun z => Real.cos (6*z)) = C 6 := rfl
  have r3 : M A y (fun z => Real.cos (9*z)) = C 9 := rfl
  linarith

end U425

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxHeartbeats 1000000 in
open U425 in
theorem solution (A : Finset ℕ) (y : ℕ → ℝ) (hA : 0 < A.card) (hy : ∀ i ∈ A, |y i| ≤ 1/2)
    (J : Finset ℕ) (x e : ℕ → ℝ) (hx : ∀ j ∈ J, |x j| ≤ 1) (δ : ℝ)
    (hconv : ∀ g : ℝ → ℝ, (∑ i ∈ A, ∑ k ∈ A, g (y i + y k)) / (A.card : ℝ)^2 =
      δ * ∑ j ∈ J, g (x j) + ∑ j ∈ J, e j * g (x j))
    (hodd : ∀ g : ℝ → ℝ, (∀ z, g (-z) = - g z) → ∑ j ∈ J, g (x j) = 0)
    (hcos : ∀ t : ℝ, 3 ≤ t → t ≤ 27/2 →
      |δ * ∑ j ∈ J, Real.cos (t * x j) - 806/1000 * Real.sin t / t| ≤ 1/10000000)
    (he : ∑ j ∈ J, e j = 194/1000)
    (hlam : ∑ j ∈ J, (|e j| - e j) ≤ 4/100000) : False := by
  first
  | exact U425.core_aux (A := A) (y := y) (hA := hA) (hy := hy) (J := J) (x := x) (e := e) (hx := hx) (δ := δ) (hconv := hconv) (hodd := hodd) (hcos := hcos) (he := he) (hlam := hlam)
  | (apply U425.core_aux <;> assumption)
