import Mathlib
import Definitions.Def_Prove2MeRestrictedBases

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

theorem cosT5 (z : ℝ) (hz : 0 ≤ z) : Real.cos z ≤ (1*z^0 - (1/2)*z^2 + (1/24)*z^4 - (1/720)*z^6 + (1/40320)*z^8) := by
  have h := (tay 4 z hz).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem cosT6 (z : ℝ) (hz : 0 ≤ z) : (1*z^0 - (1/2)*z^2 + (1/24)*z^4 - (1/720)*z^6 + (1/40320)*z^8 - (1/3628800)*z^10) ≤ Real.cos z := by
  have h := (tay 5 z hz).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem cosT7 (z : ℝ) (hz : 0 ≤ z) : Real.cos z ≤ (1*z^0 - (1/2)*z^2 + (1/24)*z^4 - (1/720)*z^6 + (1/40320)*z^8 - (1/3628800)*z^10 + (1/479001600)*z^12) := by
  have h := (tay 6 z hz).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem cosT8 (z : ℝ) (hz : 0 ≤ z) : (1*z^0 - (1/2)*z^2 + (1/24)*z^4 - (1/720)*z^6 + (1/40320)*z^8 - (1/3628800)*z^10 + (1/479001600)*z^12 - (1/87178291200)*z^14) ≤ Real.cos z := by
  have h := (tay 7 z hz).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem cosT9 (z : ℝ) (hz : 0 ≤ z) : Real.cos z ≤ (1*z^0 - (1/2)*z^2 + (1/24)*z^4 - (1/720)*z^6 + (1/40320)*z^8 - (1/3628800)*z^10 + (1/479001600)*z^12 - (1/87178291200)*z^14 + (1/20922789888000)*z^16) := by
  have h := (tay 8 z hz).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem sinT4 (z : ℝ) (hz : 0 ≤ z) : (1*z^1 - (1/6)*z^3 + (1/120)*z^5 - (1/5040)*z^7) ≤ Real.sin z := by
  have h := (tay 3 z hz).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem sinT5 (z : ℝ) (hz : 0 ≤ z) : Real.sin z ≤ (1*z^1 - (1/6)*z^3 + (1/120)*z^5 - (1/5040)*z^7 + (1/362880)*z^9) := by
  have h := (tay 4 z hz).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem sinT6 (z : ℝ) (hz : 0 ≤ z) : (1*z^1 - (1/6)*z^3 + (1/120)*z^5 - (1/5040)*z^7 + (1/362880)*z^9 - (1/39916800)*z^11) ≤ Real.sin z := by
  have h := (tay 5 z hz).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem sinT9 (z : ℝ) (hz : 0 ≤ z) : Real.sin z ≤ (1*z^1 - (1/6)*z^3 + (1/120)*z^5 - (1/5040)*z^7 + (1/362880)*z^9 - (1/39916800)*z^11 + (1/6227020800)*z^13 - (1/1307674368000)*z^15 + (1/355687428096000)*z^17) := by
  have h := (tay 8 z hz).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem sinT10 (z : ℝ) (hz : 0 ≤ z) : (1*z^1 - (1/6)*z^3 + (1/120)*z^5 - (1/5040)*z^7 + (1/362880)*z^9 - (1/39916800)*z^11 + (1/6227020800)*z^13 - (1/1307674368000)*z^15 + (1/355687428096000)*z^17 - (1/121645100408832000)*z^19) ≤ Real.sin z := by
  have h := (tay 9 z hz).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem fL_up_q (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ (3/4)) :
    0 ≤ (((19/625))*x^0 + ((92/625))*x^1 + ((-6113/4000))*x^2 + ((26599/5000))*x^3 + ((-14558959/2240000))*x^4 + ((531441/143360))*x^6 + ((-43046721/45875200))*x^8) := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (1245184/4100625)*u^0*v^8
      + (14483456/4100625)*u^1*v^7
      + (6261632/820125)*u^2*v^6
      + (45352832/4100625)*u^3*v^5
      + (1297322081/57408750)*u^4*v^4
      + (148550746/5740875)*u^5*v^3
      + (15248308001/1469664000)*u^6*v^2
      + (6355784101/3674160000)*u^7*v^1
      + (2614824961543/7524679680000)*u^8*v^0 := by
    intro u v hu hv
    positivity
  have h := key (x - 0) ((3/4) - x) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem fL_up (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ (3/4)) : 2/9 * Real.sin (9/2*x) - x * Real.cos (9/2*x) ≤ x^3*(((16951/2500))*x^0 + ((92/625))*x^1 + ((-15197/1000))*x^2 + ((26599/5000))*x^3 + ((33859/10000))*x^4) := by
  have h := mul_nonneg (pow_nonneg (by linarith : (0:ℝ) ≤ x) 3) (fL_up_q x h0 h1)
  have hx : (0:ℝ) ≤ x := by linarith
  have hz : (0:ℝ) ≤ 9/2*x := by linarith
  have := sinT5 _ hz
  have := mul_le_mul_of_nonneg_left (cosT6 _ hz) hx
  linarith

theorem fL_lo_q (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ (3/4)) :
    0 ≤ (((16913/1250))*x^0 + ((92/625))*x^1 + ((-115463/4000))*x^2 + ((26599/5000))*x^3 + ((29727791/2240000))*x^4 + ((-531441/143360))*x^6 + ((-43046721/504627200))*x^8) := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (554205184/4100625)*u^0*v^8
      + (4438163456/4100625)*u^1*v^7
      + (2976866432/820125)*u^2*v^6
      + (27231976832/4100625)*u^3*v^5
      + (414515588831/57408750)*u^4*v^4
      + (27299537446/5740875)*u^5*v^3
      + (2709833648351/1469664000)*u^6*v^2
      + (1405342133851/3674160000)*u^7*v^1
      + (2628276665161223/82771476480000)*u^8*v^0 := by
    intro u v hu hv
    positivity
  have h := key (x - 0) ((3/4) - x) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem fL_lo (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ (3/4)) : 0 ≤ x^3*(((16951/2500))*x^0 + ((92/625))*x^1 + ((-15197/1000))*x^2 + ((26599/5000))*x^3 + ((33859/10000))*x^4) + (2/9 * Real.sin (9/2*x) - x * Real.cos (9/2*x)) := by
  have h := mul_nonneg (pow_nonneg (by linarith : (0:ℝ) ≤ x) 3) (fL_lo_q x h0 h1)
  have hx : (0:ℝ) ≤ x := by linarith
  have hz : (0:ℝ) ≤ 9/2*x := by linarith
  have := sinT6 _ hz
  have := mul_le_mul_of_nonneg_left (cosT5 _ hz) hx
  linarith

theorem hL_lo_q (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ (3/4)) :
    0 ≤ (((657/16000))*x^0 + ((-3429/10000))*x^1 + ((2273797/640000))*x^2 + ((-123127/10000))*x^3 + ((306192893/20480000))*x^4 + ((-2211057/262144))*x^6 + ((252946233/104857600))*x^8 + ((-177147/350350))*x^10) := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (598016/820125)*u^0*v^10
      + (11173888/4100625)*u^1*v^9
      + (4461376/164025)*u^2*v^8
      + (470578688/4100625)*u^3*v^7
      + (6609955301/32805000)*u^4*v^6
      + (2667322799/16402500)*u^5*v^5
      + (280591552207/4199040000)*u^6*v^4
      + (7604087491/209952000)*u^7*v^3
      + (31610069134057/1074954240000)*u^8*v^2
      + (1858933313443/179159040000)*u^9*v^1
      + (4055562727975543/7532204359680000)*u^10*v^0 := by
    intro u v hu hv
    positivity
  have h := key (x - 0) ((3/4) - x) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem hL_lo (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ (3/4)) : x^4*(((1656/125))*x^0 + ((3429/10000))*x^1 + ((-142349/5000))*x^2 + ((123127/10000))*x^3 + ((43109/10000))*x^4) ≤ (1 - Real.cos (9/2*x)) - 9/16*(1 - Real.cos (6*x)) := by
  have h := mul_nonneg (pow_nonneg (by linarith : (0:ℝ) ≤ x) 4) (hL_lo_q x h0 h1)
  have hx : (0:ℝ) ≤ x := by linarith
  have hz : (0:ℝ) ≤ 9/2*x := by linarith
  have := cosT7 _ hz
  have := cosT8 (6*x) (by linarith)
  linarith

theorem p_L_q (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ (3/4)) :
    0 ≤ 14/25*(((1656/125))*x^0 + ((3429/10000))*x^1 + ((-142349/5000))*x^2 + ((123127/10000))*x^3 + ((43109/10000))*x^4) - x^2*(((16951/2500))*x^0 + ((92/625))*x^1 + ((-15197/1000))*x^2 + ((26599/5000))*x^3 + ((33859/10000))*x^4)^2 := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (2701131776/20503125)*u^0*v^10
      + (135318765568/102515625)*u^1*v^9
      + (4555927687168/854296875)*u^2*v^8
      + (1877760813056/170859375)*u^3*v^7
      + (379428535552/31640625)*u^4*v^6
      + (5468067382208/854296875)*u^5*v^5
      + (1063022730652/854296875)*u^6*v^4
      + (94561191902/854296875)*u^7*v^3
      + (321793893431/1708593750)*u^8*v^2
      + (3773279483881/41006250000)*u^9*v^1
      + (8401992856039/656100000000)*u^10*v^0 := by
    intro u v hu hv
    positivity
  have h := key (x - 0) ((3/4) - x) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem cR_up_q (x : ℝ) (h0 : (3/4) ≤ x) (h1 : x ≤ 1) :
    0 ≤ (((15841/2000))*x^0 + ((-166841/5000))*x^1 + ((225167/5000))*x^2 + ((-21339/2000))*x^3 + ((-2187/128))*x^4 + ((59049/5120))*x^6 + ((-4782969/1146880))*x^8 + ((43046721/45875200))*x^10 + ((-1162261467/8074035200))*x^12 + ((94143178827/5877897625600))*x^14 + ((-2541865828329/1880927240192000))*x^16) := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (81316132077841680375347/9404636200960000)*u^0*v^16
      + (12248127320118546472177/146947440640000)*u^1*v^15
      + (36364637835210613065773/73473720320000)*u^2*v^14
      + (302830800774045071967/119275520000)*u^3*v^13
      + (1053031524151855416831/100925440000)*u^4*v^12
      + (197464112058397122163/6307840000)*u^5*v^11
      + (19345865730039986371/286720000)*u^6*v^10
      + (26513980745872343989/250880000)*u^7*v^9
      + (61110800712250728567/501760000)*u^8*v^8
      + (1629192714455846389/15680000)*u^9*v^7
      + (73436741455959811/1120000)*u^10*v^6
      + (46901547360441523/1540000)*u^11*v^5
      + (16022104302908031/1540000)*u^12*v^4
      + (3345815338814037/1251250)*u^13*v^3
      + (218019114243943/398125)*u^14*v^2
      + (388430841068936/4379375)*u^15*v^1
      + (35943267968614/4379375)*u^16*v^0 := by
    intro u v hu hv
    positivity
  have h := key (x - (3/4)) (1 - x) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem cR_up (x : ℝ) (h0 : (3/4) ≤ x) (h1 : x ≤ 1) : Real.cos (9/2*x) ≤ (((17841/2000))*x^0 + ((-166841/5000))*x^1 + ((87271/2500))*x^2 + ((-21339/2000))*x^3) := by
  have h := mul_nonneg (pow_nonneg (by linarith : (0:ℝ) ≤ x) 0) (cR_up_q x h0 h1)
  have hx : (0:ℝ) ≤ x := by linarith
  have hz : (0:ℝ) ≤ 9/2*x := by linarith
  have := cosT9 _ hz
  linarith

theorem fR_up_q (x : ℝ) (h0 : (3/4) ≤ x) (h1 : x ≤ 1) :
    0 ≤ (((-61197/10000))*x^0 + ((108061/5000))*x^1 + ((-12766/625))*x^2 + ((-1138/625))*x^3 + ((2187/160))*x^5 + ((-177147/17920))*x^7 + ((531441/143360))*x^9 + ((-43046721/50462720))*x^11 + ((3486784401/26240614400))*x^13 + ((-31381059609/2099249152000))*x^15 + ((-2541865828329/31975763083264000))*x^17) := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (270888751648833177196989/12298370416640000)*u^0*v^17
      + (1609678363708592947750451/2351159050240000)*u^1*v^16
      + (472005480556237810770689/73473720320000)*u^2*v^15
      + (44591214654027149693587/1412956160000)*u^3*v^14
      + (18226231695441326187083/187432960000)*u^4*v^13
      + (148040562004462559681/720896000)*u^5*v^12
      + (28459653536473469051/90112000)*u^6*v^11
      + (190042747464414793083/501760000)*u^7*v^10
      + (196994573449621615389/501760000)*u^8*v^9
      + (49108980958959243999/125440000)*u^9*v^8
      + (2950964929142303393/7840000)*u^10*v^7
      + (138141464358105917/440000)*u^11*v^6
      + (9003583712524771/44000)*u^12*v^5
      + (5345113138726301/55000)*u^13*v^4
      + (138503313737261621/4379375)*u^14*v^3
      + (28241711096459116/4379375)*u^15*v^2
      + (231198165801978/336875)*u^16*v^1
      + (1614268400752536/74449375)*u^17*v^0 := by
    intro u v hu hv
    positivity
  have h := key (x - (3/4)) (1 - x) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem fR_up (x : ℝ) (h0 : (3/4) ≤ x) (h1 : x ≤ 1) : 2/9 * Real.sin (9/2*x) - x * Real.cos (9/2*x) ≤ (((-61197/10000))*x^0 + ((108061/5000))*x^1 + ((-12766/625))*x^2 + ((12323/2500))*x^3) := by
  have h := mul_nonneg (pow_nonneg (by linarith : (0:ℝ) ≤ x) 0) (fR_up_q x h0 h1)
  have hx : (0:ℝ) ≤ x := by linarith
  have hz : (0:ℝ) ≤ 9/2*x := by linarith
  have := sinT9 _ hz
  have := mul_le_mul_of_nonneg_left (cosT8 _ hz) hx
  linarith

theorem fR_lo_q (x : ℝ) (h0 : (3/4) ≤ x) (h1 : x ≤ 1) :
    0 ≤ (((60337/10000))*x^0 + ((-26599/1250))*x^1 + ((100067/5000))*x^2 + ((1991/1000))*x^3 + ((-2187/160))*x^5 + ((177147/17920))*x^7 + ((-531441/143360))*x^9 + ((43046721/50462720))*x^11 + ((-3486784401/26240614400))*x^13 + ((31381059609/2099249152000))*x^15 + ((-2541865828329/1998485192704000))*x^17 + ((-22876792454961/4860315988656128000))*x^19) := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (16020845800733093319274561129/24301579943280640000)*u^0*v^19
      + (2455230435836255087044419107/319757630832640000)*u^1*v^18
      + (565111141418567041595420047/11419915386880000)*u^2*v^17
      + (44995263198397870236649943/167939932160000)*u^3*v^16
      + (94297052830016219993853387/73473720320000)*u^4*v^15
      + (90418499252294205789146059/18368430080000)*u^5*v^14
      + (1342205457815841866370037/93716480000)*u^6*v^13
      + (2777842904709759495448977/88309760000)*u^7*v^12
      + (2326398334590073912901137/44154880000)*u^8*v^11
      + (1392347974108869671859/20480000)*u^9*v^10
      + (2435687933299997745527/35840000)*u^10*v^9
      + (36307713535693803835843/689920000)*u^11*v^8
      + (2707204822758879248363/86240000)*u^12*v^7
      + (81668690095830751743/5720000)*u^13*v^6
      + (343399195631571571321/70070000)*u^14*v^5
      + (22346634164171074033/17517500)*u^15*v^4
      + (665398624136052717/2502500)*u^16*v^3
      + (522067657600320493/10635625)*u^17*v^2
      + (567432312493253252/74449375)*u^18*v^1
      + (926104154205112496/1414538125)*u^19*v^0 := by
    intro u v hu hv
    positivity
  have h := key (x - (3/4)) (1 - x) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem fR_lo (x : ℝ) (h0 : (3/4) ≤ x) (h1 : x ≤ 1) : (((-60337/10000))*x^0 + ((26599/1250))*x^1 + ((-100067/5000))*x^2 + ((4759/1000))*x^3) ≤ 2/9 * Real.sin (9/2*x) - x * Real.cos (9/2*x) := by
  have h := mul_nonneg (pow_nonneg (by linarith : (0:ℝ) ≤ x) 0) (fR_lo_q x h0 h1)
  have hx : (0:ℝ) ≤ x := by linarith
  have hz : (0:ℝ) ≤ 9/2*x := by linarith
  have := sinT10 _ hz
  have := mul_le_mul_of_nonneg_left (cosT9 _ hz) hx
  linarith

theorem p_R (x : ℝ) (h0 : (3/4) ≤ x) (h1 : x ≤ 1) :
    0 ≤ 14/25*(-1/8 - (((17841/2000))*x^0 + ((-166841/5000))*x^1 + ((87271/2500))*x^2 + ((-21339/2000))*x^3)) - (((-61197/10000))*x^0 + ((108061/5000))*x^1 + ((-12766/625))*x^2 + ((12323/2500))*x^3)^2 := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (304401359/6250000)*u^0*v^6
      + (110988683/156250)*u^1*v^5
      + (1710035608/390625)*u^2*v^4
      + (4097279482/390625)*u^3*v^3
      + (4019972564/390625)*u^4*v^2
      + (1458833552/390625)*u^5*v^1
      + (75060464/390625)*u^6*v^0 := by
    intro u v hu hv
    positivity
  have h := key (x - (3/4)) (1 - x) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem p_R2 (x : ℝ) (h0 : (3/4) ≤ x) (h1 : x ≤ 1) :
    0 ≤ 14/25*(-1/8 - (((17841/2000))*x^0 + ((-166841/5000))*x^1 + ((87271/2500))*x^2 + ((-21339/2000))*x^3)) - (((-60337/10000))*x^0 + ((26599/1250))*x^1 + ((-100067/5000))*x^2 + ((4759/1000))*x^3)^2 := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (1729846471/25000000)*u^0*v^6
      + (1297749969/1562500)*u^1*v^5
      + (3627385319/781250)*u^2*v^4
      + (168365289/15625)*u^3*v^3
      + (4085204692/390625)*u^4*v^2
      + (1476161456/390625)*u^5*v^1
      + (74958064/390625)*u^6*v^0 := by
    intro u v hu hv
    positivity
  have h := key (x - (3/4)) (1 - x) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem sinc_cmp (u v : ℝ) (hu : 0 < u) (hu2 : u ≤ 9/4) (huv : u ≤ v) :
    u * |Real.sin v| ≤ v * Real.sin u := by
  have hv : 0 < v := by linarith
  have conc : ∀ w : ℝ, u ≤ w → 0 < w → w ≤ Real.pi → u * Real.sin w ≤ w * Real.sin u := by
    intro w huw hw hwp
    have h := strictConcaveOn_sin_Icc.concaveOn.2 (Set.mem_Icc.2 ⟨le_rfl, Real.pi_pos.le⟩)
      (Set.mem_Icc.2 ⟨hw.le, hwp⟩) (sub_nonneg.2 ((div_le_one hw).2 huw)) (div_nonneg hu.le hw.le)
      (by ring : (1 - u/w) + u/w = 1)
    simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at h
    rw [div_mul_cancel₀ _ hw.ne'] at h
    calc u * Real.sin w = w * (u / w * Real.sin w) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h hw.le
  rcases le_total v Real.pi with h | h
  · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hv.le h)]
    exact conc v huv hv h
  · have p3 := Real.pi_gt_three
    have h1 := conc (9/4) hu2 (by norm_num) (by linarith)
    have h2 := sinT4 (9/4) (by norm_num)
    have h3 : (3/4:ℝ) ≤ Real.sin (9/4) := le_trans (by norm_num) h2
    have h4 : u ≤ 3 * Real.sin u := by nlinarith
    have h5 : 0 ≤ Real.sin u := by linarith
    calc u * |Real.sin v| ≤ u * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one v) hu.le
      _ ≤ 3 * Real.sin u := by linarith
      _ ≤ v * Real.sin u := mul_le_mul_of_nonneg_right (by linarith) h5

theorem one_sub_cos (z : ℝ) : 1 - Real.cos z = 2 * Real.sin (z/2)^2 := by
  have h := Real.cos_sq (z/2)
  have h2 := Real.sin_sq_add_cos_sq (z/2)
  rw [show 2 * (z/2) = z by ring] at h
  linarith

theorem kern2_g (x t : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 3/4) (ht : 6 ≤ t) :
    (9/2/t)^2 * (1 - Real.cos (t*x)) ≤ 9/16 * (1 - Real.cos (6*x)) := by
  rcases h0.eq_or_lt with rfl | hx
  · simp
  have h := sinc_cmp (6*x/2) (t*x/2) (by positivity) (by linarith) (by nlinarith)
  rw [one_sub_cos, one_sub_cos]
  have ht0 : 0 < t := by linarith
  have h2 : 6 * |Real.sin (t*x/2)| ≤ t * Real.sin (6*x/2) := by
    have : x/2 * (6 * |Real.sin (t*x/2)|) ≤ x/2 * (t * Real.sin (6*x/2)) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [mul_pow, mul_pow, sq_abs] at h3
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

theorem sq_aux (g P Q : ℝ) (h1 : g ≤ P) (h2 : Q ≤ g) (h3 : 0 ≤ P + Q) : g^2 ≤ P^2 :=
  sq_le_sq' (by linarith) h1

theorem kern2_pos (x t : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (ht : 6 ≤ t) :
    (x * Real.cos (9/2*x) - 2/9 * Real.sin (9/2*x))^2 ≤
      14/25 * ((1 - Real.cos (9/2*x)) - (9/2/t)^2 * (1 - Real.cos (t*x))) := by
  rcases le_total x (3/4) with h | h
  · have g := kern2_g x t h0 h ht
    have a := mul_nonneg (pow_nonneg h0 4) (p_L_q x h0 h)
    have b := hL_lo x h0 h
    have hs := sq_aux _ _ _ (fL_up x h0 h) (le_refl _) (fL_lo x h0 h)
    rw [← neg_sq, neg_sub]
    linarith
  · have g : (9/2/t)^2 * (1 - Real.cos (t*x)) ≤ 9/8 := by
      have ht0 : 0 < t := by linarith
      have h2 : (9/2/t)^2 ≤ 9/16 := by
        rw [div_pow, div_le_iff₀ (by positivity)]; nlinarith
      have h3 := Real.neg_one_le_cos (t*x)
      have h4 := Real.cos_le_one (t*x)
      nlinarith [sq_nonneg (9/2/t)]
    have a := p_R x h h1
    have b := p_R2 x h h1
    have c9 := cR_up x h h1
    have up := fR_up x h h1
    have lo := fR_lo x h h1
    rcases le_total (x * Real.cos (9/2*x)) (2/9 * Real.sin (9/2*x)) with k | k
    · have hs := pow_le_pow_left₀ (by linarith) up 2
      rw [← neg_sq, neg_sub]
      linarith
    · have hs := pow_le_pow_left₀ (by linarith) (neg_le_neg lo) 2
      rw [neg_sq, neg_sq] at hs
      rw [← neg_sq, neg_sub]
      linarith

theorem kern2 (x t : ℝ) (h : |x| ≤ 1) (ht : 6 ≤ t) :
    (x * Real.cos (9/2*x) - 2/9 * Real.sin (9/2*x))^2 ≤
      14/25 * ((1 - Real.cos (9/2*x)) - (9/2/t)^2 * (1 - Real.cos (t*x))) := by
  rcases abs_cases x with ⟨e, h'⟩ | ⟨e, h'⟩
  · exact kern2_pos x t h' (by linarith) ht
  · have k := kern2_pos (-x) t (by linarith) (by linarith) ht
    rw [show (9/2*(-x) : ℝ) = -(9/2*x) by ring, show t*(-x) = -(t*x) by ring, Real.sin_neg,
      Real.cos_neg, Real.cos_neg] at k
    calc _ = (-x * Real.cos (9/2*x) - 2/9 * -Real.sin (9/2*x))^2 := by ring
      _ ≤ _ := k

end U425

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
open U425 in
theorem solution (x t : ℝ) (h : |x| ≤ 1) (ht : 6 ≤ t) :
    (x * Real.cos (9/2*x) - 2/9 * Real.sin (9/2*x))^2 ≤
      14/25 * ((1 - Real.cos (9/2*x)) - (9/2/t)^2 * (1 - Real.cos (t*x))) := by
  first
  | exact U425.kern2 (x := x) (t := t) (h := h) (ht := ht)
  | (apply U425.kern2 <;> assumption)
