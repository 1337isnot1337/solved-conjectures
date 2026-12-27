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

theorem cosT6 (z : ℝ) (hz : 0 ≤ z) : (1*z^0 - (1/2)*z^2 + (1/24)*z^4 - (1/720)*z^6 + (1/40320)*z^8 - (1/3628800)*z^10) ≤ Real.cos z := by
  have h := (tay 5 z hz).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem cosT7 (z : ℝ) (hz : 0 ≤ z) : Real.cos z ≤ (1*z^0 - (1/2)*z^2 + (1/24)*z^4 - (1/720)*z^6 + (1/40320)*z^8 - (1/3628800)*z^10 + (1/479001600)*z^12) := by
  have h := (tay 6 z hz).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem sinT6 (z : ℝ) (hz : 0 ≤ z) : (1*z^1 - (1/6)*z^3 + (1/120)*z^5 - (1/5040)*z^7 + (1/362880)*z^9 - (1/39916800)*z^11) ≤ Real.sin z := by
  have h := (tay 5 z hz).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem A_lo_q (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ (1/2)) :
    0 ≤ (((181/450000))*x^0 + ((-547/100000))*x^1 + ((13491/100000))*x^2 + ((-63773/50000))*x^3 + ((1155301/200000))*x^4 + ((-1309599/100000))*x^5 + ((6561/512))*x^6 + ((-531441/81920))*x^8 + ((43046721/22937600))*x^10 + ((-387420489/1009254400))*x^12) := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (46336/28125)*u^0*v^12
      + (16064/1875)*u^1*v^11
      + (1159264/9375)*u^2*v^10
      + (13352416/28125)*u^3*v^9
      + (490756/625)*u^4*v^8
      + (2595108/3125)*u^5*v^7
      + (74615839/75000)*u^6*v^6
      + (14884047/12500)*u^7*v^5
      + (2848806431/3200000)*u^8*v^4
      + (527093867/1440000)*u^9*v^3
      + (194685339767/2150400000)*u^10*v^2
      + (18870846199/1075200000)*u^11*v^1
      + (342130344839/227082240000)*u^12*v^0 := by
    intro u v hu hv
    positivity
  have h := key (x - 0) ((1/2) - x) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem A_lo (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ (1/2)) : (((11091/50000))*x^0 + ((547/100000))*x^1 + ((211509/100000))*x^2 + ((63773/50000))*x^3 + ((-1716713/100000))*x^4 + ((1309599/100000))*x^5) ≤ x * Real.sin (9/2*x) + 2/9 * Real.cos (9/2*x) := by
  have h := mul_nonneg (pow_nonneg (by linarith : (0:ℝ) ≤ x) 0) (A_lo_q x h0 h1)
  have hx : (0:ℝ) ≤ x := by linarith
  have hz : (0:ℝ) ≤ 9/2*x := by linarith
  have := mul_le_mul_of_nonneg_left (sinT6 _ hz) hx
  have := cosT6 _ hz
  linarith

theorem cos_lo_q (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ (1/2)) :
    0 ≤ (((13/25000))*x^0 + ((7/1000))*x^1 + ((-16813/100000))*x^2 + ((151729/100000))*x^3 + ((-2568113/400000))*x^4 + ((1327977/100000))*x^5 + ((-59049/5120))*x^6 + ((4782969/1146880))*x^8 + ((-43046721/45875200))*x^10) := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (1664/3125)*u^0*v^10
      + (5568/625)*u^1*v^9
      + (41176/3125)*u^2*v^8
      + (133764/3125)*u^3*v^7
      + (976967/6250)*u^4*v^6
      + (667178/3125)*u^5*v^5
      + (4989531/40000)*u^6*v^4
      + (2277671/50000)*u^7*v^3
      + (3919713641/179200000)*u^8*v^2
      + (660169577/89600000)*u^9*v^1
      + (3200270947/5734400000)*u^10*v^0 := by
    intro u v hu hv
    positivity
  have h := key (x - 0) ((1/2) - x) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem cos_lo (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ (1/2)) : (((24987/25000))*x^0 + ((-7/1000))*x^1 + ((-995687/100000))*x^2 + ((-151729/100000))*x^3 + ((1175311/50000))*x^4 + ((-1327977/100000))*x^5) ≤ Real.cos (9/2*x) := by
  have h := mul_nonneg (pow_nonneg (by linarith : (0:ℝ) ≤ x) 0) (cos_lo_q x h0 h1)
  have hx : (0:ℝ) ≤ x := by linarith
  have hz : (0:ℝ) ≤ 9/2*x := by linarith
  have := cosT6 _ hz
  linarith

theorem cos_up_q (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ (1/2)) :
    0 ≤ (((31/50000))*x^0 + ((-87/12500))*x^1 + ((8363/50000))*x^2 + ((-4721/3125))*x^3 + ((2560181/400000))*x^4 + ((-1325893/100000))*x^5 + ((59049/5120))*x^6 + ((-4782969/1146880))*x^8 + ((43046721/45875200))*x^10 + ((-1162261467/8074035200))*x^12) := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (7936/3125)*u^0*v^12
      + (50688/3125)*u^1*v^11
      + (569024/3125)*u^2*v^10
      + (2231168/3125)*u^3*v^9
      + (4029994/3125)*u^4*v^8
      + (4455484/3125)*u^5*v^7
      + (14922309/10000)*u^6*v^6
      + (41825323/25000)*u^7*v^5
      + (61031083543/44800000)*u^8*v^4
      + (7155211031/11200000)*u^9*v^3
      + (227804929021/1433600000)*u^10*v^2
      + (16073838717/716800000)*u^11*v^1
      + (351664262503/144179200000)*u^12*v^0 := by
    intro u v hu hv
    positivity
  have h := key (x - 0) ((1/2) - x) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem cos_up (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ (1/2)) : Real.cos (9/2*x) ≤ (((50031/50000))*x^0 + ((-87/12500))*x^1 + ((-497887/50000))*x^2 + ((-4721/3125))*x^3 + ((2348639/100000))*x^4 + ((-1325893/100000))*x^5) := by
  have h := mul_nonneg (pow_nonneg (by linarith : (0:ℝ) ≤ x) 0) (cos_up_q x h0 h1)
  have hx : (0:ℝ) ≤ x := by linarith
  have hz : (0:ℝ) ≤ 9/2*x := by linarith
  have := cosT7 _ hz
  linarith

theorem p_Apos (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ (1/2)) :
    0 ≤ (((11091/50000))*x^0 + ((547/100000))*x^1 + ((211509/100000))*x^2 + ((63773/50000))*x^3 + ((-1716713/100000))*x^4 + ((1309599/100000))*x^5) - 1/10 := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (12182/3125)*u^0*v^5
      + (122367/6250)*u^1*v^4
      + (140633/2500)*u^2*v^3
      + (298036/3125)*u^3*v^2
      + (2323643/50000)*u^4*v^1
      + (95401/20000)*u^5*v^0 := by
    intro u v hu hv
    positivity
  have h := key (x - 0) ((1/2) - x) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem p_Up_0 (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ (1/8)) :
    0 ≤ (((11091/50000))*x^0 + ((547/100000))*x^1 + ((211509/100000))*x^2 + ((63773/50000))*x^3 + ((-1716713/100000))*x^4 + ((1309599/100000))*x^5)^2 - (833/25000 + x*((((50031/50000))*x^0 + ((-87/12500))*x^1 + ((-497887/50000))*x^2 + ((-4721/3125))*x^3 + ((2348639/100000))*x^4 + ((-1325893/100000))*x^5) + 17/50))^2 - 29/1000 := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (512547706896384/390625)*u^0*v^12
      + (29294717560684544/1953125)*u^1*v^11
      + (151300892284420096/1953125)*u^2*v^10
      + (465935179747950592/1953125)*u^3*v^9
      + (4753624737054736384/9765625)*u^4*v^8
      + (1350727047276466176/1953125)*u^5*v^7
      + (6831143929841472512/9765625)*u^6*v^6
      + (4941122525655813056/9765625)*u^7*v^5
      + (2528719540784182916/9765625)*u^8*v^4
      + (890910568288066947/9765625)*u^9*v^3
      + (205303036433137781/9765625)*u^10*v^2
      + (1796553223781259483/625000000)*u^11*v^1
      + (1822270531727119639/10000000000)*u^12*v^0 := by
    intro u v hu hv
    positivity
  have h := key (x - 0) ((1/8) - x) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem p_Up_1 (x : ℝ) (h0 : (1/8) ≤ x) (h1 : x ≤ (1/4)) :
    0 ≤ (((11091/50000))*x^0 + ((547/100000))*x^1 + ((211509/100000))*x^2 + ((63773/50000))*x^3 + ((-1716713/100000))*x^4 + ((1309599/100000))*x^5)^2 - (833/25000 + x*((((50031/50000))*x^0 + ((-87/12500))*x^1 + ((-497887/50000))*x^2 + ((-4721/3125))*x^3 + ((2348639/100000))*x^4 + ((-1325893/100000))*x^5) + 17/50))^2 - 29/1000 := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (1822270531727119639/10000000000)*u^0*v^12
      + (1873705147618839951/1250000000)*u^1*v^11
      + (7365374364061166803/1250000000)*u^2*v^10
      + (5488829761043074551/312500000)*u^3*v^9
      + (6234742693148704909/125000000)*u^4*v^8
      + (4814951870056186839/39062500)*u^5*v^7
      + (8922584712083002701/39062500)*u^6*v^6
      + (23338619360512423/78125)*u^7*v^5
      + (2111788470290105141/7812500)*u^8*v^4
      + (1617799325741289542/9765625)*u^9*v^3
      + (641764522784069254/9765625)*u^10*v^2
      + (148881524843211928/9765625)*u^11*v^1
      + (3070675617823692/1953125)*u^12*v^0 := by
    intro u v hu hv
    positivity
  have h := key (x - (1/8)) ((1/4) - x) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem p_Up_2 (x : ℝ) (h0 : (1/4) ≤ x) (h1 : x ≤ (1/2)) :
    0 ≤ (((11091/50000))*x^0 + ((547/100000))*x^1 + ((211509/100000))*x^2 + ((63773/50000))*x^3 + ((-1716713/100000))*x^4 + ((1309599/100000))*x^5)^2 - (833/25000 + x*((((50031/50000))*x^0 + ((-87/12500))*x^1 + ((-497887/50000))*x^2 + ((-4721/3125))*x^3 + ((2348639/100000))*x^4 + ((-1325893/100000))*x^5) + 17/50))^2 - 29/1000 := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (767668904455923/2000000000)*u^0*v^12
      + (3983727523778761/625000000)*u^1*v^11
      + (58149501138145469/1250000000)*u^2*v^10
      + (3845558780635663/19531250)*u^3*v^9
      + (336077345094720757/625000000)*u^4*v^8
      + (19472542313763907/19531250)*u^5*v^7
      + (50142494699518143/39062500)*u^6*v^6
      + (11242909264161252/9765625)*u^7*v^5
      + (27671947387786073/39062500)*u^8*v^4
      + (2809202201370468/9765625)*u^9*v^3
      + (695364109483178/9765625)*u^10*v^2
      + (88231192053696/9765625)*u^11*v^1
      + (3412721176396/9765625)*u^12*v^0 := by
    intro u v hu hv
    positivity
  have h := key (x - (1/4)) ((1/2) - x) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem p_Up (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ (1/2)) :
    0 ≤ (((11091/50000))*x^0 + ((547/100000))*x^1 + ((211509/100000))*x^2 + ((63773/50000))*x^3 + ((-1716713/100000))*x^4 + ((1309599/100000))*x^5)^2 - (833/25000 + x*((((50031/50000))*x^0 + ((-87/12500))*x^1 + ((-497887/50000))*x^2 + ((-4721/3125))*x^3 + ((2348639/100000))*x^4 + ((-1325893/100000))*x^5) + 17/50))^2 - 29/1000 := by
  rcases le_total x (1/8) with h2 | h2
  · exact p_Up_0 x (by linarith) h2
  rcases le_total x (1/4) with h3 | h3
  · exact p_Up_1 x (by linarith) h3
  exact p_Up_2 x (by linarith) h1

theorem p_Um (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ (1/2)) :
    0 ≤ (((11091/50000))*x^0 + ((547/100000))*x^1 + ((211509/100000))*x^2 + ((63773/50000))*x^3 + ((-1716713/100000))*x^4 + ((1309599/100000))*x^5)^2 - (833/25000 - x*((((24987/25000))*x^0 + ((-7/1000))*x^1 + ((-995687/100000))*x^2 + ((-151729/100000))*x^3 + ((1175311/50000))*x^4 + ((-1327977/100000))*x^5) + 17/50))^2 - 29/1000 := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (30550224/390625)*u^0*v^12
      + (2199772072/1953125)*u^1*v^11
      + (62016547341/9765625)*u^2*v^10
      + (182975440921/9765625)*u^3*v^9
      + (281118678149/7812500)*u^4*v^8
      + (2647855120233/39062500)*u^5*v^7
      + (21930413416847/156250000)*u^6*v^6
      + (8412254474253/39062500)*u^7*v^5
      + (30934698443617/156250000)*u^8*v^4
      + (8005421554791/78125000)*u^9*v^3
      + (68844205449723/2500000000)*u^10*v^2
      + (1873401044129/625000000)*u^11*v^1
      + (59674396051/10000000000)*u^12*v^0 := by
    intro u v hu hv
    positivity
  have h := key (x - 0) ((1/2) - x) (by linarith) (by linarith)
  refine h.trans_eq ?_
  ring

theorem kern1_pos (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    0 < x * Real.sin (9/2*x) + 2/9 * Real.cos (9/2*x) ∧
    29/1000 + (833/25000 + |x * (Real.cos (9/2*x) + 17/50)|)^2 ≤
      (x * Real.sin (9/2*x) + 2/9 * Real.cos (9/2*x))^2 := by
  have hA := A_lo x h0 h1
  have cl := cos_lo x h0 h1
  have cu := cos_up x h0 h1
  have a := p_Apos x h0 h1
  have u := p_Up x h0 h1
  have w := p_Um x h0 h1
  set S := Real.sin (9/2*x)
  set C := Real.cos (9/2*x)
  refine ⟨by linarith, ?_⟩
  have hA2 := pow_le_pow_left₀ (by linarith) hA 2
  rcases abs_cases (x * (C + 17/50)) with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h]
    have hV := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 833/25000 + x * (C + 17/50))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add cu le_rfl) h0)) 2
    linarith
  · rw [h]
    have hV := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 833/25000 + -(x * (C + 17/50)))
      (add_le_add le_rfl (neg_le_neg (mul_le_mul_of_nonneg_left (add_le_add cl le_rfl) h0))) 2
    linarith

theorem kern1 (x : ℝ) (h : |x| ≤ 1/2) :
    0 < x * Real.sin (9/2*x) + 2/9 * Real.cos (9/2*x) ∧
    29/1000 + (833/25000 + |x * (Real.cos (9/2*x) + 17/50)|)^2 ≤
      (x * Real.sin (9/2*x) + 2/9 * Real.cos (9/2*x))^2 := by
  rcases abs_cases x with ⟨e, h'⟩ | ⟨e, h'⟩
  · exact kern1_pos x h' (by linarith)
  · have k := kern1_pos (-x) (by linarith) (by linarith)
    rw [show (9/2*(-x) : ℝ) = -(9/2*x) by ring, Real.sin_neg, Real.cos_neg, neg_mul_neg, neg_mul,
      abs_neg] at k
    exact k

end U425

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
open U425 in
theorem solution (x : ℝ) (h : |x| ≤ 1/2) :
    0 < x * Real.sin (9/2*x) + 2/9 * Real.cos (9/2*x) ∧
    29/1000 + (833/25000 + |x * (Real.cos (9/2*x) + 17/50)|)^2 ≤
      (x * Real.sin (9/2*x) + 2/9 * Real.cos (9/2*x))^2 := by
  first
  | exact U425.kern1 (x := x) (h := h)
  | (apply U425.kern1 <;> assumption)
