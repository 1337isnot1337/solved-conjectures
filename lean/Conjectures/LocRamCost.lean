import Conjectures.LocRamParam

/-!
# The cost of the recursion

Write `L = log₂ T`. Two-way merges cost `O(L)` in the logarithm of the size, and
four-way merges cost `(16/3) L + (log₂ a) / 6` up to a small multiple of `L`. The
sum over the recursion has leading coefficient `65/24`.
-/

namespace LocRam

open Finset

variable {T : ℕ} {e L w : ℝ} {t : ℕ} {x : Coin T → Bool} {c : Bool}

/-- The proportion of a clique that a small matching may cover. -/
noncomputable def del (e : ℝ) : ℝ := (4-2^(2-e/2))/24

/-- `L` is large compared with `1/e`. -/
structure Large (e L : ℝ) : Prop where
  e0 : 0 < e
  e1 : e ≤ 1/10
  hL : 100 ≤ L
  heL : 100 ≤ e*L
  hexp : 1000*L ≤ 2^(e/2*L)
  hdet : 100*L ≤ del e*2^(2*e*L)
  round : 1 ≤ (2:ℝ)^(2*e*L)*(2^(-(2-e))-2^(-(2-e/2)))

/-- `-log₂ (1-w)`. -/
noncomputable def lam (w : ℝ) : ℝ := -Real.logb 2 (1-w)

theorem lam_pow (w1 : w ≤ 1/2) (a : ℕ) : (1-w)^a = 2^(-(lam w*a)) := by
  rw [show -(lam w*a) = Real.logb 2 (1-w)*a by rw [lam]; ring, ← e_pow,
    Real.rpow_logb two_pos (by norm_num) (by linarith)]

theorem le_lam (w0 : 0 ≤ w) (w1 : w ≤ 1/2) : w ≤ lam w := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 1-w by linarith)
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_pos one_lt_two
  rw [lam, Real.logb, ← neg_div, le_div_iff₀ h3]
  nlinarith

/-- Sets of some size at most `2 ^ y` contain cliques of order `s`. -/
def Bnd (x : Coin T → Bool) (c : Bool) (s : ℕ) (y : ℝ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ (M:ℝ) ≤ 2^y ∧ Good x c s M

theorem Bnd.mono {s s' : ℕ} {y y' : ℝ} (h : Bnd x c s y) (hs : s' ≤ s) (hy : y ≤ y') :
    Bnd x c s' y' := by
  obtain ⟨M, M0, hM, hg⟩ := h
  refine ⟨M, M0, hM.trans (e_le hy), fun S hS => ?_⟩
  obtain ⟨A, hA, hc, hm⟩ := hg S hS
  obtain ⟨A', hA', hc'⟩ := exists_subset_card_eq (hs.trans hc.ge)
  exact ⟨A', hA'.trans hA, hc', hm.subset hA'⟩

theorem two_step (hl : Large e L) (hT : (T:ℝ) = 2^L) (w0 : 0 ≤ w) (w1 : w ≤ 1/2)
    (hx : Outcome e L w t x) {a : ℕ} (a0 : 0 < a) (ha : a ≤ T) {y : ℝ} (h : Bnd x c a y) :
    Bnd x c (2*a) (y+(10*L+7)+lam w*a) := by
  obtain ⟨M, M0, hM, hg⟩ := h
  have hL := hl.hL
  have T0' : 0 < T := by omega
  have T1 : (1:ℝ) ≤ T := by exact_mod_cast T0'
  have T4 : (4:ℝ) ≤ T := by
    rw [hT]
    calc (4:ℝ) = 2^((2:ℕ):ℝ) := by rw [Real.rpow_natCast]; norm_num
      _ ≤ _ := e_le (by push_cast; linarith)
  set b := (1-w)^a with hb
  have b0 : 0 < b := pow_pos (by linarith) _
  have b1 : b ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have M1 : (1:ℝ) ≤ M := by exact_mod_cast M0
  let Q : ℝ := 16*(T:ℝ)^4*M/b
  have Q1 : 16*(T:ℝ)^4*M ≤ Q := le_div_self (by positivity) b0 b1
  have T4p : (1:ℝ) ≤ (T:ℝ)^4 := one_le_pow₀ T1
  have Q2 : 1 ≤ Q := by nlinarith
  let H := ⌈Q⌉₊
  have H1 : Q ≤ H := Nat.le_ceil _
  have H2 : (H:ℝ) ≤ 2*Q := by have := Nat.ceil_lt_add_one (show 0 ≤ Q by linarith); linarith
  have H0 : 0 < H := Nat.ceil_pos.mpr (by linarith)
  refine ⟨4*T*T^5*H, by positivity, ?_, ?_⟩
  · have e1 : (32:ℝ) = 2^(5:ℝ) := by
      rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have e2 : (4:ℝ) = 2^(2:ℝ) := by
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have e3 : b⁻¹ = 2^(lam w*a) := by rw [hb, lam_pow w1, Real.rpow_neg two_pos.le, inv_inv]
    push_cast
    calc 4*(T:ℝ)*T^5*H ≤ 4*(T:ℝ)*T^5*(2*Q) := mul_le_mul_of_nonneg_left H2 (by positivity)
      _ = 4*32*(T:ℝ)^10*b⁻¹*M := by simp only [Q]; ring
      _ ≤ 4*32*(T:ℝ)^10*b⁻¹*2^y := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = 2^(2+5+L*(10:ℕ)+lam w*a+y) := by rw [e1, e2, e3, hT, e_pow, e_mul, e_mul, e_mul, e_mul]
      _ = _ := by congr 1; push_cast; ring
  by_cases hH : H ≤ 2^T
  swap
  · intro S hS
    have h1 : #S ≤ 2^T := (card_le_univ S).trans (by simp [Leaf])
    have h2 : H ≤ 4*T*T^5*H := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hbH : 16*(T:ℝ)^4*M ≤ b*H := by
    calc _ = b*Q := by simp only [Q]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left H1 b0.le
  have hsv := hx.survive c a ha H hH H0 (le_trans (le_mul_of_one_le_right (by positivity) M1) hbH)
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast a0
  have a2 : (a:ℝ) ≤ T := by exact_mod_cast ha
  have H3 : 16*(T:ℝ)^4*M ≤ H := Q1.trans H1
  refine good_two (θ := 1/(32*T)) (k := H/(2*a)) T0' (by positivity) H0 hg (hx.two c) hsv
    ?_ ?_ ?_ ?_ ?_ le_rfl
  · rw [div_le_one (by positivity)]; linarith
  · have h1 := (floor_bounds (y := (1+e/2)*L) (by have := hl.e0; positivity)).1
    change _ ≤ (h₂ e L:ℝ)+1 at h1
    have h2 : (1000*L)/32 ≤ 1/(32*T)*(h₂ e L+1) := by
      calc 1000*L/32 ≤ 2^(e/2*L)/32 := div_le_div_of_nonneg_right hl.hexp (by norm_num)
        _ = 1/(32*T)*2^((1+e/2)*L) := by
            rw [show (1+e/2)*L = L+e/2*L by ring, ← e_mul, ← hT]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (1-1/(32*(T:ℝ)))^(h₂ e L+1) ≤ Real.exp (-(1000*L/32)) := by
      have h4 : 1/(32*(T:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      calc _ ≤ (Real.exp (-(1/(32*(T:ℝ)))))^(h₂ e L+1) := pow_le_pow_left₀ (by linarith)
            (by linarith [Real.add_one_le_exp (-(1/(32*(T:ℝ))))]) _
        _ = Real.exp (-(1/(32*T)*(h₂ e L+1))) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have h5 : ((T^5 : ℕ):ℝ)^2 ≤ Real.exp (10*L) := by
      push_cast
      rw [hT, e_pow, e_pow, Real.rpow_def_of_pos two_pos]
      refine Real.exp_le_exp.mpr ?_
      have := Real.log_two_lt_d9
      push_cast; nlinarith
    calc _ ≤ Real.exp (10*L)*Real.exp (-(1000*L/32)) :=
          mul_le_mul h5 h3 (pow_nonneg (by
            rw [sub_nonneg, div_le_one (by positivity)]; linarith) _) (Real.exp_nonneg _)
      _ = Real.exp (10*L-1000*L/32) := by rw [← Real.exp_add]; ring_nf
      _ < 1 := by rw [Real.exp_lt_one_iff]; linarith
  · have h1 := Nat.div_mul_le_self H (2*a)
    have h2 : 2*M ≤ H := by
      have : (2*M:ℝ) ≤ H := le_trans (by nlinarith) H3
      exact_mod_cast this
    have h3 : H/(2*a)*(2*a) = 2*(H/(2*a)*a) := by ring
    omega
  · have h1 : (H:ℝ) < 2*a*((H/(2*a) : ℕ)+1) := by
      exact_mod_cast Nat.lt_mul_div_succ H (show 0 < 2*a by omega)
    set k : ℝ := ((H/(2*a) : ℕ):ℝ)
    have k0 : 0 ≤ k := Nat.cast_nonneg _
    have h2 : (⌈(T:ℝ)^2/b⌉₊:ℝ) ≤ (T:ℝ)^2/b+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have T0 : (0:ℝ) < T := by linarith
    let r : ℝ := H/T
    have hr : (H:ℝ) = r*T := by simp only [r]; field_simp
    have h3 : (T:ℝ)^2/b ≤ r/16 := by
      rw [div_le_iff₀ b0]
      have : 16*(T:ℝ)^4 ≤ b*(r*T) := by
        rw [← hr]; exact (le_mul_of_one_le_right (by positivity) M1).trans hbH
      have h4 : (T:ℝ)*(16*T^3) ≤ T*(b*r) := by nlinarith
      have h5 := le_of_mul_le_mul_left h4 T0
      have h6 : (T:ℝ)^2 ≤ T^3 := pow_le_pow_right₀ T1 (by norm_num)
      linarith
    have h4 : 2*(1/(32*(T:ℝ)))*H = r/16 := by rw [hr]; field_simp; ring
    have h5 : 32 ≤ r := by
      rw [le_div_iff₀ T0]
      refine le_trans ?_ H3
      have : (T:ℝ)*2 ≤ T^4 := by
        calc (T:ℝ)*2 ≤ T*T^3 := by
              refine mul_le_mul_of_nonneg_left ?_ T0.le
              calc (2:ℝ) ≤ T := by linarith
                _ ≤ _ := le_self_pow₀ T1 (by norm_num)
          _ = _ := by ring
      nlinarith
    have h6 : r ≤ 2*(k+1) := by
      have : r*T ≤ 2*(k+1)*T := by
        rw [← hr]
        calc (H:ℝ) ≤ 2*a*(k+1) := h1.le
          _ ≤ 2*T*(k+1) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_right this T0
    rw [h4]; linarith
  · nlinarith

theorem four_step (hl : Large e L) (hT : (T:ℝ) = 2^L) (hw : w ≤ 2^(-(1-e)*L))
    (hx : Outcome e L w t x) {a s : ℕ} (a0 : 0 < a) (h1 : 2*e*L ≤ Real.logb 2 a)
    (h2 : Real.logb 2 a ≤ (1-4*e)*L) (hs : s+24*⌊del e*a⌋₊ ≤ 4*a) {y : ℝ} (h : Bnd x c a y) :
    Bnd x c s (y+((16/3+3*e)*L+Real.logb 2 a/6+3)) := by
  obtain ⟨M, M0, hM, hg⟩ := h
  have hL := hl.hL
  have e0 := hl.e0
  have e1 := hl.e1
  have heL := hl.heL
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast a0
  have x0 : 0 ≤ Real.logb 2 a := Real.logb_nonneg one_lt_two a1
  have hga := hx.four hw a a0 h2 c
  have ha : (a:ℝ) = 2^Real.logb 2 a := (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
  set u := Real.logb 2 a
  have T0' : 0 < T := by
    have : (0:ℝ) < T := by rw [hT]; exact e_pos _
    exact_mod_cast this
  obtain ⟨q1, q2⟩ := ceil_bounds (y := (13/3+3*e)*L+u/6) (by positivity)
  change _ ≤ (q₄ e L u:ℝ) at q1
  change (q₄ e L u:ℝ) ≤ _ at q2
  have q0 : 0 < q₄ e L u := by
    have := (e_pos _).trans_le q1
    exact_mod_cast this
  refine ⟨4*T*q₄ e L u*M, by positivity, ?_, ?_⟩
  · have e2 : (4:ℝ) = 2^(2:ℝ) := by
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
    push_cast
    calc 4*(T:ℝ)*q₄ e L u*M ≤ 4*2^L*2^((13/3+3*e)*L+u/6+1)*2^y := by rw [hT]; gcongr
      _ = 2^(2+L+((13/3+3*e)*L+u/6+1)+y) := by rw [e2, e_mul, e_mul, e_mul]
      _ = _ := by congr 1; ring
  refine good_four (z := 2^(e*L-u/2)) T0' q0 M0 hg hga (e_pos _).le ?_ ?_ hs
  · exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  let Z : ℝ := 2^(e*L+u/2)
  have hZ : 1000*L ≤ Z := hl.hexp.trans (e_le (by linarith))
  have za : (2:ℝ)^(e*L-u/2)*a = Z := by
    rw [ha, e_mul]; congr 1; ring
  have hh : 2*Z ≤ h₄ e L u+1 := by
    refine le_trans (le_of_eq ?_) (floor_bounds (y := u/2+e*L+1) (by positivity)).1
    rw [← e_mul, Real.rpow_one, mul_comm, show u/2+e*L = e*L+u/2 by ring]
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have hq : (q₄ e L u:ℝ) ≤ Real.exp (4*L) := by
    refine q2.trans ((e_le (b := 5*L) ?_).trans ?_)
    · nlinarith
    · rw [Real.rpow_def_of_pos two_pos]
      exact Real.exp_le_exp.mpr (by nlinarith)
  have t1 : (q₄ e L u:ℝ)*(Real.exp (2^(e*L-u/2)*a)/2^(h₄ e L u+1)) ≤ Real.exp (-L) := by
    have h3 : Real.exp ((1386/1000)*Z) ≤ 2^(h₄ e L u+1) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
      refine Real.exp_le_exp.mpr ?_
      push_cast; nlinarith
    calc _ ≤ Real.exp (4*L)*(Real.exp Z/Real.exp ((1386/1000)*Z)) := by rw [za]; gcongr
      _ = Real.exp (4*L+(Z-1386/1000*Z)) := by rw [← Real.exp_sub, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have t2 : (q₄ e L u:ℝ)^2*Real.exp (-((2^(e*L-u/2))^2*(⌊del e*a⌋₊+1 : ℕ))) ≤ Real.exp (-L) := by
    have h3 : 100*L ≤ (2^(e*L-u/2))^2*(⌊del e*a⌋₊+1 : ℕ) := by
      have h4 : del e*a ≤ (⌊del e*a⌋₊+1 : ℕ) := by push_cast; exact (Nat.lt_floor_add_one _).le
      calc 100*L ≤ del e*2^(2*e*L) := hl.hdet
        _ = (2^(e*L-u/2))^2*(del e*a) := by
            have : (2:ℝ)^(2*e*L) = (2^(e*L-u/2))^2*2^u := by
              rw [e_pow, e_mul]; congr 1; push_cast; ring
            rw [this, ← ha]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
    calc _ ≤ (Real.exp (4*L))^2*Real.exp (-(100*L)) := by gcongr
      _ = Real.exp ((2:ℕ)*(4*L)+-(100*L)) := by rw [Real.exp_add, Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; linarith)
  have t3 : Real.exp (-L) < 1/2 := by
    have : Real.exp (-L) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have := Real.exp_neg_one_lt_d9
    linarith
  linarith

/-- The potential function for four-way merges. -/
noncomputable def pot (e L l : ℝ) : ℝ := (8/3+5*e)*L*l+l^2/24

theorem pot_mono (e0 : 0 < e) (hL : 0 ≤ L) {l l' : ℝ} (l0 : 0 ≤ l) (h : l ≤ l') :
    pot e L l ≤ pot e L l' := by
  unfold pot
  have : 0 ≤ (8/3+5*e)*L := by positivity
  have := mul_le_mul_of_nonneg_left h this
  have := pow_le_pow_left₀ l0 h 2
  linarith

/-- Repeated four-way merges. -/
theorem four_chain (hl : Large e L) (hT : (T:ℝ) = 2^L) (hw : w ≤ 2^(-(1-e)*L))
    (hx : Outcome e L w t x) {B : ℝ}
    (hB : ∀ s : ℕ, 1 ≤ s → Real.logb 2 s ≤ 2*e*L+3 → Bnd x c s B) (s : ℕ) (hs : 1 ≤ s)
    (hls : Real.logb 2 s ≤ (1-4*e)*L) : Bnd x c s (B+pot e L (Real.logb 2 s)) := by
  have hL := hl.hL
  have e0 := hl.e0
  have e1 := hl.e1
  have heL := hl.heL
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have l0 : 0 ≤ Real.logb 2 s := Real.logb_nonneg one_lt_two s1
  by_cases hsm : Real.logb 2 s ≤ 2*e*L+3
  · refine (hB s hs hsm).mono le_rfl ?_
    have : 0 ≤ pot e L (Real.logb 2 s) := by unfold pot; positivity
    linarith
  rw [not_le] at hsm
  have es : (s:ℝ) = 2^Real.logb 2 s := (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
  set l := Real.logb 2 s
  let ρ : ℝ := 2^(2-e/2)
  have ρ0 : 0 < ρ := e_pos _
  have ρ4 : ρ ≤ 4 := by
    calc ρ ≤ 2^((2:ℕ):ℝ) := e_le (by push_cast; linarith)
      _ = 4 := by rw [Real.rpow_natCast]; norm_num
  have hρ : 4-24*del e = ρ := by simp only [del, ρ]; ring
  let a := ⌈(s:ℝ)/ρ⌉₊
  have a1 : (s:ℝ)/ρ ≤ a := Nat.le_ceil _
  have a2 : (a:ℝ) ≤ 2^(l-(2-e)) := by
    have h1 : (a:ℝ) ≤ s/ρ+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (s:ℝ)/ρ = s*2^(-(2-e/2)) := by rw [Real.rpow_neg two_pos.le]; rfl
    have h3 : (2:ℝ)^(2*e*L) ≤ s := by rw [es]; exact e_le (by linarith)
    have h4 : 0 ≤ (2:ℝ)^(-(2-e))-2^(-(2-e/2)) := sub_nonneg.mpr (e_le (by linarith))
    have h5 := hl.round.trans (mul_le_mul_of_nonneg_right h3 h4)
    have h6 : (2:ℝ)^(l-(2-e)) = s*2^(-(2-e)) := by rw [es, e_mul]; congr 1
    rw [h6]; linarith
  have a0 : 0 < a := Nat.ceil_pos.mpr (by positivity)
  have a0' : (0:ℝ) < a := by exact_mod_cast a0
  have la2 : Real.logb 2 a ≤ l-(2-e) := by
    rwa [Real.logb_le_iff_le_rpow one_lt_two a0']
  have la1 : 2*e*L+1 ≤ Real.logb 2 a := by
    rw [Real.le_logb_iff_rpow_le one_lt_two a0']
    refine le_trans ?_ a1
    rw [le_div_iff₀ ρ0]
    calc _ ≤ (2:ℝ)^(2*e*L+1)*2^((2:ℕ):ℝ) :=
          mul_le_mul_of_nonneg_left (ρ4.trans (by rw [Real.rpow_natCast]; norm_num)) (e_pos _).le
      _ = 2^(2*e*L+1+(2:ℕ)) := e_mul _ _
      _ ≤ 2^l := e_le (by push_cast; linarith)
      _ = s := es.symm
  have has : a < s := by
    have : (a:ℝ) < s := by
      rw [es]; exact a2.trans_lt (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith))
    exact_mod_cast this
  have hr : s+24*⌊del e*a⌋₊ ≤ 4*a := by
    have h0 : 0 ≤ del e := by
      have : 0 ≤ 24*del e := by linarith
      linarith
    have h1 := Nat.floor_le (show 0 ≤ del e*a by positivity)
    have h2 : (s:ℝ) ≤ a*ρ := (div_le_iff₀ ρ0).mp a1
    have h3 : (s+24*⌊del e*a⌋₊:ℝ) ≤ 4*a := by rw [← hρ] at h2; linarith
    exact_mod_cast h3
  refine (four_step hl hT hw hx a0 (by linarith) (by linarith) hr
    (ih a has a0 (by linarith))).mono le_rfl ?_
  set u := Real.logb 2 a
  have u0 : 0 ≤ u := by nlinarith
  have h1 : pot e L (u+(2-e)) ≤ pot e L l :=
    pot_mono e0 (by linarith) (by linarith) (by linarith)
  have uL : u ≤ L := by nlinarith
  have h2 : pot e L u+((16/3+3*e)*L+u/6+3) ≤ pot e L (u+(2-e)) := by
    unfold pot
    have h3 : e*u ≤ e*L := mul_le_mul_of_nonneg_left uL e0.le
    have h4 : e*(e*L) ≤ 1/10*(e*L) := mul_le_mul_of_nonneg_right e1 (by positivity)
    nlinarith
  linarith

/-- Repeated two-way merges. -/
theorem two_chain (hl : Large e L) (hT : (T:ℝ) = 2^L) (w0 : 0 ≤ w) (w1 : w ≤ 1/2)
    (hx : Outcome e L w t x) {a : ℕ} (a0 : 0 < a) {y : ℝ} (h : Bnd x c a y) (k : ℕ)
    (hk : a*2^k ≤ 2*T) : Bnd x c (a*2^k) (y+k*(10*L+7)+lam w*(a*2^k : ℕ)) := by
  have l0 : 0 ≤ lam w := w0.trans (le_lam w0 w1)
  induction k with
  | zero =>
    refine h.mono (by simp) ?_
    have : 0 ≤ lam w*(a*2^0 : ℕ) := by positivity
    push_cast at this ⊢; linarith
  | succ k ih =>
    have e1 : a*2^(k+1) = 2*(a*2^k) := by ring
    have h1 : a*2^k ≤ T := by omega
    refine (two_step hl hT w0 w1 hx (by positivity) h1 (ih (by omega))).mono e1.le ?_
    rw [e1]; push_cast; apply le_of_eq; ring

theorem bnd_one (x : Coin T → Bool) (c : Bool) : Bnd x c 1 0 :=
  ⟨1, one_pos, by simp, good_one x c⟩

/-- The total cost. -/
theorem cost (hl : Large e L) (hT : (T:ℝ) = 2^L) (w0 : 0 ≤ w) (w1 : w ≤ 1/2)
    (hx : Outcome e L w t x) : Bnd x c T ((65/24+70*e)*L^2+4*(lam w*T)) := by
  have hL := hl.hL
  have e0 := hl.e0
  have e1 := hl.e1
  have heL := hl.heL
  have hlw := le_lam w0 w1
  have l0 : 0 ≤ lam w := w0.trans hlw
  have T0 : (0:ℝ) < T := by rw [hT]; exact e_pos _
  have two : (2:ℝ) = 2^(1:ℝ) := (Real.rpow_one 2).symm
  have L2 : 100*L ≤ L^2 := by nlinarith
  by_cases hw : w ≤ 2^(-(1-e)*L)
  swap
  · rw [not_le] at hw
    let k := ⌈L⌉₊
    have k1 : L ≤ k := Nat.le_ceil _
    have k2 : (k:ℝ) ≤ L+1 := (Nat.ceil_lt_add_one (by linarith)).le
    have hk1 : T ≤ 1*2^k := by
      have : (T:ℝ) ≤ 2^k := by rw [hT, ← Real.rpow_natCast]; exact e_le k1
      rw [one_mul]; exact_mod_cast this
    have hk2 : 1*2^k ≤ 2*T := by
      have : (2:ℝ)^k ≤ 2*T := by
        rw [hT, ← Real.rpow_natCast]
        calc _ ≤ (2:ℝ)^(1+L) := e_le (by linarith)
          _ = _ := by rw [← e_mul, Real.rpow_one]
      rw [one_mul]; exact_mod_cast this
    refine (two_chain hl hT w0 w1 hx one_pos (bnd_one x c) k hk2).mono hk1 ?_
    have h1 : lam w*(1*2^k : ℕ) ≤ lam w*(2*T) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hk2) l0
    have h2 : (1000*L)^2 ≤ lam w*T := by
      calc (1000*L)^2 ≤ (2^(e/2*L))^2 := pow_le_pow_left₀ (by positivity) hl.hexp 2
        _ = 2^(-(1-e)*L)*T := by rw [e_pow, hT, e_mul]; congr 1; push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hw.le.trans hlw) T0.le
    have h3 : (k:ℝ)*(10*L+7) ≤ (L+1)*(10*L+7) := by gcongr
    have h4 : 0 ≤ (65/24+70*e)*L^2 := by positivity
    nlinarith
  let k := ⌈2*e*L+3⌉₊
  have k1 : 2*e*L+3 ≤ k := Nat.le_ceil _
  have k2 : (k:ℝ) ≤ 2*e*L+4 := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 2*e*L+3 by positivity)).le; linarith
  have hk2 : 1*2^k ≤ 2*T := by
    have : (2:ℝ)^k ≤ 2*T := by
      rw [hT, ← Real.rpow_natCast]
      calc _ ≤ (2:ℝ)^(1+L) := e_le (by nlinarith)
        _ = _ := by rw [← e_mul, Real.rpow_one]
    rw [one_mul]; exact_mod_cast this
  let B : ℝ := (2*e*L+4)*(10*L+7)+lam w*(2*T)
  have hB : ∀ s : ℕ, 1 ≤ s → Real.logb 2 s ≤ 2*e*L+3 → Bnd x c s B := by
    intro s hs hls
    have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
    have hs2 : s ≤ 1*2^k := by
      have : (s:ℝ) ≤ 2^k := by
        rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow one_lt_two (by linarith)]
        exact hls.trans k1
      rw [one_mul]; exact_mod_cast this
    refine (two_chain hl hT w0 w1 hx one_pos (bnd_one x c) k hk2).mono hs2 ?_
    have h1 : lam w*(1*2^k : ℕ) ≤ lam w*(2*T) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hk2) l0
    have h3 : (k:ℝ)*(10*L+7) ≤ (2*e*L+4)*(10*L+7) := by gcongr
    simp only [B]; linarith
  let S := ⌊(2:ℝ)^((1-4*e)*L)⌋₊
  have y0 : 1 ≤ (1-4*e)*L := by nlinarith
  have S1 : 1 ≤ S := Nat.le_floor (by
    push_cast; exact Real.one_le_rpow one_le_two (by linarith))
  have S1' : (1:ℝ) ≤ S := by exact_mod_cast S1
  have S2 : (S:ℝ) ≤ 2^((1-4*e)*L) := Nat.floor_le (e_pos _).le
  have S3 : Real.logb 2 S ≤ (1-4*e)*L := by
    rwa [Real.logb_le_iff_le_rpow one_lt_two (by linarith)]
  have S4 : (1-4*e)*L-1 ≤ Real.logb 2 S := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_sub two_pos, Real.rpow_one]
    have := Nat.lt_floor_add_one ((2:ℝ)^((1-4*e)*L))
    change _ < (S:ℝ)+1 at this
    linarith
  have hS := four_chain (c := c) hl hT hw hx hB S S1 S3
  have eS : (S:ℝ) = 2^Real.logb 2 S :=
    (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
  have u0 : 0 ≤ Real.logb 2 S := Real.logb_nonneg one_lt_two S1'
  set u := Real.logb 2 S
  let j := ⌈L-u⌉₊
  have uL : u ≤ L := by nlinarith
  have j1 : L-u ≤ j := Nat.le_ceil _
  have j2 : (j:ℝ) ≤ L-u+1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hj1 : T ≤ S*2^j := by
    have : (T:ℝ) ≤ S*2^j := by
      rw [hT, eS, ← Real.rpow_natCast, e_mul]; exact e_le (by linarith)
    exact_mod_cast this
  have hj2 : S*2^j ≤ 2*T := by
    have : (S:ℝ)*2^j ≤ 2*T := by
      rw [hT, eS, ← Real.rpow_natCast, e_mul]
      calc _ ≤ (2:ℝ)^(1+L) := e_le (by linarith)
        _ = _ := by rw [← e_mul, Real.rpow_one]
    exact_mod_cast this
  refine (two_chain hl hT w0 w1 hx S1 hS j hj2).mono hj1 ?_
  have h1 : lam w*(S*2^j : ℕ) ≤ lam w*(2*T) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hj2) l0
  have h2 : (j:ℝ)*(10*L+7) ≤ (4*e*L+2)*(10*L+7) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h3 : pot e L u ≤ (65/24+5*e)*L^2 :=
    (pot_mono e0 (by linarith) u0 uL).trans (le_of_eq (by unfold pot; ring))
  have h4 : (6*(e*L)+6)*(10*L+7) ≤ 65*e*L^2 := by nlinarith
  simp only [B]
  linarith

end LocRam
