import Conjectures.CillerueloQuasiSidon.StageLineTwoLabelPathOpt
import Conjectures.CillerueloQuasiSidon.StageLeaveExistsOpt
import Conjectures.CillerueloQuasiSidon.StageLeaveArithOpt
import Conjectures.CillerueloQuasiSidon.StageTwoLeaveFiveOpt
import Mathlib.Tactic

/-!
# The path from a `LineStartOpt` stage to the stage after the stage with two labels, with options

`exists_leave_path_opt`: `exists_line_two_label_path_opt` followed by the boundary `t → v` into the
stage `v` of `SecPlane.leaveOpt` (both in the exchanged coordinates, `Stage.swapG` of the stage `t`
with two labels and options), which is `Stage.crs_inj_leave_five_opt`. The shifts, the numbers `τ`
and the enumeration of the inputs of `t` are chosen first from the steps of `v`. The six option
sets `A0, ..., A5` are consecutively disjoint.
-/

open Finset

namespace CillerueloQuasiSidon

set_option maxHeartbeats 16000000 in
theorem exists_leave_path_opt (κ : ℕ) (e W : ℕ) (hW4 : 4 ≤ W) (heW : e ≤ W) (ε : ℝ) (p : ℕ)
    [Fact p.Prime] (n K : ℕ) (hn : 2 ≤ n) (h6n : 6 * n ≤ p) (hK : p ≤ K * n)
    (hWn : 448 * n * n ≤ 2 ^ W) (hn4 : n ≤ 4 ^ W) (k : ℕ) (hk : 0 < k)
    (he : 1 / (n : ℝ) + 1 / n + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1))
    (P M Z : ℕ) [Fact P.Prime] (d : ℕ → ℤ × ℤ)
    (Hs Nd : ℕ) (hHs : 1 ≤ Hs) (hpNd : p ≤ Nd) (hSec : SecPlane P M Z d W ε Hs Nd)
    (hdetN : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (Q : ℕ) [Fact Q.Prime] (dQ : ℕ → ℤ × ℤ)
    (hdetQ : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (L : ℕ) [Fact L.Prime] (S E K' cu n₃ K₃ m0 : ℕ) (hS1 : 1 ≤ S) (hSH : S ≤ Hs) (hSE : S ≤ E)
    (hEK : E ≤ K' * S) (hKS : K' * S ≤ 4 * L) (hLE : 2 * L ≤ E) (hEQ : E ≤ 4 * L * Q)
    (hRS : 4 * L ^ 2 ≤ E ^ 2)
    (hLS : 6 * n + 2 * S ≤ L) (hcuS : 3 * n + S ≤ cu) (hcuNd : cu + n₃ ≤ Nd)
    (het : 1 / (n : ℝ) + (if S = 1 then (0 : ℝ) else 1 / S) + 1 / n + 2 * ε +
      ((n / k + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1))
    (hn₃ : 2 ≤ n₃) (hn₃4 : n₃ ≤ 4 ^ W) (hcuL : cu + n₃ ≤ L) (hLN : L ≤ Nd) (hK₃ : 6 * L ≤ K₃ * n₃)
    (hK₃S : K₃ * n₃ ≤ 11 * (K' * S))
    (hmp : m0 + n₃ ≤ p) (hm0 : 6 * n ≤ m0)
    (hev : 1 / (n₃ : ℝ) + 1 / n₃ + 1 / n₃ + 2 * ε + ((n₃ / k + 1 : ℕ) : ℝ) / n₃ ≤ 1 / (e + 1))
    (c₁ n₁ : ℕ) (hc₁Nd : c₁ + n₁ ≤ Nd) (hc₁ : cu + n₃ ≤ c₁)
    (q Rd : ℕ) [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R : ℕ) (hRpos : 0 < R) (hRq : R ≤ q) (hRd : 2 * q ≤ Rd)
    (hκp : 46 * p ≤ κ * n) (hRd16 : Rd ≤ 512 * R ^ 2) (A0 A1 A2 A3 A4 A5 : ℕ → ℕ)
    (o0 : OptSteps q R k A0) (o1 : OptSteps q R k A1) (o2 : OptSteps q R k A2)
    (o3 : OptSteps q R k A3) (o4 : OptSteps q R k A4) (o5 : OptSteps q R k A5)
    (o01 : OptStepsPair q R k A0 A1)
    (o12 : OptStepsPair q R k A1 A2) (o23 : OptStepsPair q R k A2 A3)
    (o34 : OptStepsPair q R k A3 A4) (o45 : OptStepsPair q R k A4 A5)
    (shiftV : ℕ → ℕ → ℕ → ℕ)
    (hshV : ∀ h i w, shiftV h i w ≤ (2 ^ h / (512 * K₃ * n₃ * P * (p * Q * R))) ^ 2)
    (τV : ℕ → ℕ → ℕ → ℕ → ℝ) (ordV : ℕ → ℕ → ℕ → ℕ) :
    ∃ H : ℕ, ∀ j (u : Stage), LineStartOpt p κ P M Z Q d dQ W ε n K j q Rd R k lam A0 u → H ≤ u.h →
      ∃ v : Stage, LeaveLayoutOpt p P M d m0 cu Q L dQ q Rd lam k R A5 v ∧ v.h = u.h + 5 * W ∧
        v.W = W ∧ v.n = n₃ ∧ v.Z = Z ∧ v.ε = ε ∧
        v.X0 = 2 ^ (u.h + 5 * W) / (512 * K₃ * n₃ * P * (p * Q * R)) ∧
        v.step = stepFun n₃ (2 ^ (u.h + 5 * W) / (512 * K₃ * n₃ * P * (p * Q * R))) ∧
        v.Cv = 2 * ((512 * K₃ : ℕ) : ℝ) ∧
        v.frac = 1 / n₃ + 1 / n₃ + 1 / n₃ + 2 * ε + ((n₃ / k + 1 : ℕ) : ℝ) / n₃ ∧
        v.shift = shiftV v.h ∧
        v.Aq = 4 ^ (u.h + 5 * W) / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) + 1 ∧
        OffTo d cu c₁ n₁ n₃ 1 (τV v.h) (ordV v.h) v ∧
        Stage.Path (1024 * (κ : ℝ) * K' + 1024 * K₃) e u v := by
  classical
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by omega
  have hppos : 0 < p := by omega
  have hPpos := (Fact.out : P.Prime).pos
  have hQpos := (Fact.out : Q.Prime).pos
  have hLpos := (Fact.out : L.Prime).pos
  have hL3 : 3 ≤ L := by omega
  have hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0 :=
    fun i hi j hj => hdetN i (by omega) j (by omega)
  have hdetQp : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0 :=
    fun i hi j hj => hdetQ i (by omega) j (by omega)
  have hκ0 : 0 < κ := opt_a_pos hppos hκp
  have hK₃0 : 0 < K₃ := by
    rcases Nat.eq_zero_or_pos K₃ with h | h
    · rw [h, zero_mul] at hK₃; omega
    · exact h
  have hK'0 : 0 < K' := by
    rcases Nat.eq_zero_or_pos K' with h | h
    · rw [h, zero_mul] at hEK; omega
    · exact h
  obtain ⟨H1, hmain⟩ := exists_line_two_label_path_opt κ e W hW4 heW ε p n K hn (by omega) hK hWn
    hn4 k hk he P M Z d hdet Hs Nd hHs hpNd hSec Q dQ hdetQp L S E K' cu n₃ hS1 hSH hSE hEK hKS
    hLE hEQ hRS hLS (by omega) hcuNd het q Rd lam hlam R hRpos hRq hRd hκp hRd16 A0 A1 A2 A3 A4 o0 o1 o2
    o3 o4 o01 o12 o23 o34
  have dj : ∀ a b la lb : ℕ, a + la ≤ b ∨ b + lb ≤ a →
      Disjoint (Set.Ico a (a + la)) (Set.Ico b (b + lb)) := by
    intro a b la lb hab
    rw [Set.disjoint_left]
    intro x h1 h2
    rw [Set.mem_Ico] at h1 h2
    omega
  have hxn : ∀ x, x < 3 → x * n + n ≤ 3 * n := fun x hx => by nlinarith
  have keyL : ∀ a : ℕ, a < 3 → ∃ g : ℕ, ∀ h, g ≤ h → ∀ (shift : ℕ → ℕ → ℕ)
      (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      (∀ i w, shift i w ≤ (2 ^ h / (512 * K₃ * n₃ * P * (p * Q * R))) ^ 2) →
      ∃ v : Stage, LeaveLayoutOpt p P M d m0 cu Q L dQ q Rd lam k R A5 v ∧
        v.h = h ∧ v.W = W ∧ v.n = n₃ ∧ v.Z = Z ∧ v.ε = ε ∧
        v.X0 = 2 ^ h / (512 * K₃ * n₃ * P * (p * Q * R)) ∧
        v.step = stepFun n₃ (2 ^ h / (512 * K₃ * n₃ * P * (p * Q * R))) ∧ v.shift = shift ∧
        v.Cv = 2 * ((512 * K₃ : ℕ) : ℝ) ∧
        v.Aq = 4 ^ h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) + 1 ∧
        v.frac = 1 / n₃ + 1 / n₃ + 1 / n₃ + 2 * ε + ((n₃ / k + 1 : ℕ) : ℝ) / n₃ ∧
        OffFrom d (a * n) n n₃ 1 v ∧ OffTo d cu c₁ n₁ n₃ 1 τ ordOf v := by
    intro a ha
    have h1 := hxn a ha
    exact hSec.leaveOpt hHs p Q L K₃ n₃ cu m0 (a * n) n dQ hL3 hn₃ (by omega) hcuNd hcuL hLN hK₃
      hmp (by omega) (dj _ _ _ _ (Or.inr (by omega))) c₁ n₁ hc₁Nd (dj _ _ _ _ (Or.inl hc₁))
      (dj _ _ _ _ (Or.inr (by omega))) hdetQ q Rd lam hlam R k hk hRpos hRq hRd A5 o5.hco o5.hAR o5.hAq
      hRd16
  choose! g hg using keyL
  set V := 512 * K₃ * n₃ * P * (p * Q * R) with hV
  set Dt := 128 * κ * K' * n * S * P * (Q * R) with hDt
  have hVpos : 0 < V := by positivity
  have hVB : V ≤ Dt := by
    have e1 : V = (P * (Q * R)) * (512 * K₃ * n₃ * p) := by rw [hV]; ring
    have e2 : Dt = (P * (Q * R)) * (128 * κ * K' * n * S) := by rw [hDt]; ring
    rw [e1, e2]
    refine Nat.mul_le_mul_left _ ?_
    calc 512 * K₃ * n₃ * p = 512 * (K₃ * n₃) * p := by ring
      _ ≤ 512 * (11 * (K' * S)) * p :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK₃S)
      _ ≤ 128 * (K' * S) * (46 * p) := by nlinarith [Nat.zero_le (K' * S * p)]
      _ ≤ 128 * (K' * S) * (κ * n) := Nat.mul_le_mul_left _ hκp
      _ = _ := by ring
  obtain ⟨h₁, harith⟩ := leave_arith_opt W n n₃ V Dt (by omega) hVpos hVB
  refine ⟨max (max (max H1 h₁) (g 0 + g 1 + g 2)) 0, ?_⟩
  intro j u hu hH
  simp only [max_le_iff] at hH
  obtain ⟨⟨⟨hH1, hH2⟩, hH3⟩, -⟩ := hH
  have hjm : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hjm1 : (j + 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hgj : g ((j + 1) % 3) ≤ g 0 + g 1 + g 2 := by
    have h3 : (j + 1) % 3 = 0 ∨ (j + 1) % 3 = 1 ∨ (j + 1) % 3 = 2 := by omega
    rcases h3 with h | h | h <;> rw [h] <;> omega
  have hcls : ∀ x, cls n x + n ≤ 3 * n := fun x => by
    have := Nat.mod_lt x (by norm_num : 0 < 3)
    show x % 3 * n + n ≤ 3 * n
    nlinarith
  obtain ⟨b1, b2, b3, b4, b5⟩ := harith u.h hH2
  set X0t := 2 ^ (u.h + 4 * W) / Dt with hX0t
  set X2 := 2 ^ (u.h + 5 * W) / V with hX2
  set Aqt := 4 ^ (u.h + 4 * W) / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) + 1
    with hAqt
  obtain ⟨shift0, m, wordE, idxE, levE, τ0, hsh0, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
    exists_boundary_data_two W n n₃ X0t X0t X2 Aqt hn₃4 b1 b2 b3 b4 b5
  set ordT : ℕ → ℕ → ℕ := fun w x =>
    if h : ∃ k, k < m ∧ wordE k = w ∧ idxE k = x then h.choose else 0 with hordT
  have hord : ∀ k < m, ordT (wordE k) (idxE k) = k := by
    intro k hk
    have hex : ∃ k', k' < m ∧ wordE k' = wordE k ∧ idxE k' = idxE k := ⟨k, hk, rfl, rfl⟩
    have e : ordT (wordE k) (idxE k) = hex.choose := by simp only [hordT, hex, dite_true]
    obtain ⟨q1, q2, q3⟩ := hex.choose_spec
    rw [e]
    exact hdist _ q1 _ hk q2 q3
  set shiftT : ℕ → ℕ → ℕ := fun i w => if i < n then shift0 i w else 0 with hshiftT
  have hshT : ∀ i w, shiftT i w ≤ X0t ^ 2 := by
    intro i w
    by_cases hi : i < n
    · simp only [hshiftT, hi, ite_true]
      exact hsh0 i hi w
    · simp only [hshiftT, hi, ite_false]; exact Nat.zero_le _
  set τT : ℕ → ℕ → ℕ → ℝ := fun g' jj k => τ0 (g' - cls n (j + 1)) (jj - cu) k with hτT
  obtain ⟨s, t, hs, ht, t_h, t_W, t_n, t_S, t_Z, t_ε, t_X, t_step, t_shift, t_Cv, t_Aq, t_frac,
    to1, to2, hpath⟩ := hmain j u hu hH1 shiftT τT ordT hshT
  obtain ⟨v, vl, v_h, v_W, v_n, v_Z, v_ε, v_X, v_step, v_shift, v_Cv, v_Aq, v_frac, vo, vo1⟩ :=
    hg ((j + 1) % 3) hjm1 (u.h + 5 * W) (by omega) (shiftV (u.h + 5 * W))
      (τV (u.h + 5 * W)) (ordV (u.h + 5 * W)) (hshV _)
  refine ⟨v, vl, v_h, v_W, v_n, v_Z, v_ε, v_X, v_step, v_Cv, v_frac,
    by rw [v_shift, v_h], v_Aq, by rw [v_h]; exact vo1, ?_⟩
  have hTt : 4 ≤ t.T := by have := ht.hT; omega
  have hSt : t.jS ≠ 3 := by have := ht.hjS; omega
  have hcn : cls n (j + 1) = (j + 1) % 3 * n := rfl
  have hcl1 := hcls (j + 1)
  have hbound : ∀ i < n, cls n (j + 1) + i < 3 * n := fun i hi => by omega
  have hsw : ∀ k, Equiv.swap (1 : ℕ) 3 k = 3 ↔ k = 1 := fun k => by
    constructor
    · intro h; have := congrArg (Equiv.swap (1 : ℕ) 3) h; simpa using this
    · intro h; rw [h]; exact Equiv.swap_apply_left _ _
  obtain ⟨hstp, hinjs⟩ := stepFun_spec b1
  obtain ⟨hstv, -⟩ := stepFun_spec b2
  have hPt : t.P = P := ht.hP
  have : Fact t.P.Prime := ⟨t.hP⟩
  have hdets : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ t.P d i) (dirZ t.P d j) ≠ 0 := by
    have key : ∀ (a : ℕ) [Fact a.Prime], a = P →
        ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ a d i) (dirZ a d j) ≠ 0 := by
      intro a _ ea
      subst ea
      exact hdetN
    exact key t.P hPt
  have hdec3 : ∀ i < n, ∀ j' < v.n, ∀ x x', x < (t.swapG hTt ht.hjL ht.hjA hSt).b 1 →
      x' < (t.swapG hTt ht.hjL ht.hjA hSt).b 1 → ∀ y y', y < v.b 1 → y' < v.b 1 →
      (t.swapG hTt ht.hjL ht.hjA hSt).dg 1 i x + v.dg 1 j' y =
        (t.swapG hTt ht.hjL ht.hjA hSt).dg 1 i x' + v.dg 1 j' y' → x = x' ∧ y = y' := by
    intro i hi j' hj' x x' hx hx' y y' hy hy' h
    have hbq : (t.swapG hTt ht.hjL ht.hjA hSt).b 1 = Q := by
      show t.b (Equiv.swap 1 3 1) = Q
      rw [Equiv.swap_apply_left, ht.hb3]
    rw [hbq] at hx hx'
    rw [vl.hb3] at hy hy'
    have e1 : (t.swapG hTt ht.hjL ht.hjA hSt).dg 1 i =
        Stage.planeDigit Q dQ (cls n (j + 1) + i) := by
      funext x
      show t.dg (Equiv.swap 1 3 1) i x = _
      rw [Equiv.swap_apply_left, ht.hdg3]
    rw [e1, vl.hdg3, vl.hdg3] at h
    rw [v_n] at hj'
    exact Stage.planeDigit_add_decode hdetQ (i := cls n (j + 1) + i) (j := cu + j')
      (by omega) (by omega) (by omega) hx hy hx' hy' h
  have hdec2 : ∀ i < n, ∀ j' < v.n, ∀ x x', x < (t.swapG hTt ht.hjL ht.hjA hSt).b 2 →
      x' < (t.swapG hTt ht.hjL ht.hjA hSt).b 2 → ∀ y y', y < v.b 2 → y' < v.b 2 →
      (t.swapG hTt ht.hjL ht.hjA hSt).dg 2 i x + v.dg 2 j' y =
        (t.swapG hTt ht.hjL ht.hjA hSt).dg 2 i x' + v.dg 2 j' y' → x = x' ∧ y = y' := by
    intro i hi j' hj' x x' hx hx' y y' hy hy' h
    have hbq : (t.swapG hTt ht.hjL ht.hjA hSt).b 2 = R := by
      show t.b (Equiv.swap 1 3 2) = R
      rw [Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num), ht.hb2]
    rw [hbq] at hx hx'
    rw [vl.hbD] at hy hy'
    have e1 : (t.swapG hTt ht.hjL ht.hjA hSt).dg 2 i = fun x => optDigit q lam (A4 (i % k)) x := by
      funext x
      show t.dg (Equiv.swap 1 3 2) i x = _
      rw [Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num), ht.hdg2]
    rw [e1, vl.hdgD, vl.hdgD] at h
    exact option_pair_decode_coprime q hlam (o45.hco _ (Nat.mod_lt _ hk) _ (Nat.mod_lt _ hk))
      (o4.hAR _ (Nat.mod_lt _ hk)) (o5.hAR _ (Nat.mod_lt _ hk))
      (o45.hAq _ (Nat.mod_lt _ hk) _ (Nat.mod_lt _ hk)) hx hx' hy hy' h
  have cinj : ∀ (μ μ' : (t.swapG hTt ht.hjL ht.hjA hSt).Mk) (ν ν' : v.Mk),
      Stage.Crs (t.swapG hTt ht.hjL ht.hjA hSt) v μ ν →
      Stage.Crs (t.swapG hTt ht.hjL ht.hjA hSt) v μ' ν' →
      (t.swapG hTt ht.hjL ht.hjA hSt).val μ + v.val ν =
        (t.swapG hTt ht.hjL ht.hjA hSt).val μ' + v.val ν' → μ = μ' ∧ ν = ν' := by
    intro μ μ' ν ν' hc hc' hsum
    set a := t.swapG hTt ht.hjL ht.hjA hSt with ha
    have hsw2 : ∀ k, a.b k = t.b (Equiv.swap 1 3 k) := fun k => rfl
    have hcpP : 2 * (cls n (j + 1) + n) ≤ p := by omega
    have hmpv : m0 + v.n ≤ p := by rw [v_n]; exact hmp
    have hslv : ∀ j' < v.n, ∀ i < n, ∀ i' < n, i ≠ i' →
        (cls n (j + 1) + i) + (cls n (j + 1) + i') ≠ m0 + j' := by
      intro j' hj' i hi i' hi' hne
      have := hbound i hi; have := hbound i' hi'; omega
    have hcl : 3 * n + a.S ≤ cu := by show 3 * n + t.S ≤ cu; rw [t_S]; exact hcuS
    have hcuLv : cu + v.n ≤ L := by rw [v_n]; exact hcuL
    have hba : ∀ k, k ≠ 1 → k ≠ 2 → a.b k = 1 := fun k hk hk2 => by
      rw [hsw2]
      have h3 : ¬ Equiv.swap (1 : ℕ) 3 k = 3 := fun h => hk ((hsw k).1 h)
      have h2 : Equiv.swap (1 : ℕ) 3 k ≠ 2 := by
        intro h
        have := congrArg (Equiv.swap (1 : ℕ) 3) h
        rw [Equiv.swap_apply_self,
          Equiv.swap_apply_of_ne_of_ne (by norm_num : (2 : ℕ) ≠ 1) (by norm_num)] at this
        exact hk2 this
      exact ht.hb _ h2 h3
    have hrada : a.rad = optSwapRad p P Q L Rd := by
      funext k
      show t.rad (Equiv.swap 1 3 k) = _
      rw [ht.hrad]
      unfold optSwapRad swapRad twoLineOptRad twoLineRad
      by_cases h2 : k = 2
      · subst h2
        simp [Equiv.swap_apply_of_ne_of_ne]
      · have h2' : Equiv.swap (1 : ℕ) 3 k ≠ 2 := by
          intro h
          have := congrArg (Equiv.swap (1 : ℕ) 3) h
          rw [Equiv.swap_apply_self,
            Equiv.swap_apply_of_ne_of_ne (by norm_num : (2 : ℕ) ≠ 1) (by norm_num)] at this
          exact h2 this
        simp only [h2, h2', ite_false]
        by_cases h5 : Equiv.swap (1 : ℕ) 3 k = 5
        · simp [h5, simpleRad]
        · simp [h5]
    have hUa : v.U₂ = a.U₂ := by
      show v.U₂ = t.U₂
      rw [vl.hU, ht.hU]
    have hρa : a.ρ = stageDelta / (2 * a.M * 2 ^ a.W) := by
      show t.ρ = stageDelta / (2 * t.M * 2 ^ t.W)
      rw [ht.hρ, ht.hM]
    have hρb : v.ρ = stageDelta / (2 * a.M * 2 ^ v.W) := by
      rw [vl.hρ]
      show _ = stageDelta / (2 * t.M * 2 ^ v.W)
      rw [ht.hM]
    have hDD : 64 * a.U₂ ≤ V * V := by
      show 64 * t.U₂ ≤ _
      rw [ht.hU]
      have h1 : (6 * L) ^ 2 ≤ (K₃ * n₃) ^ 2 := Nat.pow_le_pow_left hK₃ 2
      have h2 : (K₃ * n₃) ^ 2 * Rd ≤ (K₃ * n₃) ^ 2 * (512 * R ^ 2) := Nat.mul_le_mul_left _ hRd16
      have h3 : (6 * L) ^ 2 * Rd ≤ (K₃ * n₃) ^ 2 * Rd := Nat.mul_le_mul_right _ h1
      have h4 : 36 * (L ^ 2 * Rd) ≤ 512 * ((K₃ * n₃) ^ 2 * R ^ 2) := by
        have e1 : (6 * L) ^ 2 * Rd = 36 * (L ^ 2 * Rd) := by ring
        have e2 : (K₃ * n₃) ^ 2 * (512 * R ^ 2) = 512 * ((K₃ * n₃) ^ 2 * R ^ 2) := by ring
        omega
      have e1 : 64 * (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) =
          (p ^ 2 * P ^ 2 * Q ^ 2) * (16384 * (L ^ 2 * Rd)) := by ring
      have e2 : V * V = (p ^ 2 * P ^ 2 * Q ^ 2) * (262144 * ((K₃ * n₃) ^ 2 * R ^ 2)) := by
        rw [hV]; ring
      rw [e1, e2]
      refine Nat.mul_le_mul_left _ ?_
      omega
    have hBq : 4 ^ (a.h + a.W) ≤ a.U₂ * v.Aq := by
      show 4 ^ (t.h + t.W) ≤ t.U₂ * v.Aq
      rw [t_h, t_W, ht.hU, v_Aq]
      have e : u.h + 4 * W + W = u.h + 5 * W := by ring
      rw [e]
      have hU0 : 0 < 16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd := by
        have := (Fact.out : q.Prime).pos
        have : 0 < Rd := by omega
        positivity
      have := (div_bounds (4 ^ (u.h + 5 * W)) _ hU0).2
      linarith
    have hX1 : X2 * V ≤ 2 ^ (a.h + a.W) := by
      show _ ≤ 2 ^ (t.h + t.W)
      rw [t_h, t_W]
      have e : u.h + 4 * W + W = u.h + 5 * W := by ring
      rw [e]
      exact Nat.div_mul_le_self _ _
    have hXs : a.X0 ≤ X0t := by
      show t.X0 ≤ X0t
      rw [t_X]
    have hst : ∀ i < n, 0 < a.step i ∧ a.step i ≤ 4 * X0t := fun i hi => by
      show 0 < t.step i ∧ t.step i ≤ 4 * X0t
      rw [t_step]
      exact ⟨lt_of_le_of_lt (Nat.zero_le _) (hstp i hi).2.1, (hstp i hi).2.2⟩
    have hst' : ∀ j' < v.n, (v.step j').Prime ∧ X2 < v.step j' ∧ v.step j' ≤ 4 * X2 :=
      fun j' hj' => by
        rw [v_step]
        rw [v_n] at hj'
        exact hstv j' hj'
    have hsh : ∀ i < n, ∀ w, a.shift i w ≤ X0t ^ 2 := fun i hi w => by
      show t.shift i w ≤ X0t ^ 2
      rw [t_shift]; exact hshT i w
    have hsh' : ∀ j' < v.n, ∀ w, v.shift j' w ≤ X2 ^ 2 := fun j' hj' w => by
      rw [v_shift]; exact hshV _ _ _
    have hXt : v.X0 ≤ X2 := by rw [v_X]
    have hlev' : ∀ k < m, (a.W + 1) / 2 ≤ levE k ∧ levE k < a.W ∧ IsLevel (levE k) (wordE k) := by
      intro k hk
      have := hlev k hk
      rw [← t_W] at this
      exact this
    have hidx' : ∀ k < m, idxE k < a.X0 := fun k hk => lt_of_lt_of_eq (hidx k hk) t_X.symm
    have hcomp' : ∀ l, (a.W + 1) / 2 ≤ l → l < a.W → ∀ w, IsLevel l w → ∀ x < a.X0,
        ∃ k < m, wordE k = w ∧ idxE k = x := by
      intro l h1 h2 w hw x hx
      change (t.W + 1) / 2 ≤ l at h1
      change l < t.W at h2
      change x < t.X0 at hx
      rw [t_W] at h1 h2
      rw [t_X] at hx
      exact hcomp l h1 h2 w hw x hx
    have hτr' : ∀ i < n, ∀ j' < v.n, ∀ k < m, 1 / 4 ≤ τ0 i j' k ∧ τ0 i j' k ≤ 1 / 2 :=
      fun i hi j' hj' k hk => hτr i hi j' (by rwa [v_n] at hj') k hk
    have hτsep' : ∀ i < n, ∀ j' < v.n, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ u₁ ∈ ({0} : Finset ℤ), ∃ u' ∈ ({0} : Finset ℤ),
          obs (1 * v.step j') (a.step i) (fun w => ((a.Aq * w : ℕ) : ℤ)) (a.shift i) (wordE k)
            (idxE k) u₁ =
          obs (1 * v.step j') (a.step i) (fun w => ((a.Aq * w : ℕ) : ℤ)) (a.shift i) (wordE k')
            (idxE k') u') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ0 i j' k - τ0 i j' k'| := by
      intro i hi j' hj' k hk k' hk' hne hobs
      rw [v_n] at hj'
      change ∃ u₁ ∈ ({0} : Finset ℤ), ∃ u' ∈ ({0} : Finset ℤ),
        obs (1 * v.step j') (t.step i) (fun w => ((t.Aq * w : ℕ) : ℤ)) (t.shift i) (wordE k)
          (idxE k) u₁ =
        obs (1 * v.step j') (t.step i) (fun w => ((t.Aq * w : ℕ) : ℤ)) (t.shift i) (wordE k')
          (idxE k') u' at hobs
      rw [v_step, t_step, t_Aq, t_shift] at hobs
      have e : shiftT i = shift0 i := by funext w; simp only [hshiftT, hi, ite_true]
      rw [e] at hobs
      exact hτsep i hi j' hj' k hk k' hk' hne hobs
    have hoffs' : ∀ i < n, ∀ σ < a.S, ∀ j' < v.n, ∀ k < m, ∀ (z : Fin a.Z),
        Near (((crd (a.dir i) (dirZ a.P d (cu + j')) (a.off i σ (wordE k) (idxE k) z)).1.val : ℝ) /
          a.P - (((z.val : ℕ) : ℝ) + τ0 i j' k) / a.M) a.ρ ∧
        Near (((crd (a.dir i) (dirZ a.P d (cu + j')) (a.off i σ (wordE k) (idxE k) z)).2.val : ℝ) /
          a.P) a.ρ := by
      intro i hi σ hσ j' hj' k hk z
      rw [v_n] at hj'
      have := to1 i hi σ (by rw [← t_S]; exact hσ) (cu + j') (by omega) (by omega) (wordE k)
        (idxE k) z
      simp only [hτT, hord k hk] at this
      have e1 : cls n (j + 1) + i - cls n (j + 1) = i := by omega
      have e2 : cu + j' - cu = j' := by omega
      rw [e1, e2] at this
      exact this
    have hofft' : ∀ j' < v.n, ∀ i < n, ∀ w x (z : Fin v.Z),
        Near (((crd (dirZ v.P d (cls n (j + 1) + i)) (v.dir j') (v.off j' 0 w x z)).1.val : ℝ) /
          v.P) v.ρ ∧
        Near (((crd (dirZ v.P d (cls n (j + 1) + i)) (v.dir j') (v.off j' 0 w x z)).2.val : ℝ) /
          v.P - ((z.val : ℕ) : ℝ) / v.M) v.ρ := by
      intro j' hj' i hi w x z
      exact vo j' (by rwa [v_n] at hj') 0 one_pos (cls n (j + 1) + i) (by omega) (by omega) w x z
    exact Stage.crs_inj_leave_five_opt a v p L n (cls n (j + 1)) m0 (3 * n) cu Nd
      (Rad := optSwapRad p P Q L Rd) (kA := 3) (kQ := 1) (hkA := Or.inr rfl)
      (hkQ := Or.inl rfl) (hkAQ := by omega)
      (d := d) (hL3 := hL3) (hcp := hcpP) (hmp := hmpv) (hsl := hslv) (hcl := hcl)
      (hcuL := hcuLv) (hna := t_n) (hSb := vl.hS) (hP := vl.hP.trans hPt.symm)
      (hM := vl.hM.trans ht.hM.symm) (hU := hUa) (hTa := ht.hT) (hTb := vl.hT)
      (hrada := hrada) (hradb := vl.hrad) (hjLa := ht.hjL) (hjAa := rfl) (hjSa := ht.hjS)
      (hjLb := vl.hjL) (hjAb := vl.hjA) (hjSb := vl.hjS) (hlaba := ht.hlab)
      (hseca := fun σ => by show t.secDig σ = _; rw [ht.hsec]; rfl) (hlabb := vl.hlab)
      (hba := hba) (hbb0 := vl.hb0) (hbb := fun k h0 h1 h2 => vl.hb k h0 h1 h2)
      (hdgb := vl.hdg0)
      (hdec3 := hdec3) (hdec2 := hdec2) (hdira := ht.hdir) (hdirb := vl.hdir) (hρa := hρa)
      (hρb := hρb)
      (hW := by show t.W ≤ v.W; rw [t_W, v_W]) (hNd := by rw [v_n]; exact hcuNd)
      (hncu := by omega) (hdet := hdets) (Xs := X0t) (hXs := hXs) (D := V)
      (X1 := X2) (hDD := hDD) (hBq := hBq) (hX1 := hX1) (hgap := b4) (hst := hst) (hst' := hst')
      (hsh := hsh) (hsh' := hsh') (hXt := hXt) (m := m) (wordE := wordE) (idxE := idxE)
      (levE := levE) (τ := τ0) (hlev := hlev') (hidx := hidx') (hdist := hdist)
      (hcomp := hcomp') (hτr := hτr') (hτsep := hτsep') (hoffs := hoffs') (hofft := hofft')
      hc hc' hsum
  have hstep : Stage.Step e (t.swapG hTt ht.hjL ht.hjA hSt) v := by
    refine Stage.step_of_crs e (by change v.h = t.h + t.W; rw [v_h, t_h, t_W]; ring)
      (fun k hk => by
        show t.rad (Equiv.swap 1 3 k) = v.rad k
        rw [ht.hrad, vl.hrad]; interval_cases k <;> simp [optSwapRad, swapRad, twoLineOptRad, twoLineRad, simpleRad, Equiv.swap_apply_def]) ?_
    intro μ μ' ν ν' hc hc' hsum
    exact cinj μ μ' ν ν' hc hc' hsum
  have hK₃' : (0 : ℝ) ≤ K₃ := Nat.cast_nonneg K₃
  have hκ' : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hK'' : (0 : ℝ) ≤ K' := Nat.cast_nonneg K'
  have hfine : Stage.Fine (1024 * (κ : ℝ) * K' + 1024 * K₃) e v := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show v.Cv ≤ _
      rw [v_Cv]
      have : (0 : ℝ) ≤ 1024 * κ * K' := by positivity
      push_cast
      linarith
    · show 1 ≤ v.W
      omega
    · show e ≤ v.W
      omega
    · show v.frac ≤ _
      rw [v_frac]
      exact hev
  have hp1 : Stage.Path (1024 * (κ : ℝ) * K' + 1024 * K₃) e u
      (t.swapG hTt ht.hjL ht.hjA hSt) := by
    refine Stage.Path.mono ?_ le_rfl hpath
    nlinarith [(by positivity : (0 : ℝ) ≤ 1024 * K₃)]
  exact hp1.tail ⟨hstep, hfine⟩


end CillerueloQuasiSidon
