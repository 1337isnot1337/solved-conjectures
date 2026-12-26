import Conjectures.CillerueloQuasiSidon.StageSwapGen
import Conjectures.CillerueloQuasiSidon.StageTwoLineStage
import Conjectures.CillerueloQuasiSidon.StageLineTargetBoundary
import Conjectures.CillerueloQuasiSidon.StageSchedule
import Mathlib.Tactic

/-!
# The insertion of the position `4` from a `LineStart` stage

`exists_line_path_from`: from every `LineStart` stage `u` at a large level (swapped positions `1`
and `3`) a path of three stages of quality `e` leads to the exchange of the younger stage `s` of the
insertion of the line of slope the label in the plane `𝔽_L²` (`TwoLineLayout`, five positions):
the stage `v` before the older stage (`LineClass`, class `j + 1`), the older stage `r` (`LineTarget`)
and `s`. The boundaries are `LineReady.crs_inj` and `LineTarget.crs_inj_swap` (both after the
exchange of the positions `1` and `3`) and `exists_line_insertion_pair` carried over to the
exchanged stages by `Stage.crs_inj_swapG`, which allows an inserted position `4`.

The shifts, the numbers `τ` and the enumeration of `s` are arbitrary data (they are the data of the
next boundary), only bounded by the shifts of a stage of this level. The labels of `s` are in the
class `cls n j`, its offsets are accurate towards the class `cls n (j + 1)`.
-/

open Finset

namespace CillerueloQuasiSidon

theorem exists_line_path_from (e W : ℕ) (hW3 : 3 ≤ W) (heW : e ≤ W) (ε : ℝ) (p : ℕ)
    [Fact p.Prime] (n K : ℕ) (hn : 2 ≤ n) (h3n : 3 * n ≤ p) (hK : p ≤ K * n)
    (hWn : 448 * n * n ≤ 2 ^ W) (hn4 : n ≤ 4 ^ W)
    (he : 1 / (n : ℝ) + 1 / n + 1 / n + 2 * ε ≤ 1 / (e + 1))
    (P M Z : ℕ) [Fact P.Prime] (d : ℕ → ℤ × ℤ)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hC : ClassData p P M Z d W ε n K)
    (Q : ℕ) [Fact Q.Prime] (dQ : ℕ → ℤ × ℤ)
    (hdetQ : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (L : ℕ) [Fact L.Prime] (hL : 3 * n ≤ L) :
    ∃ H : ℕ, ∀ j (u : Stage), LineStart p P M Z Q d dQ W ε n K j u → H ≤ u.h →
      ∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      (∀ i w, shift i w ≤ (2 ^ (u.h + 3 * W) / (32 * p * (4 * Q * P) * (4 * L))) ^ 2) →
      ∃ (s : Stage) (hs : TwoLineLayout p P M d (cls n j) Q L (Stage.planeDigit Q dQ) s),
        s.h = u.h + 3 * W ∧ s.W = W ∧ s.n = n ∧ s.shift = shift ∧ s.Cv = 1024 * (K : ℝ) ∧
        s.frac = 1 / n + 1 / n + 1 / n + 2 * ε ∧
        s.Aq = 4 ^ (u.h + 3 * W) / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2)) + 1 ∧
        s.step = stepFun n (2 ^ (u.h + 2 * W) / (32 * p * (4 * Q * P)) * 2 ^ W / (2 * L)) ∧
        s.X0 = 2 ^ (u.h + 3 * W) / (32 * p * (4 * Q * P) * (4 * L)) ∧
        (∀ i < n, ∀ j', cls n (j + 1) ≤ j' → j' < cls n (j + 1) + n → ∀ w x (z : Fin s.Z),
          Near (((crd (s.dir i) (dirZ s.P d j') (s.off i 0 w x z)).1.val : ℝ) / s.P -
            (((z.val : ℕ) : ℝ) + τ (cls n j + i) j' (ordOf w x)) / s.M) s.ρ ∧
          Near (((crd (s.dir i) (dirZ s.P d j') (s.off i 0 w x z)).2.val : ℝ) / s.P) s.ρ) ∧
        Stage.Path (1024 * K) e u
          (s.swapG (by have := hs.hT; omega) hs.hjL hs.hjA (by have := hs.hjS; omega)) := by
  classical
  have hPpos := (Fact.out : P.Prime).pos
  have hQpos := (Fact.out : Q.Prime).pos
  have hLpos := (Fact.out : L.Prime).pos
  have hp3 : 3 ≤ p := by omega
  have hppos : 0 < p := by omega
  set D := 32 * p * (4 * Q * P) with hDdef
  have hD : 0 < D := by positivity
  have hxn : ∀ x, x < 3 → x * n + n ≤ 3 * n := fun x hx => by nlinarith
  -- the insertion pair for each residue class
  have key : ∀ a : ℕ, a < 3 → ∃ H : ℕ, ∀ h, H ≤ h → ∀ (shift : ℕ → ℕ → ℕ)
      (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      (∀ i w, shift i w ≤ (2 ^ (h + W) / (32 * p * (4 * Q * P) * (4 * L))) ^ 2) →
      ∀ cc : ℕ → ℕ, (∀ l < n, (cc l).Prime ∧ (2 * L) ^ 2 * n.factorial < cc l ∧
        32 * n * n ≤ cc l) →
      ∃ s r : Stage, s.h = h + W ∧ s.W = W ∧ s.n = n ∧ s.shift = shift ∧
        s.Cv = 1024 * (K : ℝ) ∧ s.frac = 1 / n + 1 / n + 1 / n + 2 * ε ∧
        s.Aq = 4 ^ (h + W) / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2)) + 1 ∧ s.X0 =
          2 ^ (h + W) / (32 * p * (4 * Q * P) * (4 * L)) ∧
        s.step = stepFun n (2 ^ h / (32 * p * (4 * Q * P)) * 2 ^ W / (2 * L)) ∧
        TwoLineLayout p P M d (a * n) Q L (Stage.planeDigit Q dQ) s ∧
        (∀ i < n, ∀ j, ((a + 1) % 3) * n ≤ j → j < ((a + 1) % 3) * n + n → ∀ w x (z : Fin s.Z),
          Near (((crd (s.dir i) (dirZ s.P d j) (s.off i 0 w x z)).1.val : ℝ) / s.P -
            (((z.val : ℕ) : ℝ) + τ (a * n + i) j (ordOf w x)) / s.M) s.ρ ∧
          Near (((crd (s.dir i) (dirZ s.P d j) (s.off i 0 w x z)).2.val : ℝ) / s.P) s.ρ) ∧
        r.h = h ∧ r.W = W ∧ r.n = n ∧ r.P = P ∧ r.jA = 1 ∧ r.Cv = 512 * (K : ℝ) ∧
        r.frac = 1 / n + 1 / n + 2 * ε ∧
        LineTarget p P M Z Q d dQ n (((a + 2) % 3) * n) (((a + 1) % 3) * n) cc r ∧
        (∀ (μ μ' : r.Mk) (ν ν' : s.Mk), Stage.Crs r s μ ν → Stage.Crs r s μ' ν' →
          r.val μ + s.val ν = r.val μ' + s.val ν' → μ = μ' ∧ ν = ν') := by
    intro a ha
    have h1 := hxn ((a + 2) % 3) (by omega)
    have h2 := hxn a ha
    have h3 := hxn ((a + 1) % 3) (by omega)
    exact exists_line_insertion_pair p P Q L M Z W n K (((a + 2) % 3) * n) (a * n)
      (((a + 1) % 3) * n) (((a + 1) % 3) * n) hp3 ε d dQ hC hW3 hK hdet hdetQ hn (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (disjoint_Ico_class (by omega)) (disjoint_Ico_class (by omega))
      (disjoint_Ico_class (by omega)) (disjoint_Ico_class (by omega))
      (disjoint_Ico_class (by omega)) hWn
  choose! Hp hpair using key
  obtain ⟨g, hold⟩ := exists_lineOlderStage hC hW3 hp3 h3n hK hdetQ
  obtain ⟨h₁, hb⟩ := boundary_hyps_large W n p (4 * Q * P) hW3 hD
  set Cbig := (2 * L) ^ 2 * n.factorial + 32 * n * n with hCbig
  refine ⟨Hp 0 + Hp 1 + Hp 2 + g + h₁ + D * Cbig + 1, fun j u hu hH shift τ ordOf hsh => ?_⟩
  obtain ⟨v₀, hT0, hL0, hA0, hS0, rfl, hq⟩ := hu
  have hHp : Hp (j % 3) ≤ Hp 0 + Hp 1 + Hp 2 := by
    have : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> omega
  have hv₀h : (v₀.swapPlane hT0 hL0 hA0 hS0).h = v₀.h := rfl
  rw [hv₀h] at hH hsh ⊢
  obtain ⟨vW, vn, vC, vf⟩ := hq.basic
  set hv := v₀.h + W with hhv
  obtain ⟨b1, b2, b3, b4⟩ := hb hv (by omega)
  rw [← hDdef] at b1 b2 b3 b4
  set X := 2 ^ hv / D with hX
  obtain ⟨cstep, -⟩ := stepFun_spec b1
  have hXC : Cbig ≤ X := (Nat.le_div_iff_mul_le hD).2
    (by rw [mul_comm]; exact le_trans (by omega) (Nat.lt_two_pow_self).le)
  have hcc : ∀ l < n, (stepFun n X l).Prime ∧ (2 * L) ^ 2 * n.factorial < stepFun n X l ∧
      32 * n * n ≤ stepFun n X l := by
    intro l hl
    have := (cstep l hl).2.1
    exact ⟨(cstep l hl).1, by omega, by omega⟩
  have e3 : v₀.h + 3 * W = hv + W + W := by omega
  rw [e3] at hsh ⊢
  have hmod : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
  obtain ⟨s, r, s_h, s_W, s_n, s_shift, s_Cv, s_frac, s_Aq, s_X, s_step, slay, off1, r_h, r_W, r_n, -,
    -, r_Cv, r_frac, rt0, hrs⟩ := hpair (j % 3) hmod (hv + W) (by omega) shift τ ordOf hsh
    (stepFun n X) hcc
  -- the classes
  have ec : ∀ x, cls n x = (x % 3) * n := fun x => rfl
  have e1 : (j % 3 + 1) % 3 = (j + 1) % 3 := by omega
  have e2 : (j % 3 + 2) % 3 = (j + 1 + 1) % 3 := by omega
  have e0 : j % 3 * n = cls n j := rfl
  rw [e1] at rt0 off1
  rw [e2] at rt0
  have rt : LineTarget p P M Z Q d dQ n (cls n (j + 1 + 1)) (cls n (j + 1)) (stepFun n X) r := rt0
  -- the older stage of the insertion
  have rX : r.X0 = 2 ^ (hv + W) / D := by rw [rt.hX, r_h]
  have hrlo : ∀ l < n, 2 ^ (hv + W) / D ≤ r.step l := fun l hl => rX ▸ (rt.hstep l hl).1
  have hrhi : ∀ l < n, r.step l ≤ 4 * (2 ^ (hv + W) / D) := fun l hl => rX ▸ (rt.hstep l hl).2
  have hmul : X * 2 ^ W ≤ 2 ^ (hv + W) / D := by rw [hX]; exact X0_mul_le _ _ W hD
  have hXX : X ≤ 2 ^ (hv + W) / D :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hmul
  have hXpos : 0 < X := by
    rcases Nat.eq_zero_or_pos X with h | h
    · rw [h] at b4; omega
    · exact h
  have hrpos : ∀ l < n, 0 < r.step l := fun l hl =>
    lt_of_lt_of_le hXpos (le_trans hXX (hrlo l hl))
  have hdz : ∀ x ∈ diffSet (diffSet ({0} : Finset ℤ)), x = 0 := by
    intro x hx
    rw [diffSet_singleton_zero, diffSet_singleton_zero] at hx
    simpa using hx
  obtain ⟨shiftv, m, wordE, idxE, levE, τv, hshv, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
    exists_shifts_tau W n n X X (X * X + 1) 1 (4 ^ hv / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2)) + 1)
      (stepFun n X) r.step (fun _ => {0}) (Nat.succ_pos _) le_rfl hn4
      (fun i hi l hl => by
        rw [one_mul, ZMod.isUnit_iff_coprime]
        exact (Nat.Prime.coprime_iff_not_dvd (cstep i hi).1).2 (rt.havoid i hi l hl))
      (fun i _ l _ x hx hne => absurd (by rw [hdz x hx]; simp) hne)
      (fun l hl => ⟨by rw [one_mul]; exact hrpos l hl, by
        rw [one_mul]; have := hrhi l hl; omega⟩)
      (fun l hl => by rw [one_mul]; exact le_trans hXX (hrlo l hl))
      (fun l hl x hx => by
        rw [Finset.mem_singleton] at hx
        subst hx
        exact ⟨le_rfl, by have := hrpos l hl; push_cast; omega⟩)
      (fun l hl => by
        rw [diffSet_singleton_zero, Finset.card_singleton, one_mul]
        have := le_trans hmul (hrlo l hl)
        calc 4 * X * 1 * 2 ^ W = 4 * (X * 2 ^ W) := by ring
          _ ≤ 10 * r.step l := Nat.mul_le_mul (by norm_num) this)
  obtain ⟨v, vh, hvc, hvo, vX⟩ := hold hv (by omega) (j + 1) r.step shiftv m wordE idxE levE τv
    (fun i hi w => by
      have := hshv i hi w
      rw [← hX, sq]
      omega) hlev (by rw [← hX]; exact hidx) hdist (by rw [← hX]; exact hcomp) hτr
    (by rw [← hX]; exact hτsep)
  rw [← hX] at vX
  have vstep : v.step = stepFun n X := by rw [hvc.hstep, vX]
  obtain ⟨vW', vn', vC', vf'⟩ := hvc.basic
  -- the boundaries
  have hqv : Stage.Step e (v₀.swapPlane hT0 hL0 hA0 hS0) (v.swapPlane hvc.lay.hT hvc.lay.hjL
      hvc.lay.hjA hvc.lay.hjS) := by
    refine Stage.step_of_crs e (by change v.h = v₀.h + v₀.W; omega)
      (fun k _ => by
        show v₀.rad (Equiv.swap 1 3 k) = v.rad (Equiv.swap 1 3 k)
        rw [hvc.lay.hrad, hq.lay.hrad]) ?_
    exact Stage.crs_inj_swapPlane v₀ v hT0 hL0 hA0 hS0 hvc.lay.hT hvc.lay.hjL hvc.lay.hjA
      hvc.lay.hjS (by rw [hvc.lay.hU, hq.lay.hU]) (by rw [hvc.lay.hrad, hq.lay.hrad])
      fun μ μ' ν ν' hc hc' hsum =>
        hq.crs_inj hp3 h3n hdet hdetQ hvc (by omega) hc hc' hsum
  have hvr : Stage.Step e (v.swapPlane hvc.lay.hT hvc.lay.hjL hvc.lay.hjA hvc.lay.hjS)
      (r.swapPlane rt.lay.hT rt.lay.hjL rt.lay.hjA rt.lay.hjS) := by
    refine Stage.step_of_crs e (by change r.h = v.h + v.W; omega)
      (fun k _ => by
        show v.rad (Equiv.swap 1 3 k) = r.rad (Equiv.swap 1 3 k)
        rw [hvc.lay.hrad, rt.lay.hrad]) ?_
    exact LineTarget.crs_inj_swap hp3 h3n hdet hdetQ hvc hvo (vstep ▸ rt) r_W r_n
      (by omega) (by rw [vX, rX]; exact b3)
  have hrs' : Stage.Step e (r.swapPlane rt.lay.hT rt.lay.hjL rt.lay.hjA rt.lay.hjS)
      (s.swapG (by have := slay.hT; omega) slay.hjL slay.hjA (by have := slay.hjS; omega)) := by
    have hradrs : ∀ k < 4, s.rad k = r.rad k := by
      intro k hk
      rw [slay.hrad, rt.lay.hrad]
      unfold twoLineRad lineRad
      split_ifs <;> first | rfl | omega
    refine Stage.step_of_crs e (by change s.h = r.h + r.W; omega)
      (fun k hk => (hradrs _ (by rw [Equiv.swap_apply_def]; split_ifs <;> omega)).symm) ?_
    exact Stage.crs_inj_swapG r s (by have := rt.lay.hT; omega) rt.lay.hjL rt.lay.hjA
      (by have := rt.lay.hjS; omega) (by have := slay.hT; omega) slay.hjL slay.hjA
      (by have := slay.hjS; omega) hradrs
      hrs
  have hfr : 1 / (n : ℝ) + 1 / n + 2 * ε ≤ 1 / (e + 1) := by
    have : (0 : ℝ) ≤ 1 / n := by positivity
    linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have fA : Stage.Fine (1024 * K) e (v.swapPlane hvc.lay.hT hvc.lay.hjL hvc.lay.hjA hvc.lay.hjS) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show v.Cv ≤ _
      rw [vC']; linarith
    · show 1 ≤ v.W
      omega
    · show e ≤ v.W
      omega
    · show v.frac ≤ _
      rw [vf']; exact hfr
  have fB : Stage.Fine (1024 * K) e (r.swapPlane rt.lay.hT rt.lay.hjL rt.lay.hjA rt.lay.hjS) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show r.Cv ≤ _
      rw [r_Cv]; linarith
    · show 1 ≤ r.W
      omega
    · show e ≤ r.W
      omega
    · show r.frac ≤ _
      rw [r_frac]; exact hfr
  have fC : Stage.Fine (1024 * K) e
      (s.swapG (by have := slay.hT; omega) slay.hjL slay.hjA (by have := slay.hjS; omega)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show s.Cv ≤ _
      rw [s_Cv]
    · show 1 ≤ s.W
      omega
    · show e ≤ s.W
      omega
    · show s.frac ≤ _
      rw [s_frac]; exact he
  refine ⟨s, slay, by omega, s_W, s_n, s_shift, s_Cv, s_frac, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s_Aq]
  · rw [s_step, show hv + W = v₀.h + 2 * W by omega]
  · rw [s_X]
  · intro i hi j' hj1 hj2 w x z
    exact off1 i hi j' hj1 hj2 w x z
  · exact ((Relation.TransGen.single ⟨hqv, fA⟩).tail ⟨hvr, fB⟩).tail ⟨hrs', fC⟩

end CillerueloQuasiSidon
