import Conjectures.ErdosFaudreeOrdmanFiveHighPair
import Conjectures.ErdosFaudreeOrdmanFiveMixedBound

/-! Five endpoint tests and two mixed tests suffice for the
five-label inequality. -/

namespace ErdosFaudreeOrdmanRectangle.Five
open Finset Lift
noncomputable section

namespace High

private theorem table (z : Tests) {a b d : ℕ} {s t h : ℝ}
    (hb : a = 3 → b = 2 ∨ b = 3) (hd : a = 3 → d = 2 ∨ d = 3)
    (hh : 1/6 ≤ h)
    (gs : Good s (reply (model a b) s)) (gt : Good t (reply (model a d) t)) :
    endpoint s (reply (model a b) s) t (reply (model a d) t)
      (factor b d) (rate a h b d) := by
  by_cases e : a = 3
  · specialize hb e
    specialize hd e
    subst a
    rcases hb with rfl|rfl <;> rcases hd with rfl|rfl <;>
      norm_num [rate,model,factor,floorNum,not_lt.mpr hh] at gs gt ⊢
    · convert z.gen20 s t gs gt using 1 <;> norm_num
    · convert z.mix15 s t gs gt using 1 <;> norm_num
    · convert (z.mix15 t s gt gs).swap using 1 <;> norm_num
    convert z.tri19 s t gs gt using 1 <;> norm_num
  simp only [model,e,false_and,ite_false,rate] at gs gt ⊢
  split
  · next u =>
      have e' : ¬(b = 2 ∧ d = 2) := by omega
      convert z.gen15 s t gs gt using 1 ; norm_num [factor,floorNum,u,e']
  next u =>
    have le : (1930:ℕ) ≤ floorNum b d := by unfold floorNum; split_ifs <;> omega
    have e' : (1930:ℝ)/1000 ≤ factor b d :=
      div_le_div_of_nonneg_right (by exact_mod_cast le) (by norm_num)
    convert (z.gen19 s t gs gt).mono e' (add_nonneg gs.param.le gt.param.le) using 1

theorem high {Y : Face → Face → ℝ} (h : Dual (masks 5) Y) (z : Tests) : BothHigh Y := by
  intro i j k hm hj hk pj pk
  have g := directed h hj pj
  have f := directed h hk pk
  have l := (edge_sizes hj.1).2
  have r := (edge_sizes hk.1).2
  have hh : 1/6 ≤ penalty Y i := by linarith only [pj,(profile_penalty h hj.2.1).2.1]
  have a : 3/2 ≤ factor j.card k.card := by linarith only [factor_min j.card k.card]
  have e := table (a:=i.card) (b:=j.card) (d:=k.card) z (by omega) (by omega) hh g.good f.good
  have q := g.both f a (rate_nn _ _ _ _) (fun _ _ => e.checks)
  have nn : pay (2*Y i j-1) (2*Y i k-1) (penalty Y i) ≤ negative Y j k := by
    have key := off h hm hj.2.1 hk.2.1
    rw [pay,show (2*Y i j-1+(2*Y i k-1))/2 = Y i j+Y i k-1 by ring,
      show 1+(2*Y i j-1)+(2*Y i k-1)-penalty Y i =
        2*Y i j+2*Y i k-1-penalty Y i by ring]
    exact key
  exact q.trans (add_le_add_left (mul_le_mul_of_nonneg_left nn (by linarith only [a])) _)

end High

variable {Y : Face → Face → ℝ} {x : Face → ℝ}

theorem from_tests (h : Dual (masks 5) Y) (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1)
    (hi : High.Tests) (mix : Mixed.Estimates) : bilinear x Y x / 2 ≤ 5/56 :=
  from_cells h hx sx (High.high h hi)
    (fun hm hj hk a b p q => Mixed.bound h hm hj hk a b p q mix)

end
end ErdosFaudreeOrdmanRectangle.Five
