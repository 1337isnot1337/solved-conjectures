import Conjectures.YanPengStableMove
import Conjectures.YanPengSymUpper

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q N : ℕ} {G H : Graph V} {U W Z : Finset V}
  {x : V} {F : Graph (Fin t)} {A b τ ζ d : ℝ}

variable [Fintype V]

theorem Margin.few (m : Margin r t ζ τ b) (hr : 3 ≤ r) (ht : 2 ≤ t)
    (crit : LinkCriterion r t F) (u : IsUniform r G) (onU : On G U) (weak : WeakFree F G)
    (big : 1 ≤ b*U.card)
    (dense : (level r (t-1)-b*τ/2)*(U.card:ℝ)^r ≤ (G.card:ℝ)) :
    SmallOutside U (highSet r U G (r*level r (t-1)-τ)) b :=
  few_low hr (level_nonneg _ _) m.positive m.bpos m.size m.slope big onU dense
    (fun W _ ne => weak_upper hr ht (restrict_uniform u W) (restrict_on G W)
      (weak.mono (restrict_sub G W)) crit ne)

theorem Margin.stability (m : Margin r t ζ τ b) (hr : 3 ≤ r) (ht : 2 ≤ t)
    (crit : LinkCriterion r t F) (ext : Extendible r (t-1) N F (r*level r (t-1)-ζ))
    (u : IsUniform r G) (onU : On G U) (weak : WeakFree F G)
    (sz : 2*N ≤ U.card) (big : 1 ≤ b*U.card)
    (dense : (level r (t-1)-b*τ/2)*(U.card:ℝ)^r ≤ (G.card:ℝ)) :
    Partite (t-1) (restrict G (highSet r U G (r*level r (t-1)-τ))) := by
  let d := r*level r (t-1)-τ
  let J := BL r U G
  let W (p : V → V) := highSet r U (J p) d
  let P (p : V → V) := G.card ≤ (J p).card ∧ ¬ Partite (t-1) (restrict (J p) (W p))
  have small (p : V → V) (le : G.card ≤ (J p).card) : SmallOutside U (W p) b :=
    m.few hr ht crit (BL_uniform _ _ _ _) (BL_on _ _ _ _) (BL_weak u weak U p)
      big (dense.trans (Nat.cast_le.mpr le))
  by_contra bad
  have start : P id := by
    simp only [P,W,J,d,BL_id u onU]
    exact ⟨le_rfl,bad⟩
  obtain ⟨p,adm,⟨le,fail⟩,best⟩ := BL_max r U G P ⟨id,fun _ h => h,start⟩
  apply fail
  have sw := small p le
  have sub : W p ⊆ U := high_sub _ _ _ _
  rcases BL_improve u adm sub with sat|⟨x,_,p',adm',improve,eq⟩
  · have pos : 0 < U.card := by
      by_contra! c
      rw [Nat.eq_zero_of_le_zero c,Nat.cast_zero,mul_zero] at big
      exact (not_le.mpr zero_lt_one) big
    have ne : (W p).Nonempty := by
      have h := sw.half (by linarith [m.size])
      exact card_pos.mp (by omega)
    have high : MinDegree (restrict (J p) (W p)) (W p)
        ((r*level r (t-1)-2*τ)*((W p).card:ℝ)^(r-1)) :=
      sw.min hr (BL_uniform _ _ _ _) (BL_on _ _ _ _) sub (high_min r U (J p) d)
        (by unfold d; linarith [m.loss,m.bpos])
    unfold J at high ⊢
    rw [restrict_BL sub] at high ⊢
    exact BL_partite hr ht u weak crit sat high m.budget ne
  have ge := le.trans improve.1
  have prev : Partite (t-1) (restrict (J p') (W p')) := by
    by_contra no
    exact best p' adm' improve ⟨ge,no⟩
  exact m.move hr ext u weak sz big rfl sw (small p' ge) prev eq

end
end YanPengSparsePerfection.Turan
