import Conjectures.FastJLShells
import Conjectures.FastJLPadding

/-!
Amplification uses one fresh diagonal and two applications of the
same rotation, one in each direction. The good signs are chosen
uniformly for the entire collection of supports before seeing any input.
-/
namespace FastJL
open Real Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {B p j : ℕ} {M q D : ℝ}

def liftSigns (Q : Rotation I) (a : Signs I) := (Q.seq (flip a)).seq Q.tr

theorem lift_ip (Q : Rotation I) (a : Signs I) (x y : V I) :
    ip ((liftSigns Q a).act x) y = ip ((flip a).act (Q.act x)) (Q.act y) :=
  Q.tr.adj _ _

theorem lift_bound {Q : Rotation I} (hB : 1 < B) (hj : j ≤ p)
    (hI : Fintype.card I = B^p) (hr : 2 ≤ ratio B q)
    (hM : 0 < M) (hq : 0 < q) (h : Profile B p M q Q) :
    risk (fun a => Mix (width B p j) (liftSigns Q a) (4*spread B M q*(2*q^2)^j)) ≤
      loss (width B p j) := by
  obtain ⟨S,hs⟩ := exist_net (I:=I) (width_pos hB p j) ((width_le hB p j).trans_eq hI.symm)
  have hS := hs.size
  rw [hI] at hS
  let r := spread B M q*(2*q^2)^j
  have hp := spread_pos hB hM q
  have hh (x : V I) (hx : x ∈ S) (y : V I) (hy : y ∈ S) :
      risk (fun a => |ip ((liftSigns Q a).act x) y| ≤ r) ≤
        2 * exp (-(2*budget (B^p) (width B p j)+6*width B p j)) := by
    simp only [lift_ip]
    exact weak_tail hB hj hr hM hq (by rw [Q.lengths]; exact (hs.ball x hx).2)
      (by rw [Q.lengths]; exact (hs.ball y hy).2)
      (h.caps hB hj (hs.ball x hx)) (h.caps hB hj (hs.ball y hy))
  refine risk.slant (risk.pair hS (fun x y a => |ip ((liftSigns Q a).act x) y| ≤ r) hh) ?_
  intro a ha
  rw [mul_assoc (4:ℝ)]
  exact hs.mix (by positivity) ha

theorem lift_profile {Q : Rotation I} (hB : 1 < B)
    (hI : Fintype.card I = B^p) (hr : 2 ≤ ratio B q)
    (hM : 0 < M) (hq : 0 < q) (h : Profile B p M q Q) :
    ∃ a, Profile B p (4*spread B M q) (2*q^2) (liftSigns Q a) := by
  have hl := risk.levels hB (le_refl p)
    (fun j a => Mix (width B p j) (liftSigns Q a) (4*spread B M q*(2*q^2)^j))
    (fun _ hj => lift_bound hB hj hI hr hM hq h)
  exact risk.good (hl.trans_lt (loss_small (width_pos hB p p)))

theorem double_cost {N : ℕ} (hN : 0 < N) {c : ℝ}
    (hc : c ≤ D*N*log (2*N)) :
    c + N + c ≤ (2*D+2)*N*log (2*N) := by
  have h₁ : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hl := log_half (show (2:ℝ) ≤ 2*N by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N)]

def Powers (B : ℕ) (q : ℝ) : Prop :=
  ∃ M D : ℝ, 0 < M ∧ 0 ≤ D ∧ ∀ p : ℕ, 0 < p →
    ∃ Q : Rotation (Fin (B^p)), Profile B p M q Q ∧
      Q.cost ≤ D*↑(B^p : ℕ)*log (2*↑(B^p : ℕ))

theorem Powers.next (h : Powers B q) (hB : 1 < B) (hq : 0 < q)
    (hr : 2 ≤ ratio B q) {v : ℝ} (hv : 2*q^2 ≤ v) : Powers B v := by
  obtain ⟨M,D,hM,hD,h⟩ := h
  have ht := spread_pos hB hM q
  refine ⟨4*spread B M q,2*D+2,by positivity,by positivity,?_⟩
  intro p hp
  obtain ⟨Q,hQ,hc⟩ := h p hp
  obtain ⟨a,ha⟩ := lift_profile hB (Fintype.card_fin _) hr hM hq hQ
  refine ⟨liftSigns Q a,ha.mono (by positivity) (by positivity) hv,?_⟩
  change Q.cost + Fintype.card (Fin (B^p)) + Q.cost ≤ _
  rw [Fintype.card_fin]
  exact double_cost (pow_pos (by omega) _) hc

end
end FastJL
