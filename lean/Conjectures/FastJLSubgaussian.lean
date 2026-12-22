import Conjectures.FastJLPairMoment
import Conjectures.FastJLTransfer

/-! An entire grid of subgaussian orthogonal circuits from the weak power bound. -/
namespace FastJL
open Real
open scoped Classical
noncomputable section

variable {A I : Type} [Fintype A] [Fintype I] {B b p : ℕ} {M q v : ℝ}

theorem proxy_unit {Z : A → Rotation I}
    (h : ∀ x y : V I, len x ≤ 1 → len y ≤ 1 → ∀ t : ℝ,
      avg (fun a => exp (t * ip y ((Z a).act x))) ≤ exp (v*t^2)) :
    Proxy Z v := by
  intro x y t
  obtain ⟨u,hu,he,-⟩ := unit_form x
  obtain ⟨w,hw,hf,-⟩ := unit_form y
  refine le_trans (le_of_eq (avg_congr ?_))
    ((h u w hu hw (t*len x*len y)).trans_eq ?_)
  · intro a
    have hs : (Z a).act x = len x • (Z a).act u :=
      (congrArg (Z a).act he).trans ((Z a).forward.map_smul _ _)
    rw [hs,ip_smul',show ip y ((Z a).act u) = len y*ip w ((Z a).act u) from
      (congrArg (fun z => ip z ((Z a).act u)) hf).trans (ip_smul _ _ _)]
    ring_nf
  · rw [mul_pow,mul_pow,len_sq,len_sq]
    ring_nf

def symmMap (Q : Rotation I) (w : Three I × Bool) :=
  (triple Q w.1).seq (flip (fun _ => w.2))

theorem symm_ip (Q : Rotation I) (a : Three I) (z : Bool) (x y : V I) :
    ip y ((symmMap Q (a,z)).act x) = sgn z * ip y ((triple Q a).act x) :=
  ip_smul' _ _ _

theorem symm_proxy (hB : 1 < B) (hM : 0 < M) (hq : 0 < q)
    (hr : ratio B (2*q) ≤ 1/2) (hI : Fintype.card I = B^p) {Q : Rotation I}
    (h : Profile B p M q Q) :
    Proxy (symmMap Q) (84*radius B M q / ↑(B^p:ℕ)) := by
  apply proxy_unit
  intro x y hx hy t
  have hn : 0 < B^p := pow_pos (by omega) _
  have hs : 0 < radius B M q / ↑(B^p:ℕ) :=
    div_pos (by linarith [radius_ge hB hM q]) (by positivity)
  rw [avg_prod]
  simp only [symm_ip,signed_cosh]
  exact (cosh_avg hs t _ (scalar_square hB hM hq hr hI h hx hy)).trans_eq (by ring_nf)

theorem symm_cost {N : ℕ} (hN : 0 < N) {D : ℝ} {Q : Rotation (Fin N)}
    (h : Q.cost ≤ D*N*log (2*N)) (w : Three (Fin N) × Bool) :
    (symmMap Q w).cost ≤ (2*D+8)*N*log (2*N) := by
  change Fintype.card (Fin N) + (Q.cost + Fintype.card (Fin N) + Q.cost) +
    Fintype.card (Fin N) + Fintype.card (Fin N) ≤ _
  rw [Fintype.card_fin]
  have h₁ : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hl := log_half (show (2:ℝ) ≤ 2*N by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N)]

theorem realize {c : ℝ} {Q : Rotation I} (h : Proxy (symmMap Q) v)
    (hc : ∀ w, (symmMap Q w).cost ≤ c) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (Z : Ω → Rotation I),
      Proxy Z v ∧ ∀ a, (Z a).cost ≤ c :=
  ⟨Three I × Bool,inferInstance,inferInstance,symmMap Q,h,hc⟩

theorem grid_of_powers (hB : 1 < B) (hq : 0 < q)
    (hr : ratio B (2*q) ≤ 1/2) (h : Powers B q) :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ Grid B C D := by
  obtain ⟨M,D,hM,hD,h⟩ := h
  refine ⟨84*radius B M q,2*D+8,by linarith [radius_ge hB hM q],by positivity,?_⟩
  intro p hp
  obtain ⟨Q,hQ,hc⟩ := h p hp
  exact realize (symm_proxy hB hM hq hr (Fintype.card_fin _) hQ)
    (symm_cost (pow_pos (by omega) _) hc)

theorem failure_of_power (hb : 1 < b) (h : Powers (b^1024) (rate b 8)) :
    ∃ K : ℝ, 1 ≤ K ∧ SmallFailure K := by
  obtain ⟨q,hq,hr,hs⟩ := powers_strong hb h
  obtain ⟨C,D,hC,hD,hg⟩ := grid_of_powers (grid_big hb) hq hr hs
  exact transfer (grid_big hb) hC hD hg

end
end FastJL
