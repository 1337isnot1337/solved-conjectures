import Conjectures.FastJLStrong

/-! Three independent sign matrices and one shared mixer Q. -/
namespace FastJL
open Real
open scoped Classical
noncomputable section

abbrev Three (I : Type) := (Signs I × Signs I) × Signs I

variable {I : Type} [Fintype I] {B p j : ℕ} {M q : ℝ} {x y : V I}

def triple (Q : Rotation I) (w : Three I) :=
  ((flip w.1.1).seq (liftSigns Q w.2)).seq (flip w.1.2)

theorem triple_ip (Q : Rotation I) (x y : V I) (w : Three I) :
    ip y ((triple Q w).act x) =
      ip ((flip w.2).act (scatter Q x w.1.1)) (scatter Q y w.1.2) := by
  rw [ip_comm]
  change ip ((flip w.1.2).act ((liftSigns Q w.2).act ((flip w.1.1).act x))) y = _
  rw [(flip w.1.2).adj,lift_ip]
  rfl

def limit (B : ℕ) (M q : ℝ) := threshold (2*slack B M) (2*q)

theorem limit_pos (hB : 1 < B) (hM : 0 < M) (q : ℝ) : 0 < limit B M q :=
  threshold_pos (mul_pos (by norm_num) (slack_pos hB hM)) _

theorem triple_level (hB : 1 < B) (hj : j ≤ p) (hM : 0 < M) (hq : 0 < q)
    (hr : ratio B (2*q) ≤ 1/2) (hI : Fintype.card I = B^p) {Q : Rotation I}
    (h : Profile B p M q Q) (hx : len x ≤ 1) (hy : len y ≤ 1) :
    risk (fun w => |ip y ((triple Q w).act x)| ≤
      limit B M q * √(width B p j/↑(B^p:ℕ) : ℝ)) ≤ 5*loss (width B p j) := by
  let c := 2*slack B M
  let P (x : V I) (a : Signs I) := Caps B p j c (2*q) (scatter Q x a)
  have ht : 0 < c := mul_pos (by norm_num) (slack_pos hB hM)
  have hx' := risk.prod' (fun a (_ : Signs I) => P x a)
    (fun _ => scatter_caps hB hj hM hq hI h hx)
  have hy' := risk.prod (fun (_ : Signs I) b => P y b)
    (fun _ => scatter_caps hB hj hM hq hI h hy)
  let R (w : Signs I × Signs I) (a : Signs I) :=
    |ip ((flip a).act (scatter Q x w.1)) (scatter Q y w.2)| ≤
      limit B M q * √(width B p j/↑(B^p:ℕ) : ℝ)
  have h₁ (w : Signs I × Signs I) (hw : P x w.1 ∧ P y w.2) :
      risk (R w) ≤ loss (width B p j) := by
    refine strong_tail hB hj hr ht ?_ ?_ hw.1 hw.2
    · simpa [scatter] using hx
    · simpa [scatter] using hy
  simp only [triple_ip]
  exact (risk.given (risk.both hx' hy') h₁ (by unfold loss; positivity)).trans_eq (by ring)

theorem triple_tail (hB : 1 < B) (hM : 0 < M) (hq : 0 < q)
    (hr : ratio B (2*q) ≤ 1/2) (hI : Fintype.card I = B^p) {Q : Rotation I}
    (h : Profile B p M q Q) (hx : len x ≤ 1) (hy : len y ≤ 1)
    (hj : 1 ≤ j) (hle : j ≤ B^p) :
    risk (fun w => |ip y ((triple Q w).act x)| ≤
      limit B M q * √(B*(j:ℝ)/↑(B^p:ℕ))) ≤ 10*exp (-(6*(j:ℝ))) := by
  obtain ⟨l,hl,h₁,h₂⟩ := width_grid hB hj hle
  have hu := triple_level hB hl hM hq hr hI h hx hy
  refine (risk.slant hu ?_).trans ?_
  · intro a ha
    have := limit_pos hB hM q
    refine ha.trans ?_
    have hb : (width B p l:ℝ) ≤ (B:ℝ)*j := by exact_mod_cast h₂
    gcongr
  rw [loss,← mul_assoc]
  norm_num
  gcongr

end
end FastJL
