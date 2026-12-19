import Conjectures.PostageBoard

namespace Postage
open Finset
noncomputable section

open Filter
open scoped Topology
variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

variable {D d Q u v : ℕ} {C L : ℝ}

variable {b M P t s : ℕ}

variable {V E : Type} [Fintype V] {G : Board h V E} {T : Finset ℕ}

theorem Filled.almost (hu : 0 < u) (hs : 0 < s) (hst : Q*t ≤ (Q+1)*s)
    (hc : Fintype.card V ≤ k*b*t) (ht : T.card ≤ (k/Q*b)^h)
    (hg : ∀ m ≤ n*b^h, m ∉ T → Good G s m)
    (hf : Filled G pos s Q u) : Almost pos h n k Q b u := by
  obtain ⟨A,P,ha,hc',hp,hp',hr⟩ := hf
  refine ⟨A,T,P,ha,?_,ht,hp,hp',?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < (Q+1)*s by positivity)
    calc
      _ = Q*((Q+1)*s*A.card) := by ring
      _ ≤ Q*((Q+2)*Fintype.card V*u) := Nat.mul_le_mul_left _ hc'
      _ ≤ Q*((Q+2)*(k*b*t)*u) := by gcongr
      _ = ((Q+2)*k*b*u)*(Q*t) := by ring
      _ ≤ ((Q+2)*k*b*u)*((Q+1)*s) := Nat.mul_le_mul_left _ hst
      _ = _ := by ring
  · intro i hi hx
    apply hr i
    apply hg _ _ hx
    have hj : i ≤ (n*b^h)*P := by
      rw [mul_pow,← mul_assoc] at hi
      exact hi.trans (Nat.mul_le_mul_left _ hp)
    exact (Nat.div_le_div_right hj).trans_eq (Nat.mul_div_cancel _ ((pow_pos hu h).trans_le hp))

theorem Placed.near (hl : Lifts h) (hp : Placed pos h n k Q) : Near pos h n k Q := by
  obtain ⟨V,E,fv,fe,G,b,s,t,T,hb,hs,hst,hc,ha,ht,hg⟩ := hp
  let _ := fv
  let _ := fe
  obtain ⟨D,d,hD,hd,hu⟩ := hl G hs ha Q
  refine ⟨b,D,d,hb,hD,hd,?_⟩
  filter_upwards [hu,eventually_gt_atTop 0] with u hf hv
  exact hf.almost (scale_pos hD hv d) hs hst hc ht hg

def Places (pos : Bool) (h : ℕ) :=
  ∀ Q : ℕ, 0 < Q → ∀ᶠ n in atTop, Placed pos h n (F pos h n + 1) Q

theorem from_placement (hh : 0 < h) (hl : Lifts h) (hp : Places pos h) :
    ∃ L : ℝ, Tendsto (ratio pos h) atTop (𝓝 L) :=
  convergence_of_near hh (fun Q hq => (hp Q hq).mono fun _ h => h.near hl)

end
end Postage
