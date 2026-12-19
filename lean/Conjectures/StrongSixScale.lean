import Conjectures.StrongSixLift
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Finite estimates for the final density adjustment

Use t = ⌊n/(2 N Q)⌋ so the vertex budget holds uniformly for all
families with N/2 ≤ |C| ≤ N. For the power estimates, B represents
n^η and U represents n^(1−β). It suffices to have B U ≤ N ≤ B² U
when B⁸ is below both p^(1/e) and n^(1−2β).
-/

namespace StrongSixShift
open Real
noncomputable section

variable {e p n N Q t m b : ℕ} {B U H θ : ℝ}

private theorem active_threshold (hB : 0 < B) (low : B^8 ≤ N) (hp : (B^8)^e ≤ p) :
    ∃ b : ℕ, N^e ≤ p*b^e ∧ (b:ℝ)*B^8 ≤ 2*N := by
  let b := ⌊(N:ℝ)/B^8⌋₊+1
  have lo : (N:ℝ) ≤ b*B^8 := by
    apply (div_le_iff₀ (by positivity : 0 < B^8)).mp
    simpa [b] using (Nat.lt_floor_add_one ((N:ℝ)/B^8)).le
  have hi : (b:ℝ) ≤ (N:ℝ)/B^8 + 1 := by
    simp only [b,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  refine ⟨b,?_,?_⟩
  · have h : (N:ℝ)^e ≤ p*(b:ℝ)^e := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg N) lo e).trans ?_
      rw [mul_pow,mul_comm]
      exact mul_le_mul_of_nonneg_right hp (by positivity)
    exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ B^8)).trans ?_
  rw [add_mul,div_mul_cancel₀ _ (by positivity : B^8 ≠ 0),one_mul]
  linarith

private theorem group_order (hN : 0 < N) (hQ : 0 < Q) (fit : 2*N*Q ≤ n) :
    ∃ t : ℕ, 0 < t ∧ 2*N*Q*t ≤ n ∧ (n:ℝ) ≤ 4*N*Q*t ∧ Q*t ≤ n := by
  let z := 2*N*Q
  let t := n/z
  have hz : 0 < z := by unfold z; positivity
  have ht : 0 < t := Nat.div_pos fit hz
  have size : z*t ≤ n := Nat.mul_div_le _ _
  refine ⟨t,ht,size,?_,(Nat.mul_le_mul_right t ?_).trans size⟩
  · have h : n ≤ 4*N*Q*t := by
      calc
        _ ≤ z*(t+1) := (Nat.lt_mul_div_succ n hz).le
        _ ≤ z*(2*t) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by unfold z; ring
    exact_mod_cast h
  · exact (one_mul Q).symm.le.trans (Nat.mul_le_mul_right Q (by omega))

private theorem edge_supply (hB : 48 ≤ B) (hU : 0 ≤ U) (low : B*U ≤ N)
    (full : (n:ℝ) ≤ 4*N*Q*t) (hm : (m:ℝ) ≤ 2*n*U) : 2*m ≤ N*N*Q*t := by
  have h : (16:ℝ)*U ≤ N := (mul_le_mul_of_nonneg_right (by linarith : 16 ≤ B) hU).trans low
  have supply : (2:ℝ)*m ≤ (N:ℝ)*N*Q*t := by
    calc
      _ ≤ 4*n*U := by linarith
      _ ≤ 4*(4*N*Q*t)*U := mul_le_mul_of_nonneg_right (by linarith) hU
      _ = 16*U*(N*Q*(t:ℝ)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h
        (show (0:ℝ) ≤ (N:ℝ)*Q*t by positivity)).trans_eq (by ring)
  exact_mod_cast supply

private theorem shift_budget (hB : 48 ≤ B) (hU : 0 ≤ U) (hθ : 0 ≤ θ)
    (hH : U^2 = n*H) (hout : θ*B = U*H)
    (high : (N:ℝ) ≤ B^2*U) (hN : 0 < N) (hQ : 0 < Q)
    (hb : (b:ℝ)*B^8 ≤ 2*N) (hp : B^8 ≤ p) (full : (n:ℝ) ≤ 4*N*Q*t) :
    4*((b:ℝ)*N/Q + (N:ℝ)^2/(p*(Q:ℝ))) ≤ t*θ := by
  have hB' : 0 < B := by linarith
  have hb' := (le_div_iff₀ (by positivity : 0 < B^8)).mpr hb
  calc
    _ ≤ 4*((2*N/B^8)*(N:ℝ)/Q + (N:ℝ)^2/(B^8*Q)) := by
      gcongr
    _ = 12*(N:ℝ)^2/(B^8*Q) := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity : 0 < B^8*(Q:ℝ))]
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*N by positivity)
      calc
        _ = 48*(N:ℝ)^3 := by ring
        _ ≤ 48*(B^2*U)^3 := by gcongr
        _ ≤ B*(B^2*U)^3 := mul_le_mul_of_nonneg_right hB (by positivity)
        _ = n*B^8*θ := by
          calc
            _ = B^7*U*U^2 := by ring
            _ = (n:ℝ)*B^7*(U*H) := by rw [hH]; ring
            _ = _ := by rw [← hout]; ring
        _ ≤ (4*N*Q*t)*B^8*θ := by gcongr
        _ = _ := by ring

private theorem label_budget (hB : 48 ≤ B) (hU : 0 ≤ U) (hH : B^8 ≤ H)
    (hout : θ*B = U*H) (high : (N:ℝ) ≤ B^2*U)
    (hexp : (n:ℝ)+1 ≤ exp B) (fit : Q*t ≤ n) :
    ((Q:ℝ)*t+1)^(2*N) ≤ exp (θ/2) := by
  have hB' : 0 < B := by linarith
  have h : 4*B^4 ≤ H := by
    calc
      _ ≤ B*B^4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = B^5 := by ring
      _ ≤ B^8 := pow_le_pow_right₀ (by linarith : 1 ≤ B) (by decide)
      _ ≤ H := hH
  have limit : 4*(N:ℝ)*B ≤ θ := by
    apply le_of_mul_le_mul_right _ hB'
    rw [hout]
    calc
      _ ≤ 4*(B^2*U)*B*B := by gcongr
      _ = U*(4*B^4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hU
  have small : (Q:ℝ)*t+1 ≤ exp B := by
    exact le_trans (add_le_add (by exact_mod_cast fit : (Q:ℝ)*t ≤ n) le_rfl) hexp
  refine (pow_le_pow_left₀ (by positivity) small (2*N)).trans ?_
  rw [← exp_nat_mul,exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
  linarith

/-- The finite construction with cyclic shifts, prescribed edge count
and no free integer thresholds. Taking U = n^(1−β), H = n^(1−2β)
and B = n^η gives θ = n^(2−3β−η). -/
theorem scaled_graph (F : Type) [Field F] [Fintype F] {k : ℕ} [CharP F p]
    (hp : Fintype.card F = p) (hk : 32 ≤ k) (large : fieldBound k 2 ≤ p)
    (hB : 48 ≤ B) (hU : 0 ≤ U) (hθ : 0 ≤ θ) (hH : B^8 ≤ H)
    (hprod : U^2 = n*H) (hout : θ*B = U*H) (hm : (m:ℝ) ≤ 2*n*U)
    (hexp : (n:ℝ)+1 ≤ exp B) :
    let d := k * inputCols k
    let e := 2*d*(2*inputCols k+3)
    let N := p^d
    let Q := p^(k*outputCols k)
    (2*d)^(2*d)*32^e < p → (B^8)^e ≤ p →
    B*U ≤ N → (N:ℝ) ≤ B^2*U → 2*N*Q ≤ n →
    Controlled n m θ := by
  intro d e N Q field power low high fit
  have hk' : 0 < k := by omega
  have hd : 0 < d := Nat.mul_pos hk' (by unfold inputCols; omega)
  have he : 0 < e := by unfold e; positivity
  have hp' : 0 < p := hp ▸ Fintype.card_pos (α:=F)
  have hN : 0 < N := pow_pos hp' _
  have hQ : 0 < Q := pow_pos hp' _
  have hB' : 0 < B := by linarith
  have hpB : B^8 ≤ p := by
    refine le_trans ?_ power
    simpa only [pow_one] using pow_le_pow_right₀
      (one_le_pow₀ (by linarith : 1 ≤ B) (n:=8)) (show 1 ≤ e from he)
  have hNB : B^8 ≤ N := hpB.trans (Nat.cast_le.mpr (Nat.le_self_pow hd.ne' _))
  obtain ⟨b,dense,hb⟩ := active_threshold hB' hNB power
  obtain ⟨t,ht,size,full,hfit⟩ := group_order hN hQ fit
  let : NeZero t := ⟨ht.ne'⟩
  exact finite_graph F (ZMod t) hp (ZMod.card t) hk large field dense size
    (edge_supply hB hU low full hm)
    (shift_budget hB hU hθ hprod hout high hN hQ hb hpB full)
    (label_budget hB hU hH hout high hexp hfit)

end
end StrongSixShift
