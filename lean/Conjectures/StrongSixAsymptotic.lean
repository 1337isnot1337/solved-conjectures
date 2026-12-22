import Conjectures.StrongSixScale
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Bertrand

/-!
# A polynomial gap for strong six-cycle connectivity

Choose a prime between n^γ and twice that value. A small positive
exponent η absorbs the rounding factors in both the vertex budget and
the edge target. The dimensions are fixed before n tends to infinity.
-/

namespace StrongSixShift
open Real Filter
noncomputable section

variable {β η γ x : ℝ} {d e f n p : ℕ}

private theorem dimension_ratio (hβ : 0 < β) :
    ∃ k : ℕ, 32 ≤ k ∧ 2*((k*outputCols k : ℕ):ℝ) ≤ β*((k*inputCols k : ℕ):ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 32 (8/β))
  have h32 : 32 ≤ k := by exact_mod_cast (le_max_left _ _).trans hk.le
  have h8 : 8 ≤ β*k := by
    rw [mul_comm]
    exact (div_le_iff₀ hβ).mp ((le_max_right _ _).trans hk.le)
  have hi : k^7 ≤ k*inputCols k := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left k (Nat.le_add_right _ _)
  have ho : k*outputCols k ≤ 4*k^6 := by
    unfold outputCols
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h32
    rw [show 2*(32+j)-1 = 63+2*j by omega]
    ring_nf
    omega
  refine ⟨k,h32,?_⟩
  calc
    _ ≤ 2*(4*(k:ℝ)^6) := by exact_mod_cast Nat.mul_le_mul_left 2 ho
    _ = 8*(k:ℝ)^6 := by ring
    _ ≤ β*k*(k:ℝ)^6 := mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = β*(k:ℝ)^7 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hβ.le

private theorem exponents (hβ : 0 < β) (hβ' : β < 1/2) (hd : 0 < d) (he : 0 < e)
    (ratio : 2*(f:ℝ) ≤ β*d) :
    ∃ η γ : ℝ, 0 < η ∧ 0 < γ ∧ 8*η ≤ 1-2*β ∧ 8*η*e ≤ γ ∧
      γ*d = η+(1-β) ∧ η + γ*((d+f:ℕ):ℝ) ≤ 1 := by
  let η := min (β/8) (min ((1-2*β)/8) ((1-β)/(8*d*e)))
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have he' : (0:ℝ) < e := Nat.cast_pos.mpr he
  have hη : 0 < η := lt_min (by linarith) (lt_min (by linarith)
    (div_pos (by linarith) (by positivity)))
  have h₁ : η ≤ β/8 := min_le_left _ _
  have h₂ : η ≤ (1-2*β)/8 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : η*(8*d*(e:ℝ)) ≤ 1-β := (le_div_iff₀ (by positivity)).mp
    (show η ≤ (1-β)/(8*d*e) from (min_le_right _ _).trans (min_le_right _ _))
  let γ := (η+(1-β))/d
  have hγ : 0 < γ := div_pos (by linarith) hd'
  have eq : γ*d = η+(1-β) := div_mul_cancel₀ _ hd'.ne'
  refine ⟨η,γ,hη,hγ,by linarith,?_,eq,?_⟩
  · apply le_of_mul_le_mul_right _ hd'
    rw [eq]
    linarith
  have hsmall : γ*d ≤ 1 := by linarith
  rw [Nat.cast_add]
  linarith only [eq,h₁,hβ,mul_le_mul_of_nonneg_left ratio hγ.le,
    mul_le_mul_of_nonneg_left hsmall hβ.le]

private theorem near_prime (hx : 1 ≤ x) :
    ∃ p : ℕ, Nat.Prime p ∧ x ≤ p ∧ (p:ℝ) ≤ 2*x := by
  have h : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul _ (by omega : ⌊x⌋₊ ≠ 0)
  refine ⟨p,hp,(Nat.lt_floor_add_one x).le.trans (by exact_mod_cast (show ⌊x⌋₊+1 ≤ p from hlo)),?_⟩
  exact le_trans (by exact_mod_cast hhi : (p:ℝ) ≤ 2*⌊x⌋₊)
    (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))

private theorem powers (hn : 1 ≤ (n:ℝ)) (hη : (2:ℝ)^(d+f+1) ≤ (n:ℝ)^η)
    (active : 8*η*e ≤ γ) (eq : γ*d = η+(1-β))
    (size : η + γ*((d+f:ℕ):ℝ) ≤ 1)
    (lo : (n:ℝ)^γ ≤ p) (hi : (p:ℝ) ≤ 2*(n:ℝ)^γ) :
    (((n:ℝ)^η)^8)^e ≤ p ∧
    (n:ℝ)^η * (n:ℝ)^(1-β) ≤ (p:ℝ)^d ∧
    (p:ℝ)^d ≤ ((n:ℝ)^η)^2 * (n:ℝ)^(1-β) ∧
    2*p^d*p^f ≤ n := by
  have hn' := zero_lt_one.trans_le hn
  have hγ : ((n:ℝ)^γ)^d = (n:ℝ)^η * (n:ℝ)^(1-β) := by
    rw [← rpow_mul_natCast hn'.le,eq,rpow_add hn']
  refine ⟨?_,hγ.symm.le.trans (pow_le_pow_left₀ (by positivity) lo d),?_,?_⟩
  · rw [← rpow_mul_natCast hn'.le,← rpow_mul_natCast hn'.le,Nat.cast_ofNat]
    exact (rpow_le_rpow_of_exponent_le hn (by linarith : η*8*e ≤ γ)).trans lo
  · have h : (2:ℝ)^d ≤ (n:ℝ)^η :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)).trans hη
    calc
      _ ≤ (2*(n:ℝ)^γ)^d := pow_le_pow_left₀ (Nat.cast_nonneg _) hi d
      _ = 2^d*((n:ℝ)^η * (n:ℝ)^(1-β)) := by rw [mul_pow,hγ]
      _ ≤ (n:ℝ)^η*((n:ℝ)^η * (n:ℝ)^(1-β)) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  · have h : (2:ℝ)*(p:ℝ)^d*(p:ℝ)^f ≤ n := by
      calc
        _ = 2*(p:ℝ)^(d+f) := by rw [pow_add,mul_assoc]
        _ ≤ 2*(2*(n:ℝ)^γ)^(d+f) := by gcongr
        _ = 2^(d+f+1)*(n:ℝ)^(γ*((d+f:ℕ):ℝ)) := by
          rw [mul_pow,pow_succ',rpow_mul_natCast hn'.le,mul_assoc]
        _ ≤ (n:ℝ)^η*(n:ℝ)^(γ*((d+f:ℕ):ℝ)) := mul_le_mul_of_nonneg_right hη (by positivity)
        _ = (n:ℝ)^(η + γ*((d+f:ℕ):ℝ)) := (rpow_add hn' _ _).symm
        _ ≤ (n:ℝ)^((1:ℝ)) := rpow_le_rpow_of_exponent_le hn size
        _ = _ := rpow_one _
    exact_mod_cast h

private theorem exp_room (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)+1 ≤ exp ((n:ℝ)^η) := by
  have hlog := (isLittleO_log_rpow_atTop hη).bound (by norm_num : (0:ℝ) < 1/2)
  suffices w : ∀ᶠ x : ℝ in atTop, x+1 ≤ exp (x^η) from tendsto_natCast_atTop_atTop.eventually w
  filter_upwards [eventually_ge_atTop (2:ℝ),hlog] with x hx h
  have hx' : 0 < x := by linarith
  change x+1 ≤ exp (x^η)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hx' η)] at h
  refine le_trans (by nlinarith : x+1 ≤ x^2) ?_
  apply (log_le_iff_le_exp (by positivity : 0 < x^2)).mp
  rw [log_pow,Nat.cast_ofNat]
  linarith [le_abs_self (log x)]

private theorem edges_ceil (hn : 1 ≤ x) (hβ : β < 1/2) :
    (⌈x^(2-β)⌉₊ : ℝ) ≤ 2*x*x^(1-β) := by
  have h : 1 ≤ x^(2-β) := one_le_rpow hn (by linarith)
  have he : x^(2-β) = x*x^(1-β) := by
    rw [show 2-β = 1+(1-β) by ring,rpow_add (zero_lt_one.trans_le hn),rpow_one]
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans h)]

/-- For every fixed 0 < β < 1/2 and all sufficiently large n, there is
a bipartite graph on n vertices with exactly ⌈n^(2−β)⌉ edges in which
every strongly C₆-connected subgraph has at most n^(2−3β−η) edges. -/
theorem polynomial_gap (hβ : 0 < β) (hβ' : β < 1/2) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      Controlled n ⌈(n:ℝ)^(2-β)⌉₊ ((n:ℝ)^(2-3*β-η)) := by
  obtain ⟨k,hk,ratio⟩ := dimension_ratio hβ
  let d := k*inputCols k
  let f := k*outputCols k
  let e := 2*d*(2*inputCols k+3)
  have hd : 0 < d := Nat.mul_pos (by omega) (by unfold inputCols; omega)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨η,γ,hη,hγ,hsmall,active,eq,size⟩ := exponents (f:=f) hβ hβ' hd he ratio
  refine ⟨η,hη,?_⟩
  have power (a : ℝ) (ha : 0 < a) (M : ℝ) : ∀ᶠ n : ℕ in atTop, M ≤ (n:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop M)
  let threshold := fieldBound k 2 + (2*d)^(2*d)*32^e + 1
  filter_upwards [eventually_ge_atTop 1,exp_room hη,power η hη 48,
    power η hη (2^(d+f+1)),power γ hγ threshold] with n hn hexp hB hB' hprime
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  obtain ⟨p,pp,hlo,hhi⟩ := near_prime (one_le_rpow hn' hγ.le)
  have hp : threshold ≤ p := Nat.cast_le.mp (hprime.trans hlo)
  have large : fieldBound k 2 ≤ p := by unfold threshold at hp; omega
  have field : (2*d)^(2*d)*32^e < p := by unfold threshold at hp; omega
  obtain ⟨power',low,high,fit⟩ := powers hn' hB' active eq size hlo hhi
  let : Fact p.Prime := ⟨pp⟩
  have hH : ((n:ℝ)^η)^8 ≤ (n:ℝ)^(1-2*β) := by
    rw [← rpow_mul_natCast hn₀.le,Nat.cast_ofNat]
    exact rpow_le_rpow_of_exponent_le hn' (by linarith)
  have hprod : ((n:ℝ)^(1-β))^2 = n*(n:ℝ)^(1-2*β) := by
    rw [← rpow_mul_natCast hn₀.le,Nat.cast_ofNat,show (1-β)*2 = 1+(1-2*β) by ring,
      rpow_add hn₀,rpow_one]
  have hout : (n:ℝ)^(2-3*β-η)*(n:ℝ)^η = (n:ℝ)^(1-β)*(n:ℝ)^(1-2*β) := by
    rw [← rpow_add hn₀,← rpow_add hn₀,show 2-3*β-η+η = 1-β+(1-2*β) by ring]
  rw [← Nat.cast_pow] at low high
  exact scaled_graph (ZMod p) (ZMod.card p) hk large hB (by positivity) (by positivity)
    hH hprod hout (edges_ceil hn' hβ') hexp field power' low high fit

end
end StrongSixShift
