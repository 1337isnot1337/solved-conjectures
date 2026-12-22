import Conjectures.DukeErdosRodlTenCycles

/-! An integer intercept box with the right volume. Varying its side
length fills the gap between the required and available vertices. -/

namespace DukeErdosRodlTenCycles.Sample
open Finset
open scoped Classical
noncomputable section

variable {r D C k n T : ℕ}

theorem box (hk : 0 < k) (hr : 0 < r) (hd : 0 < D)
    (fit : 2^(k+2) * (r*r^k)^k * D ≤ n) :
    ∃ T : ℕ, r*r^k ≤ T ∧ 2^(k+2) * T^k * D ≤ n ∧ n ≤ 2^(2*k+2) * T^k * D := by
  have ex : ∃ u : ℕ, n < 2^(k+2) * u^k * D := by
    refine ⟨n+1,(Nat.lt_succ_self n).trans_le ?_⟩
    exact (Nat.le_self_pow hk.ne' _).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(k+2))).trans
        (Nat.le_mul_of_pos_right _ hd))
  have g := Nat.find_spec ex
  have h : r*r^k < Nat.find ex := by
    by_contra! le
    exact (not_lt_of_ge ((Nat.mul_le_mul_right D
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le k))).trans fit)) g
  let T := Nat.find ex - 1
  have t : r*r^k ≤ T := Nat.le_sub_one_of_lt h
  have pos : 0 < T := (by positivity : 0 < r*r^k).trans_le t
  refine ⟨T,t,not_lt.mp (Nat.find_min ex (show T < Nat.find ex by unfold T; omega)),?_⟩
  have e : Nat.find ex ≤ 2*T := by unfold T at *; omega
  calc
    _ ≤ 2^(k+2) * Nat.find ex ^ k * D := g.le
    _ ≤ 2^(k+2) * (2*T)^k * D :=
      Nat.mul_le_mul_right D (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e k))
    _ = _ := by rw [mul_pow,show 2*k+2=k+2+k by omega,pow_add _ (k+2) k,← mul_assoc (2^(k+2)) (2^k) (T^k)]

theorem budget {c : ℕ} (hd : D = r*c) (fit : 2^(k+2) * T^k * D ≤ n) :
    2 * (T^k * D) + r*(2*T)^k*c ≤ n := by
  rw [mul_pow,show r*(2^k*T^k)*c = 2^k*(T^k*D) by rw [hd]; ring]
  have h : 1 ≤ 2^k := Nat.one_le_pow k _ (by decide)
  rw [← add_mul]
  refine le_trans (Nat.mul_le_mul_right _ (show 2+2^k ≤ 2^(k+2) by rw [pow_add]; omega)) ?_
  rwa [← mul_assoc]

theorem degrees {s : ℕ} (hk : 16 ≤ k) (hr : 1 ≤ r)
    (hd : D = r^(k*(k-2)-21)) (hs : s = r^(k*(k-2)-1)) :
    r^60 ≤ D ∧ s = D*r^20 ∧ ∃ c : ℕ, 0 < c ∧ D = r*c := by
  have hk' : 16*14 ≤ k*(k-2) := Nat.mul_le_mul hk (by omega)
  rw [hd,hs]
  refine ⟨Nat.pow_le_pow_right hr (by omega),?_,r^(k*(k-2)-22),by positivity,?_⟩
  · rw [← pow_add,show k*(k-2)-21+20 = k*(k-2)-1 by omega]
  rw [← pow_succ',show k*(k-2)-22+1 = k*(k-2)-21 by omega]

end
end DukeErdosRodlTenCycles.Sample
