module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/PrimeScale.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66PrimeInterval

/-! Both uses of the progression lemma, with constants chosen before the scale. -/

@[expose] public section
noncomputable section
open Filter
open scoped Classical
namespace Erdos66

theorem scaled_power_bracket {D d : ℕ} (hD : 0 < D) (hd : 0 < d)
    (L : ℕ) : ∀ᶠ Q : ℕ in atTop, ∃ n ≥ L, D * n^d ≤ Q ∧ Q < D * (n+1)^d := by
  have hm : StrictMono (fun n : ℕ ↦ D * n^d) :=
    fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h hd.ne') hD
  filter_upwards [eventually_ge_atTop (D * L^d)] with Q hQ
  have hh : ∃ n : ℕ, Q < D * (n+1)^d := ⟨Q, (Nat.lt_succ_self Q).trans_le (hm.id_le _)⟩
  let n := Nat.find hh
  have h : Q < D * (n+1)^d := Nat.find_spec hh
  have hL : L < n+1 := hm.lt_iff_lt.mp (hQ.trans_lt h)
  refine ⟨n,by omega,?_,h⟩
  by_cases h0 : n = 0
  · rw [h0, zero_pow hd.ne', mul_zero]
    exact Nat.zero_le _
  · have hh' : ¬ Q < D * (n-1+1)^d := Nat.find_min hh (show n-1 < n by omega)
    rwa [show n-1+1 = n by omega, not_lt] at hh'

theorem ap_auxiliary {q a A d : ℕ} (hq : 0 < q) (ha : a.Coprime q) (hA : 0 < A) (hd : 0 < d) :
    ∃ K : ℕ, 0 < K ∧ ∀ L : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ L ≤ p ∧ A*n < p^d ∧ p^d ≤ K*n := by
  obtain ⟨C,hC,hh⟩ := eventual_prime_AP_interval hq ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  have hC' : 0 < C := by omega
  refine ⟨C^d*A,by positivity,fun L ↦ ?_⟩
  have ht : Tendsto (fun n : ℕ ↦ A*n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hA) tendsto_id
  filter_upwards [ht.eventually (scaled_power_bracket (D := 1) one_pos hd (max N L))] with n hn
  obtain ⟨b,hb,hlo,hhi⟩ := hn
  rw [one_mul] at hlo hhi
  obtain ⟨p,hp,hbp,hpc,hmod⟩ := hN b ((le_max_left _ _).trans hb)
  refine ⟨p,hp,hmod,((le_max_right _ _).trans hb).trans hbp.le,?_,?_⟩
  · exact hhi.trans_le (Nat.pow_le_pow_left (by omega) _)
  · rw [mul_assoc]
    have h := Nat.pow_le_pow_left hpc d
    rw [mul_pow] at h
    exact h.trans (Nat.mul_le_mul_left _ hlo)

theorem ap_inner_period {q a A d : ℕ} (hq : 0 < q) (ha : a.Coprime q)
    (hA : 0 < A) (hd : 0 < d) :
    ∃ K : ℕ, 1 < K ∧ ∀ L : ℕ, ∀ᶠ Q : ℕ in atTop,
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ L ≤ p ∧ A*p^d ≤ Q ∧ Q < K*(A*p^d) := by
  obtain ⟨C,hC,hh⟩ := eventual_prime_AP_interval hq ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  have hC' : 0 < C := by omega
  refine ⟨C^d,one_lt_pow₀ hC hd.ne',fun L ↦ ?_⟩
  filter_upwards [scaled_power_bracket (D := A*C^d) (by positivity) hd (max N L)] with Q hQ
  obtain ⟨b,hb,hlo,hhi⟩ := hQ
  obtain ⟨p,hp,hbp,hpc,hmod⟩ := hN b ((le_max_left _ _).trans hb)
  refine ⟨p,hp,hmod,((le_max_right _ _).trans hb).trans hbp.le,?_,?_⟩
  · rw [mul_assoc, ← mul_pow] at hlo
    exact (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hpc d)).trans hlo
  · rw [mul_left_comm, ← mul_assoc]
    exact hhi.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

end Erdos66
