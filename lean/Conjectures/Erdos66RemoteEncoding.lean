module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteEncoding.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteTests
public import Conjectures.Erdos66DigitsWord

/-! Specialization to the raw integer words of §4.2. The projection-map
coefficient is uniform in the prime, the target radix and all old tests. -/

@[expose] public section
open Finset Real Filter
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Digit

def volume (m : Fin 16 → ℕ) (f : ℕ) := (∏ i, m i) * f^33

def sourceCost (m : Fin 16 → ℕ) (f K : ℕ) : ℝ :=
  max 1 (max ((↑(2^32 : ℕ) : ℝ) * ↑(K * volume m f))
    (∑ i, (↑(m i * (m i+1)) : ℝ)))

theorem source_one (m : Fin 16 → ℕ) (f K : ℕ) : 1 ≤ sourceCost m f K :=
  le_max_left _ _

theorem source_raw (m : Fin 16 → ℕ) (f K : ℕ) :
    ((↑(2^32 : ℕ) : ℝ) * ↑(K * volume m f)) ≤ sourceCost m f K :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem source_plane (m : Fin 16 → ℕ) (f K : ℕ) (i : Fin 16) :
    (↑(m i * (m i+1)) : ℝ) ≤ sourceCost m f K :=
  (single_le_sum (f := fun i ↦ (↑(m i * (m i+1)) : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
    (mem_univ i)).trans ((le_max_right _ _).trans (le_max_right _ _))

variable {m : Fin 16 → ℕ} {f K q p : ℕ} {ε : ℝ} {S : Finset (Finset ℕ)}

theorem volume_pos (hm : ∀ i, 0 < m i) (hf : 0 < f) : 0 < volume m f :=
  Nat.mul_pos (prod_pos fun i _ ↦ hm i) (pow_pos hf _)

theorem raw_period (p : ℕ) (m : Fin 16 → ℕ) (f : ℕ) :
    Raw.pos p ((∏ i, m i)*f) f 32 = volume m f * p^32 := by
  rw [Raw.pos,volume,mul_pow]
  ring

theorem choose_encoding [Fact p.Prime] (hm : ∀ i, 0 < m i) (hf : 2 ≤ f) (hK : 0 < K)
    (A : Plane.Atlas m (ZMod p)) (ha : ∀ i, (A i).Good ε)
    (hscale : TestScale (sourceCost m f K) q p)
    (hq : q ≤ K * (volume m f * p^32)) (hs : (S.card : ℝ) ≤ (log q)^5)
    (hp : ∀ P ∈ S, P ⊆ range q) :
    ∃ E : Encoding m p, E.f = f ∧ E.A = A ∧ PrefixShift E.shifts ∧
      ∃ g : ℕ → Fin ((hashSize q)^2),
        (∀ P ∈ S, CyclicBound q P (E.D q)
          (2*projectionCoeff (sourceCost m f K)*(log q)^3*(1 + P.card/√(q:ℝ)))) ∧
        ∀ P ∈ S, ∀ c, CyclicBound q P (hashClass (E.D q) g c)
          (20*(log (log q))^2 + 20*(P.card/√(q:ℝ)/hashSize q)) := by
  have hf' : 0 < f := lt_of_lt_of_le (by decide) hf
  have hi : 0 < ∏ i, m i := prod_pos fun i _ ↦ hm i
  have hM := Nat.mul_pos hi hf'
  have hq' := hq
  rw [← raw_period] at hq'
  let R := Raw.decoder p ((∏ i,m i)*f) f K q hM hf' hq'
  let C := sourceCost m f K
  have hK' : R.K = K * volume m f := by
    change K * ((∏ i,m i)*f * f^32) = K * ((∏ i,m i)*f^33)
    ring
  have hH : (R.H.card : ℝ) * ↑(K * volume m f) ≤ C :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Raw.shifts_card p)) (Nat.cast_nonneg _)).trans
      (source_raw _ _ _)
  have hsize : q ≤ (K * volume m f) * Fintype.card (ZMod p)^32 := by
    rw [ZMod.card,Nat.mul_assoc]
    exact hq
  have ht : (R.H.card : ℝ) * √(q : ℝ) ≤ C * (Fintype.card (ZMod p) : ℝ)^16 := by
    have hs' := sqrt_scaled (Nat.mul_pos hK (volume_pos hm hf')) hsize
    refine (mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg R.H.card)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hH (by positivity)
  have hd : ∀ i, ((A i).domain.card : ℝ) ≤ C * Fintype.card (ZMod p) := by
    intro i
    have h := (Nat.cast_le (α := ℝ)).mpr (ha i).total
    rw [Nat.cast_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (source_plane m f K i) (Nat.cast_nonneg _))
  have hl : SparseLines (fun i ↦ (A i).domain) C := by
    intro i a b hb
    refine le_trans (le_of_eq ?_)
      ((Nat.cast_le.mpr ((ha i).line a b hb)).trans (source_plane m f K i))
    exact congrArg (fun T : Finset (ZMod p) ↦ (T.card : ℝ))
      (filter_congr_decidable univ (fun t ↦ a + t • b ∈ (A i).domain) _)
  have hscale' : TestScale C q (Fintype.card (ZMod p)) := by rw [ZMod.card]; exact hscale
  obtain ⟨U,r,hr,h⟩ := R.choose (source_one m f K) hscale'
    (by rw [hK']; exact hH) ht hd hl hs hp
  let E : Encoding m p := ⟨hm,f,hf,A,U,r⟩
  exact ⟨E,rfl,rfl,hr,h (E.D q) (fun _ hx ↦ (E.mem_D.mp hx).1) E.accepts⟩

end Erdos66.Remote
