module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteFactory.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteEncoding
public import Conjectures.Erdos66DigitsWordInput
public import Conjectures.Erdos66Factory
public import Conjectures.Erdos66PrimeScale

/-! The finite proposition from a family of plane encodings. The order
of choices is δ, the fixed word parameters, the prime interval factor,
the total coefficient, the radix threshold, and finally the old sets. -/

@[expose] public section
open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Erdos66.Digit

open Remote

theorem WordInput.finiteInput (h : WordInput) : FiniteInput := by
  intro δ hd hd'
  obtain ⟨ε,_,m,f,B,k,a,hm,hf,hB,hk,ha,ht⟩ := h δ hd hd'
  have hv := volume_pos hm (show 0 < f by omega)
  have hv' := Nat.mul_pos hB hv
  obtain ⟨K,hK,hp⟩ := ap_inner_period hk ha hv' (show 0 < 32 by decide)
  have hK' := Nat.mul_pos (Nat.zero_lt_of_lt hK) hB
  obtain ⟨C,hC,hc⟩ := ht (K*B) hK'
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  let R := sourceCost m f (K*B)
  let C' := max C (2*projectionCoeff R)
  have hle : C ≤ C' := le_max_left _ _
  have hr : 2*projectionCoeff R ≤ C' := le_max_right _ _
  refine ⟨C',hC.trans hle,?_⟩
  filter_upwards [hp N, eventually_test_scale (source_one m f (K*B))
    ((K*B)*volume m f)] with q hp' hscale
  obtain ⟨p,hprime,hmod,hNp,hlo,hhi⟩ := hp'
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨A,hA,hT⟩ := hN p hNp hmod
  have hpq : p ≤ q :=
    (Nat.le_self_pow (show 32 ≠ 0 by decide) p).trans
      ((Nat.le_mul_of_pos_left _ hv').trans hlo)
  have hlo' : B * (volume m f * p^32) ≤ q := by rw [← Nat.mul_assoc]; exact hlo
  have hhi' : q ≤ K*B * (volume m f * p^32) := by
    rw [Nat.mul_assoc,← Nat.mul_assoc B]
    exact hhi.le
  have hsc := hscale p hpq (by rw [Nat.mul_assoc]; exact hhi')
  intro S hs hS
  obtain ⟨E,hf',hA',hpre,g,hold,hg⟩ := choose_encoding hm hf hK' A hA hsc hhi' hs hS
  obtain ⟨T,hD,hgood,href⟩ := hT q hlo' hhi' E hf' hA' hpre g
  refine ⟨T,{ hgood with hi := hgood.hi.trans hle },?_,?_⟩
  · intro P hP
    rw [hD]
    have hlog : 0 ≤ log q := log_nonneg
      (by exact_mod_cast Nat.one_le_of_lt (hprime.pos.trans_le hpq))
    exact (hold P hP).weaken (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr (by positivity)) (by positivity))
  · intro P hP u
    let : NeZero ((hashSize q)^2) := ⟨(pow_pos (hashSize_pos q) 2).ne'⟩
    rw [← hD] at hg
    exact refined_class (D := T.D) (g := g) (τ := T.τ) (P := P) href (hg P hP) u

end Erdos66.Digit
