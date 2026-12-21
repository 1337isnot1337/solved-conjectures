module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraColor.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraTransfer
public import Conjectures.Erdos66AlgebraNorm

/-!
Section 2. A color includes the preliminary digit data and a layered norm
for every split homomorphism. The norm input uses doubled digits, so the
direction of a symmetric pair is exactly the full digit difference.
-/

@[expose] public section

namespace Erdos66.Radicals.Model

open Finset

variable {M : Model} {p l d k W N H K : ℕ}

abbrev Packet (M : Model) (d W l : ℕ) :=
  (Fin d → M.J → Fin 2 × Fin W) × (M.J → ZMod l)

def count (M : Model) (d W l : ℕ) : ℕ :=
  ((2 * W) ^ M.D) ^ d * l ^ M.D

namespace Expansion

def vector (E : Expansion M d l p) (ψ : M.R →+* ZMod l) (a : ZMod p) :
    Fin d → ZMod l := fun i ↦ ψ (E.g a i + E.g a i)

def delta (E : Expansion M d l p) (t r : ZMod p) : Fin d → M.R :=
  E.g (t + r) - E.g (t - r)

def direction (E : Expansion M d l p) (ψ : M.R →+* ZMod l) (t r : ZMod p) :
    Fin d → ZMod l := fun i ↦ ψ (E.delta t r i)

def packet (E : Expansion M d l p) (hW : 0 < W) (ev : M.J → M.R →+* ZMod l)
    (C : (Fin d → ZMod l) → ZMod l) (a : ZMod p) : Packet M d W l :=
  (E.pre hW a, fun j ↦ C (E.vector (ev j) a))

theorem delta_eval (E : Expansion M d l p) (t r : ZMod p) :
    E.φ (assemble l (E.delta t r)) = 2 * r := by
  unfold delta
  rw [E.diff]
  ring

theorem direction_ne [Fact p.Prime] (E : Expansion M d l p) (hp : 2 < p)
    (ev : M.J → M.R →+* ZMod l)
    (he : ∀ x, (∀ j, ev j x = 0) → ∀ b, (M.e x b : ZMod l) = 0)
    (t z : ZMod p) (hz : z ≠ 0) :
    ∃ j : M.J, E.direction (ev j) t z ≠ 0 := by
  by_contra h
  push Not at h
  have hh (i : Fin d) : E.delta t z i = 0 := by
    apply M.e.injective
    funext b
    rw [map_zero, Pi.zero_apply]
    apply small_int (p := l) _ (he _ (fun j ↦ congrFun (h j) i) b)
    rw [delta, Pi.sub_apply, map_sub, Pi.sub_apply, abs_lt]
    have ha := E.digits (t + z) i b
    have hb := E.digits (t - z) i b
    omega
  have hz' := E.delta_eval t z
  simp only [assemble, hh, mul_zero, sum_const_zero, map_zero] at hz'
  exact mul_ne_zero (two_ne p hp) hz hz'.symm

theorem vectors [Fact l.Prime] (E : Expansion M d l p) (ψ : M.R →+* ZMod l)
    (t r z : ZMod p) (A B : M.R) (hB : ψ B ≠ 0)
    (hm : E.g (t + r) + E.g (t - r) = E.g t + E.g t)
    (hv : ∀ i, B * E.delta t r i = A * E.delta t z i) :
    E.vector ψ (t + r) = E.vector ψ t + (ψ A / ψ B) • E.direction ψ t z ∧
    E.vector ψ (t - r) = E.vector ψ t - (ψ A / ψ B) • E.direction ψ t z := by
  have he (i : Fin d) : ψ A / ψ B * ψ (E.delta t z i) = ψ (E.delta t r i) := by
    rw [div_mul_eq_mul_div, div_eq_iff hB, mul_comm (ψ (E.delta t r i)),
      ← map_mul, ← map_mul, hv]
  constructor
  · funext i
    simp only [vector, direction, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he]
    rw [← map_add, ← show E.g (t + r) i + E.g (t - r) i = E.g t i + E.g t i from congrFun hm i]
    congr 1
    rw [delta, Pi.sub_apply]
    ring
  · funext i
    simp only [vector, direction, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he]
    rw [← map_sub, ← show E.g (t + r) i + E.g (t - r) i = E.g t i + E.g t i from congrFun hm i]
    congr 1
    rw [delta, Pi.sub_apply]
    ring

theorem norm_collision [Fact p.Prime] [Fact l.Prime]
    (E : Expansion M d l p) (hps : (M.C * N) ^ M.D < p)
    (hl : 0 < l) (hlK : l ^ d ≤ K * N) (ev : M.J → M.R →+* ZMod l)
    (C : (Fin d → ZMod l) → ZMod l) (t z r : ZMod p) {A B : M.R}
    (hA : Box M.e A H) (hB : Box M.e B H)
    (hcZ : E.packet (M.bins_pos d H K) ev C (t + z) =
      E.packet (M.bins_pos d H K) ev C (t - z))
    (hcR : E.packet (M.bins_pos d H K) ev C (t + r) =
      E.packet (M.bins_pos d H K) ev C (t - r))
    (hr : (E.φ B * r) ^ 2 = (E.φ A * z) ^ 2)
    (j : M.J) (hj : ev j B ≠ 0) :
    C (E.vector (ev j) t + (ev j A / ev j B) • E.direction (ev j) t z) =
      C (E.vector (ev j) t - (ev j A / ev j B) • E.direction (ev j) t z) := by
  obtain ⟨hz, _⟩ := E.pre_eq hl (M.bins_pos d H K) (t := t)
    (a := t + z) (b := t - z) (by ring) (congrArg Prod.fst hcZ)
  obtain ⟨s, hs, hc⟩ : ∃ s : ZMod p, E.φ B * s = E.φ A * z ∧
      E.packet (M.bins_pos d H K) ev C (t + s) =
        E.packet (M.bins_pos d H K) ev C (t - s) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with h | h
    · exact ⟨r, h, hcR⟩
    · exact ⟨-r, by rw [mul_neg, h, neg_neg],
        by rw [← sub_eq_add_neg, sub_neg_eq_add]; exact hcR.symm⟩
  obtain ⟨hx, hm⟩ := E.pre_eq hl (M.bins_pos d H K) (t := t)
    (a := t + s) (b := t - s) (by ring) (congrArg Prod.fst hc)
  have hφ : E.φ B * E.φ (assemble l (E.delta t s)) =
      E.φ A * E.φ (assemble l (E.delta t z)) := by
    rw [delta_eval, delta_eval, mul_left_comm _ (2 : ZMod p), hs, mul_left_comm]
  have hv := transfer E.φ hps hl hlK hA hB (x := E.delta t s) (y := E.delta t z) hx hz hφ
  obtain ⟨h1, h2⟩ := E.vectors (ev j) t s z A B hj hm hv
  rw [← h1, ← h2]
  exact congrFun (congrArg Prod.snd hc) j

end Expansion

end Erdos66.Radicals.Model
