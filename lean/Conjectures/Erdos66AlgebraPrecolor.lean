module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraPrecolor.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraDigits
public import Mathlib.Algebra.Field.ZMod

/-!
Section 2. The parity of each digit forces the integral midpoint, and the
interval containing that digit bounds the scaled difference strictly.
-/

@[expose] public section

namespace Erdos66.Radicals.Model

variable {M : Model} {p d l N W : ℕ}

structure Expansion (M : Model) (d l p : ℕ) where
  φ : M.R →+* ZMod p
  g : ZMod p → Fin d → M.R
  digits : ∀ a, M.Digits l (g a)
  diff : ∀ a b, φ (assemble l (g a - g b)) = a - b
  center : ∀ a b t u, a + b = t + t → M.Digits l u → g a + g b = u + u → g t = u

theorem two_ne (p : ℕ) (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
    (Nat.not_dvd_of_pos_of_lt (by decide) hp)

theorem expansion [Fact p.Prime] (φ : M.R →+* ZMod p)
    (hp : 2 < p) (hps : (M.C * N) ^ M.D < p) (hpl : p ≤ (2 * M.C * N) ^ M.D)
    (hN : 2 ≤ N) (hl : 0 < l) (hl' : 2 * (M.radius * N) < l ^ d) :
    ∃ E : Expansion M d l p, E.φ = φ := by
  obtain ⟨v, hv, hmid⟩ := lifting φ hps hpl hN
  choose g hg hd using fun a ↦ shifted_expand (hv a).2 hl'
  let T := M.shift (M.radius * N)
  have hg' (a : ZMod p) : assemble l (g a) = v a + T := hg a
  refine ⟨⟨φ, g, hd, ?_, ?_⟩, rfl⟩
  · intro a b
    rw [assemble_sub, hg', hg', add_sub_add_right_eq_sub, map_sub, (hv a).1, (hv b).1]
  · intro a b t u hsum hu hgu
    let m := assemble l u - T
    have he : v a + v b = m + m := by
      have hh := congrArg (assemble l) hgu
      rw [assemble_add, assemble_add, hg', hg'] at hh
      calc
        _ = (v a + T + (v b + T)) - T - T := by ring
        _ = _ := by rw [hh]; unfold m; ring
    have hm : φ m = t := by
      have hh := congrArg φ he
      rw [map_add, map_add, (hv a).1, (hv b).1, hsum, ← two_mul, ← two_mul] at hh
      exact (mul_left_cancel₀ (two_ne p hp) hh).symm
    apply unique_digits hl (hd _) hu
    rw [hg', ← hm, hmid a b m he]
    exact sub_add_cancel _ _

def tag (l : ℕ) (hW : 0 < W) (x : ℤ) : Fin 2 × Fin W :=
  (⟨x.toNat % 2, Nat.mod_lt _ (by decide)⟩,
    ⟨(W * x.toNat / l) % W, Nat.mod_lt _ hW⟩)

theorem tag_eq (hl : 0 < l) (hW : 0 < W) {x y : ℤ}
    (hx : 0 ≤ x ∧ x < (l : ℤ)) (hy : 0 ≤ y ∧ y < (l : ℤ))
    (h : tag l hW x = tag l hW y) :
    |(W : ℤ) * (x - y)| < (l : ℤ) ∧
      ∃ z : ℤ, x + y = z + z ∧ 0 ≤ z ∧ z < (l : ℤ) := by
  have he : x.toNat % 2 = y.toNat % 2 := congrArg (fun t ↦ t.1.val) h
  have hf : (W * x.toNat / l) % W = (W * y.toNat / l) % W :=
    congrArg (fun t ↦ t.2.val) h
  have bnd {z : ℤ} (hz : z < (l : ℤ)) : W * z.toNat / l < W :=
    (Nat.div_lt_iff_lt_mul hl).mpr (Nat.mul_lt_mul_of_pos_left (by omega) hW)
  rw [Nat.mod_eq_of_lt (bnd hx.2), Nat.mod_eq_of_lt (bnd hy.2)] at hf
  constructor
  · have ha := Nat.mod_add_div (W * x.toNat) l
    have hb := Nat.mod_add_div (W * y.toNat) l
    rw [hf] at ha
    have ha' := Nat.mod_lt (W * x.toNat) hl
    have hb' := Nat.mod_lt (W * y.toNat) hl
    have hc : |((W * x.toNat : ℕ) : ℤ) - ((W * y.toNat : ℕ) : ℤ)| < (l : ℤ) := by
      rw [abs_lt]
      omega
    rw [Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg hx.1, Int.toNat_of_nonneg hy.1,
      ← mul_sub] at hc
    exact hc
  · exact ⟨(x + y) / 2, by omega, by omega, by omega⟩

namespace Expansion

def pre (E : Expansion M d l p) (hW : 0 < W) (a : ZMod p) :
    Fin d → M.J → Fin 2 × Fin W :=
  fun i j ↦ tag l hW (M.e (E.g a i) j)

theorem pre_eq (E : Expansion M d l p) (hl : 0 < l) (hW : 0 < W)
    {a b t : ZMod p} (hs : a + b = t + t) (h : E.pre hW a = E.pre hW b) :
    (∀ i j, |(W : ℤ) * M.e ((E.g a - E.g b) i) j| < (l : ℤ)) ∧
      E.g a + E.g b = E.g t + E.g t := by
  have hh (i : Fin d) (j : M.J) := tag_eq hl hW (E.digits a i j) (E.digits b i j)
    (congrFun (congrFun h i) j)
  constructor
  · intro i j
    rw [Pi.sub_apply, map_sub, Pi.sub_apply]
    exact (hh i j).1
  · choose z hz h0 hb using fun i j ↦ (hh i j).2
    let u := fun i ↦ M.e.symm (z i)
    have hu (i : Fin d) : M.e (u i) = z i := M.e.apply_symm_apply _
    have hd : M.Digits l u := by
      intro i j
      rw [hu]
      exact ⟨h0 i j, hb i j⟩
    have he : E.g a + E.g b = u + u := by
      funext i
      apply M.e.injective
      funext j
      simp only [Pi.add_apply, map_add, hu]
      exact hz i j
    rw [E.center a b t u hs hd he]
    exact he

end Expansion

end Erdos66.Radicals.Model
