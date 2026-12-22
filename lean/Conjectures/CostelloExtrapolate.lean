import Conjectures.CostelloProgression

namespace Costello
open Finset
noncomputable section

open Filter
variable {h D : ℕ} {T : Type} [Fintype T]

/-- Extrapolate the finitely many modular tests down a single arithmetic
progression. The determinant argument also keeps nonrelations nonzero. -/
theorem extrapolate (hD : 0 < D) {s : ℕ → ℕ} (hs : StrictMono s)
    (α : ∀ i, Fin h → ZMod (modulus D (s i))) (v : T → Aff h) :
    ∃ i j : ℕ, i < j ∧ ∀ᶠ t : ℕ in atTop,
      ∃ β : Fin h → ZMod (modulus D (nextN (s i) (s j) t)), ∀ u : T,
        evaluate (v u) β = 0 ↔ evaluate (v u) (α i) = 0 := by
  let m (i : ℕ) : ℤ := modulus D (s i)
  let a (i : ℕ) (k : Fin h) : ℤ := (α i k).val
  let x (i : ℕ) (u : T) := raw (v u) (a i)
  let b (u : T) : ℤ := |(v u).1| + ∑ k, |(v u).2 k|
  have hm (i) : 0 < m i := by unfold m modulus;positivity
  have hi : StrictMono m := by
    intro i j hij
    unfold m modulus
    exact_mod_cast Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (hs hij) hD) 1
  obtain ⟨i,j,hij,h⟩ := repeat_carries m x b hm hi fun i u => raw_bound _ (α i)
  refine ⟨i,j,hij,h.mono ?_⟩
  intro t ht
  refine ⟨fun k => (line (a i k) (a j k) t : ZMod (modulus D (nextN (s i) (s j) t))),
    fun u => ?_⟩
  have he : α i = fun k => (a i k:ZMod (modulus D (s i))) := by
    ext k
    simp [a]
  rw [he,evaluate_cast,evaluate_cast,ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd,modulus_line D (hs hij),raw_line]
  exact ht u

end
end Costello
