import Mathlib.Tactic
import Mathlib.SetTheory.Cardinal.Finite

open Finset

namespace CillerueloQuasiSidon

/-- A residue class modulo `k` meets `[0, n)` in at most `n / k + 1` points, for a type map `f`
injective on `[0, k)` composed with the residue. -/
theorem fiber_card_le (n k : ℕ) (hk : 0 < k) (f : ℕ → ℕ)
    (hf : ∀ i < k, ∀ i' < k, f i = f i' → i = i') (i : ℕ) :
    Nat.card {j : ℕ // j < n ∧ f (j % k) = f (i % k)} ≤ n / k + 1 := by
  let φ : {j : ℕ // j < n ∧ f (j % k) = f (i % k)} → Fin (n / k + 1) := fun j =>
    ⟨j.1 / k, Nat.lt_succ_of_le (Nat.div_le_div_right j.2.1.le)⟩
  have hφ : Function.Injective φ := by
    intro a b hab
    have h1 : a.1 / k = b.1 / k := congrArg Fin.val hab
    have h2 : a.1 % k = b.1 % k := by
      have := hf _ (Nat.mod_lt _ hk) _ (Nat.mod_lt _ hk) (a.2.2.trans b.2.2.symm)
      exact this
    apply Subtype.ext
    rw [← Nat.div_add_mod a.1 k, ← Nat.div_add_mod b.1 k, h1, h2]
  calc _ ≤ Nat.card (Fin (n / k + 1)) := Nat.card_le_card_of_injective φ hφ
    _ = n / k + 1 := by simp

end CillerueloQuasiSidon
