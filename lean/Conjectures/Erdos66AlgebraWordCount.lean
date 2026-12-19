module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraWordCount.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraWords

/-!
Section 4.2. Subtracting the successive translations is a triangular
permutation. For fixed indices the unshifted choices form a Cartesian product.
-/

@[expose] public section

namespace Erdos66.Plane

open Remote Finset

variable {m : Fin 16 → ℕ} {F : Type*} [Field F] {f : Shifts F}

def residual (f : Shifts F) (x : Planes F) : Planes F := fun i ↦ x i - f i x

theorem residual_injective (hf : PrefixShift f) : Function.Injective (residual f) := by
  intro x y he
  have hs (n : ℕ) : Prefix n x y := by
    induction n with
    | zero => exact fun _ h ↦ (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      intro i hi
      have h := congrFun he i
      unfold residual at h
      have hh := hf i x y (fun j hj ↦ ih j (by omega))
      simp only [hh, sub_left_inj] at h
      exact h
  exact funext (fun i ↦ hs 16 i i.isLt)

variable [DecidableEq F] [Fintype F] {A : Atlas m F} {ε : ℝ}

theorem words_fiber (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f) (q : Idx m) :
    ((words A f).filter fun x ↦ x.1 = q).card =
      ∏ i, (Fintype.card F + m i - 2) := by
  classical
  let T := Fintype.piFinset (fun i ↦ (A i).E (q i))
  have hcard : T.card = ∏ i, (Fintype.card F + m i - 2) := by
    unfold T
    rw [Fintype.card_piFinset]
    exact prod_congr rfl fun i _ ↦ (hA i).card _
  rw [← hcard]
  apply card_bij (fun x _ ↦ residual f x.2)
  · intro x hx
    obtain ⟨hw, he⟩ := mem_filter.mp hx
    unfold T
    rw [← he]
    exact Fintype.mem_piFinset.mpr (mem_words.mp hw)
  · intro x hx y hy h
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      (residual_injective hf h)
  · intro y hy
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective (residual_injective hf) y
    rw [← hx] at hy
    exact ⟨(q, x), mem_filter.mpr ⟨mem_words.mpr (Fintype.mem_piFinset.mp hy), rfl⟩, hx⟩

theorem words_card (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f) :
    (words A f).card = (∏ i, m i) * ∏ i, (Fintype.card F + m i - 2) := by
  classical
  have hs : Set.MapsTo Prod.fst (words A f : Set (ChartWord m F)) (univ : Finset (Idx m)) :=
    fun _ _ ↦ mem_univ _
  rw [card_eq_sum_card_fiberwise hs]
  simp only [words_fiber hA hf, sum_const, card_univ, Idx, Fintype.card_pi,
    Fintype.card_fin, smul_eq_mul]

end Erdos66.Plane
