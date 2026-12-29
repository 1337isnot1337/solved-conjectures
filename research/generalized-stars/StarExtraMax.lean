import StarExtraOrder
import StarExtraRows
import SuffixEntropy

/-!
# Maximum free sets and the two candidate terms

Choose a witness for every point outside the free set. The geometric
comparison from trailing.md uses natural-number multiplication.
-/

namespace Stars.Extras
open Finset
open Stars.Nested

/-- The larger of the two prefix terms, with A and B the two degrees. -/
def target (r n a b A B : ℕ) : ℕ :=
  let t := min (a+1) (b-a)
  max (n^(r-b-1) * (A*B)^(b+1)) (n^(r-a-1) * (A*B)^(a+1-t) * A^t)

variable {V : Type*} [DecidableEq V]

theorem representatives (Ω I : Finset V) (Good : Finset V → Prop) (sub : I ⊆ Ω)
    (free : ∀ T ⊆ I, T.Nonempty → ¬ Good T)
    (maximal : ∀ S ⊆ Ω, I.card < S.card → ∃ T ⊆ S, T.Nonempty ∧ Good T) :
    ∃ F : V → Finset V,
      ∀ x ∈ Ω \ I, x ∈ F x ∧ F x ⊆ insert x I ∧ Good (F x) := by
  classical
  refine (Classical.skolem (p := fun x (A : Finset V) =>
    x ∈ Ω \ I → x ∈ A ∧ A ⊆ insert x I ∧ Good A)).mp ?_
  intro x
  by_cases hx : x ∈ Ω \ I
  swap
  · exact ⟨∅, fun h => (hx h).elim⟩
  obtain ⟨xΩ, xi⟩ := mem_sdiff.mp hx
  obtain ⟨A, ain, ne, good⟩ := maximal (insert x I) (insert_subset_iff.mpr ⟨xΩ,sub⟩)
    (by rw [card_insert_of_notMem xi]; omega)
  refine ⟨A, fun _ => ⟨?_, ain, good⟩⟩
  by_contra xa
  apply free A _ ne good
  intro y hy
  exact (mem_insert.mp (ain hy)).resolve_left (fun eq => xa (eq ▸ hy))

variable {r n a b q h A B : ℕ}

/-- The intermediate terms are bounded by one of the endpoints according
to which of D² or nA is larger. -/
theorem interpolate (ab : a < b) (br : b < r) (gap : b-a ≤ a+1)
    (ah : a < h) (size : h+q = b) :
    n^(r-h) * (A*B)^(h-(q+1)) * A^(q+1) ≤ target r n a b A B := by
  unfold target
  dsimp only
  rw [min_eq_right gap]
  rcases le_total ((A*B)^2) (n*A) with small | large
  · refine le_trans ?_ (le_max_right _ _)
    let u := h-(a+1)
    let v := a+1-(b-a)
    have ueq : r-h+u = r-a-1 := by unfold u; omega
    have veq : h-(q+1) = v+2*u := by unfold u v; omega
    have geq : q+1+u = b-a := by unfold u; omega
    calc
      _ = n^(r-h) * (A*B)^v * A^(q+1) * ((A*B)^2)^u := by
        rw [veq, pow_add, pow_mul]
        ring
      _ ≤ n^(r-h) * (A*B)^v * A^(q+1) * (n*A)^u :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small u)
      _ = n^(r-h+u) * (A*B)^v * A^(q+1+u) := by
        rw [mul_pow n A, pow_add n (r-h) u, pow_add A (q+1) u]
        ring
      _ = _ := by rw [ueq, geq]
  refine le_trans ?_ (le_max_left _ _)
  calc
    _ = n^(r-b-1) * (A*B)^(h-(q+1)) * (n*A)^(q+1) := by
      rw [show r-h = r-b-1+(q+1) by omega, pow_add, mul_pow n A]
      ring
    _ ≤ n^(r-b-1) * (A*B)^(h-(q+1)) * ((A*B)^2)^(q+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left large _)
    _ = _ := by
      rw [Nat.mul_assoc, ← pow_mul, ← pow_add, show h-(q+1)+2*(q+1) = b+1 by omega]

theorem largest_free (R : Finset (Fin r → Fin n)) (D : ℕ) :
    ∃ I : Finset (Fin r), (∀ T ⊆ I, T.Nonempty → ¬ safe R D T) ∧
      ∀ S : Finset (Fin r), I.card < S.card → ∃ T ⊆ S, T.Nonempty ∧ safe R D T := by
  classical
  let free := fun I : Finset (Fin r) => ¬ ∃ T ⊆ I, T.Nonempty ∧ safe R D T
  obtain ⟨I, hi, best⟩ := exists_max_image (univ.filter free) card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [free]⟩⟩
  refine ⟨I, fun T sub ne good => (mem_filter.mp hi).2 ⟨T,sub,ne,good⟩, ?_⟩
  intro S big
  by_contra miss
  exact big.not_ge (best S (mem_filter.mpr ⟨mem_univ _,miss⟩))

end Stars.Extras
