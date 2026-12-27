import GPGeoOrder

/-! # Ordering the neighbourhood of e and its complement -/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V}
    {W K : Finset V} {e u z : V}

/-- Refine each side by the neighbours of z, then by those of v. The
distinguished vertex z itself goes first among the non-neighbours of e. -/
theorem geo_final_order (g : GeoCut U W K e u)
    (miss : Bip.Missing U (anchoredCap U e (insert e W) + K.card))
    (h : GeoHigh U W K e u D) (out : ∀ x ∈ W, U e x → D e x)
    (v : V) (zw : z ∈ W) (ez : ¬ U e z) :
    ∃ E S, GeoHigh U W K e u E ∧ (∀ x ∈ W, U e x → E e x) ∧ General E S ∧
      anchoredCap U e (insert e W) + K.card < S.card ∧
      (∀ r ∈ S ∩ W, ¬ U e r → ∀ n ∈ W, U e n → ¬ E r n) ∧
      (∀ r ∈ S ∩ W, r ≠ z → ¬ U e r → ¬ E r z) ∧
      (∀ x ∈ S ∩ W, ∀ y ∈ S ∩ W, x ≠ z → y ≠ z →
        (U e x ↔ U e y) → E x y → U z y → U z x) ∧
      (∀ x ∈ S ∩ W, ∀ y ∈ S ∩ W, x ≠ z → y ≠ z →
        (U e x ↔ U e y) → (U z x ↔ U z y) → E x y → U v y → U v x) := by
  classical
  let k (x : V) := if x = z then 4 else
    (if U e x then 0 else 5) + (if U z x then 0 else 2) + (if U v x then 0 else 1)
  obtain ⟨r, inj, mono⟩ := refine_blocks k
  obtain ⟨E, S, he, send, gen, big, fwd⟩ :=
    geo_order g miss h out r (fun _ _ _ _ eq => inj eq)
  have step (x) (hx : x ∈ S ∩ W) (y) (hy : y ∈ W) (edge : E x y) : k x ≤ k y :=
    le_of_not_gt (fun lt => (fwd x hx y hy edge).asymm (mono _ _ lt))
  refine ⟨E, S, he, send, gen, big, ?_, ?_, ?_, ?_⟩
  · intro a ha ea b hb eb ab
    have bz : b ≠ z := fun eq => ez (eq ▸ eb)
    have bad := step a ha b hb ab
    simp only [k, ea, eb, bz, ite_false, ite_true] at bad
    split_ifs at bad <;> omega
  · intro a ha az ea az'
    have bad := step a ha z zw az'
    simp only [k, ea, az, ite_false, ite_true] at bad
    omega
  · intro x hx y hy xz yz adj xy zy
    by_contra zx
    have bad := step x hx y (inter_subset_right hy) xy
    simp only [k, xz, yz, adj, zx, zy, ite_false, ite_true] at bad
    split_ifs at bad <;> omega
  · intro x hx y hy xz yz ne nz xy vy
    by_contra vx
    have bad := step x hx y (inter_subset_right hy) xy
    simp only [k, xz, yz, ne, nz, vx, vy, ite_false, ite_true] at bad
    omega

end GPInterval.Rank.Pair
