import Omissions

/-!
# Sharp degree and order threshold for packing directed two-cycles

The endpoint criterion is the written result of #2112. We use the matching
barrier, the arc count and the digon model of Farzan Ahmed Hossain (#2693).
For sharpness we assign omissions by Hall's theorem.
-/

namespace BermondThomassenDigons
open Finset

/-- The excess in the arc count is a convex quadratic in the barrier size.
A nonnegative value forces at least one nonnegative endpoint. -/
theorem endpoints {n k p d m s B : ℕ} (hp : p + 1 = 2 * k) (hn : 2 * k ≤ n)
    (hm : m + s = n) (hb : B + 2 * s + 1 ≤ p)
    (arcs : 2 * (m * (d - s)) ≤ m * m - m + B * (B + 1)) :
    2 * n * d + n + p ≤ n * n + p * p ∨ 2 * d + 2 ≤ n + k := by
  have mm := Nat.le_mul_self m
  have h : 2 * (m * d) + m ≤ m * m + B * (B + 1) + 2 * (m * s) := by
    have h1 := Nat.mul_le_mul_left m (show d ≤ d - s + s by omega)
    rw [Nat.mul_add] at h1
    omega
  have hbs : B * (B + 1) + 4 * p * s + p ≤ p * p + 4 * s * s + 2 * s := by
    have l : B * (B + 1) ≤ (p - (2*s + 1)) * (p - 2*s) :=
      Nat.mul_le_mul (by omega) (by omega)
    have b1 : p = (p - (2*s + 1)) + (2*s+1) := by omega
    have b2 : p - 2*s = (p - (2*s+1)) + 1 := by omega
    rw [b2] at l
    rw [b1]
    nlinarith only [l]
  have fx : 2 * n * d + n + p + 4 * p * s ≤ n * n + p * p + s * (3 + 2*d + 3*s) := by
    rw [← hm]
    nlinarith only [h,hbs]
  by_cases c : 3 + 2*d + 3*s ≤ 4*p
  · left
    nlinarith only [fx,Nat.mul_le_mul_left s c]
  right
  let j := k - 1
  have sk : s ≤ j := by dsimp [j]; omega
  have pk : p = 2*j + 1 := by dsimp [j]; omega
  have fj : 2 * n * d + n + p + 4 * p * j ≤ n * n + p * p + j * (3 + 2*d + 3*j) := by
    have step := Nat.mul_le_mul_left (j - s) (le_of_not_ge c)
    have z : j - s + s = j := by omega
    have w : 4 * p * (j - s) ≤ (3 + 2*d + 3*s) * (j - s) := by nlinarith only [step]
    rw [← z]
    nlinarith only [fx,w,Nat.zero_le (s * (j - s)),Nat.zero_le ((j - s) * (j - s))]
  rw [pk] at fj
  by_contra ne
  have l : n + j ≤ 2 * d := by dsimp [j]; omega
  have hnj : j < n := by omega
  have eq : n - j + j = n := by omega
  rw [← eq] at fj
  have step : (n-j) * (n-j+j+j) ≤ (n-j) * (2*d) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith only [fj,step,show 0 < n - j by omega]

/-- A strict deficit at both endpoints forces k digons. -/
theorem degree_order_packing {V : Type*} [Fintype V]
    (adj : V → V → Prop) [DecidableRel adj] (hirr : ∀ v, ¬ adj v v)
    {k n p d : ℕ} (hp : p + 1 = 2*k) (hn : 2*k ≤ n) (hd : d < n)
    (hc : Fintype.card V = n) (deg : ∀ v, d ≤ outDeg adj v)
    (l : n*n + p*p < 2*n*d + n + p) (r : n + k < 2*d + 2) :
    HasDisjointDigons adj k := by
  classical
  by_contra no
  have nom : ¬ ∃ a b : Fin k → V, Function.Injective (Sum.elim a b) ∧
      ∀ i, (digonGraph adj).Adj (a i) (b i) := by
    rintro ⟨a,b,h,t⟩
    exact no ⟨a,b,h,fun i => ⟨(t i).2.1,(t i).2.2⟩⟩
  obtain ⟨S,κ,_,c,he,hq⟩ := exists_barrier (digonGraph adj) k (n - 2*k) (by omega) nom
  obtain ⟨hm,arcs⟩ := barrier_count adj hirr d (n-d) deg (by omega) S c
    (fun x y u v a b => he x y u v ⟨fun e => hirr x (e ▸ a),a,b⟩)
  have m : Sᶜ.card + S.card = n := by omega
  have bound := card_image_le (s := Sᶜ) (f := c)
  have e := endpoints (B := Sᶜ.card - (Sᶜ.image c).card) (d := d) hp hn m (by omega)
    (arcs.trans (Nat.add_le_add_left (card_same_le Sᶜ c) _))
  exact e.elim l.not_ge r.not_ge

end BermondThomassenDigons
