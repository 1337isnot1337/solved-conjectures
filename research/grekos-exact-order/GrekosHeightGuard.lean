import GrekosHeightPerturb

/-!
# Discrepancies at a simultaneous nonfree upper digit

The two lower bounds treat a used displaced row and the all-nominal case.
The final estimate applies either bound with the carry supplied by the
preceding digits.
-/

namespace GrekosHeight
open Finset

variable {ρ : Type*} [Fintype ρ] {m p C : ℕ} {s : Scale m C}

/-- Multiplicities allow repeated positions of a displaced row. -/
def weighted (f : ρ → Fin m → ℕ) (a : ρ → Fin m → ℤ) : ℤ :=
  ∑ r, ∑ i, (f r i : ℤ) * a r i

private theorem weighted_le (f : ρ → Fin m → ℕ) (a : ρ → Fin m → ℤ) (A : ℤ)
    (bound : ∀ r i, |a r i| ≤ A) :
    |weighted f a| ≤ ↑(∑ r, ∑ i, f r i) * A := by
  unfold weighted
  simp only [Nat.cast_sum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (bound r i) (Int.natCast_nonneg _)

/-- After multiplication by D, the total perturbation has magnitude
strictly below D/(2m). -/
theorem perturb_small (f : ρ → Fin m → ℕ) (size : ∑ r, ∑ i, f r i ≤ 2*m)
    (a : ρ → Fin m → ℤ) {A R D : ℤ} (cap : 0 ≤ A) (bound : ∀ r i, |a r i| ≤ A)
    (pos : 0 < R) (large : 100*(m : ℤ)^2*R*(1+A) < D) :
    2*m*|R * weighted f a| < D := by
  have count : (↑(∑ r, ∑ i, f r i) : ℤ) ≤ 2*m := by exact_mod_cast size
  have lim := (weighted_le f a A bound).trans (mul_le_mul_of_nonneg_right count cap)
  have step := mul_le_mul_of_nonneg_left lim
    (mul_nonneg (show (0 : ℤ) ≤ 2*m by omega) pos.le)
  have prod := mul_le_mul_of_nonneg_left (show 4*A ≤ 100*(1+A) by omega)
    (mul_nonneg (sq_nonneg (m : ℤ)) pos.le)
  rw [abs_mul,abs_of_pos pos]
  linarith only [prod,step,large]

private theorem discrepancy_dvd (D R N : ℤ) (f : ρ → Fin m → ℕ)
    (a b : ρ → Fin m → ℤ) (form : ∀ r i, D ∣ m*(a r i - R*b r i)) :
    D ∣ m*(D*N - weighted f a + R*weighted f b) := by
  have eq : m*(D*N - weighted f a + R*weighted f b) =
      D*(m*N) - ∑ r, ∑ i, (f r i : ℤ) * (m*(a r i - R*b r i)) := by
    unfold weighted
    simp only [mul_sum]
    rw [show (m : ℤ)*(D*N - ∑ r, ∑ i, (f r i : ℤ)*a r i +
        ∑ r, ∑ i, R*(f r i*b r i)) =
      D*(m*N) - ∑ r, ∑ i, (m*(f r i*a r i) - m*(R*(f r i*b r i))) by
        simp only [sum_sub_distrib, ← mul_sum]; ring]
    congr 1
    exact sum_congr rfl fun r _ => sum_congr rfl fun i _ => by ring
  rw [eq]
  exact dvd_sub (dvd_mul_right _ _) (dvd_sum fun r _ =>
    dvd_sum fun i _ => dvd_mul_of_dvd_right (form r i) _)

/-- If some displaced position occurs but no displaced row is complete,
its perturbation prevents cancellation. Here N is the target weight
minus the weights of all nominal positions. -/
theorem displaced_discrepancy {s : Scale (p+1) C} (res : Resolution s)
    (E : ρ × Fin p → ℕ) (inj : Function.Injective E)
    (f : ρ → Fin (p+1) → ℕ) (size : ∑ r, ∑ i, f r i ≤ 2*(p+1))
    (used : ∃ r i, 0 < f r i) (missing : ∀ r, ∃ i, f r i = 0)
    {A R : ℤ} (cap : 0 ≤ A) (bound : ∀ r i, |perturb E r i| ≤ A)
    (rp : 0 < R)
    (step : (↑(p+1 : ℕ) : ℤ)*R ∣ res.D)
    (large : 100*(↑(p+1 : ℕ) : ℤ)^2*R*(1+A) < res.D)
    (z : ρ → Fin (p+1) → Anchor)
    (split : ∀ r, ∃ l u e, Split res l u e (fun i => R*perturb E r i) (z r))
    (N : ℤ) :
    R ≤ |res.D*N - weighted f (fun r i => (z r i).α)| := by
  let m := (↑(p+1 : ℕ) : ℤ)
  let δ := res.D*N - weighted f (fun r i => (z r i).α)
  let w := weighted f (perturb E)
  have mp : 0 < m := by unfold m; omega
  have nz : w ≠ 0 := by
    intro eq
    obtain ⟨r,i,hi⟩ := used
    obtain ⟨j,hj⟩ := missing r
    have same := perturb_rigid E inj f size eq r
    exact (show f r i ≠ 0 by omega) ((same i).trans ((same j).symm.trans hj))
  have form : ∀ r i, res.D ∣ m*((z r i).α - R*perturb E r i) := by
    intro r i
    obtain ⟨l,u,e,parts⟩ := split r
    exact ⟨_,(parts.2.2.2.2 i).2.2.2.2⟩
  have div : res.D ∣ m*(δ + R*w) :=
    discrepancy_dvd _ _ _ f (fun r i => (z r i).α) (perturb E) form
  have unit : R ∣ δ + R*w := (mul_dvd_mul_iff_left mp.ne').mp (step.trans div)
  have coarse : R ∣ δ := (dvd_add_left (dvd_mul_right R w)).mp unit
  have small : 2*m*|R*w| < res.D := perturb_small f size _ cap bound rp large
  change R ≤ |δ|
  by_contra! lt
  rw [Int.eq_zero_of_abs_lt_dvd coarse lt,zero_add] at div
  have tiny : |m*(R*w)| < res.D := by
    rw [abs_mul,abs_of_pos mp]
    rw [mul_assoc] at small
    have := mul_nonneg mp.le (abs_nonneg (R*w))
    omega
  have := Int.eq_zero_of_abs_lt_dvd div tiny
  exact mul_ne_zero mp.ne' (mul_ne_zero rp.ne' nz) this

private theorem nominal_cap (l u : Fin m → Endpoint) (a : Fin m → ℕ)
    (choice : ∀ i, a i = (l i).weight ∨ a i = (u i).weight) :
    ∑ i, a i ≤ (aggregate l).weight + (aggregate u).weight := by
  unfold aggregate
  dsimp only
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by have := choice i; omega

/-- With no displaced position, the two nominal endpoint budgets share
the same deficit of at least 3C even if the endpoints are mixed. -/
theorem nominal_discrepancy (r : Resolution s) {x y : Tuple p} (rows : Forced m x y)
    (arity : p+1 = m) (cx : x.Bounded C) (cy : y.Bounded C)
    (l u l' u' : Fin m → Endpoint)
    (left : x.Inherits ((aggregate l).weight + (aggregate u).weight))
    (right : y.Inherits ((aggregate l').weight + (aggregate u').weight))
    (a b : Fin m → ℕ)
    (first : ∀ i, a i = (l i).weight ∨ a i = (u i).weight)
    (second : ∀ i, b i = (l' i).weight ∨ b i = (u' i).weight) :
    100*((m : ℤ)+1) < 3*C*r.D ∧
    3*C*r.D ≤ r.D*(m*(C : ℤ) - ↑(∑ i, a i) - ↑(∑ i, b i)) := by
  have le := (Nat.add_le_add (nominal_cap l u a first) (nominal_cap l' u' b second)).trans
    (joint_bound rows arity cx cy left right)
  have cap : (↑(∑ i, a i) : ℤ) + ↑(∑ i, b i) ≤ ((m : ℤ)-3)*C := by
    rw [← (show ((3 : ℕ) : ℤ) = 3 by decide), ← Nat.cast_sub s.order]
    exact_mod_cast le
  rw [sub_mul] at cap
  have dp := r.positive.2.1
  constructor
  · have := le_mul_of_one_le_right (show (0 : ℤ) ≤ 3*C by omega) (show 1 ≤ r.D by omega)
    have := s.cap
    have := s.order
    omega
  rw [mul_comm r.D]
  exact mul_le_mul_of_nonneg_right (by omega) dp.le

/-- At a nonfree digit let a i be the scaled weight in position i.
A discrepancy exceeding the carry bound cannot vanish modulo the radix. -/
theorem guard_digit (r : Resolution s) (B c : ℤ) (a : Fin (2*m) → ℤ)
    (cap : ∀ i, |a i| ≤ ((C : ℤ)+2)*r.D)
    (radix : 2*(r.D*(2*m*((C : ℤ)+2)+m*C)) < B)
    (carry : |c| ≤ 100*((m : ℤ)+1))
    (lower : 100*((m : ℤ)+1) < |r.D*(m*(C : ℤ)) - ∑ i, a i|) :
    |r.D*(m*(C : ℤ)) - ∑ i, a i| ≤ r.D*(2*m*((C : ℤ)+2)+m*C) ∧
    ¬ B ∣ r.D*(m*(C : ℤ)) - ∑ i, a i + c := by
  let δ := r.D*(m*(C : ℤ)) - ∑ i, a i
  have total := (abs_sum_le_sum_abs a univ).trans (sum_le_sum fun i _ => cap i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    show ((2 : ℕ) : ℤ) = 2 by decide] at total
  have size : |δ| ≤ r.D*(2*m*((C : ℤ)+2)+m*C) := by
    have pos := mul_nonneg r.positive.2.1.le
      (mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg C))
    have step := abs_sub (r.D*(m*(C : ℤ))) (∑ i, a i)
    rw [abs_of_nonneg pos] at step
    unfold δ
    linarith only [total,step]
  refine ⟨size, ?_⟩
  change 100*((m : ℤ)+1) < |δ| at lower
  intro div
  have small : |δ+c| < B := (abs_add_le _ _).trans_lt (by omega)
  have eq := Int.eq_zero_of_abs_lt_dvd div small
  change δ+c = 0 at eq
  rw [show δ = -c by omega, abs_neg] at lower
  omega

end GrekosHeight
