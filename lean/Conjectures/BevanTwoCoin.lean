import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The asymptotic minimum cost of a two-coin system

David Bevan's OEIS entry A165885, created September 29, 2009.
Source: https://oeis.org/A165885

The source permits repetition of a denomination and permits one-coin payments.
The main theorem is BevanTwoCoin.bevan_two_coin_asymptotic at the end of the file.
Its definition of cost minimizes over all finite sets of positive denominations.

Contributed by NHLOCAL (https://github.com/NHLOCAL), with proof discovery and
the original Lean 4.19.0 formalization generated with OpenAI ChatGPT (GPT-6.2):
https://github.com/1337isnot1337/solved-conjectures/issues/992
(original source SHA-256 32940788408d89c108b3fdf22950fdb9638d311e135afa0fc07c736afe424984).

Port to the repository's Lean 4.35.0 toolchain: the namespaces `Coin` and
`CoinLimit` were renamed `BevanTwoCoin` and `BevanTwoCoinLimit`,
`Finset.not_mem_erase` became `Finset.notMem_erase`, three tactic steps that
newer `norm_num`/`field_simp` already close were removed, and the final
`#print axioms` line moved to `ProofAudit.lean`. Definitions, statements and
proofs are otherwise unchanged.
-/

namespace BevanTwoCoin

open Finset
open scoped BigOperators

/-- Every amount from 0 through n is payable using zero, one, or two coins.
The same positive denomination may be used twice. -/
def Covers (n : ℕ) (A : Finset ℕ) : Prop :=
  ∀ j, j ≤ n → ∃ a ∈ insert 0 A, ∃ b ∈ insert 0 A, a + b = j

def small (A : Finset ℕ) (T : ℕ) : Finset ℕ := (insert 0 A).filter (· ≤ T)
def large (A : Finset ℕ) (T : ℕ) : Finset ℕ := (insert 0 A).filter (T < ·)
def totalValue (A : Finset ℕ) : ℕ := ∑ x ∈ A, x

/-- Sum the weight of the second coin over the ordered representations of j. -/
private def charge (U V : Finset ℕ) (w : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ a ∈ U, ∑ b ∈ V, if a+b = j then w b else 0

private lemma represented_charge {U V : Finset ℕ} (w : ℕ → ℕ)
    {a b : ℕ} (ha : a ∈ U) (hb : b ∈ V) :
    w b ≤ charge U V w (a+b) := by
  have inner : w b ≤ ∑ y ∈ V, if a+y = a+b then w y else 0 := by
    simpa using (Finset.single_le_sum (f := fun y => if a+y = a+b then w y else 0)
      (fun _ _ => Nat.zero_le _) hb)
  exact le_trans inner (Finset.single_le_sum
    (f := fun x => ∑ y ∈ V, if x+y = a+b then w y else 0) (fun _ _ => Nat.zero_le _) ha)

private lemma total_charge (J U V : Finset ℕ) (w : ℕ → ℕ) :
    (∑ j ∈ J, charge U V w j) ≤ U.card * ∑ b ∈ V, w b := by
  unfold charge
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _a ∈ U, ∑ b ∈ V, w b := by
      apply Finset.sum_le_sum
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro b _
      simp only [Finset.sum_ite_eq]
      split <;> omega
    _ = _ := by simp

private lemma point_bound {n T : ℕ} {A : Finset ℕ} (hA : Covers n A) (j : ℕ)
    (hj : j ≤ n) :
    j ≤ 2*T + charge (small A T) (large A T) id j +
              charge (large A T) (large A T) (fun _ => n) j := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hA j hj
  by_cases ax : a ≤ T <;> by_cases bx : b ≤ T
  · omega
  · have h := represented_charge id
      (show a ∈ small A T from Finset.mem_filter.mpr ⟨ha,ax⟩)
      (show b ∈ large A T from Finset.mem_filter.mpr ⟨hb,by omega⟩)
    simp only [id_eq] at h
    omega
  · have h := represented_charge id
      (show b ∈ small A T from Finset.mem_filter.mpr ⟨hb,bx⟩)
      (show a ∈ large A T from Finset.mem_filter.mpr ⟨ha,by omega⟩)
    rw [Nat.add_comm b a] at h
    simp only [id_eq] at h
    omega
  · have h := represented_charge (fun _ => n)
      (show a ∈ large A T from Finset.mem_filter.mpr ⟨ha,by omega⟩)
      (show b ∈ large A T from Finset.mem_filter.mpr ⟨hb,by omega⟩)
    change n ≤ _ at h
    omega

theorem moment_bound (n T : ℕ) (A : Finset ℕ) (hA : Covers n A) :
    n*(n+1) ≤ 2*n*(2*T+(large A T).card^2) +
                 2*(small A T).card*totalValue (large A T) := by
  let J := (Finset.range (n+1)).erase 0
  have hJ : J.card = n := by simp [J]
  have hjSum : (∑ j ∈ J, j)*2 = n*(n+1) := by
    have hh := Finset.sum_range_id_mul_two (n+1)
    have he : (∑ j ∈ J, j) = ∑ j ∈ Finset.range (n+1), j := by
      have h0 : 0 ∈ Finset.range (n+1) := by simp
      simpa [J] using (Finset.sum_erase_add (f := fun j : ℕ => j) _ h0)
    rw [he]
    simpa [Nat.mul_comm] using hh
  have h := Finset.sum_le_sum (s := J) (fun j hj =>
    point_bound (T := T) hA j
      (by have := Finset.mem_range.mp (Finset.mem_of_mem_erase hj); omega))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  simp only [Finset.sum_const, Nat.nsmul_eq_mul, hJ] at h
  have hm := total_charge J (small A T) (large A T) id
  have hl := total_charge J (large A T) (large A T) (fun _ => n)
  simp only [Finset.sum_const, Nat.nsmul_eq_mul] at hl
  change (∑ j ∈ J, charge (small A T) (large A T) id j) ≤
    (small A T).card * totalValue (large A T) at hm
  rw [← hjSum]
  nlinarith

private theorem distinct_sum_bound (s : Finset ℕ) :
    s.card*(s.card-1) ≤ 2*totalValue s := by
  let R := Finset.range s.card
  have ceq : (R \ s).card = (s \ R).card := by
    exact Finset.card_sdiff_comm (by simp [R])
  have low : totalValue (R \ s) ≤ (R \ s).card * s.card := by
    calc
      _ ≤ ∑ _x ∈ R \ s, s.card := by
        apply Finset.sum_le_sum
        intro x hx
        exact Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1)
      _ = _ := by simp
  have high : (s \ R).card * s.card ≤ totalValue (s \ R) := by
    calc
      _ = ∑ _x ∈ s \ R, s.card := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        have hn := (Finset.mem_sdiff.mp hx).2
        simp only [R, Finset.mem_range, not_lt] at hn
        exact hn
  rw [ceq] at low
  have h1 : totalValue (R \ s) + totalValue (R ∩ s) = totalValue R := by
    unfold totalValue
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter R s), Finset.sdiff_union_inter]
  have h2 : totalValue (s \ R) + totalValue (R ∩ s) = totalValue s := by
    unfold totalValue
    rw [Finset.inter_comm R s, ← Finset.sum_union (Finset.disjoint_sdiff_inter s R),
      Finset.sdiff_union_inter]
  have hr := Finset.sum_range_id_mul_two s.card
  change totalValue R * 2 = s.card*(s.card-1) at hr
  omega

theorem coin_estimates (n T : ℕ) (A : Finset ℕ) (h0 : 0 ∉ A) (hA : Covers n A) :
    n*(n+1) ≤ 2*n*(2*T+(large A T).card^2) + 2*(small A T).card*totalValue (large A T) ∧
    (small A T).card*((small A T).card-1)+2*totalValue (large A T) ≤ 2*totalValue A ∧
    T*(large A T).card ≤ totalValue A ∧ totalValue (large A T) ≤ totalValue A := by
  have hp : totalValue (small A T) + totalValue (large A T) = totalValue A := by
    have h := Finset.sum_filter_add_sum_filter_not (insert 0 A) (fun x => x ≤ T) (fun x => x)
    simpa [totalValue, small, large, not_le, h0] using h
  have hl : T*(large A T).card ≤ totalValue (large A T) := by
    calc
      _ = ∑ _x ∈ large A T, T := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        exact Nat.le_of_lt (Finset.mem_filter.mp hx).2
  have hs := distinct_sum_bound (small A T)
  exact ⟨moment_bound n T A hA, by omega, by omega, by omega⟩

end BevanTwoCoin

/-! The minimum over positive coin denominations, and a grid construction. -/

namespace BevanTwoCoin

private def Attained (n k : ℕ) : Prop :=
  ∃ A : Finset ℕ, 0 ∉ A ∧ Covers n A ∧ A.sum id = k

private theorem exists_attained (n : ℕ) : ∃ k, Attained n k := by
  let B := Finset.range (n + 1)
  have h0 : 0 ∈ B := by simp [B]
  refine ⟨_, B.erase 0, Finset.notMem_erase _ _, ?_, rfl⟩
  intro j hj
  rw [Finset.insert_erase h0]
  exact ⟨j, Finset.mem_range.mpr (by omega), 0, h0, Nat.add_zero j⟩

/-- Minimum sum of a set of positive integer denominations covering 0 through n. -/
noncomputable def cost (n : ℕ) : ℕ := by
  classical exact Nat.find (exists_attained n)

theorem optimal (n : ℕ) :
    ∃ A : Finset ℕ, 0 ∉ A ∧ Covers n A ∧ A.sum id = cost n := by
  classical exact Nat.find_spec (exists_attained n)

theorem cost_le_of_covers {n : ℕ} {A : Finset ℕ}
    (h0 : 0 ∉ A) (h : Covers n A) : cost n ≤ A.sum id := by
  classical exact Nat.find_min' (exists_attained n) ⟨A, h0, h, rfl⟩

theorem cost_mono : Monotone cost := by
  intro n k hnk
  obtain ⟨A, h0, hc, hA⟩ := optimal k
  rw [← hA]
  exact cost_le_of_covers h0 (fun j hj => hc j (hj.trans hnk))

/-- Small denominations 0,...,r-1 and multiples 0,r,...,s*r cover 0,...,r*s. -/
private def grid (r s : ℕ) : Finset ℕ :=
  Finset.range r ∪ (Finset.range (s+1)).image (fun j => r * j)

private theorem zero_mem_grid {r : ℕ} (hr : 0 < r) (s : ℕ) : 0 ∈ grid r s :=
  Finset.mem_union_left _ (Finset.mem_range.mpr hr)

private theorem grid_covers {r : ℕ} (hr : 0 < r) (s : ℕ) :
    Covers (r*s) ((grid r s).erase 0) := by
  intro j hj
  rw [Finset.insert_erase (zero_mem_grid hr s)]
  refine ⟨j%r, Finset.mem_union_left _ (Finset.mem_range.mpr (Nat.mod_lt j hr)),
          r*(j/r), Finset.mem_union_right _ ?_, Nat.mod_add_div _ _⟩
  apply Finset.mem_image_of_mem
  exact Finset.mem_range.mpr (by have := Nat.div_le_of_le_mul hj; omega)

/-- Twice the grid's cost is bounded without using truncated division. -/
private theorem grid_sum (r s : ℕ) :
    ((grid r s).erase 0).sum id * 2 ≤ r*r + r*((s+1)*s) := by
  let B := (Finset.range (s+1)).image (fun j => r*j)
  have himage : B.sum id ≤ r * (Finset.range (s+1)).sum id := by
    rw [Finset.mul_sum]
    apply Finset.sum_image_le_of_nonneg
    intros; exact Nat.zero_le _
  have hboth := Finset.sum_union_inter (s₁ := Finset.range r) (s₂ := B) (f := id)
  change (Finset.range r ∪ B).sum id + (Finset.range r ∩ B).sum id =
      (Finset.range r).sum id + B.sum id at hboth
  have hsum : (grid r s).sum id ≤ (Finset.range r).sum id + r * (Finset.range (s+1)).sum id := by
    unfold grid
    change (Finset.range r ∪ B).sum id ≤ _
    omega
  have hlo : (Finset.range r).sum id * 2 ≤ r*r := by
    exact (Finset.sum_range_id_mul_two r).le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hhi : (Finset.range (s+1)).sum id * 2 = (s+1)*s := by
    simpa using Finset.sum_range_id_mul_two (s+1)
  rw [Finset.sum_erase _ (rfl : id 0 = 0)]
  calc
    _ ≤ ((Finset.range r).sum id + r * (Finset.range (s+1)).sum id) * 2 :=
        Nat.mul_le_mul_right 2 hsum
    _ = (Finset.range r).sum id * 2 + r * ((Finset.range (s+1)).sum id * 2) := by ring
    _ ≤ r*r + r*((s+1)*s) := by rw [hhi]; omega

/-- Upper estimate on the grid of arguments used to squeeze the asymptotic. -/
theorem upper_grid (m : ℕ) (hm : 1 ≤ m) :
    cost (4*m^9) ≤ 6*m^12 + 3*m^9 := by
  let r := 2*m^6
  let s := 2*m^3
  have hr : 0 < r := by dsimp [r]; positivity
  have harg : 4*m^9 = r*s := by dsimp [r,s]; ring
  have h := grid_sum r s
  have heval : r*r + r*((s+1)*s) = 12*m^12 + 4*m^9 := by dsimp [r,s]; ring
  rw [heval] at h
  rw [harg]
  exact (cost_le_of_covers (Finset.notMem_erase _ _) (grid_covers hr s)).trans (by omega)

end BevanTwoCoin

namespace BevanTwoCoin

/-- Combining the weighted covering inequality and the cost of the small
denominations at n = 4m⁹. Here K and L are the sizes of the small and large
classes, H is the sum of the large denominations, and S is the total cost. -/
private theorem lower_algebra (m K L H S : ℤ)
    (hm : 1000 ≤ m) (hk : 0 ≤ K) (hl : 0 ≤ L) (hh : 0 ≤ H)
    (hcount : (4*m^9)*(4*m^9+1) ≤ 2*(4*m^9)*(3*m^8+L^2)+2*K*H)
    (hsmall : K^2+2*H ≤ 2*S+K) (hlarge : m^8*L ≤ S) (hsum : H ≤ S) :
    6*m^12 ≤ S + 1000*m^11 := by
  by_contra! hbad
  have hm1 : 1 ≤ m := by omega
  have m8 : 0 < m^8 := by positivity
  have m17 : 0 < m^17 := by positivity
  have s_bound : S < 6*m^12 := by linarith [show 0 ≤ m^11 by positivity]
  have l_bound : L ≤ 6*m^4 := by
    apply le_of_mul_le_mul_left (a := m^8) _ m8
    calc
      m^8 * L ≤ S := hlarge
      _ ≤ 6*m^12 := s_bound.le
      _ = m^8*(6*m^4) := by ring
  have sq_bound : L^2 ≤ 36*m^8 := by
    calc
      L^2 ≤ (6*m^4)^2 := by exact pow_le_pow_left₀ hl l_bound _
      _ = 36*m^8 := by ring
  have weighted : 16*m^18 ≤ 312*m^17 + 2*K*H := by
    nlinarith only [hcount, mul_nonneg (show 0 ≤ 8*m^9 by positivity)
      (sub_nonneg.mpr sq_bound), show 0 ≤ 4*m^9 by positivity]
  have k_bound : m^6 ≤ K := by
    by_contra hnot
    have hkl : K < m^6 := lt_of_not_ge hnot
    have kh : K*H ≤ m^6*(6*m^12) :=
      mul_le_mul hkl.le (hsum.trans s_bound.le) hh (by positivity)
    have err := mul_nonneg (show 0 ≤ m-1000 by omega) m17.le
    nlinarith only [weighted, kh, err, m17]
  have cube : 12*m^12*K ≤ K^3+16*m^18 := by
    have h := mul_nonneg (sq_nonneg (K-2*m^6)) (show 0 ≤ K+4*m^6 by positivity)
    nlinarith only [h]
  have m12le : m^12 ≤ m^17 := by
    exact pow_le_pow_right₀ hm1 (by decide)
  have err : m^17 ≤ K*m^11 := by
    calc
      m^17 = m^6*m^11 := by ring
      _ ≤ K*m^11 := mul_le_mul_of_nonneg_right k_bound (by positivity)
  have kk : K ≤ K*m^11 := by
    have h11 : (1 : ℤ) ≤ m^11 := one_le_pow₀ hm1
    simpa using mul_le_mul_of_nonneg_left h11 hk
  have kpositive : 0 < K := lt_of_lt_of_le (by positivity : 0 < m^6) k_bound
  have tri := mul_le_mul_of_nonneg_right hsmall hk
  have hb := mul_lt_mul_of_pos_right hbad kpositive
  nlinarith only [weighted, cube, tri, hb, hsmall, hh, s_bound, m12le, err, kk,
    show 0 ≤ K*m^11 by positivity]

theorem lower_grid_numeric (m K L H S : ℕ) (hm : 1000 ≤ m)
    (hcount : (4*m^9)*(4*m^9+1) ≤ 2*(4*m^9)*(3*m^8+L^2)+2*K*H)
    (hsmall : K*(K-1)+2*H ≤ 2*S) (hlarge : m^8*L ≤ S) (hsum : H ≤ S) :
    6*m^12 ≤ S+1000*m^11 := by
  have htri : K^2+2*H ≤ 2*S+K := by
    cases K with
    | zero => simpa using hsmall
    | succ k =>
      simp only [Nat.add_one_sub_one] at hsmall
      nlinarith only [hsmall]
  exact_mod_cast lower_algebra (m : ℤ) K L H S (by exact_mod_cast hm)
    (by positivity) (by positivity) (by positivity) (by exact_mod_cast hcount)
    (by exact_mod_cast htri) (by exact_mod_cast hlarge) (by exact_mod_cast hsum)

end BevanTwoCoin

open Filter
open scoped Topology

namespace BevanTwoCoinLimit

/-- The real parameter with 4 * u^9 = n. -/
private noncomputable def scale (n : ℕ) : ℝ := ((n : ℝ)/4) ^ (1/9 : ℝ)

private lemma scale_nonneg (n : ℕ) : 0 ≤ scale n :=
  Real.rpow_nonneg (by positivity) _

private lemma scale_ninth (n : ℕ) : (scale n)^9 = (n : ℝ)/4 := by
  unfold scale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

private lemma block_lower (n : ℕ) : 4 * ⌊scale n⌋₊^9 ≤ n := by
  have hf := Nat.floor_le (scale_nonneg n)
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ (⌊scale n⌋₊ : ℝ)) hf 9
  rw [scale_ninth] at h
  exact_mod_cast (show (4 : ℝ) * (⌊scale n⌋₊ : ℝ)^9 ≤ n by linarith)

private lemma block_upper (n : ℕ) : n ≤ 4 * (⌊scale n⌋₊+1)^9 := by
  have hf := (Nat.lt_floor_add_one (scale n)).le
  have h := pow_le_pow_left₀ (scale_nonneg n) hf 9
  rw [scale_ninth] at h
  exact_mod_cast (show (n : ℝ) ≤ 4 * ((⌊scale n⌋₊ : ℝ)+1)^9 by linarith)

private lemma normalization (n : ℕ) :
    (n : ℝ)^(4/3 : ℝ) = (4 : ℝ)^(4/3 : ℝ)*(scale n)^12 := by
  have hn : (n:ℝ) = 4*(scale n)^9 := by rw [scale_ninth]; ring
  calc
    (n : ℝ)^(4/3 : ℝ) = (4*(scale n)^9)^(4/3 : ℝ) := congrArg (fun x : ℝ => x ^ (4/3:ℝ)) hn
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (pow_nonneg (scale_nonneg n) 9),
        ← Real.rpow_natCast_mul (scale_nonneg n)]
      norm_num

private lemma constant_simplify : (6 : ℝ)/4^(4/3:ℝ) = (3/4:ℝ)*2^(1/3:ℝ) := by
  apply (div_eq_iff (Real.rpow_pos_of_pos (by norm_num) _).ne').2
  calc
    (6 : ℝ) = (3/4:ℝ)*2^((1/3:ℝ)+2*(4/3:ℝ)) := by norm_num
    _ = _ := by
      rw [Real.rpow_add (by norm_num : (0:ℝ)<2),
        Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      norm_num [mul_assoc]

/-- Interpolation of estimates at the blocks 4 m^9. All occurrences of
fractional powers are real powers. -/
theorem asymptotic_from_blocks (f : ℕ → ℕ) (hmono : Monotone f)
    (hup : ∀ m : ℕ, 1 ≤ m → f (4*m^9) ≤ 6*m^12 + 3*m^9)
    (hlo : ∀ m : ℕ, 1000 ≤ m → 6*m^12 ≤ f (4*m^9) + 1000*m^11) :
    Tendsto (fun n : ℕ => (f n : ℝ)/(n:ℝ)^(4/3:ℝ)) atTop
      (𝓝 ((3/4:ℝ)*2^(1/3:ℝ))) := by
  have hscale : Tendsto scale atTop atTop := by
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/9)).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ)<4))
  let a (n : ℕ) : ℝ := (⌊scale n⌋₊:ℝ)/scale n
  let b (n : ℕ) : ℝ := ((⌊scale n⌋₊:ℝ)+1)/scale n
  let e (n : ℕ) : ℝ := (scale n)⁻¹
  have ha : Tendsto a atTop (𝓝 1) := tendsto_nat_floor_div_atTop.comp hscale
  have he : Tendsto e atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hscale
  have hb : Tendsto b atTop (𝓝 1) := by
    simpa [a,b,e,add_div,one_div] using ha.add he
  have hL : Tendsto (fun n => 6*(a n)^12 - 1000*(a n)^11*e n) atTop (𝓝 6) := by
    simpa using ((ha.pow 12).const_mul 6).sub (((ha.pow 11).const_mul 1000).mul he)
  have hU : Tendsto (fun n => 6*(b n)^12 + 3*(b n)^9*(e n)^3) atTop (𝓝 6) := by
    simpa using ((hb.pow 12).const_mul 6).add (((hb.pow 9).const_mul 3).mul (he.pow 3))
  have hlarge : ∀ᶠ n : ℕ in atTop, 1000 ≤ ⌊scale n⌋₊ :=
    (tendsto_nat_floor_atTop.comp hscale).eventually (eventually_ge_atTop 1000)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < scale n :=
    hscale.eventually (eventually_gt_atTop 0)
  have hmid : Tendsto (fun n => (f n : ℝ)/(scale n)^12) atTop (𝓝 6) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
    · filter_upwards [hlarge,hpos] with n hn hs
      let m := ⌊scale n⌋₊
      have hh : 6*m^12 ≤ f n + 1000*m^11 :=
        (hlo m hn).trans (Nat.add_le_add_right (hmono (block_lower n)) _)
      have hr : 6*(m:ℝ)^12 ≤ (f n:ℝ) + 1000*(m:ℝ)^11 := by exact_mod_cast hh
      change 6*((m:ℝ)/scale n)^12 - 1000*((m:ℝ)/scale n)^11*(scale n)⁻¹ ≤ _
      calc
        _ = (6*(m:ℝ)^12 - 1000*(m:ℝ)^11) / (scale n)^12 := by field_simp
        _ ≤ _ := (div_le_div_iff_of_pos_right (pow_pos hs 12)).2 (by linarith)
    · filter_upwards [hpos] with n hs
      let m := ⌊scale n⌋₊+1
      have hh : f n ≤ 6*m^12 + 3*m^9 := (hmono (block_upper n)).trans (hup m (by dsimp [m]; omega))
      have hr : (f n:ℝ) ≤ 6*(m:ℝ)^12 + 3*(m:ℝ)^9 := by exact_mod_cast hh
      have hm : (m : ℝ) = (⌊scale n⌋₊:ℝ)+1 := by simp [m]
      change _ ≤ 6*(((⌊scale n⌋₊:ℝ)+1)/scale n)^12 + 3*(((⌊scale n⌋₊:ℝ)+1)/scale n)^9*((scale n)⁻¹)^3
      rw [← hm]
      calc
        _ ≤ (6*(m:ℝ)^12 + 3*(m:ℝ)^9)/(scale n)^12 := (div_le_div_iff_of_pos_right (pow_pos hs 12)).2 hr
        _ = _ := by field_simp
  rw [← constant_simplify]
  apply (hmid.div_const ((4 : ℝ)^(4/3:ℝ))).congr
  intro n
  rw [normalization, div_div, mul_comm]
end BevanTwoCoinLimit

namespace BevanTwoCoin

/-- Every admissible set pays at least the principal term minus
a lower-order error on the sequence of arguments 4m⁹. -/
theorem lower_grid (m : ℕ) (hm : 1000 ≤ m) :
    6*m^12 ≤ cost (4*m^9) + 1000*m^11 := by
  obtain ⟨A, h0, hc, hcost⟩ := optimal (4*m^9)
  obtain ⟨hcount, htri, hlarge, hsum⟩ := coin_estimates (4*m^9) (m^8) A h0 hc
  change totalValue A = cost (4*m^9) at hcost
  rw [← hcost]
  apply lower_grid_numeric m (small A (m^8)).card (large A (m^8)).card
    (totalValue (large A (m^8))) (totalValue A) hm _ htri hlarge hsum
  exact hcount.trans (by gcongr; omega)

/-- The asymptotic conjecture recorded in OEIS A165885. -/
theorem bevan_two_coin_asymptotic :
    Filter.Tendsto (fun n : ℕ => (cost n : ℝ) / (n : ℝ) ^ (4/3 : ℝ))
      Filter.atTop (nhds ((3/4 : ℝ) * (2 : ℝ) ^ (1/3 : ℝ))) :=
  BevanTwoCoinLimit.asymptotic_from_blocks cost cost_mono upper_grid lower_grid

end BevanTwoCoin

