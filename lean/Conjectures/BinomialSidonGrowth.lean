import Conjectures.BinomialSidonBinary
import Conjectures.BinomialSidonDecode

/-!
# Quantitative growth

For arity h the construction packs an alphabet of size 2^(n^(h-1))
with at most h n^(h-1) + O(n^(h-2)) bits. Padding is separate at
each stage. The chosen moduli need not match between stages.
-/
namespace BinomialSidon

variable {h n a p : ℕ}

private theorem budget (S K : ℕ) (hp : 1 < p) (hn : 1 ≤ n) (hh : 2 ≤ h) :
    (S * 2^(h*n^(h-1)+K*n^(h-2)))^n * (S*p^n)^Nat.clog p (2^(n^(h-1))) ≤
      2^((h+1)*n^h+(K+2*S+p)*n^(h-1)) := by
  let m := n^(h-1)
  let b := n^(h-2)
  let u := Nat.clog p (2^m)
  have nle : n ≤ m := by
    calc
      n = n^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hn (by omega : 1 ≤ h-1)
  have ule : u ≤ m := (Nat.clog_le_iff_le_pow hp).mpr (Nat.pow_le_pow_left hp _)
  have sb : S ≤ 2^S := Nat.lt_two_pow_self.le
  have eq : b * n = m := by
    unfold b m
    rw [← pow_succ,show h-2+1 = h-1 by omega]
  have eq' : m * n = n^h := by
    unfold m
    rw [← pow_succ,show h-1+1 = h by omega]
  have co : S * (n+u) ≤ 2*S*m := by
    calc
      _ ≤ S * (m+m) := Nat.mul_le_mul_left _ (Nat.add_le_add nle ule)
      _ = _ := by ring
  calc
    _ = S^(n+u) * (2^(h*m+K*b))^n * (p^u)^n := by
      change (S * 2^(h*m+K*b))^n * (S*p^n)^u = _
      rw [mul_pow,mul_pow,pow_add S,← pow_mul p,← pow_mul p]
      rw [mul_comm n u]
      ring
    _ ≤ (2^S)^(n+u) * (2^(h*m+K*b))^n * (2^(p+m))^n :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sb _))
        (Nat.pow_le_pow_left (rounding hp m) n)
    _ = 2^(S*(n+u)+(h*m+K*b)*n+(p+m)*n) := by
      rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
    _ ≤ 2^((h+1)*n^h+(K+2*S+p)*m) := by
      apply Nat.pow_le_pow_right (by decide)
      rw [← eq']
      calc
        _ = S*(n+u)+p*n+h*(m*n)+K*(b*n)+m*n := by ring
        _ ≤ 2*S*m+p*m+h*(m*n)+K*m+m*n := by
          rw [eq]
          have := Nat.mul_le_mul_left p nle
          omega
        _ = _ := by ring

theorem add_coefficient {c : Fin h → ℕ} (hh : 2 ≤ h)
    (hp : 1 < p) (cop : p.Coprime a) (old : Efficient c) :
    Efficient (next a p c) := by
  obtain ⟨K,old⟩ := old
  refine ⟨K + 2 * pad (next a p c) + p,fun n hn => ?_⟩
  have step := lift_code (by omega : 0 < p) cop (by positivity)
    (old n hn) (Nat.le_pow_clog hp _) n
  rw [← pow_mul,← pow_succ,show h-1+1=h by omega] at step
  rw [show h+1-1=h by omega,show h+1-2=h-1 by omega]
  exact enlarge step (budget _ K hp hn hh)

def six : Fin 3 → ℕ := next 1 5 (binary 1 2)
def ten : Fin 5 → ℕ := next 1 3 (next 3 2 (next 6 7 (binary 2 3)))

theorem six_efficient : Efficient six :=
  add_coefficient (by decide) (by decide) (by decide)
    (binary_efficient (by decide) (by decide))

theorem ten_efficient : Efficient ten :=
  add_coefficient (by decide) (by decide) (by decide)
    (add_coefficient (by decide) (by decide) (by decide)
      (add_coefficient (by decide) (by decide) (by decide)
        (binary_efficient (by decide) (by decide))))

end BinomialSidon
