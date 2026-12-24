import MixedTransfer

/-!
# Uniform transfer to affine copies

For a basis A, one scale h works simultaneously for every multiplier
1 ≤ q < 2^h and every offset 0 ≤ b < 2^h. First pass to a dense residue
class of A modulo q. Neither the pool nor the scale depends on the class.
-/

namespace ErdosTuranReflectedPatterns.Quantitative
open Finset

def copy (q b : ℕ) : Set ℕ := (fun x => q*x + b) '' pool

/-- The prefix below radix^h has more than q times the required density
as soon as h reaches the basis threshold and q < 2^h. -/
theorem prefix_many {A : Set ℕ} (basis : IsBasisOrderTwo A) :
    ∃ N, ∀ h ≥ N, ∀ q < 2^h, q*2048^h < (A ∩ Set.Ico 0 (radix^h)).ncard := by
  obtain ⟨N,lower⟩ := basis_lower basis
  refine ⟨N,fun h hn q hq => ?_⟩
  let m := 2048^h
  have high : N < m := hn.trans_lt (Nat.lt_pow_self (by decide))
  have lo := lower (radix^h)
  have eq : radix^h = (2^h*m)^2 := by
    unfold m
    rw [← mul_pow,← pow_mul,Nat.mul_comm h, pow_mul]
    rfl
  conv_lhs at lo => rw [eq]
  by_contra! ne
  change (A ∩ Set.Ico 0 (radix^h)).ncard ≤ q*m at ne
  have a := Nat.pow_le_pow_left ne 2
  have step := Nat.pow_le_pow_left (Nat.mul_le_mul_right m hq) 2
  have b := Nat.le_mul_self m
  rw [Nat.succ_mul] at step
  have : (q*m+m)^2 ≤ N + (q*m)^2 := by omega
  nlinarith only [this,b,high,Nat.zero_le (q*m*m)]

/-- Divide a large residue class by q. -/
theorem dense_residue (A : Set ℕ) {q h : ℕ} (hq : 0 < q)
    (many : q*2048^h < (A ∩ Set.Ico 0 (radix^h)).ncard) :
    ∃ r < q, 2048^h < ({x | q*x+r ∈ A} ∩ Set.Ico 0 (radix^h)).ncard := by
  classical
  let B := (range (radix^h)).filter (· ∈ A)
  have e : A ∩ Set.Ico 0 (radix^h) = ↑B := by ext; simp [B]; tauto
  rw [e,Set.ncard_coe_finset] at many
  have into (x) (_ : x ∈ B) : x % q ∈ range q := mem_range.mpr (Nat.mod_lt _ hq)
  obtain ⟨r,hr,hit⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to into
    (show (range q).card * 2048^h < B.card by simpa)
  refine ⟨r,mem_range.mp hr,hit.trans_le ?_⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun x => x/q) ?_ ?_
    (Set.finite_Ico _ _ |>.subset Set.inter_subset_right)
  · intro x hx
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    refine ⟨?_,Nat.zero_le _,(Nat.div_le_self x q).trans_lt (mem_range.mp h1)⟩
    change q*(x/q)+r ∈ A
    rwa [← e,Nat.div_add_mod]
  intro x hx y hy eq
  have ex := (mem_filter.mp hx).2
  have ey := (mem_filter.mp hy).2
  change x/q = y/q at eq
  calc
    x = q*(x/q)+x%q := (Nat.div_add_mod x q).symm
    _ = q*(y/q)+y%q := by rw [eq,ex,ey]
    _ = y := Nat.div_add_mod y q

theorem lift_count (A : Set ℕ) {q : ℕ} (hq : 0 < q) (b r t : ℕ) :
    rep pool {x | q*x+r ∈ A} t ≤ rep (copy q b) A (q*t+b+r) := by
  refine Set.ncard_le_ncard_of_injOn (fun p => (q*p.1+b,q*p.2+r)) ?_ ?_
    (rep_set_finite _ _ _)
  · rintro ⟨x,y⟩ ⟨hx,hy,h⟩
    change x+y=t at h
    refine ⟨⟨x,hx,rfl⟩,hy,?_⟩
    dsimp
    rw [← h]
    ring
  rintro ⟨x,y⟩ _ ⟨u,v⟩ _ he
  simp only [Prod.mk.injEq,add_left_inj] at he
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hq he.1) (Nat.eq_of_mul_eq_mul_left hq he.2)

def limit (h : ℕ) := 2^(1152*(h*h)+h+73)

theorem limit_eq (h : ℕ) : limit h = 2^h * (budget h + budget h) := by
  rw [← two_mul,budget,← pow_succ',← pow_add,limit]
  congr 1
  omega

theorem affine_scale {A : Set ℕ} (basis : IsBasisOrderTwo A) :
    ∃ N, ∀ h ≥ N, ∀ q b, 0 < q → q < 2^h → b < 2^h →
      ∃ s < limit h, h ≤ rep (copy q b) A s := by
  obtain ⟨N,many⟩ := prefix_many basis
  refine ⟨N,fun h hn q b hq small off => ?_⟩
  obtain ⟨r,hr,hits⟩ := dense_residue A hq (many h hn q small)
  rw [← zero_add (radix^h)] at hits
  obtain ⟨t,_,lt,count⟩ := interval_transfer _ hits
  refine ⟨q*t+b+r,?_,count.trans (lift_count A hq b r t)⟩
  rw [zero_add] at lt
  have d : 2 ≤ budget h := by
    unfold budget
    exact Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ 1152*(h*h)+72 by omega)
  have lo := Nat.mul_le_mul small.le lt.le
  have hi := Nat.mul_le_mul_left (2^h) d
  rw [limit_eq,Nat.mul_add]
  omega

end ErdosTuranReflectedPatterns.Quantitative
