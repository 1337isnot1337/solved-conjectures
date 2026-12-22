import Conjectures.CliqueFreePackingSharpRestored

/-! A realization of the round. Test both cutoffs on the same provisional
vector. Counter deletion takes precedence when both cutoffs fail. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

structure Step (B : Type) (k : ℕ) (V : Type) where
  G : SimpleGraph V
  D : B → Board k V
  f : Weights B k V
  a : Rates
  q : Cell B k V → ℝ
  M : Cell B k V → ℝ
  mark : Cell B k V → ℝ
  ω : Cell B k V → Bool

namespace Step
variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {s : Step B k V} {b : B} {z : Fin k ⊕ V} {i j : Cell B k V}

variable (s)

def N := trimmed s.G s.D

def pre (i : Cell B k V) :=
  s.f.x i * s.M i * cellRetained s.N s.q s.D i s.ω (kept s.G s.D s.ω)

def inc (i : Cell B k V) := s.f.counter i + if s.mark i = 1 then 1 else 0

def pressure (i : Cell B k V) := mass s.pre (s.N i)

def next : Weights B k V where
  x i := if (s.inc i : ℝ) < s.a.K ∧ s.pressure i ≤ s.a.R then s.pre i else 0
  counter := s.inc
  πr b r := s.f.πr b r * (1 - rateAt s.q s.D b (.inl r))
  πc b v := s.f.πc b v * (1 - rateAt s.q s.D b (.inr v))

def high (i : Cell B k V) := if s.a.K ≤ (s.inc i : ℝ) then s.pre i else 0

def heavy (i : Cell B k V) :=
  if (s.inc i : ℝ) < s.a.K ∧ s.a.R < s.pressure i then s.pre i else 0

def counterLoss (b : B) (z : Fin k ⊕ V) :=
  ∑ i ∈ line s.D b z, s.next.π b z * s.high i

def loadLoss (b : B) (z : Fin k ⊕ V) :=
  ∑ i ∈ line s.D b z, s.next.π b z * s.heavy i

def actual (b : B) (z : Fin k ⊕ V) :=
  retained s.N s.q s.D s.f s.a b z s.M s.mark s.ω (kept s.G s.D s.ω)

def after [DecidableEq V] : B → Board k V :=
  advance s.G s.D s.ω (fun i => 0 < s.next.x i)

structure Valid : Prop where
  rare : Rare s.N s.q s.D s.a.θ
  weight : ∀ i, 0 ≤ s.f.x i
  off : ∀ i, i ∉ support s.D i.1 → s.f.x i = 0
  pi : ∀ b z, z ∈ sites s.D b → 0 ≤ s.f.π b z
  nonneg : ∀ i, 0 ≤ s.M i
  marks : ∀ i, s.mark i = 0 ∨ s.mark i = 1
  counter : ∀ i ∈ support s.D i.1, (s.f.counter i : ℝ)+1 ≤ s.a.K
  integer : ∃ m : ℕ, s.a.K = m
  gap : s.a.Z ≤ (s.a.R - s.a.R₀)^2

theorem split (i : Cell B k V) : s.pre i = s.next.x i + s.high i + s.heavy i := by
  rcases lt_or_ge (s.inc i : ℝ) s.a.K with hc|hc
  · rcases le_or_gt (s.pressure i) s.a.R with hh|hh
    · simp [next,high,heavy,hc,hh,not_le.mpr hc,not_lt.mpr hh]
    simp [next,high,heavy,hc,hh,not_le.mpr hc,not_le.mpr hh]
  simp [next,high,heavy,hc,not_lt.mpr hc]

theorem pi_eq (b : B) (z : Fin k ⊕ V) :
    s.next.π b z = s.f.π b z * (1-rateAt s.q s.D b z) := by cases z <;> rfl

variable {s}

namespace Valid
variable (h : s.Valid)
include h

theorem inc_eq (i : Cell B k V) : (s.next.counter i : ℝ) = s.f.counter i + s.mark i := by
  rcases h.marks i with e|e <;> simp [next,inc,e]

theorem count (hi : i ∈ support s.D i.1) : (s.next.counter i : ℝ) ≤ s.a.K := by
  rw [h.inc_eq]
  exact (add_le_add_right (show s.mark i ≤ 1 by
    rcases h.marks i with e|e <;> simp [e]) _).trans (h.counter _ hi)

theorem alive (hi : 0 < s.next.x i) :
    (s.next.counter i : ℝ)+1 ≤ s.a.K ∧ s.pressure i ≤ s.a.R := by
  obtain ⟨m,e⟩ := h.integer
  have ok : (s.inc i : ℝ) < s.a.K ∧ s.pressure i ≤ s.a.R := by
    by_contra bad
    simp [next,bad] at hi
  have a : s.inc i < m := by exact_mod_cast (ok.1.trans_eq e)
  rw [e]
  exact ⟨by change (s.inc i : ℝ) + 1 ≤ m; exact_mod_cast Nat.succ_le_of_lt a,ok.2⟩

theorem rate_pos (b : B) (z : Fin k ⊕ V) : 0 < 1-rateAt s.q s.D b z :=
  sub_pos.mpr ((h.rare.rate b z).trans_lt (h.rare.small.trans_lt (by norm_num)))

theorem pi_nonneg (hz : z ∈ sites s.D b) : 0 ≤ s.next.π b z := by
  rw [pi_eq]
  exact mul_nonneg (h.pi b z hz) (h.rate_pos _ _).le

theorem pre_nonneg (i : Cell B k V) : 0 ≤ s.pre i :=
  mul_nonneg (mul_nonneg (h.weight i) (h.nonneg i)) (h.rare.cell_retained_bound _ _ _).1

theorem nonnegative (i : Cell B k V) :
    0 ≤ s.next.x i ∧ 0 ≤ s.high i ∧ 0 ≤ s.heavy i := by
  exact ⟨ite_nonneg (h.pre_nonneg _) le_rfl,ite_nonneg (h.pre_nonneg _) le_rfl,
    ite_nonneg (h.pre_nonneg _) le_rfl⟩

theorem bounded (i : Cell B k V) : s.next.x i ≤ s.pre i := by
  dsimp only [next]
  split
  · exact le_rfl
  exact h.pre_nonneg i

theorem pre_off (hi : i ∉ support s.D i.1) : s.pre i = 0 := by
  simp only [pre,h.off i hi,zero_mul]

theorem next_off (hi : i ∉ support s.D i.1) : s.next.x i = 0 :=
  le_antisymm ((h.bounded i).trans_eq (h.pre_off hi)) (h.nonnegative i).1

theorem losses (hz : z ∈ sites s.D b) : 0 ≤ s.counterLoss b z ∧ 0 ≤ s.loadLoss b z :=
  ⟨sum_nonneg fun i _ => mul_nonneg (h.pi_nonneg hz) (h.nonnegative i).2.1,
    sum_nonneg fun i _ => mul_nonneg (h.pi_nonneg hz) (h.nonnegative i).2.2⟩

end Valid
end Step
end
end CliqueFreePacking.Sharp
