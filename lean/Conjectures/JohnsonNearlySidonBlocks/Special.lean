import Conjectures.JohnsonNearlySidonBlocks.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# Extra digits at the ends

Mixed-radix digit families `F_j = b^j [0, b)` (`j < N`) and `F_N = b^N [0, t)` together with
their reflections `x ↦ L - 1 - x`. Any `N + 1` digit sets, each containing the low families and
one containing the top family, cover the whole interval `[-s(L-1), r(L-1)]` under signed
addition with `r` plus and `s` minus signs.
-/

namespace JohnsonNearlySidonBlocks

open Finset

/-- The reflection-closed digit family `c [0, n) ∪ (L - 1 - c [0, n))`. -/
def Yset (L c n : ℤ) : Finset ℤ :=
  (Ico 0 n).image (c * ·) ∪ ((Ico 0 n).image (c * ·)).image (fun x => L - 1 - x)

lemma mem_Yset_left {L c n d : ℤ} (h0 : 0 ≤ d) (h1 : d < n) : c * d ∈ Yset L c n :=
  mem_union_left _ (mem_image.2 ⟨d, mem_Ico.2 ⟨h0, h1⟩, rfl⟩)

lemma mem_Yset_right {L c n d : ℤ} (h0 : 0 ≤ d) (h1 : d < n) : L - 1 - c * d ∈ Yset L c n :=
  mem_union_right _ (mem_image.2 ⟨c * d, mem_image.2 ⟨d, mem_Ico.2 ⟨h0, h1⟩, rfl⟩, rfl⟩)

lemma Yset_refl {L c n x : ℤ} (hx : x ∈ Yset L c n) : L - 1 - x ∈ Yset L c n := by
  simp only [Yset, mem_union, mem_image, mem_Ico] at hx ⊢
  rcases hx with ⟨d, hd, rfl⟩ | ⟨_, ⟨d, hd, rfl⟩, rfl⟩
  · exact Or.inr ⟨c * d, ⟨d, hd, rfl⟩, rfl⟩
  · exact Or.inl ⟨d, hd, by ring⟩

lemma Yset_bounds {L c n x : ℤ} (hc : 0 ≤ c) (hcn : c * (n - 1) ≤ L - 1) (hx : x ∈ Yset L c n) :
    0 ≤ x ∧ x ≤ L - 1 := by
  simp only [Yset, mem_union, mem_image, mem_Ico] at hx
  rcases hx with ⟨d, hd, rfl⟩ | ⟨_, ⟨d, hd, rfl⟩, rfl⟩
  · constructor
    · exact mul_nonneg hc hd.1
    · have : c * d ≤ c * (n - 1) := mul_le_mul_of_nonneg_left (by omega) hc
      omega
  · have h1 : 0 ≤ c * d := mul_nonneg hc hd.1
    have : c * d ≤ c * (n - 1) := mul_le_mul_of_nonneg_left (by omega) hc
    constructor <;> omega

lemma sum_range_update (g : ℕ → ℤ) (n : ℕ) (v : ℤ) :
    ∑ j ∈ range n, Function.update g n v j = ∑ j ∈ range n, g j :=
  sum_congr rfl fun j hj => Function.update_of_ne (by simp at hj; omega) _ _

/-- Low levels: sums of one digit from each of the levels `j < ℓ`. -/
lemma low_levels (L b : ℤ) (hb : 1 ≤ b) :
    ∀ ℓ : ℕ, ∀ a ≤ ℓ, ∀ Q ρ : ℤ, 0 ≤ Q → Q < b ^ (ℓ - a) → 0 ≤ ρ → ρ < b ^ a →
      ∃ g : ℕ → ℤ, (∀ j < ℓ, g j ∈ Yset L (b ^ j) b) ∧
        ∑ j ∈ range ℓ, g j = a * (L - 1) + b ^ a * Q - ρ := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro a ha Q ρ hQ hQ' hρ hρ'
    have ha0 : a = 0 := by omega
    subst ha0
    simp at hQ' hρ'
    refine ⟨fun _ => 0, fun j hj => by omega, ?_⟩
    simp; omega
  | succ ℓ ih =>
    intro a ha Q ρ hQ hQ' hρ hρ'
    have hbpos : 0 < b := by omega
    rcases Nat.lt_or_ge a (ℓ + 1) with hal | hal
    · -- level `ℓ` unreflected: `Q = Q % b^(ℓ-a) + b^(ℓ-a) d`
      have hpow : b ^ (ℓ + 1 - a) = b ^ (ℓ - a) * b := by
        rw [show ℓ + 1 - a = (ℓ - a) + 1 by omega, pow_succ]
      have hP : 0 < b ^ (ℓ - a) := pow_pos hbpos _
      set Q1 := Q % b ^ (ℓ - a)
      set d := Q / b ^ (ℓ - a)
      have hQd : Q = Q1 + b ^ (ℓ - a) * d := by
        simp only [Q1, d]; have := Int.emod_add_ediv_mul Q (b ^ (ℓ - a)); linarith
      have hQ1 : 0 ≤ Q1 := Int.emod_nonneg _ (ne_of_gt hP)
      have hQ1' : Q1 < b ^ (ℓ - a) := Int.emod_lt_of_pos _ hP
      have hd0 : 0 ≤ d := Int.ediv_nonneg hQ hP.le
      have hd1 : d < b := by
        rw [hpow] at hQ'
        by_contra hc; push Not at hc
        have : b ^ (ℓ - a) * b ≤ b ^ (ℓ - a) * d := mul_le_mul_of_nonneg_left hc hP.le
        nlinarith
      obtain ⟨g, hg, hsum⟩ := ih a (by omega) Q1 ρ hQ1 hQ1' hρ hρ'
      refine ⟨Function.update g ℓ (b ^ ℓ * d), fun j hj => ?_, ?_⟩
      · rcases Nat.lt_or_ge j ℓ with hj' | hj'
        · rw [Function.update_of_ne (by omega)]; exact hg j hj'
        · have : j = ℓ := by omega
          subst this; rw [Function.update_self]; exact mem_Yset_left hd0 hd1
      · rw [sum_range_succ, Function.update_self,
          sum_range_update, hsum, hQd]
        have : b ^ ℓ = b ^ a * b ^ (ℓ - a) := by rw [← pow_add]; congr 1; omega
        rw [this]; ring
    · -- `a = ℓ + 1`: level `ℓ` reflected
      have hae : a = ℓ + 1 := by omega
      subst hae
      have hQ0 : Q = 0 := by
        simp at hQ'; omega
      subst hQ0
      have hP : 0 < b ^ ℓ := pow_pos hbpos _
      set ρ1 := ρ % b ^ ℓ
      set d := ρ / b ^ ℓ
      have hρd : ρ = ρ1 + b ^ ℓ * d := by
        simp only [ρ1, d]; have := Int.emod_add_ediv_mul ρ (b ^ ℓ); linarith
      have hρ1 : 0 ≤ ρ1 := Int.emod_nonneg _ (ne_of_gt hP)
      have hρ1' : ρ1 < b ^ ℓ := Int.emod_lt_of_pos _ hP
      have hd0 : 0 ≤ d := Int.ediv_nonneg hρ hP.le
      have hd1 : d < b := by
        rw [pow_succ] at hρ'
        by_contra hc; push Not at hc
        have : b ^ ℓ * b ≤ b ^ ℓ * d := mul_le_mul_of_nonneg_left hc hP.le
        nlinarith
      obtain ⟨g, hg, hsum⟩ := ih ℓ le_rfl 0 ρ1 le_rfl (by simp) hρ1 hρ1'
      refine ⟨Function.update g ℓ (L - 1 - b ^ ℓ * d), fun j hj => ?_, ?_⟩
      · rcases Nat.lt_or_ge j ℓ with hj' | hj'
        · rw [Function.update_of_ne (by omega)]; exact hg j hj'
        · have : j = ℓ := by omega
          subst this; rw [Function.update_self]; exact mem_Yset_right hd0 hd1
      · rw [sum_range_succ, Function.update_self,
          sum_range_update, hsum, hρd]
        push_cast; ring

/-- All levels: `N` low levels and the top level `b^N [0, t)` cover `[0, (N+1)(L-1)]`. -/
lemma all_levels (L b t : ℤ) (N : ℕ) (hb : 1 ≤ b) (hbL : b ^ N ≤ L)
    (hT : L ≤ b ^ N * t) (w : ℤ) (hw0 : 0 ≤ w) (hw1 : w ≤ (N + 1) * (L - 1)) :
    ∃ g : ℕ → ℤ, (∀ j < N, g j ∈ Yset L (b ^ j) b) ∧ g N ∈ Yset L (b ^ N) t ∧
      ∑ j ∈ range (N + 1), g j = w := by
  classical
  have hbpos : 0 < b := by omega
  have hP : ∀ j, 0 < b ^ j := fun j => pow_pos hbpos j
  have hmono : ∀ i j, i ≤ j → b ^ i ≤ b ^ j := fun i j hij => pow_le_pow_right₀ hb hij
  -- the largest admissible number of reflected low levels
  let ok : ℕ → Prop := fun a => (a : ℤ) * (L - 1) - b ^ a + 1 ≤ w
  set a := Nat.findGreatest ok N with ha
  have hok : ok a := Nat.findGreatest_spec (P := ok) (Nat.zero_le N) (by simp [ok]; linarith)
  have haN : a ≤ N := Nat.findGreatest_le N
  by_cases hup : w ≤ (a : ℤ) * (L - 1) + b ^ N * t - b ^ a
  · -- `w - a(L-1) = b^a Q - ρ`
    set u := w - a * (L - 1) with hu
    set Q := (u + b ^ a - 1) / b ^ a
    set ρ := b ^ a * Q - u
    have hQ0 : 0 ≤ Q := Int.ediv_nonneg (by simp only [ok] at hok; omega) (hP a).le
    have hdiv := Int.emod_add_ediv_mul (u + b ^ a - 1) (b ^ a)
    have hm0 := Int.emod_nonneg (u + b ^ a - 1) (ne_of_gt (hP a))
    have hm1 := Int.emod_lt_of_pos (u + b ^ a - 1) (hP a)
    have hρ0 : 0 ≤ ρ := by simp only [ρ, Q]; linarith
    have hρ1 : ρ < b ^ a := by simp only [ρ, Q]; linarith
    have hbN : b ^ N = b ^ a * b ^ (N - a) := by rw [← pow_add]; congr 1; omega
    have hQ1 : Q < b ^ (N - a) * t := by
      have : b ^ a * Q ≤ u + b ^ a - 1 := by simp only [Q]; linarith
      by_contra hc; push Not at hc
      have : b ^ a * (b ^ (N - a) * t) ≤ b ^ a * Q := mul_le_mul_of_nonneg_left hc (hP a).le
      rw [← mul_assoc, ← hbN] at this
      linarith
    set Q1 := Q % b ^ (N - a)
    set d := Q / b ^ (N - a)
    have hQd : Q = Q1 + b ^ (N - a) * d := by
      simp only [Q1, d]; have := Int.emod_add_ediv_mul Q (b ^ (N - a)); linarith
    have hQ10 : 0 ≤ Q1 := Int.emod_nonneg _ (ne_of_gt (hP _))
    have hQ11 : Q1 < b ^ (N - a) := Int.emod_lt_of_pos _ (hP _)
    have hd0 : 0 ≤ d := Int.ediv_nonneg hQ0 (hP _).le
    have hd1 : d < t := by
      by_contra hc; push Not at hc
      have : b ^ (N - a) * t ≤ b ^ (N - a) * d := mul_le_mul_of_nonneg_left hc (hP _).le
      nlinarith
    obtain ⟨g, hg, hsum⟩ := low_levels L b hb N a haN Q1 ρ hQ10 hQ11 hρ0 hρ1
    refine ⟨Function.update g N (b ^ N * d), fun j hj => ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact hg j hj
    · rw [Function.update_self]; exact mem_Yset_left hd0 hd1
    · rw [sum_range_succ, Function.update_self,
        sum_range_update, hsum]
      have : w = a * (L - 1) + b ^ a * Q - ρ := by simp only [ρ, u]; ring
      rw [this, hQd, hbN]; ring
  · push Not at hup
    -- then `a = N`, and we reflect every level
    have haN' : a = N := by
      by_contra hne
      have hlt : a < N := lt_of_le_of_ne haN hne
      have hnot : ¬ ok (a + 1) :=
        Nat.findGreatest_is_greatest (P := ok) (n := N) (k := a + 1) (by rw [← ha]; omega) (by omega)
      simp only [ok, not_le] at hnot
      have h1 : b ^ a ≤ b ^ (a + 1) := hmono _ _ (by omega)
      have h2 : L ≤ b ^ N * t := hT
      push_cast at hnot
      linarith
    rw [haN'] at hup
    set v := (N + 1) * (L - 1) - w with hv
    have hv0 : 0 ≤ v := by omega
    have hv1 : v < b ^ N * t := by
      have := hmono N N le_rfl
      nlinarith
    set ρ1 := v % b ^ N
    set d := v / b ^ N
    have hvd : v = ρ1 + b ^ N * d := by
      simp only [ρ1, d]; have := Int.emod_add_ediv_mul v (b ^ N); linarith
    have hρ10 : 0 ≤ ρ1 := Int.emod_nonneg _ (ne_of_gt (hP _))
    have hρ11 : ρ1 < b ^ N := Int.emod_lt_of_pos _ (hP _)
    have hd0 : 0 ≤ d := Int.ediv_nonneg hv0 (hP _).le
    have hd1 : d < t := by
      by_contra hc; push Not at hc
      have : b ^ N * t ≤ b ^ N * d := mul_le_mul_of_nonneg_left hc (hP _).le
      nlinarith
    obtain ⟨g, hg, hsum⟩ := low_levels L b hb N N le_rfl 0 ρ1 le_rfl (by simp) hρ10 hρ11
    refine ⟨Function.update g N (L - 1 - b ^ N * d), fun j hj => ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact hg j hj
    · rw [Function.update_self]; exact mem_Yset_right hd0 hd1
    · rw [sum_range_succ, Function.update_self,
        sum_range_update, hsum]
      have : w = (N + 1) * (L - 1) - v := by omega
      rw [this, hvd]; ring

/-- The low digits `G = ⋃_{j<N} (F_j ∪ (L - 1 - F_j))`, present at every coarse point. -/
def Gset (L b : ℤ) (N : ℕ) : Finset ℤ := (range N).biUnion fun j => Yset L (b ^ j) b

/-- The special digits `F_N ∪ (L - 1 - F_N)`, present at special coarse points. -/
def Sset (L b t : ℤ) (N : ℕ) : Finset ℤ := Yset L (b ^ N) t

lemma Gset_refl {L b : ℤ} {N : ℕ} {x : ℤ} (hx : x ∈ Gset L b N) : L - 1 - x ∈ Gset L b N := by
  simp only [Gset, mem_biUnion] at hx ⊢
  obtain ⟨j, hj, hx⟩ := hx
  exact ⟨j, hj, Yset_refl hx⟩

lemma sum_ite_lt (N r : ℕ) (c : ℤ) :
    ∑ k : Fin N, (if (k : ℕ) < r then (0 : ℤ) else c) = ((N - r : ℕ) : ℤ) * c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < r then (0 : ℤ) else c) N, sum_ite,
    sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  congr 2
  have : (range N).filter (fun i => ¬ i < r) = Ico r N := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]

/-- **Covering with special digits.** If every digit set contains `G` and one contains the
special digits, then signed sums cover the whole interval `[-s(L-1), r(L-1)]`, even when the
underlying coarse points repeat. -/
theorem special_cover (L b t : ℤ) (N : ℕ) (hb : 1 ≤ b) (hbL : b ^ N ≤ L) (hT : L ≤ b ^ N * t)
    (X : Fin (N + 1) → Finset ℤ) (k0 : Fin (N + 1)) (hG : ∀ k, Gset L b N ⊆ X k)
    (hS : Sset L b t N ⊆ X k0) (r : ℕ) (hr : r ≤ N + 1) (z : ℤ)
    (hz0 : -(((N + 1 - r : ℕ) : ℤ) * (L - 1)) ≤ z) (hz1 : z ≤ r * (L - 1)) :
    ∃ e : Fin (N + 1) → ℤ, (∀ k, e k ∈ X k) ∧ ∑ k, sgn r k * e k = z := by
  set w := z + ((N + 1 - r : ℕ) : ℤ) * (L - 1) with hw
  have hcast : (((N + 1 - r : ℕ) : ℤ)) = (N : ℤ) + 1 - r := by push_cast [Nat.cast_sub hr]; ring
  have hw0 : 0 ≤ w := by omega
  have hw1 : w ≤ (N + 1) * (L - 1) := by rw [hw, hcast]; nlinarith
  obtain ⟨g, hgG, hgS, hsum⟩ := all_levels L b t N hb hbL hT w hw0 hw1
  set σ := Equiv.swap k0 (Fin.last N) with hσ
  set f : Fin (N + 1) → ℤ := fun k => g (σ k : ℕ) with hf
  have hfmem : ∀ k, f k ∈ X k ∧ L - 1 - f k ∈ X k := by
    intro k
    by_cases hk : k = k0
    · subst hk
      have : (σ k : ℕ) = N := by simp [hσ, Equiv.swap_apply_left]
      have h1 : f k ∈ Sset L b t N := by simp only [hf, this]; exact hgS
      exact ⟨hS h1, hS (Yset_refl h1)⟩
    · have hne : σ k ≠ Fin.last N := by
        intro h
        apply hk
        have : σ k = σ k0 := by rw [h]; simp [hσ]
        exact σ.injective this
      have hlt : (σ k : ℕ) < N := by
        have := (σ k).2
        have : (σ k : ℕ) ≠ N := fun h => hne (Fin.ext h)
        omega
      have h1 : f k ∈ Gset L b N := by
        simp only [Gset, mem_biUnion, mem_range]
        exact ⟨σ k, hlt, hgG _ hlt⟩
      exact ⟨hG k h1, hG k (Gset_refl h1)⟩
  have hfsum : ∑ k, f k = w := by
    rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    exact Equiv.sum_comp σ (fun j : Fin (N + 1) => g (j : ℕ))
  refine ⟨fun k => if (k : ℕ) < r then f k else L - 1 - f k, fun k => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact (hfmem k).1
    · exact (hfmem k).2
  · have : ∀ k : Fin (N + 1), sgn r k * (if (k : ℕ) < r then f k else L - 1 - f k) =
        f k - (if (k : ℕ) < r then 0 else L - 1) := by
      intro k; unfold sgn; split_ifs <;> ring
    rw [sum_congr rfl fun k _ => this k, sum_sub_distrib, hfsum, sum_ite_lt (N + 1) r]
    omega

/-- `special_cover` for an arbitrary `h = N + 1`. -/
theorem special_cover' (L b t : ℤ) (h N : ℕ) (hN : h = N + 1) (hb : 1 ≤ b) (hbL : b ^ N ≤ L)
    (hT : L ≤ b ^ N * t) (X : Fin h → Finset ℤ) (k0 : Fin h) (hG : ∀ k, Gset L b N ⊆ X k)
    (hS : Sset L b t N ⊆ X k0) (r : ℕ) (hr : r ≤ h) (z : ℤ)
    (hz0 : -(((h - r : ℕ) : ℤ) * (L - 1)) ≤ z) (hz1 : z ≤ r * (L - 1)) :
    ∃ e : Fin h → ℤ, (∀ k, e k ∈ X k) ∧ ∑ k, sgn r k * e k = z := by
  subst hN
  exact special_cover L b t N hb hbL hT X k0 hG hS r hr z hz0 hz1

end JohnsonNearlySidonBlocks
