import GrekosExactTail

/-!
# Exact finite protection test for a periodic tail

Check sums through (h−1)T directly. A larger equality uses the periodic
tail on both sides. Each side can then absorb arbitrary multiples of
the period, so testing intersection of two finite residue sets is exact.
-/

open scoped Pointwise
open Finset

namespace GrekosExact

variable {h q T k n c : ℕ} {F Q : Finset ℕ}

/-- Residues of k+1 terms of which at least one comes from the tail. -/
def withTail (k q : ℕ) (F Q : Finset ℕ) : Finset ℕ :=
  residues q (Q + k • (residues q F ∪ Q))

/-- Direct check of small sums and modular check of sums with tail
terms on both sides. -/
def TailTest (h q T c : ℕ) (F Q : Finset ℕ) : Prop :=
  let D := (range ((h-1)*T+1)).filter fun x => x ∈ F ∨ T ≤ x ∧ x % q ∈ Q
  Disjoint ({c} + (h-2) • D) ((h-1) • D.erase c) ∧
    Disjoint (residues q ({c % q} + withTail (h-3) q F Q))
      (withTail (h-2) q (F.erase c) Q)

private theorem large_residue (below : F ⊆ range T)
    (mem : n ∈ (k+1) • restore F Q q T) (big : (k+1)*T < n) :
    n % q ∈ withTail k q F Q := by
  obtain ⟨x, old | tail, high, y, hy, rfl⟩ := Tail.large_term mem big
  · exact False.elim (high.not_ge (mem_range.mp (below old)).le)
  obtain ⟨v, hv, ev⟩ := Tail.project hy
  exact mem_image.mpr ⟨_, add_mem_add tail.2 hv, (Nat.mod_modEq x q).add ev⟩

private theorem realize_tail (pos : 0 < q) (reduced : Q ⊆ range q)
    (T : ℕ) {a : ℕ} (ha : a ∈ Q) : ∃ x ≥ T, x % q = a := by
  have le : T ≤ T*q := Nat.le_mul_of_pos_right _ pos
  refine ⟨a + T*q, by omega, ?_⟩
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_range.mp (reduced ha))]

private theorem realize_sum (pos : 0 < q) (reduced : Q ⊆ range q)
    (T : ℕ) (mem : n ∈ k • (residues q F ∪ Q)) :
    ∃ x ∈ k • restore F Q q T, x ≡ n [MOD q] := by
  induction k generalizing n with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero] at mem
    exact ⟨0, by simp, by rw [mem]⟩
  | succ k ih =>
    rw [succ_nsmul, mem_add] at mem
    obtain ⟨y, hy, a, ha, rfl⟩ := mem
    obtain ⟨x, hx, eq⟩ := ih hy
    have rep : ∃ b ∈ restore F Q q T, b % q = a := by
      rcases mem_union.mp ha with old | tail
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp old
        exact ⟨b, .inl hb, rfl⟩
      obtain ⟨b, hi, same⟩ := realize_tail pos reduced T tail
      exact ⟨b, .inr ⟨hi, same.symm ▸ tail⟩, same⟩
    obtain ⟨b, hb, rfl⟩ := rep
    rw [succ_nsmul]
    exact ⟨_, Set.add_mem_add hx hb, eq.add (Nat.mod_modEq b q).symm⟩

/-- Every listed residue is represented at all sufficiently large
heights in its congruence class. -/
theorem withTail_eventually (pos : 0 < q) (reduced : Q ⊆ range q)
    (T : ℕ) (mem : n ∈ withTail k q F Q) :
    ∃ L : ℕ, ∀ y ≥ L, y % q = n → y ∈ (k+1) • restore F Q q T := by
  obtain ⟨s, hs, rfl⟩ := mem_image.mp mem
  obtain ⟨a, ha, m, hm, rfl⟩ := mem_add.mp hs
  obtain ⟨x, hx, eq⟩ := realize_sum pos reduced T hm
  refine ⟨x + T, ?_⟩
  intro y hy same
  have diff : y-x ≡ a [MOD q] := by
    apply Nat.ModEq.add_left_cancel eq
    rw [Nat.add_sub_of_le (by omega), add_comm m]
    exact same
  have good : (y-x) % q ∈ Q := by
    change (y-x) % q = a % q at diff
    rw [diff, Nat.mod_eq_of_lt (mem_range.mp (reduced ha))]
    exact ha
  rw [succ_nsmul, Set.mem_add]
  exact ⟨x, hx, y-x, .inr ⟨by omega, good⟩, by omega⟩

private theorem no_common_residue (hh : 3 ≤ h) (hc : c < T)
    (pos : 0 < q) (reduced : Q ⊆ range q)
    (safe : Protected h (restore F Q q T) c) :
    Disjoint (residues q ({c % q} + withTail (h-3) q F Q))
      (withTail (h-2) q (F.erase c) Q) := by
  rw [disjoint_left]
  intro z left right
  obtain ⟨s, hs, ez⟩ := mem_image.mp left
  obtain ⟨a, ha, n, hn, rfl⟩ := mem_add.mp hs
  obtain rfl := mem_singleton.mp ha
  obtain ⟨L, l⟩ := withTail_eventually pos reduced T hn
  obtain ⟨R, r⟩ := withTail_eventually pos reduced T right
  have hnq : n < q := by
    obtain ⟨_, _, rfl⟩ := mem_image.mp hn
    exact Nat.mod_lt _ pos
  let y := n + (L+R)*q
  have eq : y % q = n := by
    unfold y
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hnq]
  have high : L+R ≤ y :=
    (Nat.le_mul_of_pos_right (L+R) pos).trans (Nat.le_add_left _ _)
  have same : (c+y) % q = z := by
    have yn : y ≡ n [MOD q] := by
      change y % q = n % q
      rw [eq, Nat.mod_eq_of_lt hnq]
    exact Eq.trans ((Nat.mod_modEq c q).symm.add yn) ez
  rw [show h-3+1 = h-2 by omega] at l
  rw [show h-2+1 = h-1 by omega, ← Tail.erased hc] at r
  exact safe y (l y (by omega) eq) (r (c+y) (by omega) same)

private theorem common_residue (hh : 3 ≤ h) (hc : c < T) (below : F ⊆ range T)
    (high : (h-1)*T < c+n) (left : n ∈ (h-2) • restore F Q q T)
    (right : c+n ∈ (h-1) • (restore F Q q T \ {c})) :
    (c+n) % q ∈ residues q ({c % q} + withTail (h-3) q F Q) ∧
    (c+n) % q ∈ withTail (h-2) q (F.erase c) Q := by
  rw [Tail.erased hc, show h-1 = h-2+1 by omega] at right
  rw [show h-1 = h-2+1 by omega] at high
  refine ⟨?_, large_residue ((erase_subset _ _).trans below) right high⟩
  rw [Nat.succ_mul] at high
  have large : (h-2)*T < n := by omega
  rw [show h-2 = h-3+1 by omega] at left large
  exact mem_image.mpr ⟨_, add_mem_add (mem_singleton_self _) (large_residue below left large),
    (Nat.mod_modEq c q).add (Nat.mod_modEq n q)⟩

theorem protected_finset_iff :
    Protected h (F : Set ℕ) c ↔ Disjoint ({c} + (h-2) • F) ((h-1) • F.erase c) := by
  rw [disjoint_left]
  constructor
  · intro safe _ left right
    obtain ⟨a, ha, n, hn, rfl⟩ := mem_add.mp left
    obtain rfl := mem_singleton.mp ha
    rw [Tail.sum_mem, coe_erase] at right
    exact safe n (Tail.sum_mem.mp hn) right
  intro apart n left right
  rw [← coe_erase, ← Tail.sum_mem] at right
  exact apart (add_mem_add (mem_singleton_self c) (Tail.sum_mem.mpr left)) right

/-- Protection is decidable by finite sumsets for every positive modulus
and every mark below the threshold. -/
theorem protected_restore_iff (hh : 3 ≤ h) (hc : c < T) (pos : 0 < q)
    (below : F ⊆ range T) (reduced : Q ⊆ range q) :
    Protected h (restore F Q q T) c ↔ TailTest h q T c F Q := by
  let D := (range ((h-1)*T+1)).filter fun x => x ∈ F ∨ T ≤ x ∧ x % q ∈ Q
  have sub : (D : Set ℕ) ⊆ restore F Q q T := fun _ hx => (mem_filter.mp hx).2
  constructor
  · intro safe
    refine ⟨protected_finset_iff.mp ?_, no_common_residue hh hc pos reduced safe⟩
    intro n left right
    exact safe n (Set.nsmul_subset_nsmul_left sub left)
      (Set.nsmul_subset_nsmul_left (Set.sdiff_subset_sdiff_left sub) right)
  rintro ⟨finite, apart⟩ n left right
  by_cases high : (h-1)*T < c+n
  · obtain ⟨l, r⟩ := common_residue hh hc below high left right
    exact disjoint_left.mp apart l r
  have same : ∀ x ≤ c+n, x ∈ restore F Q q T ↔ x ∈ (D : Set ℕ) :=
    fun x hx => ⟨fun mem => mem_filter.mpr ⟨mem_range.mpr (by omega), mem⟩, fun mem => sub mem⟩
  have l : n ∈ (h-2) • (D : Set ℕ) :=
    (prefix_sums fun x hx => same x (by omega)).mp left
  have r : c+n ∈ (h-1) • ((D : Set ℕ) \ {c}) :=
    (prefix_sums fun x hx => and_congr_left' (same x hx)).mp right
  exact protected_finset_iff.mpr finite n l r

end GrekosExact
