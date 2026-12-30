import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Thompson's group `F`

`thompsonF` is Thompson's group `F`: the increasing piecewise linear homeomorphisms of `[0, 1]` with
finitely many break points, all of them dyadic rationals, and with slopes that are powers of 2.  We extend
the homeomorphisms by the identity to `ℝ`.  This file defines `F` and shows that
the elements of `F` supported in an interval `[u, v]` with `0 ≤ u` and `v ≤ 1` act transitively on the
dyadic rationals in `(u, v)` (`exists_map_eq`).  The facts on the commutator subgroup `Q` that Section 3 of
the written proof uses are in `ThompsonPerfect`.
-/

namespace SimpleElementaryGroupsRank

open Set Filter Topology

/-- The ring `ℤ[1/2]` of dyadic rationals. -/
def dy : Subring ℝ where
  carrier := {x | ∃ (m : ℤ) (n : ℕ), x = m / 2 ^ n}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    refine ⟨m * 2 ^ n' + m' * 2 ^ n, n + n', ?_⟩
    push_cast
    rw [pow_add]
    field_simp
  mul_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    refine ⟨m * m', n + n', ?_⟩
    push_cast
    rw [pow_add]
    field_simp
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨-m, n, by push_cast; ring⟩

theorem half_mem : (2⁻¹ : ℝ) ∈ dy := ⟨1, 1, by norm_num⟩

theorem two_mem : (2 : ℝ) ∈ dy := ⟨2, 0, by norm_num⟩

theorem zpow_mem_dy (n : ℤ) : (2 : ℝ) ^ n ∈ dy := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact pow_mem two_mem k
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem half_mem k

instance : Countable dy := by
  have : (dy : Set ℝ) ⊆ range fun p : ℤ × ℕ => (p.1 : ℝ) / 2 ^ p.2 := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨(m, n), rfl⟩
  exact ((countable_range _).mono this).to_subtype

theorem exists_dy_btwn {x y : ℝ} (h : x < y) : ∃ d ∈ dy, x < d ∧ d < y := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.2 h) (by norm_num : (2⁻¹ : ℝ) < 1)
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [inv_pow] at hn
  refine ⟨(⌊x * 2 ^ n⌋ + 1 : ℤ) / 2 ^ n, ⟨_, n, rfl⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ h2]
    push_cast
    exact Int.lt_floor_add_one _
  · have h3 := Int.floor_le (x * 2 ^ n)
    have h4 : ((⌊x * 2 ^ n⌋ + 1 : ℤ) : ℝ) / 2 ^ n ≤ x + (2 ^ n)⁻¹ := by
      rw [div_le_iff₀ h2, add_mul, inv_mul_cancel₀ h2.ne']
      push_cast
      linarith
    linarith

/-! ### Piecewise linear maps -/

/-- `f` is linear with a power of 2 as its slope on each interval `[a, b]` with no element of `S` in
`(a, b)`. -/
def PL (f : ℝ ≃o ℝ) (S : Finset ℝ) : Prop :=
  ∀ a b, a < b → (∀ s ∈ S, s ≤ a ∨ b ≤ s) → ∃ n : ℤ, ∀ x ∈ Icc a b, f x = f a + 2 ^ n * (x - a)

theorem PL.mul {f g : ℝ ≃o ℝ} {S T : Finset ℝ} (hf : PL f S) (hg : PL g T) :
    PL (f * g) (T ∪ S.image g.symm) := by
  intro a b hab h
  obtain ⟨n, hn⟩ := hg a b hab fun s hs => h s (Finset.mem_union_left _ hs)
  obtain ⟨m, hm⟩ := hf (g a) (g b) (g.lt_iff_lt.2 hab) fun s hs => by
    have := h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))
    rwa [g.symm_apply_le, g.le_symm_apply] at this
  refine ⟨m + n, fun x hx => ?_⟩
  change f (g x) = f (g a) + _
  rw [hm (g x) ⟨g.monotone hx.1, g.monotone hx.2⟩, hn x hx, zpow_add₀ two_ne_zero]
  ring

theorem PL.inv {f : ℝ ≃o ℝ} {S : Finset ℝ} (hf : PL f S) : PL f⁻¹ (S.image f) := by
  intro a b hab h
  obtain ⟨n, hn⟩ := hf (f.symm a) (f.symm b) (f.symm.lt_iff_lt.2 hab) fun s hs => by
    have := h _ (Finset.mem_image_of_mem _ hs)
    rwa [f.le_symm_apply, f.symm_apply_le]
  refine ⟨-n, fun x hx => ?_⟩
  change f.symm x = f.symm a + _
  have h1 := hn (f.symm x) ⟨f.symm.monotone hx.1, f.symm.monotone hx.2⟩
  rw [f.apply_symm_apply, f.apply_symm_apply] at h1
  have h2 : (2 : ℝ) ^ n ≠ 0 := zpow_ne_zero _ two_ne_zero
  rw [zpow_neg]
  field_simp
  linarith

theorem PL.map_dy {f : ℝ ≃o ℝ} {S : Finset ℝ} (hf : PL f S) (hS : ∀ s ∈ S, s ∈ dy)
    (h0 : ∀ x ≤ 0, f x = x) : ∀ x ∈ dy, f x ∈ dy := by
  intro x
  obtain ⟨n, hn⟩ : ∃ n, (S.filter (· < x)).card ≤ n := ⟨_, le_rfl⟩
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  intro hx
  rcases le_or_gt x 0 with hx0 | hx0
  · rwa [h0 x hx0]
  obtain ⟨s, hs, hmax⟩ := (insert 0 (S.filter (· < x))).exists_max_image id ⟨0, by simp⟩
  have hsx : s < x := by
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hx0
    · exact (Finset.mem_filter.1 hs).2
  obtain ⟨m, hm⟩ := hf s x hsx fun t ht => by
    by_contra h
    push Not at h
    exact absurd (hmax t (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨ht, h.2⟩))) (not_le.2 h.1)
  have hfs : s ∈ dy ∧ f s ∈ dy := by
    rcases Finset.mem_insert.1 hs with rfl | hs
    · rw [h0 0 le_rfl]; exact ⟨dy.zero_mem, dy.zero_mem⟩
    · have hs1 := hS s (Finset.mem_filter.1 hs).1
      refine ⟨hs1, ih _ ?_ s le_rfl hs1⟩
      refine lt_of_lt_of_le (Finset.card_lt_card ?_) hn
      refine Finset.ssubset_iff_of_subset (fun t ht => ?_) |>.2 ⟨s, hs, by simp⟩
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨ht.1, ht.2.trans hsx⟩
  rw [hm x ⟨hsx.le, le_rfl⟩]
  exact dy.add_mem hfs.2 (dy.mul_mem (zpow_mem_dy m) (dy.sub_mem hx hfs.1))

/-- Thompson's group `F`. -/
def thompsonF : Subgroup (ℝ ≃o ℝ) where
  carrier := {f | (∀ x, x ≤ 0 ∨ 1 ≤ x → f x = x) ∧ ∃ S : Finset ℝ, (∀ s ∈ S, s ∈ dy) ∧ PL f S}
  one_mem' := ⟨fun _ _ => rfl, ∅, by simp, fun a b _ _ => ⟨0, fun x _ => by
    change x = a + _
    simp⟩⟩
  inv_mem' := by
    rintro f ⟨h, S, hS, hf⟩
    refine ⟨fun x hx => f.symm_apply_eq.2 (h x hx).symm, S.image f, fun s hs => ?_, hf.inv⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    exact hf.map_dy hS (fun x hx => h x (.inl hx)) t (hS t ht)
  mul_mem' := by
    rintro f g ⟨h, S, hS, hf⟩ ⟨h', T, hT, hg⟩
    refine ⟨fun x hx => by change f (g x) = x; rw [h' x hx, h x hx], _, fun s hs => ?_, hf.mul hg⟩
    rcases Finset.mem_union.1 hs with hs | hs
    · exact hT s hs
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
      refine hg.inv.map_dy (fun s hs => ?_) (fun x hx => g.symm_apply_eq.2 (h' x (.inl hx)).symm) t
        (hS t ht)
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hs
      exact hg.map_dy hT (fun x hx => h' x (.inl hx)) r (hT r hr)

theorem map_dy_of_mem {f : ℝ ≃o ℝ} (hf : f ∈ thompsonF) {x : ℝ} (hx : x ∈ dy) : f x ∈ dy := by
  obtain ⟨h, S, hS, h'⟩ := hf
  exact h'.map_dy hS (fun x hx => h x (.inl hx)) x hx

/-! ### The basic elements -/

/-- The map with slopes `2, 1, 1/2` on the intervals between `u, u + l, u + 2l, u + 4l`. -/
noncomputable def bas (u l : ℝ) (hl : 0 < l) : ℝ ≃o ℝ where
  toFun x := if x ≤ u then x else if x ≤ u + l then 2 * x - u else if x ≤ u + 2 * l then x + l else
    if x ≤ u + 4 * l then (x + u) / 2 + 2 * l else x
  invFun x := if x ≤ u then x else if x ≤ u + 2 * l then (x + u) / 2 else
    if x ≤ u + 3 * l then x - l else if x ≤ u + 4 * l then 2 * x - u - 4 * l else x
  left_inv x := by
    dsimp only
    split_ifs <;> linarith
  right_inv x := by
    dsimp only
    split_ifs <;> linarith
  map_rel_iff' {x y} := by
    refine StrictMono.le_iff_le (f := fun x => if x ≤ u then x else if x ≤ u + l then 2 * x - u else
      if x ≤ u + 2 * l then x + l else if x ≤ u + 4 * l then (x + u) / 2 + 2 * l else x) ?_
    intro x y hxy
    dsimp only
    split_ifs <;> linarith

theorem bas_apply (u l : ℝ) (hl : 0 < l) (x : ℝ) : bas u l hl x =
    if x ≤ u then x else if x ≤ u + l then 2 * x - u else if x ≤ u + 2 * l then x + l else
      if x ≤ u + 4 * l then (x + u) / 2 + 2 * l else x := rfl

theorem bas_of_out {u l : ℝ} (hl : 0 < l) {x : ℝ} (hx : x ≤ u ∨ u + 4 * l ≤ x) :
    bas u l hl x = x := by
  rw [bas_apply]
  rcases hx with hx | hx <;> split_ifs <;> linarith

theorem bas_mem {u l : ℝ} (hl : 0 < l) (hu : u ∈ dy) (hl' : l ∈ dy) (h0 : 0 ≤ u)
    (h1 : u + 4 * l ≤ 1) : bas u l hl ∈ thompsonF := by
  have h4 : (4 : ℝ) ∈ dy := ⟨4, 0, by norm_num⟩
  refine ⟨fun x hx => bas_of_out hl (hx.imp (fun h => h.trans h0) fun h => h1.trans h),
    {u, u + l, u + 2 * l, u + 4 * l}, ?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    exacts [hu, dy.add_mem hu hl', dy.add_mem hu (dy.mul_mem two_mem hl'),
      dy.add_mem hu (dy.mul_mem h4 hl')]
  · intro a b hab h
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have key : ∀ n : ℤ, ∀ c d : ℝ, (∀ x ∈ Icc a b, bas u l hl x = c * x + d) → c = 2 ^ n →
        ∃ n : ℤ, ∀ x ∈ Icc a b, bas u l hl x = bas u l hl a + 2 ^ n * (x - a) :=
      fun n c d h hc => ⟨n, fun x hx => by rw [h x hx, h a ⟨le_rfl, hab.le⟩, ← hc]; ring⟩
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · rcases h3 with h3 | h3
        · rcases h4 with h4 | h4
          · exact key 0 1 0 (fun x hx => by
              rw [bas_of_out hl (.inr (h4.trans hx.1))]; ring) (by norm_num)
          · refine key (-1) (1 / 2) (u / 2 + 2 * l) (fun x hx => ?_) (by norm_num)
            have := hx.1; have := hx.2
            rw [bas_apply]; split_ifs <;> linarith
        · refine key 0 1 l (fun x hx => ?_) (by norm_num)
          have := hx.1; have := hx.2
          rw [bas_apply]; split_ifs <;> linarith
      · refine key 1 2 (-u) (fun x hx => ?_) (by norm_num)
        have := hx.1; have := hx.2
        rw [bas_apply]; split_ifs <;> linarith
    · exact key 0 1 0 (fun x hx => by rw [bas_of_out hl (.inl (hx.2.trans h1))]; ring) (by norm_num)

/-- Transitivity of the elements of `F` with support in a dyadic interval. -/
theorem exists_map_lt {u v p q : ℝ} (hv1 : v ≤ 1) (hu0 : 0 ≤ u) (hp : p ∈ dy) (hq : q ∈ dy)
    (hup : u < p) (hpq : p < q) (hqv : q < v) :
    ∃ h ∈ thompsonF, (∀ x, x ≤ u ∨ v ≤ x → h x = x) ∧ h p = q := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_min (div_pos (sub_pos.2 hup) (sub_pos.2 hpq))
    (div_pos (sub_pos.2 hqv) (mul_pos three_pos (sub_pos.2 hpq)))) (by norm_num : (2⁻¹ : ℝ) < 1)
  rw [lt_min_iff, lt_div_iff₀ (sub_pos.2 hpq),
    lt_div_iff₀ (mul_pos three_pos (sub_pos.2 hpq))] at hk
  let l : ℝ := 2⁻¹ ^ k * (q - p)
  have hl : 0 < l := mul_pos (by positivity) (sub_pos.2 hpq)
  have hl' : l ∈ dy := dy.mul_mem (pow_mem half_mem k) (dy.sub_mem hq hp)
  have h1 : l < p - u := hk.1
  have h2 : 3 * l < v - q := by have := hk.2; simp only [l]; linarith
  have h3 : ((2 ^ k : ℕ) : ℝ) * l = q - p := by
    simp only [l]; push_cast
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
  have key : ∀ j : ℕ, j ≤ 2 ^ k → ∃ h ∈ thompsonF, (∀ x, x ≤ u ∨ v ≤ x → h x = x) ∧
      h p = p + j * l := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨1, one_mem _, fun _ _ => rfl, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨h, hh, hs, hhp⟩ := ih (by omega)
      have hj1 : ((j + 1 : ℕ) : ℝ) * l ≤ q - p := by
        rw [← h3]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hl.le
      push_cast at hj1
      have hj0 : 0 ≤ (j : ℝ) * l := by positivity
      have hjd : (j : ℝ) ∈ dy := natCast_mem dy j
      refine ⟨bas (p + j * l - l) l hl * h, mul_mem (bas_mem hl (dy.sub_mem (dy.add_mem hp
        (dy.mul_mem hjd hl')) hl') hl' (by linarith) (by linarith)) hh, fun x hx => ?_, ?_⟩
      · change bas _ l hl (h x) = x
        rw [hs x hx]
        exact bas_of_out hl (hx.imp (fun h => by linarith) fun h => by linarith)
      · change bas _ l hl (h p) = _
        rw [hhp, bas_apply]
        push_cast
        split_ifs <;> linarith
  obtain ⟨h, hh, hs, hp'⟩ := key _ le_rfl
  exact ⟨h, hh, hs, by rw [hp', h3]; ring⟩

theorem exists_map_eq {u v p q : ℝ} (hv1 : v ≤ 1) (hu0 : 0 ≤ u) (hp : p ∈ dy) (hq : q ∈ dy)
    (hup : u < p) (huq : u < q) (hpv : p < v) (hqv : q < v) :
    ∃ h ∈ thompsonF, (∀ x, x ≤ u ∨ v ≤ x → h x = x) ∧ h p = q := by
  rcases lt_trichotomy p q with h | rfl | h
  · exact exists_map_lt hv1 hu0 hp hq hup h hqv
  · exact ⟨1, one_mem _, fun _ _ => rfl, rfl⟩
  · obtain ⟨g, hg, hs, hgq⟩ := exists_map_lt hv1 hu0 hq hp huq h hpv
    exact ⟨g⁻¹, inv_mem hg, fun x hx => g.symm_apply_eq.2 (hs x hx).symm,
      g.symm_apply_eq.2 hgq.symm⟩

end SimpleElementaryGroupsRank
