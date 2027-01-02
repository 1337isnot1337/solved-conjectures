import Conjectures.Erdos84CycleSets.LowerBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Sharpness of the weighted covering exponent

The last paragraph of `WEIGHT.md`. A Hamilton cycle and all chords among `O(√p)` consecutive
vertices give a graph with at least `n + p` edges and only `O(√p)` cycle lengths.
-/

set_option linter.style.header false

open Finset SimpleGraph

namespace Erdos84CycleSets

/-- The Hamilton cycle `0, 1, …, n - 1` and all edges among the first `r` vertices. -/
def blockGraph (n r : ℕ) : SimpleGraph (Fin n) :=
  fromRel fun i j => j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val + 1 = n) ∨ (i.val < r ∧ j.val < r)

variable {n r p : ℕ}

private lemma blockGraph_adj {i j : Fin n} : (blockGraph n r).Adj i j ↔ i ≠ j ∧
    ((j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val + 1 = n) ∨ (i.val < r ∧ j.val < r)) ∨
      (i.val = j.val + 1 ∨ (j.val = 0 ∧ i.val + 1 = n) ∨ (j.val < r ∧ i.val < r))) :=
  fromRel_adj _ _ _

private lemma blockGraph_isHamiltonian (hn : 3 ≤ n) : (blockGraph n r).IsHamiltonian := by
  intro _
  have hr : Rim (blockGraph n r) (fun k => if hk : k - 1 < n then ⟨k - 1, hk⟩ else ⟨0, by omega⟩)
      n := by
    refine ⟨hn, fun a ha b hb hab => ?_, fun a h3 h4 => ?_, ?_⟩
    · rw [Set.mem_Icc] at ha hb
      rw [dite_eq_left (by omega), dite_eq_left (by omega), Fin.mk.injEq] at hab
      omega
    · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      exact blockGraph_adj.2 ⟨fun h => by rw [Fin.mk.injEq] at h; omega,
        .inl (.inl (by simp only; omega))⟩
    · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      exact blockGraph_adj.2 ⟨fun h => by rw [Fin.mk.injEq] at h; omega,
        .inr (.inr (.inl ⟨rfl, show n - 1 + 1 = n by omega⟩))⟩
  obtain ⟨v, w, hw, hlen⟩ := (hr.path le_rfl (by omega) le_rfl).close (by omega) hr.wrap
  exact ⟨v, w, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.2
    ⟨hw, by rw [Fintype.card_fin]; omega⟩⟩

/-- The cycle lengths are at most `r` or at least `n - r`. -/
private lemma blockGraph_lengths {ℓ : ℕ} (h : ℓ ∈ cycleLengths (blockGraph n r)) :
    ℓ ≤ r ∨ n ≤ ℓ + r := by
  classical
  obtain ⟨v, w, hw, rfl⟩ := h
  have hcard : #w.support.toFinset = w.length := by
    have h1 : w.support.toFinset = w.support.tail.toFinset := by
      ext x
      rw [List.mem_toFinset, List.mem_toFinset]
      exact ⟨fun h => Walk.mem_support_iff _ |>.1 h |>.elim
        (fun h => h ▸ Walk.end_mem_tail_support hw.not_nil) id, List.mem_of_mem_tail⟩
    rw [h1, List.toFinset_card_of_nodup hw.support_nodup]
    simp
  by_cases hb : ∃ x ∈ w.support, r ≤ x.val
  · right
    obtain ⟨x, hx, hxr⟩ := hb
    -- outside the block the cycle contains both neighbours of each of its vertices
    have hnb : ∀ y ∈ w.support, r ≤ y.val → ∀ z : Fin n, z.val = y.val + 1 ∨ y.val = z.val + 1 →
        z ∈ w.support := by
      intro y hy hyr z hz
      obtain ⟨a, b, ha, hb, -, -, -, hab, -, ham, hbm⟩ := exists_cycle_split (hw.rotate hy)
      rw [Walk.mem_support_rotate_iff] at ham hbm
      have ha' := (blockGraph_adj.1 ha).2
      have hb' := (blockGraph_adj.1 hb).2
      have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have h1 : z.val = a.val ∨ z.val = b.val := by omega
      rcases h1 with h1 | h1
      · rwa [Fin.ext h1]
      · rwa [Fin.ext h1]
    have hup : ∀ k, ∀ h : x.val + k < n, (⟨x.val + k, h⟩ : Fin n) ∈ w.support := by
      intro k
      induction k with
      | zero => intro _; exact hx
      | succ k ih =>
        intro h
        exact hnb _ (ih (by omega)) (by simp only; omega) _ (.inl (by simp only; omega))
    have hdown : ∀ k, ∀ h : r + k ≤ x.val, (⟨x.val - k, by omega⟩ : Fin n) ∈ w.support := by
      intro k
      induction k with
      | zero => intro _; exact hx
      | succ k ih =>
        intro h
        exact hnb _ (ih (by omega)) (by simp only; omega) _ (.inr (by simp only; omega))
    have h1 : (univ.filter fun y : Fin n => r ≤ y.val) ⊆ w.support.toFinset := by
      intro y hy
      have hy := (mem_filter.1 hy).2
      rw [List.mem_toFinset]
      rcases le_total x.val y.val with h | h
      · have := hup (y.val - x.val) (by omega)
        rwa [show (⟨x.val + (y.val - x.val), _⟩ : Fin n) = y from Fin.ext (by simp only; omega)]
          at this
      · have := hdown (x.val - y.val) (by omega)
        rwa [show (⟨x.val - (x.val - y.val), _⟩ : Fin n) = y from Fin.ext (by simp only; omega)]
          at this
    have h2 := card_le_card h1
    have h3 : n - r ≤ #(univ.filter fun y : Fin n => r ≤ y.val) := by
      rw [← Nat.card_Ico]
      refine card_le_card_of_surjOn Fin.val fun k hk => ?_
      rw [coe_Ico, Set.mem_Ico] at hk
      exact ⟨⟨k, hk.2⟩, by simpa using hk.1, rfl⟩
    omega
  · left
    push Not at hb
    refine hcard.symm.le.trans (le_trans ?_ (card_range r).le)
    exact card_le_card_of_injOn Fin.val (fun x hx => by
      rw [coe_range, Set.mem_Iio]; exact hb x (List.mem_toFinset.1 hx)) Fin.val_injective.injOn

/-- The pairs `a < b < m`. -/
private def pairsBelow (m : ℕ) : Finset (ℕ × ℕ) :=
  ((range m).sigma fun b => range b).image fun x => (x.2, x.1)

private lemma mem_pairsBelow {m : ℕ} {x : ℕ × ℕ} : x ∈ pairsBelow m ↔ x.1 < x.2 ∧ x.2 < m := by
  simp only [pairsBelow, mem_image, mem_sigma, mem_range]
  constructor
  · rintro ⟨y, h, rfl⟩; exact ⟨h.2, h.1⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨x.2, x.1⟩, ⟨h2, h1⟩, rfl⟩

private lemma card_pairsBelow (m : ℕ) : #(pairsBelow m) * 2 = m * (m - 1) := by
  rw [pairsBelow, card_image_of_injective, card_sigma]
  · simp only [card_range]; exact sum_range_id_mul_two m
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]

private lemma blockGraph_edges (hnp : n + p ≤ n.choose 2) (hr : 2 * (r - 1 + p) ≤ r * (r - 1))
    (hr3 : 3 ≤ r) (hn : 0 < n) : n + p ≤ (blockGraph n r).edgeSet.ncard := by
  classical
  -- count pairs of vertices
  have key : ∀ E : Finset (ℕ × ℕ), (∀ x ∈ E, x.1 < x.2 ∧ x.2 < n ∧
      (x.2 = x.1 + 1 ∨ (x.1 = 0 ∧ x.2 + 1 = n) ∨ x.2 < r)) →
        #E ≤ (blockGraph n r).edgeSet.ncard := by
    intro E hE
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun x : ℕ × ℕ => if h : x.1 < n ∧ x.2 < n then
      s((⟨x.1, h.1⟩ : Fin n), ⟨x.2, h.2⟩) else s(⟨0, hn⟩, ⟨0, hn⟩)) (fun x hx => ?_) ?_
      (Set.toFinite _)
    · obtain ⟨h1, h2, h3⟩ := hE x hx
      rw [dite_eq_left ⟨by omega, h2⟩, mem_edgeSet]
      exact blockGraph_adj.2 ⟨fun h => by rw [Fin.mk.injEq] at h; omega, .inl (by simp only; omega)⟩
    · intro x hx y hy h
      obtain ⟨h1, h2, h3⟩ := hE x hx
      obtain ⟨h4, h5, h6⟩ := hE y hy
      simp only at h
      rw [dite_eq_left ⟨by omega, h2⟩, dite_eq_left ⟨by omega, h5⟩, Sym2.eq_iff] at h
      simp only [Fin.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
  rcases le_or_gt n r with h | h
  · refine le_trans ?_ (key (pairsBelow n) fun x hx => ?_)
    · have := card_pairsBelow n
      rw [Nat.choose_two_right] at hnp
      omega
    · have := mem_pairsBelow.1 hx
      omega
  · refine le_trans ?_ (key (pairsBelow r ∪ ((Ico (r - 1) (n - 1)).image fun i => (i, i + 1)) ∪
      {(0, n - 1)}) fun x hx => ?_)
    · have h1 := card_pairsBelow r
      rw [card_union_of_disjoint, card_union_of_disjoint, card_singleton,
        card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, Nat.card_Ico]
      · generalize r * (r - 1) = y at hr h1
        omega
      · refine disjoint_left.2 fun x hx hy => ?_
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
        have := mem_pairsBelow.1 hx
        rw [mem_Ico] at hi
        simp only at this
        omega
      · refine disjoint_singleton_right.2 fun hx => ?_
        rcases mem_union.1 hx with hx | hx
        · have := mem_pairsBelow.1 hx
          simp only at this; omega
        · obtain ⟨i, hi, h2⟩ := mem_image.1 hx
          rw [mem_Ico] at hi
          simp only [Prod.mk.injEq] at h2
          omega
    · rw [mem_union, mem_union, mem_singleton] at hx
      rcases hx with (hx | hx) | rfl
      · have := mem_pairsBelow.1 hx
        omega
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
        rw [mem_Ico] at hi
        exact ⟨Nat.lt_succ_self i, show i + 1 < n by omega, .inl rfl⟩
      · exact ⟨show 0 < n - 1 by omega, show n - 1 < n by omega,
          .inr (.inl ⟨rfl, show n - 1 + 1 = n by omega⟩)⟩

/-- **Sharpness of the weighted covering exponent** (`WEIGHT.md`). Let `1 ≤ p ≤ C(n, 2) - n`. If the
set of cycle lengths of every Hamiltonian graph on `n` vertices with at least `n + p` edges contains
a member of `𝓕`, then `∑ 2 ^ (-|S|) ≥ 2 ^ (-13 √p)`. -/
theorem weighted_cover_sharp (hp : 1 ≤ p) (hnp : n + p ≤ n.choose 2) (𝓕 : Finset (Finset ℕ))
    (h𝓕 : ∀ G : SimpleGraph (Fin n), G.IsHamiltonian → n + p ≤ G.edgeSet.ncard →
      ∃ S ∈ 𝓕, (S : Set ℕ) ⊆ cycleLengths G) :
    (2 : ℝ) ^ (-(13 * √(p : ℝ))) ≤ ∑ S ∈ 𝓕, (1 / 2 : ℝ) ^ #S := by
  classical
  have hn : 3 ≤ n := by
    by_contra! h
    have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp at hnp <;> omega
  set s := √(p : ℝ) with hs
  have hs2 : s ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by exact_mod_cast hp)
  set r := ⌈2 * s⌉₊ + 3 with hr
  have hr1 : (r : ℝ) ≤ 2 * s + 4 := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 2 * s by positivity)).le
    rw [hr]; push_cast; linarith
  have hr2 : 2 * s + 3 ≤ r := by
    have := Nat.le_ceil (2 * s)
    rw [hr]; push_cast; linarith
  have hr3 : 2 * (r - 1 + p) ≤ r * (r - 1) := by
    have h1 : (2 * ((r - 1 : ℕ) + p) : ℝ) ≤ r * (r - 1 : ℕ) := by
      rw [Nat.cast_sub (by omega), ← hs2]
      push_cast
      nlinarith
    exact_mod_cast h1
  obtain ⟨S, hS, hSG⟩ := h𝓕 (blockGraph n r) (blockGraph_isHamiltonian hn)
    (blockGraph_edges hnp hr3 (by omega) (by omega))
  have hSc : #S ≤ 2 * r + 1 := by
    have h1 : S ⊆ Icc 1 r ∪ Icc (n - r) n := by
      intro x hx
      have h2 := hSG (mem_coe.2 hx)
      have h3 := cycleLengths_subset_Icc _ h2
      have h4 := blockGraph_lengths h2
      rw [Set.mem_Icc] at h3
      rw [mem_union, mem_Icc, mem_Icc]
      omega
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [Nat.card_Icc, Nat.card_Icc] at h2
    omega
  have hS2 : (#S : ℝ) ≤ 13 * s := by
    have : (#S : ℝ) ≤ 2 * r + 1 := by exact_mod_cast hSc
    linarith
  calc (2 : ℝ) ^ (-(13 * s)) ≤ 2 ^ (-(#S : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (1 / 2 : ℝ) ^ #S := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    _ ≤ _ := single_le_sum (f := fun S => (1 / 2 : ℝ) ^ #S) (fun _ _ => by positivity) hS

end Erdos84CycleSets
