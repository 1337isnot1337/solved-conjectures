import WildFiveAverage

/-!
# Colour frequencies on eleven vertices

Suppose every seven-set has at least eight collisions. The nine-set bound
then forces at least 50 collisions on ten vertices and 79 on eleven.
A vertex meeting every colour used at least four times shows that there
are exactly five colours used five times and ten used three times.
-/

namespace WildFour.Factorization.Eleven
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] {F : Factorization V C} {O : Finset V}

/-- A hypothetical eleven-set with no seven-set of weight at most seven. -/
structure Dense (F : Factorization V C) (O : Finset V) : Prop where
  size : O.card = 11
  palette : Fintype.card C = 15
  range : ∀ c, (F.ends O c).card = 6 ∨ (F.ends O c).card = 8 ∨ (F.ends O c).card = 10
  seven : ∀ B ⊆ O, B.card = 7 → 8 ≤ (F.collisions B).card

variable (F O) in
def colours (n : ℕ) : Finset C := univ.filter fun c => (F.ends O c).card = n

variable (F O) in
def hit (x : V) : Finset C := univ.filter fun c => F.mate c x ∈ O

@[simp] theorem mem_colours {c : C} {n : ℕ} :
    c ∈ colours F O n ↔ (F.ends O c).card = n := by simp [colours]

@[simp] theorem mem_hit {c : C} {x : V} :
    c ∈ hit F O x ↔ F.mate c x ∈ O := by simp [hit]

theorem hit_card (F : Factorization V C) {x : V} (hx : x ∈ O) :
    (hit F O x).card = O.card - 1 := by
  rw [← card_erase_of_mem hx]
  refine card_bij (fun c _ => F.mate c x) ?_ ?_ ?_
  · exact fun c h => mem_erase.mpr ⟨F.ne c x, mem_hit.mp h⟩
  · exact fun _ _ _ _ he => F.colour_mate_inj x he
  intro y hy
  obtain ⟨hne, hy⟩ := mem_erase.mp hy
  have he := (F.edge (F.colour x y) x y hne.symm).mp rfl
  exact ⟨F.colour x y, mem_hit.mpr (he.symm ▸ hy), he⟩

omit [Fintype C] in
theorem erase_ends (F : Factorization V C) {x : V} (hx : x ∈ O) (c : C) :
    (F.ends O c).card =
      (F.ends (O.erase x) c).card + if F.mate c x ∈ O then 2 else 0 := by
  simpa only [insert_erase hx, mem_erase, F.ne c x, ne_eq, not_false_eq_true, true_and]
    using F.insert_count (notMem_erase x O) c

variable [DecidableEq C] in
theorem gaps (F : Factorization V C) (O : Finset V) (n : ℕ) :
    ∑ x ∈ O, (colours F O n \ hit F O x).card = (colours F O n).card * (O.card - n) := by
  simp_rw [← filter_notMem_eq_sdiff, mem_hit, card_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro c hc
  rw [← card_filter]
  have h := card_filter_add_card_filter_not (s := O) (fun x => F.mate c x ∈ O)
  have hn := mem_colours.mp hc
  unfold ends at hn
  omega

namespace Dense

variable (d : Dense F O)
include d

theorem ten {X : Finset V} (sub : X ⊆ O) (size : X.card = 10) :
    50 ≤ (F.collisions X).card := by
  have low : (∑ _ ∈ X.powersetCard 9, (30 : ℕ)) ≤
      ∑ Y ∈ X.powersetCard 9, (F.collisions Y).card := by
    apply sum_le_sum
    intro Y hY
    obtain ⟨yx, sy⟩ := mem_powersetCard.mp hY
    exact F.nine_lower_bound d.seven (yx.trans sub) sy
  rw [sum_const, nsmul_eq_mul, card_powersetCard, F.collision_sum _ _ (by decide), size,
    show Nat.choose 10 9 = 10 by decide, show Nat.choose (10 - 4) (9 - 4) = 6 by decide] at low
  omega

theorem lower : 79 ≤ (F.collisions O).card := by
  have low : (∑ _ ∈ O.powersetCard 10, (50 : ℕ)) ≤
      ∑ X ∈ O.powersetCard 10, (F.collisions X).card := by
    apply sum_le_sum
    intro X hX
    exact d.ten (mem_powersetCard.mp hX).1 (mem_powersetCard.mp hX).2
  rw [sum_const, nsmul_eq_mul, card_powersetCard, F.collision_sum _ _ (by decide), d.size,
    show Nat.choose 11 10 = 11 by decide, show Nat.choose (11 - 4) (10 - 4) = 7 by decide] at low
  omega

theorem frequencies :
    (colours F O 8).card + 2 * (colours F O 10).card = 10 ∧
    (F.collisions O).card = 75 + (colours F O 10).card := by
  have sizes (c : C) : (F.ends O c).card = 6 +
      2 * (if (F.ends O c).card = 8 then 1 else 0) +
      4 * (if (F.ends O c).card = 10 then 1 else 0) := by
    rcases d.range c with h | h | h <;> rw [h] <;> decide
  have weights (c : C) : (F.ends O c).card * ((F.ends O c).card - 2) =
      24 + 24 * (if (F.ends O c).card = 8 then 1 else 0) +
      56 * (if (F.ends O c).card = 10 then 1 else 0) := by
    rcases d.range c with h | h | h <;> rw [h] <;> decide
  have s := sum_congr (s₁ := univ) rfl (fun c _ => sizes c)
  have w := sum_congr (s₁ := univ) rfl (fun c _ => weights c)
  rw [F.mass, d.size] at s
  rw [← F.collision_mass] at w
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← card_filter, ← card_filter,
    sum_const, nsmul_eq_mul, card_univ, d.palette] at s w
  unfold colours
  omega

/-- Deleting a vertex meeting all four- and five-edge colours loses
two collisions per incident colour, plus another ten in all. -/
theorem lose {x : V} (hx : x ∈ O) (full : ∀ c, (F.ends O c).card ≠ 6 → F.mate c x ∈ O) :
    (F.collisions O).card = (F.collisions (O.erase x)).card + 30 := by
  have cost (c : C) : (F.ends O c).card * ((F.ends O c).card - 2) =
      (F.ends (O.erase x) c).card * ((F.ends (O.erase x) c).card - 2) +
      16 * (if F.mate c x ∈ O then 1 else 0) +
      8 * (if (F.ends O c).card = 8 then 1 else 0) +
      16 * (if (F.ends O c).card = 10 then 1 else 0) := by
    have he := erase_ends F hx c
    have hh := full c
    rcases d.range c with h | h | h <;> rw [h] at he hh ⊢ <;>
      by_cases hm : F.mate c x ∈ O <;> simp [hm] at he hh ⊢ <;>
      have h' : (F.ends (O.erase x) c).card = 4 ∨ (F.ends (O.erase x) c).card = 6 ∨
          (F.ends (O.erase x) c).card = 8 := by omega
    all_goals rcases h' with e | e | e <;> rw [e] at he ⊢ <;> omega
  have total := sum_congr (s₁ := univ) rfl (fun c _ => cost c)
  rw [← F.collision_mass, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← F.collision_mass,
    ← mul_sum, ← mul_sum, ← mul_sum, ← card_filter, ← card_filter, ← card_filter] at total
  have fr := d.frequencies.1
  have h := hit_card F hx
  rw [d.size] at h
  unfold colours at fr
  unfold hit at h
  omega

theorem counts :
    (colours F O 10).card = 5 ∧ (colours F O 8).card = 0 ∧ (F.collisions O).card = 80 := by
  classical
  obtain ⟨f, w⟩ := d.frequencies
  have low := d.lower
  have ex : ∃ x ∈ O, ∀ c, (F.ends O c).card ≠ 6 → F.mate c x ∈ O := by
    by_contra none
    have all : (∑ _ ∈ O, (1 : ℕ)) ≤
        ∑ x ∈ O, ((colours F O 8 \ hit F O x).card + (colours F O 10 \ hit F O x).card) := by
      apply sum_le_sum
      intro x hx
      by_contra zero
      apply none
      refine ⟨x, hx, ?_⟩
      intro c ne
      by_contra miss
      rcases d.range c with h | h | h
      · exact ne h
      · have := card_pos.mpr (show (colours F O 8 \ hit F O x).Nonempty from
          ⟨c, mem_sdiff.mpr ⟨mem_colours.mpr h, fun m => miss (mem_hit.mp m)⟩⟩)
        omega
      · have := card_pos.mpr (show (colours F O 10 \ hit F O x).Nonempty from
          ⟨c, mem_sdiff.mpr ⟨mem_colours.mpr h, fun m => miss (mem_hit.mp m)⟩⟩)
        omega
    rw [sum_const, nsmul_eq_mul, sum_add_distrib, gaps, gaps, d.size] at all
    omega
  obtain ⟨x, hx, full⟩ := ex
  have := d.ten (erase_subset x O) (by rw [card_erase_of_mem hx, d.size])
  have := d.lose hx full
  omega

theorem dichotomy (c : C) : (F.ends O c).card = 6 ∨ (F.ends O c).card = 10 := by
  rcases d.range c with h | h | h
  · exact Or.inl h
  · have := card_pos.mpr (show (colours F O 8).Nonempty from ⟨c, mem_colours.mpr h⟩)
    have := d.counts.2.1
    omega
  · exact Or.inr h

theorem threes : (colours F O 6).card = 10 := by
  have eq : colours F O 6 = univ.filter (fun c => ¬(F.ends O c).card = 10) := by
    ext c
    simp only [mem_colours, mem_filter, mem_univ, true_and]
    have := d.dichotomy c
    omega
  rw [eq]
  have h := card_filter_add_card_filter_not (s := univ) (fun c => (F.ends O c).card = 10)
  rw [card_univ, d.palette] at h
  have high := d.counts.1
  unfold colours at high
  omega

end Dense
end WildFour.Factorization.Eleven
