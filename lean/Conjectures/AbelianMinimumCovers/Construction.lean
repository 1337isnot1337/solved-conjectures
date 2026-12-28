import Conjectures.AbelianMinimumCovers.ExampleGroup

/-!
# Small covers for `p = 2`

* `Gq_four_containsAll`: the group `G_4` of order `2 ^ 7` contains all abelian groups of order `16`.
* `smallCover_containsAll`: the group `SmallCover m` contains all abelian groups of order `2 ^ m`.
  Its order `2 ^ (f m - ⌊m / 6⌋)` is computed in the main file from `f_eq_blocks`. For `m < 6` there
  are no blocks and the group is the abelian cover.
-/

namespace AbelianMinimumCovers

open Subgroup

/-- The product of four cyclic groups of orders `2 ^ a`, `2 ^ b`, `2 ^ c`, `2 ^ d`. -/
abbrev Quad (a b c d : ℕ) : Type := ((C (2 ^ a) × C (2 ^ b)) × C (2 ^ c)) × C (2 ^ d)

lemma embeds_fst (A : Type) [Group A] : Embeds (A × C (2 ^ 0)) A := by
  refine ⟨MonoidHom.fst _ _, fun x y h => Prod.ext h ?_⟩
  have : Subsingleton (C (2 ^ 0)) := inferInstanceAs (Subsingleton (ZMod 1))
  exact Subsingleton.elim _ _

/-- The vectors `(1)` of the written proof. -/
def Admissible (q a b c d : ℕ) : Prop :=
  (a ≤ q ∧ b ≤ 1 ∧ c = 0 ∧ d = 0) ∨ (a ≤ 2 ∧ b ≤ 2 ∧ c = 0 ∧ d = 0) ∨
    (a ≤ 2 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d = 0) ∨ (a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1)

lemma embeds_quad {q : ℕ} (hq : 3 ≤ q) {a b c d : ℕ} (h : Admissible q a b c d) :
    Embeds (Quad a b c d) (Gq q hq) := by
  have cy : ∀ {i j : ℕ}, i ≤ j → Embeds (C (2 ^ i)) (C (2 ^ j)) := fun h =>
    Embeds.cyclic Nat.prime_two h
  rcases h with ⟨ha, hb, rfl, rfl⟩ | ⟨ha, hb, rfl, rfl⟩ | ⟨ha, hb, hc, rfl⟩ | ⟨ha, hb, hc, hd⟩
  · exact (embeds_fst _).trans ((embeds_fst _).trans (((cy ha).prod (cy hb)).trans Gq.embeds_xu))
  · exact (embeds_fst _).trans ((embeds_fst _).trans (((cy ha).prod (cy hb)).trans Gq.embeds_ry))
  · exact (embeds_fst _).trans ((((cy ha).prod (cy hb)).prod (cy hc)).trans Gq.embeds_twu)
  · exact ((((cy ha).prod (cy hb)).prod (cy hc)).prod (cy hd)).trans Gq.embeds_swzu

/-- The group `G_4` contains all abelian groups of order `2 ^ 4`. -/
theorem Gq_four_containsAll : ContainsAllAbelian (2 ^ 4) (Gq 4 (by norm_num)) := by
  intro A _ hA
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨l, hl, hs, h⟩ := exists_exponents_of_card A hA
  refine h.trans (Embeds.trans (B := Quad (l 0) (l 1) (l 2) (l 3)) ?_ (embeds_quad _ ?_))
  · refine ⟨MonoidHom.mk' (fun x => (((x 0, x 1), x 2), x 3)) (fun x y => rfl), fun x y hxy => ?_⟩
    have h1 : (((x 0, x 1), x 2), x 3) = (((y 0, y 1), y 2), y 3) := hxy
    simp only [Prod.mk.injEq] at h1
    funext i
    fin_cases i
    · exact h1.1.1.1
    · exact h1.1.1.2
    · exact h1.1.2
    · exact h1.2
  · have h1 := hl (show 0 ≤ 1 by norm_num)
    have h2 := hl (show 1 ≤ 2 by norm_num)
    have h3 := hl (show 2 ≤ 3 by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
    unfold Admissible
    omega

/-- If a sequence is at least `1`, `2`, `3` on initial segments of lengths `a ≥ b ≥ c`, then its sum
is at least `a + b + c`. -/
lemma sum_ge_of_levels {l : ℕ → ℕ} {m a b c : ℕ} (ha : a ≤ m) (hba : b ≤ a) (hcb : c ≤ b)
    (h1 : ∀ k < a, 1 ≤ l k) (h2 : ∀ k < b, 2 ≤ l k) (h3 : ∀ k < c, 3 ≤ l k) :
    a + b + c ≤ ∑ k ∈ Finset.range m, l k := by
  have key : ∀ n ≤ m, ∑ k ∈ Finset.range m, (if k < n then 1 else 0) = n := by
    intro n hn
    rw [← Finset.card_filter]
    have : (Finset.range m).filter (fun k => k < n) = Finset.range n := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  calc a + b + c = ∑ k ∈ Finset.range m,
        ((if k < a then 1 else 0) + (if k < b then 1 else 0) + (if k < c then 1 else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, key a ha, key b (by omega),
          key c (by omega)]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 := h1 k
        have h2 := h2 k
        have h3 := h3 k
        split_ifs <;> omega

/-- The four indices of the `n`-th block, counted from `0`, where `n < m / 6`. -/
def blockIndex (m : ℕ) (n : ℕ) : Fin 4 → ℕ
  | 0 => m / 6 + n
  | 1 => m / 2 - 1 - n
  | 2 => m - 2 * (m / 6) + n
  | 3 => m - m / 6 + n

lemma blockIndex_lt {m n : ℕ} (hn : n < m / 6) (j : Fin 4) : blockIndex m n j < m := by
  fin_cases j <;> simp only [blockIndex] <;> omega

lemma blockIndex_injective {m n n' : ℕ} (hn : n < m / 6) (hn' : n' < m / 6) {j j' : Fin 4}
    (h : blockIndex m n j = blockIndex m n' j') : n = n' ∧ j = j' := by
  fin_cases j <;> fin_cases j' <;> simp only [blockIndex] at h <;>
    first
    | exact ⟨by omega, rfl⟩
    | (exfalso; omega)

/-- The exponent `q_n` of the `n`-th block. -/
def blockExp (m n : ℕ) : ℕ := m / (m / 6 + n + 1)

lemma three_le_blockExp {m n : ℕ} (hn : n < m / 6) : 3 ≤ blockExp m n := by
  rw [blockExp, Nat.le_div_iff_mul_le (Nat.succ_pos _)]
  omega

lemma sum_block {m n : ℕ} (hn : n < m / 6) :
    ∑ j : Fin 4, m / (blockIndex m n j + 1) = blockExp m n + 4 := by
  have h1 : m / (m / 2 - 1 - n + 1) = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have h2 : m / (m - 2 * (m / 6) + n + 1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have h3 : m / (m - m / 6 + n + 1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  simp only [Fin.sum_univ_four, blockIndex, h1, h2, h3, blockExp]

lemma block_admissible {l : ℕ → ℕ} {m n : ℕ} (hl : Antitone l)
    (hs : ∑ i ∈ Finset.range m, l i = m) (hn : n < m / 6) :
    Admissible (blockExp m n) (l (blockIndex m n 0)) (l (blockIndex m n 1))
      (l (blockIndex m n 2)) (l (blockIndex m n 3)) := by
  have hle : ∀ i < m, l i ≤ m / (i + 1) := fun i hi => by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), mul_comm]
    exact succ_mul_le_of_antitone hl hs hi
  have h0 := hle _ (blockIndex_lt hn 0)
  have h1 := hle _ (blockIndex_lt hn 1)
  have h2 := hle _ (blockIndex_lt hn 2)
  have h3 := hle _ (blockIndex_lt hn 3)
  simp only [blockIndex] at h0 h1 h2 h3 ⊢
  rw [show m / (m / 2 - 1 - n + 1) = 2 from Nat.div_eq_of_lt_le (by omega) (by omega)] at h1
  rw [show m / (m - 2 * (m / 6) + n + 1) = 1 from
    Nat.div_eq_of_lt_le (by omega) (by omega)] at h2
  rw [show m / (m - m / 6 + n + 1) = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)] at h3
  have hlev : ∀ {i v : ℕ}, v ≤ l i → ∀ k < i + 1, v ≤ l k := fun h k hk =>
    h.trans (hl (by omega))
  have hnone : ∀ {v : ℕ}, ∀ k < 0, v ≤ l k := fun k hk => absurd hk (Nat.not_lt_zero k)
  -- the four inequalities of the written proof
  have c1 : 1 ≤ l (m - m / 6 + n) → l (m / 6 + n) ≤ 1 := fun h => by
    by_contra h'
    have := sum_ge_of_levels (l := l) (m := m) (a := m - m / 6 + n + 1) (b := m / 6 + n + 1)
      (c := 0) (by omega) (by omega) (by omega) (hlev h) (hlev (by omega)) hnone
    omega
  have c2 : 1 ≤ l (m - 2 * (m / 6) + n) → l (m / 6 + n) ≤ 2 := fun h => by
    by_contra h'
    have := sum_ge_of_levels (l := l) (m := m) (a := m - 2 * (m / 6) + n + 1) (b := m / 6 + n + 1)
      (c := m / 6 + n + 1) (by omega) (by omega) (by omega) (hlev h) (hlev (by omega))
      (hlev (by omega))
    omega
  have c3 : 1 ≤ l (m - 2 * (m / 6) + n) → l (m / 2 - 1 - n) ≤ 1 := fun h => by
    by_contra h'
    have := sum_ge_of_levels (l := l) (m := m) (a := m - 2 * (m / 6) + n + 1)
      (b := m / 2 - 1 - n + 1) (c := 0) (by omega) (by omega) (by omega) (hlev h)
      (hlev (by omega)) hnone
    omega
  have c4 : 2 ≤ l (m / 2 - 1 - n) → l (m / 6 + n) ≤ 2 := fun h => by
    by_contra h'
    have := sum_ge_of_levels (l := l) (m := m) (a := m / 2 - 1 - n + 1)
      (b := m / 2 - 1 - n + 1) (c := m / 6 + n + 1) (by omega) (by omega) (by omega)
      (hlev (by omega)) (hlev h) (hlev (by omega))
    omega
  have d1 : l (m / 2 - 1 - n) ≤ l (m / 6 + n) := hl (by omega)
  have d3 : l (m - m / 6 + n) ≤ l (m - 2 * (m / 6) + n) := hl (by omega)
  unfold Admissible
  unfold blockExp
  omega

/-- The indices that are not used by the blocks. -/
def restIndex (m : ℕ) : Finset ℕ :=
  Finset.range m \ ((Finset.range (m / 6) ×ˢ (Finset.univ : Finset (Fin 4))).image
    fun a => blockIndex m a.1 a.2)

/-- The group `H` of the written proof. -/
abbrev SmallCover (m : ℕ) : Type :=
  (∀ n : Fin (m / 6), Gq (blockExp m n) (three_le_blockExp n.2)) ×
    (∀ i : restIndex m, C (2 ^ (m / (i.1 + 1))))

theorem smallCover_containsAll (m : ℕ) : ContainsAllAbelian (2 ^ m) (SmallCover m) := by
  intro A _ hA
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨l, hl, hs, h⟩ := exists_exponents_of_card A hA
  refine h.trans ?_
  choose φ hφ using fun n : Fin (m / 6) =>
    embeds_quad (three_le_blockExp n.2) (block_admissible hl hs n.2)
  have hrest : ∀ i : restIndex m, i.1 < m := fun i =>
    Finset.mem_range.1 (Finset.mem_sdiff.1 i.2).1
  choose ψ hψ using fun i : restIndex m =>
    Embeds.cyclic (a := l i.1) (b := m / (i.1 + 1)) Nat.prime_two (by
      rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), mul_comm]
      exact succ_mul_le_of_antitone hl hs (hrest i))
  let e : ∀ (n : Fin (m / 6)) (j : Fin 4), Fin m := fun n j =>
    ⟨blockIndex m n j, blockIndex_lt n.2 j⟩
  refine ⟨MonoidHom.mk' (fun x => (fun n => φ n (((x (e n 0), x (e n 1)), x (e n 2)), x (e n 3)),
    fun i => ψ i (x ⟨i.1, hrest i⟩))) ?_, ?_⟩
  · intro x y
    refine Prod.ext (funext fun n => ?_) (funext fun i => ?_)
    · exact map_mul (φ n) (((x (e n 0), x (e n 1)), x (e n 2)), x (e n 3))
        (((y (e n 0), y (e n 1)), y (e n 2)), y (e n 3))
    · exact map_mul (ψ i) _ _
  · intro x y hxy
    have h1 := fun n => hφ n (congrFun (congrArg Prod.fst hxy) n)
    have h2 := fun i => hψ i (congrFun (congrArg Prod.snd hxy) i)
    simp only [Prod.mk.injEq] at h1
    funext i
    by_cases hi : i.1 ∈ restIndex m
    · exact h2 ⟨i, hi⟩
    · have h3 : ∃ n < m / 6, ∃ j, blockIndex m n j = i := by
        simpa [restIndex] using hi
      obtain ⟨n, hn, j, hj⟩ := h3
      have h4 : i = e ⟨n, hn⟩ j := Fin.ext hj.symm
      rw [h4]
      have h5 := h1 ⟨n, hn⟩
      fin_cases j
      · exact h5.1.1.1
      · exact h5.1.1.2
      · exact h5.1.2
      · exact h5.2

lemma f_eq_blocks (m : ℕ) : f m = ∑ n ∈ Finset.range (m / 6), (blockExp m n + 4) +
    ∑ i ∈ restIndex m, m / (i + 1) := by
  have hinj : Set.InjOn (fun a : ℕ × Fin 4 => blockIndex m a.1 a.2)
      (Finset.range (m / 6) ×ˢ (Finset.univ : Finset (Fin 4)) : Finset (ℕ × Fin 4)) := by
    rintro ⟨n, j⟩ h ⟨n', j'⟩ h' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h h'
    obtain ⟨h1, h2⟩ := blockIndex_injective h.1 h'.1 heq
    exact Prod.ext h1 h2
  have hsub : (Finset.range (m / 6) ×ˢ (Finset.univ : Finset (Fin 4))).image
      (fun a => blockIndex m a.1 a.2) ⊆ Finset.range m := by
    intro i hi
    obtain ⟨⟨n, j⟩, h, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (blockIndex_lt (Finset.mem_range.1 (Finset.mem_product.1 h).1) j)
  rw [f_eq_sum_range, ← Finset.sum_sdiff hsub, add_comm]
  congr 1
  rw [Finset.sum_image hinj, Finset.sum_product]
  exact Finset.sum_congr rfl fun n hn => sum_block (Finset.mem_range.1 hn)

end AbelianMinimumCovers
