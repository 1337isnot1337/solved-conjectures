import Conjectures.AbelianMinimumCovers.Construction

/-!
# Groups that contain all abelian groups of order `p ^ m`

Cameron, Craven, Dorbidi, Harper and Sambale showed that the smallest abelian group that contains
every abelian group of order `p ^ m` has order `p ^ f m`, where `f m = ∑ i = 1, …, m, ⌊m / i⌋`.
Cameron asks (Problem 26, Subproblem 2) whether no smaller non-abelian group can contain all abelian
groups of order `p ^ m`. This file proves the results of `results/abelian-minimum-covers`.

* `theorem_one`: for `q ≥ 3` the least order of a finite group that contains `C_{2^q}`, `C_4^2` and
  `C_2^4` is `2 ^ (q + 3)`, and the least order of an abelian one is `2 ^ (q + 4)`.
* `theorem_two`: the exponents `g m` for `p = 2`.
* `exists_minimum_abelian_cover` (in `Families`): Theorem 3.
* `no_smaller_nonabelian_two_iff`, `noSmallerNonabelian_of_lt_prime`,
  `noSmallerNonabelian_of_odd`: the answers to the question.

The case of odd `p` and `m ≤ 5` is proved without the theorem of Konvisser and Jonah that the written
proof cites.
-/

namespace AbelianMinimumCovers

open Subgroup

universe u

/-! ### The least order of an abelian cover -/

/-- The least order of a finite abelian group that contains all abelian groups of order `p ^ m` is
`p ^ f m`. -/
theorem isLeast_abelian_cover {p : ℕ} (hp : p.Prime) (m : ℕ) :
    IsLeast {n | ∃ (K : Type) (_ : CommGroup K) (_ : Finite K),
      ContainsAllAbelian (p ^ m) K ∧ Nat.card K = n} (p ^ f m) := by
  constructor
  · have : ∀ i : Fin m, Finite (C (p ^ (m / (i + 1)))) := fun i =>
      have : NeZero (p ^ (m / (i.1 + 1))) := ⟨(pow_pos hp.pos _).ne'⟩
      inferInstanceAs (Finite (ZMod (p ^ (m / (i.1 + 1)))))
    exact ⟨AbelianCover p m, inferInstance, inferInstance, containsAll_product hp m,
      card_abelianCover p m⟩
  · rintro _ ⟨K, _, _, h, rfl⟩
    exact card_ge_of_abelian hp m K mul_comm h

/-! ### Theorem 1 -/

/-- `G` contains `C_{2^q}`, `C_4 × C_4` and `C_2^4`. -/
def IsFamilyCover (q : ℕ) (G : Type u) [Group G] : Prop :=
  Embeds (C (2 ^ q)) G ∧ Embeds (C 4 × C 4) G ∧ Embeds (Fin 4 → C 2) G

theorem IsFamilyCover.card_ge {q : ℕ} (hq : 1 ≤ q) {G : Type u} [Group G] [Finite G]
    (h : IsFamilyCover q G) : 2 ^ (q + 3) ≤ Nat.card G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := h.1.exists_orderOf
  obtain ⟨E, hE, hEc⟩ := exists_elementary_of_embeds (p := 2) (m := 4) h.2.2
  have := card_ge_of_cyclic_elementary hq hx hE hEc
  rwa [show q - 1 + 4 = q + 3 by omega] at this

theorem isFamilyCover_Gq (q : ℕ) (hq : 3 ≤ q) : IsFamilyCover q (Gq q hq) := by
  refine ⟨Embeds.trans ⟨MonoidHom.inl _ _, fun a b h => (Prod.mk.inj h).1⟩ Gq.embeds_xu,
    Gq.embeds_ry, Embeds.trans ?_ Gq.embeds_swzu⟩
  refine ⟨MonoidHom.mk' (fun x => (((x 0, x 1), x 2), x 3)) (fun x y => rfl), fun x y hxy => ?_⟩
  have h1 : (((x 0, x 1), x 2), x 3) = (((y 0, y 1), y 2), y 3) := hxy
  simp only [Prod.mk.injEq] at h1
  funext i
  fin_cases i
  · exact h1.1.1.1
  · exact h1.1.1.2
  · exact h1.1.2
  · exact h1.2

/-- The group `G_q` has order `2 ^ (q + 3)`. -/
theorem card_Gq (q : ℕ) (hq : 3 ≤ q) : Nat.card (Gq q hq) = 2 ^ (q + 3) :=
  le_antisymm (card_Gq_le q hq) ((isFamilyCover_Gq q hq).card_ge (by omega))

/-- **Lemma 1.** The subgroups of `G_q` used in the construction. -/
theorem lemma_one (q : ℕ) (hq : 3 ≤ q) :
    Embeds (C (2 ^ q) × C 2) (Gq q hq) ∧ Embeds (C 4 × C 4) (Gq q hq) ∧
      Embeds ((C 4 × C 2) × C 2) (Gq q hq) ∧ Embeds (((C 2 × C 2) × C 2) × C 2) (Gq q hq) :=
  ⟨Gq.embeds_xu, Gq.embeds_ry, Gq.embeds_twu, Gq.embeds_swzu⟩

theorem IsFamilyCover.card_ge_of_abelian {q : ℕ} (hq : 3 ≤ q) {G : Type u} [Group G] [Finite G]
    (hG : ∀ a b : G, a * b = b * a) (h : IsFamilyCover q G) : 2 ^ (q + 4) ≤ Nat.card G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let s : ℕ → ℕ := fun i => if i = 0 then 4 else if i = 1 then 2 else 1
  have h1 := card_ge_of_sections (p := 2) (normalizationClass_abelian 2 4) q s (fun i _ => by
    simp only [s]; split_ifs <;> omega) G hG (fun i hi => by
    apply HasSection.of_embeds Nat.prime_two
    rcases i with _ | _ | i
    · exact h.2.2
    · refine Embeds.trans (B := C 4 × C 4) ?_ h.2.1
      refine ⟨MonoidHom.mk' (fun x : Fin 2 → C 4 => (x 0, x 1)) (fun x y => rfl), fun x y hxy => ?_⟩
      have h2 : (x 0, x 1) = (y 0, y 1) := hxy
      simp only [Prod.mk.injEq] at h2
      funext i
      fin_cases i
      · exact h2.1
      · exact h2.2
    · refine Embeds.trans (B := C (2 ^ (i + 1 + 1 + 1))) ?_
        ((Embeds.cyclic Nat.prime_two (by omega)).trans h.1)
      exact ⟨Pi.evalMonoidHom (fun _ : Fin 1 => C (2 ^ (i + 1 + 1 + 1))) 0, fun x y hxy => by
        funext ⟨j, hj⟩
        obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
        exact hxy⟩)
  have h2 : ∑ i ∈ Finset.range q, s i = q + 4 := by
    obtain ⟨n, rfl⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp [s]
  rwa [h2] at h1

/-- The group `C_{2^q} × C_4 × C_2 × C_2` contains the three groups. -/
theorem isFamilyCover_abelian (q : ℕ) (hq : 2 ≤ q) :
    IsFamilyCover q ((C (2 ^ q) × C 4) × (C 2 × C 2)) := by
  have c1 : Embeds (C 4) (C (2 ^ q)) := Embeds.cyclic (a := 2) Nat.prime_two hq
  have c2 : Embeds (C 2) (C (2 ^ q)) := Embeds.cyclic (a := 1) Nat.prime_two (by omega)
  have c3 : Embeds (C 2) (C 4) := Embeds.cyclic (a := 1) (b := 2) Nat.prime_two (by omega)
  refine ⟨⟨(MonoidHom.inl _ _).comp (MonoidHom.inl _ _), fun a b h =>
    (Prod.mk.inj (Prod.mk.inj h).1).1⟩, Embeds.trans (c1.prod (Embeds.refl _))
      ⟨MonoidHom.inl _ _, fun a b h => (Prod.mk.inj h).1⟩, Embeds.trans ?_
        ((c2.prod c3).prod (Embeds.refl (C 2 × C 2)))⟩
  refine ⟨MonoidHom.mk' (fun x => ((x 0, x 1), (x 2, x 3))) (fun x y => rfl), fun x y hxy => ?_⟩
  have h1 : ((x 0, x 1), (x 2, x 3)) = ((y 0, y 1), (y 2, y 3)) := hxy
  simp only [Prod.mk.injEq] at h1
  funext i
  fin_cases i
  · exact h1.1.1
  · exact h1.1.2
  · exact h1.2.1
  · exact h1.2.2

/-- **Theorem 1.** For `q ≥ 3` the least order of a finite group that contains `C_{2^q}`, `C_4^2`
and `C_2^4` is `2 ^ (q + 3)`. The least order of a finite abelian group that contains them is
`2 ^ (q + 4)`. -/
theorem theorem_one (q : ℕ) (hq : 3 ≤ q) :
    IsLeast {n | ∃ (G : Type) (_ : Group G) (_ : Finite G),
      IsFamilyCover q G ∧ Nat.card G = n} (2 ^ (q + 3)) ∧
    IsLeast {n | ∃ (G : Type) (_ : CommGroup G) (_ : Finite G),
      IsFamilyCover q G ∧ Nat.card G = n} (2 ^ (q + 4)) := by
  refine ⟨⟨⟨Gq q hq, inferInstance, inferInstance, isFamilyCover_Gq q hq, card_Gq q hq⟩, ?_⟩,
    ⟨?_, ?_⟩⟩
  · rintro _ ⟨G, _, _, h, rfl⟩
    exact h.card_ge (by omega)
  · have : NeZero (2 ^ q) := ⟨by positivity⟩
    have : Finite (C (2 ^ q)) := inferInstanceAs (Finite (ZMod (2 ^ q)))
    have : Finite (C 4) := inferInstanceAs (Finite (ZMod 4))
    have : Finite (C 2) := inferInstanceAs (Finite (ZMod 2))
    refine ⟨(C (2 ^ q) × C 4) × (C 2 × C 2), inferInstance, inferInstance,
      isFamilyCover_abelian q (by omega), ?_⟩
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, show Nat.card (C (2 ^ q)) = 2 ^ q from
      Nat.card_zmod _, show Nat.card (C 4) = 4 from Nat.card_zmod _,
      show Nat.card (C 2) = 2 from Nat.card_zmod _, pow_add]
    ring
  · rintro _ ⟨G, _, _, h, rfl⟩
    exact h.card_ge_of_abelian hq mul_comm

/-! ### Theorem 2 -/

/-- The order of the group `H` for `m ≥ 6`. -/
theorem card_smallCover (m : ℕ) : Nat.card (SmallCover m) = 2 ^ (f m - m / 6) := by
  have h1 : Nat.card (∀ n : Fin (m / 6), Gq (blockExp m n) (three_le_blockExp n.2)) =
      2 ^ ∑ n ∈ Finset.range (m / 6), (blockExp m n + 3) := by
    rw [Nat.card_pi, Finset.prod_congr rfl (fun (n : Fin (m / 6)) _ => card_Gq _ _),
      Fin.prod_univ_eq_prod_range (fun n => 2 ^ (blockExp m n + 3)) (m / 6),
      Finset.prod_pow_eq_pow_sum]
  have h2 : Nat.card (∀ i : restIndex m, C (2 ^ (m / (i.1 + 1)))) =
      2 ^ ∑ i ∈ restIndex m, m / (i + 1) := by
    rw [Nat.card_pi, Finset.prod_congr rfl (fun (i : restIndex m) _ =>
      show Nat.card (C (2 ^ (m / (i.1 + 1)))) = 2 ^ (m / (i.1 + 1)) from Nat.card_zmod _),
      Finset.prod_coe_sort (restIndex m) (fun i => 2 ^ (m / (i + 1))), Finset.prod_pow_eq_pow_sum]
  rw [Nat.card_prod, h1, h2, ← pow_add]
  congr 1
  have h3 := f_eq_blocks m
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at h3 ⊢
  omega

/-- For every `m` some group of order `2 ^ (f m - ⌊m / 6⌋)` contains all abelian groups of order
`2 ^ m`. -/
theorem exists_small_cover (m : ℕ) : ∃ (G : Type) (_ : Group G),
    Nat.card G = 2 ^ (f m - m / 6) ∧ ContainsAllAbelian (2 ^ m) G :=
  ⟨SmallCover m, inferInstance, card_smallCover m, smallCover_containsAll m⟩

/-- `g m` is the least `e` such that a group of order `2 ^ e` contains all abelian groups of order
`2 ^ m`. -/
noncomputable def g (m : ℕ) : ℕ :=
  sInf {e | ∃ (G : Type) (_ : Group G), Nat.card G = 2 ^ e ∧ ContainsAllAbelian (2 ^ m) G}

lemma g_mem (m : ℕ) : ∃ (G : Type) (_ : Group G),
    Nat.card G = 2 ^ g m ∧ ContainsAllAbelian (2 ^ m) G :=
  Nat.sInf_mem (s := {e | ∃ (G : Type) (_ : Group G),
    Nat.card G = 2 ^ e ∧ ContainsAllAbelian (2 ^ m) G}) ⟨_, exists_small_cover m⟩

lemma g_le {m e : ℕ} {G : Type} [Group G] (hG : Nat.card G = 2 ^ e)
    (h : ContainsAllAbelian (2 ^ m) G) : g m ≤ e := Nat.sInf_le ⟨G, inferInstance, hG, h⟩

lemma le_g {m k : ℕ} (H : ∀ (G : Type) [Group G] [Finite G], ContainsAllAbelian (2 ^ m) G →
    2 ^ k ≤ Nat.card G) : k ≤ g m := by
  obtain ⟨G, _, hG, h⟩ := g_mem m
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; positivity)
  have h1 := H G h
  rw [hG] at h1
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1

/-- The least order of a finite group that contains all abelian groups of order `2 ^ m` is
`2 ^ g m`. -/
theorem isLeast_cover_two (m : ℕ) :
    IsLeast {n | ∃ (G : Type) (_ : Group G) (_ : Finite G),
      ContainsAllAbelian (2 ^ m) G ∧ Nat.card G = n} (2 ^ g m) := by
  constructor
  · obtain ⟨G, _, hG, h⟩ := g_mem m
    exact ⟨G, inferInstance, Nat.finite_of_card_ne_zero (by rw [hG]; positivity), h, hG⟩
  · rintro _ ⟨G, _, _, h, rfl⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine card_ge_of_pGroup Nat.prime_two (fun G _ _ hG h => ?_) G h
    obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hG
    rw [he]
    exact Nat.pow_le_pow_right (by norm_num) (g_le he h)

lemma g_le_f (m : ℕ) : g m ≤ f m := g_le (card_abelianCover 2 m) (containsAll_product Nat.prime_two m)

lemma g_eq_of_le_three {m : ℕ} (hm : m ≤ 3) : g m = f m :=
  le_antisymm (g_le_f m) (le_g fun _ _ _ h => card_ge_of_le_three Nat.prime_two hm h)

lemma g_five : g 5 = f 5 :=
  le_antisymm (g_le_f 5) (le_g fun G _ _ h => by
    rw [show f 5 = 10 by decide]; exact card_ge_two_five G h)

lemma g_four : g 4 = 7 :=
  le_antisymm (g_le (card_Gq 4 (by norm_num)) Gq_four_containsAll)
    (le_g fun _ _ _ h => card_ge_product Nat.prime_two (by norm_num) h)

/-- **Theorem 2.** `g m = f m` for `m = 1, 2, 3, 5`, `g 4 = 7 = f 4 - 1`, and
`g m ≤ f m - ⌊m / 6⌋` for `m ≥ 6`. -/
theorem theorem_two :
    (∀ m, m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 5 → g m = f m) ∧ (g 4 = 7 ∧ g 4 = f 4 - 1) ∧
      ∀ m, 6 ≤ m → g m ≤ f m - m / 6 := by
  refine ⟨?_, ⟨g_four, ?_⟩, fun m _ => g_le (card_smallCover m) (smallCover_containsAll m)⟩
  · rintro m (rfl | rfl | rfl | rfl)
    · exact g_eq_of_le_three (by norm_num)
    · exact g_eq_of_le_three (by norm_num)
    · exact g_eq_of_le_three (by norm_num)
    · exact g_five
  · rw [g_four]; decide

lemma div_six_le_f (m : ℕ) : m / 6 ≤ f m := by
  rw [f_eq_blocks, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

/-- For `m ≥ 1` the bound `f m` is attained exactly for `m = 1, 2, 3, 5`. -/
theorem g_eq_f_iff {m : ℕ} (hm : 1 ≤ m) : g m = f m ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 5 := by
  refine ⟨fun h => ?_, theorem_two.1 m⟩
  by_contra hne
  rcases (by omega : m = 4 ∨ 6 ≤ m) with rfl | h6
  · rw [g_four] at h
    revert h; decide
  · have h1 := theorem_two.2.2 m h6
    have h2 := div_six_le_f m
    omega

/-! ### The question -/

/-- The statement of Subproblem 2: every finite non-abelian group that contains all abelian groups of
order `p ^ m` has order at least `p ^ f m`, the least order of an abelian group with this property
(`isLeast_abelian_cover`). -/
def NoSmallerNonabelian (p m : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], (∃ a b : G, a * b ≠ b * a) →
    ContainsAllAbelian (p ^ m) G → p ^ f m ≤ Nat.card G

/-- The abelian groups of order `p ^ m` have an abelian minimum cover. -/
def HasAbelianMinimumCover (p m : ℕ) : Prop :=
  ∃ (K : Type) (_ : CommGroup K) (_ : Finite K), ContainsAllAbelian (p ^ m) K ∧
    ∀ (G : Type) [Group G] [Finite G], ContainsAllAbelian (p ^ m) G → Nat.card K ≤ Nat.card G

/-- The two formulations of the question agree. -/
theorem hasAbelianMinimumCover_iff {p : ℕ} (hp : p.Prime) (m : ℕ) :
    HasAbelianMinimumCover p m ↔ NoSmallerNonabelian p m := by
  constructor
  · rintro ⟨K, _, _, hK, h⟩ G _ _ _ hG
    exact (card_ge_of_abelian hp m K mul_comm hK).trans (h G hG)
  · intro h
    obtain ⟨K, _, _, hK, hKc⟩ := (isLeast_abelian_cover hp m).1
    refine ⟨K, inferInstance, inferInstance, hK, fun G _ _ hG => ?_⟩
    rw [hKc]
    by_cases hc : ∀ a b : G, a * b = b * a
    · exact card_ge_of_abelian hp m G hc hG
    · push Not at hc
      exact h G hc hG

theorem hasAbelianMinimumCover_two_iff {m : ℕ} (hm : 1 ≤ m) :
    HasAbelianMinimumCover 2 m ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 5 := by
  rw [← g_eq_f_iff hm]
  constructor
  · rintro ⟨K, _, _, hK, h⟩
    refine le_antisymm (g_le_f m) (le_g fun G _ _ hG => ?_)
    exact (card_ge_of_abelian Nat.prime_two m K mul_comm hK).trans (h G hG)
  · intro h
    obtain ⟨K, _, _, hK, hKc⟩ := (isLeast_abelian_cover Nat.prime_two m).1
    refine ⟨K, inferInstance, inferInstance, hK, fun G _ _ hG => ?_⟩
    rw [hKc, ← h]
    exact (isLeast_cover_two m).2 ⟨G, inferInstance, inferInstance, hG, rfl⟩

/-- **The answer for `p = 2`.** For `m ≥ 1` the statement of Subproblem 2 holds exactly for
`m = 1, 2, 3, 5`. -/
theorem no_smaller_nonabelian_two_iff {m : ℕ} (hm : 1 ≤ m) :
    NoSmallerNonabelian 2 m ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 5 := by
  rw [← hasAbelianMinimumCover_iff Nat.prime_two, hasAbelianMinimumCover_two_iff hm]

/-- **The answer for `p > m`.** -/
theorem noSmallerNonabelian_of_lt_prime {p m : ℕ} (hp : p.Prime) (hm : m < p) :
    NoSmallerNonabelian p m :=
  fun G _ _ _ h => card_ge_of_lt_prime hp hm G h

/-- **The answer for odd `p` and `m ≤ 5`.** -/
theorem noSmallerNonabelian_of_odd {p m : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hm : m ≤ 5) :
    NoSmallerNonabelian p m :=
  fun G _ _ _ h => card_ge_of_odd_of_le_five hp hodd hm G h

universe w₁ w₂

/-- Theorem 3 in the words of the written proof: under its hypotheses an abelian cover that is
smallest among the abelian covers is smallest among all finite covers. -/
theorem abelian_minimum_is_minimum {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι] (A : ι → Type w₁)
    [∀ i, CommGroup (A i)] [∀ i, Finite (A i)] (hA : ∀ i, IsPGroup p (A i))
    (hr : ∀ i, Group.rank (A i) ≤ p - 1) {K : Type w₂} [Group K]
    (hmin : ∀ (B : Type) [CommGroup B] [Finite B], (∀ i, Embeds (A i) B) → Nat.card K ≤ Nat.card B)
    (G : Type u) [Group G] [Finite G] (hG : ∀ i, Embeds (A i) G) : Nat.card K ≤ Nat.card G := by
  obtain ⟨B, _, _, hB, h⟩ := exists_minimum_abelian_cover.{u} A hA hr
  exact (hmin B hB).trans (h G hG)

/-- For `p = 2` and `m = 4` or `m ≥ 6` some non-abelian group of order less than `2 ^ f m` contains
all abelian groups of order `2 ^ m`. -/
theorem exists_smaller_nonabelian {m : ℕ} (hm : m = 4 ∨ 6 ≤ m) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), (∃ a b : G, a * b ≠ b * a) ∧
      ContainsAllAbelian (2 ^ m) G ∧ Nat.card G < 2 ^ f m := by
  have h := (no_smaller_nonabelian_two_iff (m := m) (by omega)).not.2 (by omega)
  unfold NoSmallerNonabelian at h
  push Not at h
  obtain ⟨G, i, j, h1, h2, h3⟩ := h
  exact ⟨G, i, j, h1, h2, h3⟩

/-- For a prime `p > m`, or an odd prime `p` and `m ≤ 5`, the least order of a finite group that
contains all abelian groups of order `p ^ m` is `p ^ f m`. -/
theorem isLeast_cover_of_prime {p m : ℕ} (hp : p.Prime) (h : m < p ∨ (p ≠ 2 ∧ m ≤ 5)) :
    IsLeast {n | ∃ (G : Type) (_ : Group G) (_ : Finite G),
      ContainsAllAbelian (p ^ m) G ∧ Nat.card G = n} (p ^ f m) := by
  obtain ⟨K, _, _, hK, hKc⟩ := (isLeast_abelian_cover hp m).1
  refine ⟨⟨K, inferInstance, inferInstance, hK, hKc⟩, ?_⟩
  rintro _ ⟨G, _, _, hG, rfl⟩
  rcases h with h | ⟨h2, h5⟩
  · exact card_ge_of_lt_prime hp h G hG
  · exact card_ge_of_odd_of_le_five hp h2 h5 G hG

/-- If `C_{p^j} ^ (i + 1)` embeds in a product of cyclic groups with decreasing exponents `l k`,
then `j ≤ l i`. -/
theorem le_exponent_of_embeds {p i j N : ℕ} (hp : p.Prime) {l : ℕ → ℕ} (hl : Antitone l)
    (h : Embeds (Fin (i + 1) → C (p ^ j)) (∀ k : Fin N, C (p ^ l k))) : j ≤ l i := by
  classical
  by_contra hlt
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
  have : ∀ k, NeZero (p ^ k) := fun k => ⟨(pow_pos hp.pos _).ne'⟩
  have hfin : ∀ k, Fintype (C (p ^ k)) := fun k => inferInstanceAs (Fintype (ZMod (p ^ k)))
  let u : (Fin (i + 1) → Fin p) → Fin (i + 1) → C (p ^ (r + 1)) := fun a t =>
    Multiplicative.ofAdd ((a t : ℕ) : ZMod (p ^ (r + 1)))
  have hu : ∀ a t, (u a t) ^ p ^ r =
      Multiplicative.ofAdd ((p ^ r * (a t : ℕ) : ℕ) : ZMod (p ^ (r + 1))) := fun a t => by
    show Multiplicative.ofAdd (p ^ r • ((a t : ℕ) : ZMod (p ^ (r + 1)))) = _
    rw [nsmul_eq_mul, Nat.cast_mul]
  let W := ∀ k : Fin i, {y : C (p ^ l k) // y ^ p = 1}
  have hC : ∀ k x, (x : C (p ^ k)) ^ p ^ k = 1 := fun k x => by
    show p ^ k • Multiplicative.toAdd x = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  let F : (Fin (i + 1) → Fin p) → W := fun a k =>
    if hk : k.1 < N then ⟨φ (u a ^ p ^ r) ⟨k, hk⟩, by
      rw [← Pi.pow_apply, ← map_pow, ← pow_mul, ← pow_succ]
      have : u a ^ p ^ (r + 1) = 1 := funext fun t => hC _ _
      rw [this, map_one]; rfl⟩
    else ⟨1, one_pow _⟩
  have hF : Function.Injective F := by
    intro a b hab
    have h1 : φ (u a ^ p ^ r) = φ (u b ^ p ^ r) := by
      funext k
      by_cases hk : k.1 < i
      · have h2 := congrArg Subtype.val (congrFun hab ⟨k, hk⟩)
        simpa only [F, k.2, dite_true] using h2
      · have h3 : ∀ x : C (p ^ l k), x ^ p ^ r = 1 := fun x => by
          have h4 : l k ≤ r := (hl (not_lt.1 hk)).trans (by omega)
          rw [← Nat.add_sub_cancel' h4, pow_add, pow_mul, hC, one_pow]
        rw [map_pow, map_pow, Pi.pow_apply, Pi.pow_apply, h3, h3]
    funext t
    have h2 := congrFun (hφ h1) t
    rw [Pi.pow_apply, Pi.pow_apply, hu, hu] at h2
    have h3 := (ZMod.natCast_eq_natCast_iff _ _ _).1 (Multiplicative.ofAdd.injective h2)
    have hlt : ∀ c : Fin p, p ^ r * (c : ℕ) < p ^ (r + 1) := fun c => by
      rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left c.2 (pow_pos hp.pos _)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos r)
      (Nat.ModEq.eq_of_lt_of_lt h3 (hlt _) (hlt _)))
  have h1 := Fintype.card_le_of_injective F hF
  have h2 : Fintype.card W ≤ p ^ i := by
    rw [Fintype.card_pi]
    refine (Finset.prod_le_pow_card _ _ p fun k _ => ?_).trans (by simp)
    rw [Fintype.card_subtype]
    have : IsCyclic (C (p ^ l k)) := inferInstance
    exact IsCyclic.card_pow_eq_one_le hp.pos
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
  exact absurd (h1.trans h2) (not_le.2 (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self i)))

/-- The group `∏ C_{p^⌊m/i⌋}` embeds in every finite abelian group that contains all abelian groups
of order `p ^ m`. -/
theorem abelianCover_embeds {p : ℕ} (hp : p.Prime) (m : ℕ) (K : Type u) [CommGroup K] [Finite K]
    (h : ContainsAllAbelian (p ^ m) K) : Embeds (AbelianCover p m) K := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p K := default
  have hP := h.sylow P
  obtain ⟨n, l, hl, -, hem⟩ := exists_exponents (p := p) P P.isPGroup'
  obtain ⟨h1, h2⟩ := hem (max n m) (le_max_left _ _)
  have h3 : Embeds P K := ⟨(P : Subgroup K).subtype, Subtype.val_injective⟩
  refine (Embeds.trans ?_ h2).trans h3
  have hle : ∀ i : Fin m, m / (i + 1) ≤ l i := fun i => by
    rcases Nat.eq_zero_or_pos (m / (i.1 + 1)) with h0 | h0
    · omega
    refine le_exponent_of_embeds hp hl (Embeds.trans ?_ h1)
    have h4 := hP.homocyclic (m / (i.1 + 1) - 1)
    rw [Nat.sub_add_cancel h0] at h4
    have h5 : i.1 + 1 ≤ m / (m / (i.1 + 1)) := by
      rw [Nat.le_div_iff_mul_le h0]; exact Nat.mul_div_le _ _
    refine Embeds.trans (Embeds.pi (fun k : Fin (m / (m / (i.1 + 1))) =>
      if hk : k.1 < i.1 + 1 then some (⟨k, hk⟩ : Fin (i.1 + 1)) else none)
      (fun t => ⟨⟨t, by omega⟩, dite_eq_left t.2⟩) fun _ _ _ => Embeds.refl _) h4
  refine Embeds.pi (fun k : Fin (max n m) => if hk : k.1 < m then some (⟨k, hk⟩ : Fin m) else none)
    (fun t => ⟨⟨t, by omega⟩, by simp⟩) fun k t hk => Embeds.cyclic hp ?_
  by_cases h4 : k.1 < m
  · rw [dite_eq_left h4] at hk
    obtain rfl := Option.some.inj hk
    exact hle _
  · rw [dite_eq_right h4] at hk; simp at hk

/-- The uniqueness part of Corollary 7.6 of the source paper: an abelian group of order `p ^ f m`
that contains all abelian groups of order `p ^ m` is isomorphic to `∏ C_{p^⌊m/i⌋}`. -/
theorem abelianCover_unique {p : ℕ} (hp : p.Prime) (m : ℕ) (K : Type u) [CommGroup K]
    (h : ContainsAllAbelian (p ^ m) K) (hK : Nat.card K = p ^ f m) :
    Nonempty (AbelianCover p m ≃* K) := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; exact (pow_pos hp.pos _).ne')
  obtain ⟨φ, hφ⟩ := abelianCover_embeds hp m K h
  exact ⟨MulEquiv.ofBijective φ ((Nat.bijective_iff_injective_and_card φ).2
    ⟨hφ, by rw [card_abelianCover, hK]⟩)⟩

end AbelianMinimumCovers
