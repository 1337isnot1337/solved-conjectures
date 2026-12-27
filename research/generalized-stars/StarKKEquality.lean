import StarKKShadow
import StarStrictLYM

/-!
# Equality at binomial sizes in the Kruskal–Katona bound

A family of size (t+1 choose m+1) supported on more than t+1 points
has a point of positive degree below (t choose m). Compare the families
through and away from that point with colex segments. The two partial
layers have complementary sizes on t points. Strict local LYM makes
their shadows together larger than a complete layer of lower rank.
-/

namespace Stars
open Finset

namespace KK

variable {α : Type*} [DecidableEq α] {m t u n : ℕ}

/-- Two nonempty families of complementary sizes have strictly more
than one layer of shadow when their shadows are counted separately. -/
private theorem two_shadows {X : Finset α} {F G : Finset (Finset α)}
    (gap : u < m) (subF : F ⊆ powersetCard m X) (subG : G ⊆ powersetCard m X)
    (posF : 0 < F.card) (posG : 0 < G.card) (sum : F.card + G.card = X.card.choose m) :
    X.card.choose u <
      (F.biUnion (powersetCard u)).card + (G.biUnion (powersetCard u)).card := by
  have lessF : F ≠ powersetCard m X := by
    intro eq
    rw [eq, card_powersetCard] at sum
    omega
  have lessG : G ≠ powersetCard m X := by
    intro eq
    rw [eq, card_powersetCard] at sum
    omega
  have both := Nat.add_lt_add
    (strict_lym gap subF (card_pos.mp posF) lessF)
    (strict_lym gap subG (card_pos.mp posG) lessG)
  rw [← Nat.add_mul, sum, Nat.mul_comm (X.card.choose m), ← Nat.add_mul] at both
  exact Nat.lt_of_mul_lt_mul_right both

/-- The degree average is strictly below the complete-family degree.
Take a point of the support, so its degree cannot vanish. -/
private theorem small_degree {E : Finset (Finset α)} (unif : Uniform E (m+1))
    (fit : m ≤ t) (size : E.card = (t+1).choose (m+1))
    (many : t+1 < (E.biUnion id).card) :
    ∃ x, 0 < (linkFamily E {x}).card ∧ (linkFamily E {x}).card < t.choose m := by
  let S := E.biUnion id
  have sub : ∀ F ∈ E, F ⊆ S := fun F hf => subset_biUnion_of_mem id hf
  have avg : (∑ P ∈ powersetCard 1 S, linkDegree E P) <
      ∑ _P ∈ powersetCard 1 S, t.choose m := by
    rw [sum_linkDegree_on unif 1 S sub, size, Nat.choose_mul (by omega : 1 ≤ m+1),
      Nat.choose_one_right, Nat.succ_sub_one, Nat.succ_sub_one, sum_const, smul_eq_mul,
      card_powersetCard, Nat.choose_one_right]
    exact Nat.mul_lt_mul_of_pos_right many (Nat.choose_pos fit)
  obtain ⟨P, hp, low⟩ := exists_lt_of_sum_lt avg
  obtain ⟨inside, one⟩ := mem_powersetCard.mp hp
  obtain ⟨x, rfl⟩ := card_eq_one.mp one
  obtain ⟨F, hf, xf⟩ := mem_biUnion.mp (singleton_subset_iff.mp inside)
  refine ⟨x, ?_, ?_⟩
  · rw [linkFamily_card, linkDegree]
    exact card_pos.mpr ⟨F, mem_filter.mpr ⟨hf, singleton_subset_iff.mpr xf⟩⟩
  rwa [linkFamily_card]

variable {E : Finset (Finset (Fin n))}

/-- The support of an exact binomial family cannot be larger than the
comparison set if its lower shadow is no larger than the complete one. -/
private theorem support_bound (gap : u < m) (fit : m ≤ t) (unif : Uniform E (m+1))
    (small : (E.biUnion (powersetCard (u+1))).card ≤ (t+1).choose (u+1))
    (size : E.card = (t+1).choose (m+1)) :
    (E.biUnion id).card ≤ t+1 := by
  by_contra! many
  obtain ⟨x, pos, low⟩ := small_degree unif fit size many
  have room : m+1 ≤ t := by
    by_contra bad
    have eq : m = t := by omega
    rw [eq, Nat.choose_self] at low
    omega
  have ambient : t < n := by
    have le := card_le_univ (E.biUnion id)
    rw [Fintype.card_fin] at le
    omega
  let z : Fin n := ⟨t, ambient⟩
  obtain ⟨F, subF, countF, boundF⟩ :=
    on_layer (link_uniform unif x) gap.le z low.le
  have split := split_card E x
  have total : E.card = t.choose m + t.choose (m+1) := size.trans (Nat.choose_succ_succ t m)
  obtain ⟨G, subG, countG, boundG⟩ := over_layer (E := E.filter (x ∉ ·))
    (m := m) (fun F hf => unif F (mem_filter.mp hf).1) gap.le z room
    (by change t.choose (m+1) < _; omega) ((card_filter_le _ _).trans_eq size)
  change G.card + t.choose (m+1) = _ at countG
  have excess := two_shadows gap subF subG (by omega) (by omega)
    (by rw [Fin.card_Iio]; change _ = t.choose m; omega)
  rw [Fin.card_Iio] at excess
  change t.choose u < _ at excess
  change t.choose (u+1) + _ ≤ _ at boundG
  have limit := (split_shadow E x u).trans small
  rw [Nat.choose_succ_succ] at limit
  change _ ≤ t.choose u + t.choose (u+1) at limit
  omega

/-- No extra edge is possible once a complete family is present, since
each point in an edge is seen in at least one member of a nonzero shadow. -/
private theorem extend_complete (pos : 1 ≤ u) (gap : u ≤ m) (unif : Uniform E m)
    {X : Finset (Fin n)} (fit : m ≤ X.card) (sub : powersetCard m X ⊆ E)
    (small : (E.biUnion (powersetCard u)).card ≤ X.card.choose u) :
    E = powersetCard m X := by
  have below : powersetCard u X ⊆ E.biUnion (powersetCard u) := by
    rw [← complete_shadow X gap fit]
    intro P hp
    obtain ⟨F, hf, pf⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨F, sub hf, pf⟩
  have eq := eq_of_subset_of_card_le below (by rwa [card_powersetCard])
  refine Subset.antisymm ?_ sub
  intro F hf
  refine mem_powersetCard.mpr ⟨fun x hx => ?_, unif F hf⟩
  obtain ⟨P, xp, pf, size⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
    ((card_singleton _).trans_le pos) (gap.trans_eq (unif F hf).symm)
  have mem : P ∈ powersetCard u X := eq.symm ▸
    (mem_biUnion.mpr ⟨F, hf, mem_powersetCard.mpr ⟨pf, size⟩⟩ : P ∈ E.biUnion (powersetCard u))
  exact (mem_powersetCard.mp mem).1 (singleton_subset_iff.mp xp)

end KK

variable {n m t u : ℕ} {E : Finset (Finset (Fin n))}

/-- At a binomial threshold, a nontrivial lower shadow of the minimum
size forces the complete uniform family on exactly t points. The ambient
set may be larger and the assumptions only compare cardinalities. -/
theorem kk_eq (pos : 1 ≤ u) (gap : u < m) (fit : m ≤ t) (unif : Uniform E m)
    (small : (E.biUnion (powersetCard u)).card ≤ t.choose u) (large : t.choose m ≤ E.card) :
    ∃ X : Finset (Fin n), X.card = t ∧ E = powersetCard m X := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  obtain ⟨F, sub, size⟩ := exists_subset_card_eq large
  have uniformF : Uniform F (m+1) := fun X hx => unif X (sub hx)
  have boundF : (F.biUnion (powersetCard (u+1))).card ≤ (t+1).choose (u+1) := by
    refine (card_le_card ?_).trans small
    intro P hp
    obtain ⟨Z, hz, pz⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨Z, sub hz, pz⟩
  let X := F.biUnion id
  have upper : X.card ≤ t+1 :=
    KK.support_bound (by omega) (by omega) uniformF boundF size
  have inside : F ⊆ powersetCard (m+1) X := fun Z hz =>
    mem_powersetCard.mpr ⟨subset_biUnion_of_mem id hz, uniformF Z hz⟩
  have card : X.card = t+1 := by
    by_contra ne
    have le : X.card ≤ t := by omega
    have count := card_le_card inside
    rw [size, card_powersetCard] at count
    have full := count.trans (Nat.choose_le_choose (m+1) le)
    rw [Nat.choose_succ_succ] at full
    have : 0 < t.choose m := Nat.choose_pos (by omega)
    exact (Nat.lt_add_of_pos_left this).not_ge full
  have eq := eq_of_subset_of_card_le inside (by rw [card_powersetCard, card, size])
  refine ⟨X, card, KK.extend_complete pos gap.le unif (by omega) ?_ ?_⟩
  · rwa [← eq]
  rwa [card]

section Arbitrary

variable {A : Type*} [DecidableEq A] {F : Finset (Finset A)}

/-- Label the finite union of a family. Both its size and its lower
shadow size are unchanged, even if the ambient type is infinite. -/
theorem KK.relabel (unif : Uniform F m) (u : ℕ) :
    ∃ (k : ℕ) (f : Fin k ↪ A) (C : Finset (Finset (Fin k))), Uniform C m ∧
      C.card = F.card ∧ (C.biUnion (powersetCard u)).card = (F.biUnion (powersetCard u)).card ∧
      C.map (mapEmbedding f).toEmbedding = F := by
  classical
  let S := F.biUnion id
  let inc := Function.Embedding.subtype (· ∈ S)
  let f := S.equivFin.symm.toEmbedding.trans inc
  let g := (mapEmbedding f).toEmbedding
  let C := F.preimage g g.injective.injOn
  have back : C.map g = F := by
    rw [map_eq_image]
    unfold C
    rw [image_preimage]
    apply filter_true_of_mem
    intro Y hy
    refine ⟨(Y.subtype (· ∈ S)).map S.equivFin.toEmbedding, ?_⟩
    change ((Y.subtype (· ∈ S)).map S.equivFin.toEmbedding).map f = Y
    have comp : S.equivFin.toEmbedding.trans f = inc := by
      ext x
      simp [f, inc]
    rw [map_map, comp, subtype_map]
    exact filter_true_of_mem fun _ h => subset_biUnion_of_mem id hy h
  have shadow : F.biUnion (powersetCard u) = (C.biUnion (powersetCard u)).map g := by
    rw [← back, map_eq_image, image_biUnion, map_eq_image, biUnion_image]
    refine biUnion_congr rfl fun Y _ => ?_
    change powersetCard u (Y.map f) = _
    rw [powersetCard_map, map_eq_image]
  refine ⟨S.card, f, C, ?_, by rw [← back, card_map], by rw [shadow, card_map], back⟩
  intro Y hy
  have card := unif (g Y) (mem_preimage.mp hy)
  change (Y.map f).card = m at card
  rwa [card_map] at card


/-- Equality in the binomial Kruskal–Katona bound on any ambient type. -/
theorem kk_eq_on (pos : 1 ≤ u) (gap : u < m) (fit : m ≤ t) (unif : Uniform F m)
    (small : (F.biUnion (powersetCard u)).card ≤ t.choose u) (large : t.choose m ≤ F.card) :
    ∃ X : Finset A, X.card = t ∧ F = powersetCard m X := by
  obtain ⟨_, f, _, hu, size, shadow, back⟩ := KK.relabel unif u
  obtain ⟨X, count, eq⟩ := kk_eq pos gap fit hu (shadow.trans_le small) (large.trans_eq size.symm)
  refine ⟨X.map f, by rw [card_map, count], ?_⟩
  rw [← back, eq, powersetCard_map]

/-- A lower shadow on at most the binomial budget bounds the family size. -/
theorem kk_bound (pos : 1 ≤ u) (gap : u < m) (fit : m ≤ t) (unif : Uniform F m)
    (small : (F.biUnion (powersetCard u)).card ≤ t.choose u) : F.card ≤ t.choose m := by
  by_contra! large
  obtain ⟨X, count, eq⟩ := kk_eq_on pos gap fit unif small large.le
  rw [eq, card_powersetCard, count] at large
  exact lt_irrefl _ large

/-- The complete family realizes both binomial counts, and is forced by them. -/
theorem kk_iff (pos : 1 ≤ u) (gap : u < m) (fit : m ≤ t) :
    (Uniform F m ∧ (F.biUnion (powersetCard u)).card = t.choose u ∧ F.card = t.choose m) ↔
      ∃ X : Finset A, X.card = t ∧ F = powersetCard m X := by
  constructor
  · rintro ⟨hu, shadow, size⟩
    exact kk_eq_on pos gap fit hu shadow.le size.ge
  rintro ⟨X, count, rfl⟩
  rw [KK.complete_shadow X gap.le (fit.trans_eq count.symm),
    card_powersetCard, card_powersetCard, count]
  exact ⟨fun _ h => (mem_powersetCard.mp h).2, rfl, rfl⟩

end Arbitrary

end Stars
