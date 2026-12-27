import StarElevenPairs

/-!
# Triples meeting three high vertices

Each of the three vertices lies in eleven triples on six neighbours.
At most nine of those triples can use a second vertex of the three.
Give weight two to a triple meeting the
three at one vertex, and weight one per incidence otherwise.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {E H F : Finset (Finset A)} {V Z : Finset A}

/-- Only nine of the fifteen pairs on the six neighbours can meet
the two remaining distinguished points. -/
private theorem nine_pairs {z : A} (hz : z ∈ Z) (three : Z.card = 3)
    (six : (nbr E z).card = 6) (u : Uniform F 3)
    (support : ∀ T ∈ F, z ∈ T → T ⊆ insert z (nbr E z))
    (many : ∀ T ∈ F, 2 ≤ (T ∩ Z).card) : linkDegree F {z} ≤ 9 := by
  let N := nbr E z
  let R := N \ Z.erase z
  have four : 4 ≤ R.card := by
    refine le_trans ?_ (le_card_sdiff (Z.erase z) N)
    rw [card_erase_of_mem hz, three, show N.card = 6 from six]
  rw [← linkFamily_card]
  refine (card_le_card (t := N.powersetCard 2 \ R.powersetCard 2) ?_).trans ?_
  · intro P hp
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hp
    obtain ⟨t, zt⟩ := mem_filter.mp ht
    have inside : T \ {z} ⊆ N := by
      intro x hx
      obtain ⟨xt, ne⟩ := mem_sdiff.mp hx
      exact (mem_insert.mp (support T t (singleton_subset_iff.mp zt) xt)).resolve_left
        (fun eq => ne (mem_singleton.mpr eq))
    have size : (T \ {z}).card = 2 := by
      rw [card_sdiff_of_subset zt, u T t, card_singleton]
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨inside, size⟩, ?_⟩
    intro avoid
    have only : T ∩ Z ⊆ {z} := by
      intro x hx
      obtain ⟨xt, xz⟩ := mem_inter.mp hx
      by_contra other
      exact (mem_sdiff.mp ((mem_powersetCard.mp avoid).1 (mem_sdiff.mpr ⟨xt, other⟩))).2
        (mem_erase.mpr ⟨fun eq => other (mem_singleton.mpr eq), xz⟩)
    have h := (many T t).trans (card_le_card only)
    rw [card_singleton] at h
    omega
  rw [card_sdiff_of_subset (powersetCard_mono (show R ⊆ N from sdiff_subset)),
    card_powersetCard, card_powersetCard, show N.card = 6 from six]
  exact le_trans (Nat.sub_le_sub_left (Nat.choose_le_choose 2 four) _) (by decide)

private theorem incidences (F : Finset (Finset A)) (Z : Finset A) :
    ∑ z ∈ Z, linkDegree F {z} = ∑ T ∈ F, (T ∩ Z).card := by
  simp only [linkDegree, card_filter, singleton_subset_iff]
  rw [sum_comm]
  simp only [← card_filter, filter_mem_eq_inter, inter_comm Z]

/-- Counting twice on single hits and once per incidence on other hits
costs at most two per triple, with one possible extra unit for Z itself. -/
private theorem weighted_cost (u : Uniform F 3) (three : Z.card = 3) :
    2 * (∑ T ∈ F, (T ∩ Z).card) ≤ 2 * F.card +
      (∑ T ∈ F with 2 ≤ (T ∩ Z).card, (T ∩ Z).card) + 1 := by
  have one (T : Finset A) (ht : T ∈ F) :
      2 * (T ∩ Z).card ≤ 2 + (if 2 ≤ (T ∩ Z).card then (T ∩ Z).card else 0) +
        (if T = Z then 1 else 0) := by
    have full (h : 3 ≤ (T ∩ Z).card) : T = Z := by
      have eq : T ∩ Z = T := eq_of_subset_of_card_le inter_subset_left ((u T ht).le.trans h)
      exact eq_of_subset_of_card_le (inter_eq_left.mp eq) (three.le.trans (u T ht).ge)
    by_cases all : 3 ≤ (T ∩ Z).card
    · rw [full all, inter_self, three]
      simp
    split_ifs <;> omega
  have cost := sum_le_sum one
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id,
    sum_ite_eq', Nat.mul_comm F.card] at cost
  rw [sum_filter]
  exact cost.trans (Nat.add_le_add_left (by split <;> decide) _)

/-- Three vertices with six neighbours and eleven triples each force
at least nineteen host triples meeting their set. -/
theorem outside_many (setup : Setup E H V) (three : Z.card = 3)
    (high : ∀ z ∈ Z, (nbr E z).card = 6 ∧ linkDegree H {z} = 11) :
    19 ≤ (H.filter fun T => ¬ Disjoint T Z).card := by
  let F := H.filter fun T => ¬ Disjoint T Z
  let D := F.filter fun T => 2 ≤ (T ∩ Z).card
  have sub : F ⊆ H := filter_subset _ _
  have subD : D ⊆ H := (filter_subset _ _).trans sub
  have all (z) (hz : z ∈ Z) : linkDegree F {z} = 11 := by
    have eq : F.filter ({z} ⊆ ·) = H.filter ({z} ⊆ ·) := by
      ext T
      simp only [F, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
        ⟨⟨h.1, not_disjoint_iff.mpr ⟨z, singleton_subset_iff.mp h.2, hz⟩⟩, h.2⟩⟩
    exact (congrArg Finset.card eq).trans (high z hz).2
  have few (z) (hz : z ∈ Z) : linkDegree D {z} ≤ 9 :=
    nine_pairs hz three (high z hz).1 (fun T t => setup.host_uniform T (subD t))
      (fun _ t h => setup.host_nbr (subD t) h) (fun _ t => (mem_filter.mp t).2)
  have total := sum_congr (s₁ := Z) rfl all
  have upper := sum_le_sum few
  rw [incidences, sum_const, three, nsmul_eq_mul, Nat.cast_id] at total upper
  have cost := weighted_cost (F := F) (fun T t => setup.host_uniform T (sub t)) three
  change 2 * _ ≤ 2 * F.card + (∑ T ∈ D, (T ∩ Z).card) + 1 at cost
  change 19 ≤ F.card
  omega

end Stars.Eleven
