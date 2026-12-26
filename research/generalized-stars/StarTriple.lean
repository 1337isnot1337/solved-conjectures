import StarCliques

/-! # Why equality at cliques of edge size does not force block structure

Translate one four-set to form a Steiner system on thirteen vertices.
Separately translate two triples and their negatives. The resulting
52 triples have pair degrees two but cannot be the triples of four-sets.
-/

namespace Stars
open Finset

private def translates (B : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  B.biUnion fun X => univ.image fun a => X.image (a + ·)

private def fourBase : Finset (Finset (Fin 13)) := {{0,1,3,9}}
private def threeBase : Finset (Finset (Fin 13)) := {{0,1,4}, {0,2,7}, {0,12,9}, {0,11,6}}

private theorem translate_uniform {B : Finset (Finset (Fin 13))} {r : ℕ} (u : Uniform B r) :
    Uniform (translates B) r := by
  intro F hf
  obtain ⟨X, hx, edge⟩ := mem_biUnion.mp hf
  obtain ⟨a, _, rfl⟩ := mem_image.mp edge
  exact (card_image_of_injective _ (add_right_injective a)).trans (u _ hx)

private theorem translate_le (B : Finset (Finset (Fin 13))) (a x y : Fin 13) :
    linkDegree (translates B) {x,y} ≤ linkDegree (translates B) {a+x,a+y} := by
  apply card_le_card_of_injOn (fun F => F.image (a + ·))
  · intro F hf
    obtain ⟨edge, sub⟩ := mem_filter.mp hf
    apply mem_filter.mpr
    constructor
    · obtain ⟨X, hx, mem⟩ := mem_biUnion.mp edge
      obtain ⟨b, _, rfl⟩ := mem_image.mp mem
      refine mem_biUnion.mpr ⟨X, hx, mem_image.mpr ⟨a+b, mem_univ _, ?_⟩⟩
      simp only [image_image, Function.comp_def, add_assoc]
    simpa using image_subset_image (f := (a + ·)) sub
  exact (image_injective (add_right_injective a)).injOn

/-- It suffices to check the twelve pairs containing zero. -/
private theorem translate_degree {B : Finset (Finset (Fin 13))} {d : ℕ}
    (test : ∀ y : Fin 13, y ≠ 0 →
      (((translates B).filter (0 ∈ ·)).filter (y ∈ ·)).card = d)
    (P : Finset (Fin 13)) (hp : P.card = 2) : linkDegree (translates B) P = d := by
  obtain ⟨x, y, ne, rfl⟩ := card_eq_two.mp hp
  have pair : linkDegree (translates B) {0,-x+y} = d := by
    have zero := test (-x+y) (fun h => ne (by simpa using (congrArg (x + ·) h).symm))
    simpa [linkDegree, filter_filter, insert_subset_iff] using zero
  apply le_antisymm
  · exact (translate_le B (-x) x y).trans (by simpa using pair.le)
  exact pair.ge.trans ((translate_le B x 0 (-x+y)).trans (by simp))

private theorem cyclic_design : IsSteiner (translates fourBase) 2 4 := by
  refine ⟨translate_uniform (by simp [Uniform, fourBase]), ?_⟩
  intro P hp
  have degree := translate_degree (B := fourBase) (d := 1) (by decide +kernel) P hp
  simpa only [mem_filter] using card_eq_one_iff_existsUnique.mp degree

private theorem triple_degree (P : Finset (Fin 13)) (hp : P.card = 2) :
    linkDegree (translates threeBase) P = 2 :=
  translate_degree (by decide +kernel) P hp

/-- The edge {0,1,4} cannot be completed to a four-clique. -/
private theorem no_four_shadow :
    ¬ ∃ B : Finset (Finset (Fin 13)), Uniform B 4 ∧
      translates threeBase = B.biUnion (powersetCard 3) := by
  let F : Finset (Fin 13) := {0,1,4}
  have edge : F ∈ translates threeBase := by decide +kernel
  have missing : ∀ x : Fin 13, x ∉ F → ({0,1,x} : Finset (Fin 13)) ∈ translates threeBase →
      ({0,4,x} : Finset (Fin 13)) ∉ translates threeBase := by decide +kernel
  rintro ⟨B, u, eq⟩
  rw [eq] at edge
  obtain ⟨Y, hy, mem⟩ := mem_biUnion.mp edge
  obtain ⟨sub, three⟩ := mem_powersetCard.mp mem
  obtain ⟨x, xy, out⟩ := exists_mem_notMem_of_card_lt_card (three.trans_lt (by rw [u Y hy]; decide))
  have test (a : Fin 13) (ha : a ∈ F) (nz : 0 ≠ a) :
      ({0,a,x} : Finset (Fin 13)) ∈ translates threeBase := by
    rw [eq]
    have inside : ({0,a} : Finset (Fin 13)) ⊆ F := by
      exact insert_subset (by decide) (singleton_subset_iff.mpr ha)
    have distinct : x ∉ ({0,a} : Finset (Fin 13)) := fun h => out (inside h)
    rw [show ({0,a,x} : Finset (Fin 13)) = insert x {0,a} by ext; simp; tauto]
    exact mem_biUnion.mpr ⟨Y, hy, mem_powersetCard.mpr ⟨insert_subset xy (inside.trans sub),
      by rw [card_insert_of_notMem distinct, card_eq_two.mpr ⟨_, _, nz, rfl⟩]⟩⟩
  exact missing x out (test 1 (by decide) (by decide)) (test 4 (by decide) (by decide))

/-- At clique size three, the fixed-vertex and fixed-edge bounds are both
attained by a triple system outside the packing shadows. A Steiner system
with the comparison parameters exists on the same vertex set. -/
theorem triple_endpoint :
    (∃ B : Finset (Finset (Fin 13)), IsSteiner B 2 4 ∧
      (B.biUnion (powersetCard 3)).card = 52) ∧
    ∃ H : Finset (Finset (Fin 13)), Uniform H 3 ∧
      (∀ P : Finset (Fin 13), P.card = 2 → linkDegree H P = 2) ∧
      H.card = 52 ∧ (cliques H 2 3).card = 52 ∧
      ¬ ∃ B : Finset (Finset (Fin 13)), Uniform B 4 ∧ H = B.biUnion (powersetCard 3) := by
  refine ⟨⟨_, cyclic_design, ?_⟩, ?_⟩
  · have count := (IsSteiner.attains (t := 2) (r := 3) cyclic_design (by decide) (by decide)).2.2
    rw [Fintype.card_fin] at count
    change (translates fourBase |>.biUnion (powersetCard 3)).card * 3 = 156 at count
    omega
  let H := translates threeBase
  have u : Uniform H 3 := translate_uniform (by simp [Uniform, threeBase])
  have size : H.card = 52 := by
    have count := sum_linkDegree u 2
    rw [sum_const_nat (fun P hp => triple_degree P (mem_powersetCard.mp hp).2), card_powersetCard,
      card_univ, Fintype.card_fin] at count
    change 156 = H.card * 3 at count
    omega
  refine ⟨H, u, triple_degree, size, ?_, no_four_shadow⟩
  have eq : cliques H 2 3 = H := by
    ext X
    simp only [cliques, mem_filter, mem_powersetCard, subset_univ, true_and]
    by_cases h : X.card = 3
    · simp [h, show powersetCard 3 X = {X} by rw [← h, powersetCard_self]]
    simp [h, show X ∉ H from fun hx => h (u X hx)]
  rwa [eq]

end Stars
