import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Models in a Corson compact space

Let `f : X → Γ → ℝ` be continuous and injective on a compact space `X`, and let every `f y` have
countable support. The written proof uses the restrictions of points to elementary submodels of
`H(θ)`. Only a small part of elementarity is needed. For every finite system `G` of rational
intervals `pick f G` is a point of `X` in this system, if there is one. A *model* is a set `N ⊆ Γ`
such that the support of `pick f G` is in `N` whenever the coordinates of `G` are in `N`. The points
`pick f G` of this kind form the set `pts f N`, which has the part of `X ∩ N` in the written proof.

`exists_retraction` is Lemma 5: the restriction to `N` is a continuous map from `X` to the closure
of `pts f N`. `exists_finite_hull` says that the hull operator is finitary, and `mk_hull_le` bounds
its cardinality.
-/

universe u v

open Set Filter Topology Cardinal

namespace FreeGroupsSuitableSets

variable {X : Type u} {Γ : Type v} (f : X → Γ → ℝ)

/-- The support of a point of `X`. -/
def supp (y : X) : Set Γ := {γ | f y γ ≠ 0}

/-- The point `y` satisfies the finite system `G` of open rational intervals. -/
def Sat (G : Finset (Γ × ℚ × ℚ)) (y : X) : Prop :=
  ∀ p ∈ G, (p.2.1 : ℝ) < f y p.1 ∧ f y p.1 < p.2.2

/-- The coordinates of `G` are in `N`. -/
def Over (G : Finset (Γ × ℚ × ℚ)) (N : Set Γ) : Prop := ∀ p ∈ G, p.1 ∈ N

variable [Nonempty X]

open Classical in
/-- A solution of the system `G`, if there is one. -/
noncomputable def pick (G : Finset (Γ × ℚ × ℚ)) : X :=
  if h : ∃ y, Sat f G y then h.choose else Classical.arbitrary X

variable {f}

theorem sat_pick {G : Finset (Γ × ℚ × ℚ)} {y : X} (h : Sat f G y) : Sat f G (pick f G) := by
  have h' : ∃ y, Sat f G y := ⟨y, h⟩
  rw [pick, dite_eq_left h']
  exact h'.choose_spec

variable (f)

/-- `N` is closed under the choice of solutions of finite systems. -/
def Model (N : Set Γ) : Prop := ∀ G, Over G N → supp f (pick f G) ⊆ N

/-- The chosen solutions of the systems with coordinates in `N`. -/
def pts (N : Set Γ) : Set X := {y | ∃ G, Over G N ∧ pick f G = y}

/-- The least model that contains `A`. -/
def hull (A : Set Γ) : Set Γ := ⋂₀ {N | Model f N ∧ A ⊆ N}

theorem subset_hull (A : Set Γ) : A ⊆ hull f A := subset_sInter fun _ h => h.2

variable {f}

theorem hull_subset {A N : Set Γ} (hN : Model f N) (h : A ⊆ N) : hull f A ⊆ N :=
  sInter_subset_of_mem ⟨hN, h⟩

theorem model_hull (A : Set Γ) : Model f (hull f A) := fun _ hG =>
  subset_sInter fun _ hN => hN.1 _ fun p hp => hG p hp _ hN

theorem hull_mono {A B : Set Γ} (h : A ⊆ B) : hull f A ⊆ hull f B :=
  hull_subset (model_hull B) (h.trans (subset_hull f B))

theorem pts_nonempty (N : Set Γ) : (pts f N).Nonempty := ⟨_, ∅, by simp [Over], rfl⟩

theorem supp_subset_of_mem_pts {N : Set Γ} (hN : Model f N) {y : X} (hy : y ∈ pts f N) :
    supp f y ⊆ N := by
  obtain ⟨G, hG, rfl⟩ := hy
  exact hN G hG

theorem countable_pts {N : Set Γ} (hN : N.Countable) : (pts f N).Countable := by
  have : Countable N := hN
  refine (countable_range fun G : Finset (N × ℚ × ℚ) =>
    pick f (G.map ⟨fun p => ((p.1 : Γ), p.2), fun p q h => by
      simpa [Prod.ext_iff, Subtype.ext_iff] using h⟩)).mono ?_
  classical
  rintro _ ⟨G, hG, rfl⟩
  refine ⟨G.attach.image fun p => (⟨p.1.1, hG _ p.2⟩, p.1.2), ?_⟩
  change pick f _ = pick f G
  congr 1
  ext p
  simp only [Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    exact q.2
  · intro hp
    exact ⟨_, ⟨⟨p, hp⟩, rfl⟩, rfl⟩

/-- Finitely many elements of the hull of `A` are in the hull of a finite subset of `A`. -/
theorem exists_finite_hull {A : Set Γ} {G : Finset (Γ × ℚ × ℚ)} (hG : Over G (hull f A)) :
    ∃ T ⊆ A, T.Finite ∧ Over G (hull f T) := by
  let N : Set Γ := {γ | ∃ T ⊆ A, T.Finite ∧ γ ∈ hull f T}
  have key (G : Finset (Γ × ℚ × ℚ)) (hG : Over G N) : ∃ T ⊆ A, T.Finite ∧ Over G (hull f T) := by
    have h (p : G) : ∃ T ⊆ A, T.Finite ∧ p.1.1 ∈ hull f T := hG p.1 p.2
    choose T hT hTf hp using h
    exact ⟨⋃ p, T p, iUnion_subset hT, finite_iUnion hTf, fun p hp' =>
      hull_mono (subset_iUnion T ⟨p, hp'⟩) (hp ⟨p, hp'⟩)⟩
  have hN : Model f N := fun G hG γ hγ => by
    obtain ⟨T, hT, hTf, h⟩ := key G hG
    exact ⟨T, hT, hTf, model_hull T G h hγ⟩
  refine key G fun p hp => hull_subset hN (fun γ hγ => ?_) (hG p hp)
  exact ⟨{γ}, singleton_subset_iff.2 hγ, finite_singleton γ, subset_hull f _ rfl⟩

/-- The hull of `A` has cardinality at most `max ℵ₀ #A`. -/
theorem mk_hull_le (hs : ∀ y, (supp f y).Countable) (A : Set Γ) : #(hull f A) ≤ max ℵ₀ #A := by
  set κ := max ℵ₀ #A with hκ
  have hκ0 : ℵ₀ ≤ κ := le_max_left _ _
  let emb (B : Set Γ) : B × ℚ × ℚ ↪ Γ × ℚ × ℚ :=
    ⟨fun p => ((p.1 : Γ), p.2), fun p q h => by simpa [Prod.ext_iff, Subtype.ext_iff] using h⟩
  let grow (B : Set Γ) : Set Γ := B ∪ ⋃ G : Finset (B × ℚ × ℚ), supp f (pick f (G.map (emb B)))
  have hgrow (B : Set Γ) (hB : #B ≤ κ) : #(grow B) ≤ κ := by
    have h1 : #(Finset (B × ℚ × ℚ)) ≤ κ := by
      have h2 : #(B × ℚ × ℚ) ≤ κ := by
        rw [mk_prod, lift_uzero, mk_eq_aleph0 (ℚ × ℚ), lift_aleph0]
        exact mul_le_of_le hκ0 hB hκ0
      rcases finite_or_infinite (B × ℚ × ℚ) with h | h
      · exact (mk_le_aleph0 (α := Finset (B × ℚ × ℚ))).trans hκ0
      · rwa [mk_finset_of_infinite]
    refine (mk_union_le _ _).trans (add_le_of_le hκ0 hB ?_)
    refine (mk_iUnion_le _).trans (mul_le_of_le hκ0 h1 (ciSup_le' fun G => ?_))
    exact (le_aleph0_iff_set_countable.2 (hs _)).trans hκ0
  let st : ℕ → Set Γ := fun n => grow^[n] A
  have hst (n : ℕ) : st (n + 1) = grow (st n) := Function.iterate_succ_apply' grow n A
  have hmono : Monotone st := monotone_nat_of_le_succ fun n => by
    rw [hst]; exact subset_union_left
  have hle (n : ℕ) : #(st n) ≤ κ := by
    induction n with
    | zero => exact le_max_right _ _
    | succ n ih => rw [hst]; exact hgrow _ ih
  have hN : Model f (⋃ n, st n) := by
    intro G hG
    have h1 : ∃ n, Over G (st n) := by
      have h (p : G) : ∃ n, p.1.1 ∈ st n := mem_iUnion.1 (hG p.1 p.2)
      choose n hn using h
      obtain ⟨m, hm⟩ := (finite_range n).bddAbove
      exact ⟨m, fun p hp => hmono (hm ⟨⟨p, hp⟩, rfl⟩) (hn ⟨p, hp⟩)⟩
    obtain ⟨n, hn⟩ := h1
    classical
    refine subset_iUnion_of_subset (n + 1) ?_
    rw [hst]
    refine subset_union_of_subset_right (subset_iUnion_of_subset
      (G.attach.image fun p => (⟨p.1.1, hn _ p.2⟩, p.1.2)) ?_) _
    rw [show ((G.attach.image fun p => ((⟨p.1.1, hn _ p.2⟩ : st n), p.1.2)).map (emb (st n))) = G
      from ?_]
    ext p
    simp only [Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact q.2
    · intro hp
      exact ⟨_, ⟨⟨p, hp⟩, rfl⟩, rfl⟩
  refine (mk_le_mk_of_subset (hull_subset hN (subset_iUnion st 0))).trans ?_
  have h2 := mk_iUnion_le_sum_mk_lift (f := st)
  rw [lift_uzero] at h2
  refine h2.trans ((sum_le_lift_mk_mul_iSup _).trans ?_)
  rw [mk_nat, lift_aleph0]
  exact mul_le_of_le hκ0 hκ0 (ciSup_le' hle)

variable [TopologicalSpace X] [CompactSpace X]

/-- **Lemma 5.** If `N` is a model, the restriction of the points of `X` to `N` is a continuous map
`r : X → X`, and its values are in the closure of `pts f N`. -/
theorem exists_retraction (hf : Continuous f) (hi : Function.Injective f) {N : Set Γ}
    (hN : Model f N) : ∃ r : X → X, Continuous r ∧ (∀ y, ∀ γ ∈ N, f (r y) γ = f y γ) ∧
      (∀ y, ∀ γ ∉ N, f (r y) γ = 0) ∧ ∀ y, r y ∈ closure (pts f N) := by
  classical
  have he : IsClosedEmbedding f := hf.isClosedEmbedding hi
  let ρ : X → Γ → ℝ := fun y γ => if γ ∈ N then f y γ else 0
  have hρ : Continuous ρ := continuous_pi fun γ => by
    by_cases h : γ ∈ N
    · have h1 : Continuous fun y => f y γ := (continuous_apply γ).comp hf
      simpa [ρ, h] using h1
    · simpa [ρ, h] using continuous_const
  have hcl (y : X) : ρ y ∈ closure (f '' pts f N) := by
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    rw [nhds_pi, Filter.mem_pi] at hV
    obtain ⟨I, hI, t, ht, hV⟩ := hV
    have h1 (γ : Γ) : ∃ q : ℚ × ℚ, (q.1 : ℝ) < ρ y γ ∧ ρ y γ < q.2 ∧ Ioo (q.1 : ℝ) q.2 ⊆ t γ := by
      obtain ⟨a, b, h2, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1 (ht γ)
      obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn h2.1
      obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn h2.2
      exact ⟨(c, d), hc2, hd1, (Ioo_subset_Ioo hc1.le hd2.le).trans h3⟩
    choose q hq1 hq2 hq3 using h1
    let G : Finset (Γ × ℚ × ℚ) := (hI.toFinset.filter (· ∈ N)).image fun γ => (γ, q γ)
    have hG : Over G N := by
      intro p hp
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hp
      exact (Finset.mem_filter.1 hγ).2
    have hy : Sat f G y := by
      intro p hp
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hp
      have h4 : ρ y γ = f y γ := ite_eq_left (Finset.mem_filter.1 hγ).2
      exact ⟨h4 ▸ hq1 γ, h4 ▸ hq2 γ⟩
    refine ⟨f (pick f G), hV fun γ hγ => ?_, mem_image_of_mem f ⟨G, hG, rfl⟩⟩
    by_cases hγN : γ ∈ N
    · exact hq3 γ (sat_pick hy (γ, q γ) (Finset.mem_image.2
        ⟨γ, Finset.mem_filter.2 ⟨hI.mem_toFinset.2 hγ, hγN⟩, rfl⟩))
    · have h5 : f (pick f G) γ = 0 := by
        by_contra h
        exact hγN (hN G hG h)
      have h6 : ρ y γ = 0 := ite_eq_right hγN
      rw [h5, ← h6]
      exact mem_of_mem_nhds (ht γ)
  have hex (y : X) : ∃ z ∈ closure (pts f N), f z = ρ y := by
    have := hcl y
    rwa [he.isClosedMap.closure_image_eq_of_continuous he.continuous] at this
  choose r hr hrρ using hex
  refine ⟨r, he.isInducing.continuous_iff.2 ?_, fun y γ h => ?_, fun y γ h => ?_, hr⟩
  · rwa [show f ∘ r = ρ from funext hrρ]
  · rw [hrρ]; exact ite_eq_left h
  · rw [hrρ]; exact ite_eq_right h

omit [Nonempty X] [TopologicalSpace X] [CompactSpace X] in
/-- **Lemma 5, last part.** The retractions to two models commute. -/
theorem retraction_comm (hi : Function.Injective f) {M N : Set Γ} {r s : X → X}
    (hr : ∀ y, ∀ γ ∈ M, f (r y) γ = f y γ) (hr0 : ∀ y, ∀ γ ∉ M, f (r y) γ = 0)
    (hs : ∀ y, ∀ γ ∈ N, f (s y) γ = f y γ) (hs0 : ∀ y, ∀ γ ∉ N, f (s y) γ = 0) (y : X) :
    r (s y) = s (r y) := by
  refine hi (funext fun γ => ?_)
  by_cases hM : γ ∈ M <;> by_cases hN : γ ∈ N <;> simp [*]

end FreeGroupsSuitableSets
