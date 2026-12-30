import Conjectures.OrderedStarCliques.HighDegree
import Conjectures.OrderedStarCliques.NearExtremal

/-!
# Pruning the links and applying the stability theorem
-/

namespace OrderedStarCliques

open Finset FullStarMatching

section
variable {V : Type*} [DecidableEq V] [Fintype V] {H : Finset (Finset V)} {A : Finset V}

/-- Number of colors of `A` on the pair `x y`. -/
def cn (H : Finset (Finset V)) (A : Finset V) (x y : V) : ℕ := (A ∩ tl H x y).card

theorem cn_comm (x y : V) : cn H A x y = cn H A y x := by rw [cn, cn, tl_comm]

theorem cn_self (hH : IsTripleSystem H) (x : V) : cn H A x x = 0 := by
  rw [cn, card_eq_zero, eq_empty_iff_forall_notMem]
  intro c hc
  have := hH _ (mem_tl.1 (mem_inter.1 hc).2)
  rw [pair_eq_singleton] at this
  exact absurd this (by have := card_le_two (a := c) (b := x); omega)

theorem cn_le (x y : V) : cn H A x y ≤ A.card := card_le_card inter_subset_left

theorem two_LL (hH : IsTripleSystem H) (X : Finset V) :
    2 * totalEdges (lk H A X) = ∑ x ∈ X, ∑ y ∈ X, cn H A x y := by
  classical
  rw [totalEdges, mul_sum]
  simp_rw [two_mul_edges]
  have h1 : ∀ (c : A) (x y : X), (if (lk H A X c).Adj x y then 1 else 0) =
      if c.1 ∈ tl H x.1 y.1 then 1 else 0 := by
    intro c x y
    refine ite_congr (propext ⟨fun h => mem_tl.2 h.2, fun h => ⟨?_, mem_tl.1 h⟩⟩) (fun _ => rfl)
      fun _ => rfl
    rintro rfl
    have h2 : c.1 ∈ A ∩ tl H x.1 x.1 := mem_inter.2 ⟨c.2, h⟩
    rw [card_eq_zero.1 (cn_self hH x.1)] at h2
    simp at h2
  simp_rw [h1]
  rw [sum_comm, ← sum_coe_sort X]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, ← sum_coe_sort X]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_coe_sort A (fun c => if c ∈ tl H x.1 y.1 then 1 else 0), ← card_filter,
    filter_mem_eq_inter]
  rfl

theorem LL_erase (hH : IsTripleSystem H) {X : Finset V} {x : V} (hx : x ∈ X) :
    totalEdges (lk H A X) = totalEdges (lk H A (X.erase x)) + ∑ y ∈ X, cn H A x y := by
  have h1 := two_LL (A := A) hH X
  have h2 := two_LL (A := A) hH (X.erase x)
  rw [← add_sum_erase _ _ hx] at h1
  have h3 : ∑ z ∈ X.erase x, ∑ y ∈ X, cn H A z y =
      ∑ z ∈ X.erase x, cn H A x z + ∑ z ∈ X.erase x, ∑ y ∈ X.erase x, cn H A z y := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [← add_sum_erase _ _ hx, cn_comm z x]
  have h4 : ∑ y ∈ X, cn H A x y = ∑ y ∈ X.erase x, cn H A x y := by
    rw [← add_sum_erase _ _ hx, cn_self hH, zero_add]
  rw [h3] at h1
  omega

/-- A lower bound for the growth of the Turán number. -/
theorem turan_growth {q : ℕ} (hq : 1 ≤ q) {k : ℕ} (hk : 1 ≤ k) :
    ((q : ℤ) - 1) * (2 * k - 1) - q ^ 2 ≤
      2 * q * ((SimpleGraph.turanNumber k q : ℤ) - SimpleGraph.turanNumber (k - 1) q) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := two_mul_turan hq (j + 1)
  have h2 := two_mul_turan hq j
  have h3 := phi_le q (j + 1)
  rw [Nat.add_sub_cancel]
  zify at h1 h2 h3
  have h4 : (0 : ℤ) ≤ phi q j := Nat.cast_nonneg _
  push_cast
  nlinarith

/-- The one-shot form of the pruning: a set `X` maximizing the links' excess. -/
theorem exists_pruned (hH : IsTripleSystem H) {s q : ℕ} (hq : 1 ≤ q) (B : Finset V) (l : ℕ) :
    ∃ X ⊆ B, (∀ x ∈ X, (s : ℤ) * (((q : ℤ) - 1) * (2 * X.card - 1) - q ^ 2) - 2 * q * l ≤
        2 * q * ∑ y ∈ X, (cn H A x y : ℤ)) ∧
      (totalEdges (lk H A B) : ℤ) + s * SimpleGraph.turanNumber X.card q + l * (B.card - X.card) ≤
        totalEdges (lk H A X) + s * SimpleGraph.turanNumber B.card q := by
  let Φ : Finset V → ℤ := fun X => totalEdges (lk H A X) - s * SimpleGraph.turanNumber X.card q +
    l * X.card
  obtain ⟨X, hX, hmax⟩ := B.powerset.exists_max_image Φ ⟨B, by simp⟩
  rw [mem_powerset] at hX
  refine ⟨X, hX, fun x hx => ?_, ?_⟩
  · have h1 := hmax (X.erase x) (mem_powerset.2 ((erase_subset _ _).trans hX))
    have h2 := LL_erase (A := A) hH hx
    have hk : 1 ≤ X.card := card_pos.2 ⟨x, hx⟩
    have h3 := turan_growth hq hk
    simp only [Φ, card_erase_of_mem hx] at h1
    rw [h2] at h1
    push_cast [hk] at h1
    have h4 : (s : ℤ) * ((SimpleGraph.turanNumber X.card q : ℤ) -
        SimpleGraph.turanNumber (X.card - 1) q) - l ≤ ∑ y ∈ X, (cn H A x y : ℤ) := by linarith
    have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℤ) ≤ s by positivity)
    have h6 := mul_le_mul_of_nonneg_left h4 (show (0 : ℤ) ≤ 2 * q by positivity)
    linarith
  · have h1 := hmax B (by simp)
    simp only [Φ] at h1
    linarith

end

/-- What the stability theorem gives after pruning. All error terms are at most `η k`, with `k` the
number of remaining vertices. -/
structure Struct {V : Type*} [DecidableEq V] [Fintype V] (H : Finset (Finset V)) (A : Finset V)
    (s q K : ℕ) (η : ℝ) (X Ty I : Finset V) (h : ℕ) (p : V → Fin h) : Prop where
  sub : X ⊆ Aᶜ
  big : K ≤ X.card
  prune : (totalEdges (lk H A Aᶜ) : ℤ) + s * SimpleGraph.turanNumber X.card q +
    K * ((Aᶜ).card - X.card) ≤ totalEdges (lk H A X) + s * SimpleGraph.turanNumber (Aᶜ).card q
  deg : ∀ x ∈ X, (q : ℝ) * ∑ y ∈ X, ((s : ℝ) - cn H A x y) ≤ s * X.card + η * X.card
  one_le : 1 ≤ h
  le_q : h ≤ q
  I_sub : I ⊆ A
  colors : (s = q ∧ I.card = h) ∨ (q < s ∧ h = q ∧ I = A)
  size : ∀ j, (X.card : ℝ) ≤ h * (X.filter fun x => p x = j).card + h
  Ty_sub : Ty ⊆ X
  Ty_card : ((X \ Ty).card : ℝ) ≤ η * X.card
  Ty_le : ∀ v ∈ Ty, ({y ∈ (X : Set V) | ¬ Md H A I p v y}.ncard : ℝ) ≤ η * X.card

/-- The stability theorem for the links on a vertex set. -/
theorem exists_partition {s q : ℕ} (hq : 2 ≤ q) (hqs : q ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ n₀ : ℕ, ∀ (V : Type*) [DecidableEq V] [Fintype V] (H : Finset (Finset V))
      (A X : Finset V), IsTripleSystem H → ¬ ContainsFP (q + 1) H → A.card = s → Disjoint A X →
      n₀ ≤ X.card →
      (s * SimpleGraph.turanNumber X.card q : ℝ) - δ * (X.card : ℝ) ^ 2 ≤ totalEdges (lk H A X) →
      ∃ (h : ℕ) (p : V → Fin h) (I : Finset V), 1 ≤ h ∧ h ≤ q ∧ I ⊆ A ∧
        ((s = q ∧ I.card = h) ∨ (q < s ∧ h = q ∧ I = A)) ∧
        (∀ j, X.card ≤ h * (X.filter fun x => p x = j).card + h) ∧
        ((∑ x ∈ X, {y ∈ (X : Set V) | ¬ Md H A I p x y}.ncard : ℕ) : ℝ) ≤
          2 * (ε * (X.card : ℝ) ^ 2) + X.card := by
  classical
  obtain ⟨δ, hδ, n₀, hst⟩ := near_extremal (ι := Fin s) hq (by simpa using hqs) hε
  refine ⟨δ, hδ, n₀, fun V _ _ H A X hH hF hA hAX hX hbig => ?_⟩
  let e : Fin s ≃ A := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
  let G : Fin s → SimpleGraph X := fun i => lk H A X (e i)
  obtain ⟨h, h1, hhq, p', I', hp', hI', hd⟩ := hst X (by simpa using hX) G
    (fun hp => lk_free hF hAX (hp.of_comp (fun i => e i) e.injective)) (by
      have : totalEdges G = totalEdges (lk H A X) := by
        unfold totalEdges
        exact e.sum_comp fun c => (lk H A X c).edgeSet.ncard
      rw [this]; simpa using hbig)
  simp only [Fintype.card_coe, Fintype.card_fin] at hI' hd
  let p : V → Fin h := fun v => if hv : v ∈ X then p' ⟨v, hv⟩ else ⟨0, h1⟩
  have hp : ∀ x : X, p x.1 = p' x := fun x => by simp only [p, x.2, dite_true]
  let I : Finset V := I'.image fun i => (e i).1
  have hinj : Function.Injective fun i => (e i).1 := Subtype.val_injective.comp e.injective
  have hIm : ∀ i, (e i).1 ∈ I ↔ i ∈ I' := fun i => hinj.mem_finset_image
  refine ⟨h, p, I, h1, hhq, ?_, ?_, ?_, ?_⟩
  · intro v hv; obtain ⟨i, -, rfl⟩ := mem_image.1 hv; exact (e i).2
  · rcases hI' with h2 | ⟨h2, h3, h4⟩
    · exact Or.inl ⟨h2.1, by rw [card_image_of_injective _ hinj, h2.2]⟩
    · refine Or.inr ⟨h2, h3, ?_⟩
      ext v
      constructor
      · intro hv; obtain ⟨i, -, rfl⟩ := mem_image.1 hv; exact (e i).2
      · intro hv
        have := (hIm (e.symm ⟨v, hv⟩)).2 (by rw [h4]; exact mem_univ _)
        simpa using this
  · intro j
    have h2 : ∀ j, (X.filter fun x => p x = j).card = (univ.filter fun x : X => p' x = j).card := by
      intro j
      rw [← card_map (Function.Embedding.subtype _)]
      congr 1; ext v
      simp only [mem_filter, mem_map, mem_univ, true_and, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨hv, h3⟩; exact ⟨⟨v, hv⟩, by rw [← hp]; exact h3, rfl⟩
      · rintro ⟨x, h3, rfl⟩; exact ⟨x.2, by rw [hp]; exact h3⟩
    have h3 : ∑ i, (univ.filter fun x : X => p' x = i).card = X.card := by
      rw [← card_eq_sum_card_fiberwise (f := p') (s := univ) (t := univ) (fun _ _ => mem_univ _)]
      simp
    rw [h2, ← h3]
    calc _ ≤ ∑ _i : Fin h, ((univ.filter fun x : X => p' x = j).card + 1) :=
          sum_le_sum fun i _ => hp' i j
      _ = _ := by simp [mul_add]
  · have hset : ∀ x, {y ∈ (X : Set V) | ¬ Md H A I p x y}.ncard =
        (X.filter fun y => ¬ Md H A I p x y).card := by
      intro x
      rw [← Set.ncard_coe_finset]; congr 1; ext y; simp
    let W : Fin s → Finset (X × X) := fun i => univ.filter fun z =>
      ¬ ((G i).Adj z.1 z.2 ↔ (modelSys p' I' i).Adj z.1 z.2)
    have hW : ∀ i, (W i).card = 2 * gDist (G i) (modelSys p' I' i) := fun i => (two_mul_gDist _ _).symm
    have hsub : (X.sigma fun x => X.filter fun y => ¬ Md H A I p x y) ⊆
        (X.image fun x => (⟨x, x⟩ : Σ _ : V, V)) ∪
        univ.biUnion fun i => (W i).image fun z => (⟨z.1.1, z.2.1⟩ : Σ _ : V, V) := by
      rintro ⟨x, y⟩ hz
      obtain ⟨hx, hz⟩ := mem_sigma.1 hz
      obtain ⟨hy, hz⟩ := mem_filter.1 hz
      simp only at hx hy hz
      by_cases hxy : x = y
      · subst hxy; exact mem_union_left _ (mem_image_of_mem _ hx)
      · refine mem_union_right _ ?_
        have : ∃ c ∈ A, ¬ (c ∈ tl H x y ↔ (c ∈ I → p x ≠ p y)) := by
          by_contra! hall
          exact hz ⟨hxy, fun c hc => hall c hc⟩
        obtain ⟨c, hc, hcn⟩ := this
        refine mem_biUnion.2 ⟨e.symm ⟨c, hc⟩, mem_univ _,
          mem_image.2 ⟨(⟨x, hx⟩, ⟨y, hy⟩), mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩⟩
        intro hiff
        refine hcn ?_
        have h2 : (e (e.symm ⟨c, hc⟩)).1 = c := by simp
        have h3 := hIm (e.symm ⟨c, hc⟩)
        rw [h2] at h3
        have h4 : (G (e.symm ⟨c, hc⟩)).Adj ⟨x, hx⟩ ⟨y, hy⟩ ↔ c ∈ tl H x y := by
          change _ ∧ ({(e (e.symm ⟨c, hc⟩)).1, x, y} : Finset V) ∈ H ↔ _
          rw [h2, mem_tl]
          exact ⟨fun h => h.2, fun h => ⟨fun h' => hxy (congrArg Subtype.val h'), h⟩⟩
        have h5 : (modelSys p' I' (e.symm ⟨c, hc⟩)).Adj ⟨x, hx⟩ ⟨y, hy⟩ ↔ (c ∈ I → p x ≠ p y) := by
          change _ ∧ (_ → p' ⟨x, hx⟩ ≠ p' ⟨y, hy⟩) ↔ _
          rw [h3, ← hp, ← hp]
          exact ⟨fun h => h.2, fun h => ⟨fun h' => hxy (congrArg Subtype.val h'), h⟩⟩
        rw [← h4, ← h5]; exact hiff
    have h2 := card_le_card hsub
    rw [card_sigma] at h2
    have h3 : (∑ x ∈ X, {y ∈ (X : Set V) | ¬ Md H A I p x y}.ncard) ≤
        X.card + 2 * sysDist G (modelSys p' I') := by
      rw [sum_congr rfl fun x _ => hset x]
      refine h2.trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le ?_))
      refine card_biUnion_le.trans ?_
      rw [sysDist, mul_sum]
      exact sum_le_sum fun i _ => card_image_le.trans (hW i).le
    have h4 : ((∑ x ∈ X, {y ∈ (X : Set V) | ¬ Md H A I p x y}.ncard : ℕ) : ℝ) ≤
        X.card + 2 * sysDist G (modelSys p' I') := by exact_mod_cast h3
    linarith

end OrderedStarCliques
