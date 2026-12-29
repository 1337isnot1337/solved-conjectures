import Conjectures.EdgeCriticalTreeTriples.Forest

/-!
# Counting triples by their light pairs
-/

namespace EdgeCriticalTreeTriples

open Finset

section ordered
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every triple has six orderings. -/
theorem card_ordered (H : Finset (Finset V)) (hH : IsTripleSystem H) :
    #{p : V × V × V | {p.1, p.2.1, p.2.2} ∈ H} = 6 * #H := by
  rw [card_eq_sum_card_fiberwise (f := fun p : V × V × V => ({p.1, p.2.1, p.2.2} : Finset V))
    (t := H) (fun p hp => by simpa using hp)]
  rw [sum_const_nat (m := 6), mul_comm]
  intro h hh
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 (hH h hh)
  have : ({p ∈ ({p : V × V × V | {p.1, p.2.1, p.2.2} ∈ H} : Finset (V × V × V)) |
      ({p.1, p.2.1, p.2.2} : Finset V) = {a, b, c}} : Finset (V × V × V)) =
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
    ext ⟨x, y, z⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      have hne := triple_ne hH h1
      have hx : x ∈ ({a, b, c} : Finset V) := h2 ▸ by simp
      have hy : y ∈ ({a, b, c} : Finset V) := h2 ▸ by simp
      have hz : z ∈ ({a, b, c} : Finset V) := h2 ▸ by simp
      simp only [mem_insert, mem_singleton] at hx hy hz
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;> simp_all
    · have e : ({x, y, z} : Finset V) = {a, b, c} → {x, y, z} ∈ H ∧
          ({x, y, z} : Finset V) = {a, b, c} := fun h => ⟨h ▸ hh, h⟩
      rintro (h | h | h | h | h | h) <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> apply e <;> ext v <;>
        simp only [mem_insert, mem_singleton] <;> tauto
  rw [this]
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
    card_insert_of_notMem, card_singleton] <;>
    simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]

/-- The ordered shadow: ordered pairs lying in a triple. -/
def oShadow (H : Finset (Finset V)) : Finset (V × V) := {p | 0 < codeg H p.1 p.2}

lemma mem_oShadow {H : Finset (Finset V)} {x y : V} :
    (x, y) ∈ oShadow H ↔ ∃ z, {x, y, z} ∈ H := by
  simp only [oShadow, mem_filter, mem_univ, true_and, codeg, card_pos]
  constructor
  · rintro ⟨z, hz⟩; exact ⟨z, by simpa using hz⟩
  · rintro ⟨z, hz⟩; exact ⟨z, by simpa using hz⟩

lemma oShadow_symm {H : Finset (Finset V)} {x y : V} (h : (x, y) ∈ oShadow H) :
    (y, x) ∈ oShadow H := by
  rw [mem_oShadow] at h ⊢
  obtain ⟨z, hz⟩ := h
  exact ⟨z, by rwa [Finset.insert_comm]⟩

/-- Light shadow pairs inside `U`. -/
def lightPairs (H : Finset (Finset V)) (M : ℕ) (U : Finset V) : Finset (V × V) :=
  {p | p.1 ∈ U ∧ p.2 ∈ U ∧ p ∈ oShadow H ∧ ¬ Hv H M p.1 p.2}

lemma mem_lightPairs {H : Finset (Finset V)} {M : ℕ} {U : Finset V} {x y : V} :
    (x, y) ∈ lightPairs H M U ↔ x ∈ U ∧ y ∈ U ∧ (x, y) ∈ oShadow H ∧ ¬ Hv H M x y := by
  simp [lightPairs]

lemma lightPairs_symm {H : Finset (Finset V)} {M : ℕ} {U : Finset V} {x y : V}
    (h : (x, y) ∈ lightPairs H M U) : (y, x) ∈ lightPairs H M U := by
  rw [mem_lightPairs] at h ⊢
  exact ⟨h.2.1, h.1, oShadow_symm h.2.2.1, fun h' => h.2.2.2 h'.symm⟩

/-- The heavy degree. -/
def hdeg (H : Finset (Finset V)) (M : ℕ) (x : V) : ℕ := #{y | Hv H M x y}

lemma card_filter_prod {A B : Type*} [Fintype A] [Fintype B] (P : A → B → Prop)
    [∀ a b, Decidable (P a b)] :
    #{p : A × B | P p.1 p.2} = ∑ a, #{b | P a b} := by
  simp only [card_filter]
  exact Fintype.sum_prod_type _

/-- The basic count: twice the number of triples is at most the contribution of the light pairs
inside `U` plus the exceptional triples. -/
theorem two_mul_card_le (H : Finset (Finset V)) (hH : IsTripleSystem H) (M : ℕ) (U X : Finset V) :
    2 * #H ≤ ∑ p ∈ lightPairs H M U, (#(twoHv H M X p.1 p.2) + #(oneHv H M U p.1 p.2)) +
      (6 * #{h ∈ H | ∀ x ∈ h, ∀ y ∈ h, x ≠ y → Hv H M x y} +
        6 * #{h ∈ H | ∀ x ∈ h, ∀ y ∈ h, x ≠ y → ¬ Hv H M x y} +
        2 * (#Uᶜ * Fintype.card V * M) + ∑ w ∈ Xᶜ, hdeg H M w * hdeg H M w) := by
  classical
  set H₃ := {h ∈ H | ∀ x ∈ h, ∀ y ∈ h, x ≠ y → Hv H M x y}
  set H₀ := {h ∈ H | ∀ x ∈ h, ∀ y ∈ h, x ≠ y → ¬ Hv H M x y}
  let O : Finset (V × V × V) := {p | {p.1, p.2.1, p.2.2} ∈ H}
  let P₁ : Finset (V × V × V) := {p | {p.1, p.2.1, p.2.2} ∈ H₃}
  let P₂ : Finset (V × V × V) := {p | {p.1, p.2.1, p.2.2} ∈ H₀}
  let P₃ : Finset (V × V × V) := {p | p.1 ∉ U ∧ {p.1, p.2.1, p.2.2} ∈ H ∧ ¬ Hv H M p.1 p.2.1}
  let P₄ : Finset (V × V × V) := {p | p.2.1 ∉ U ∧ {p.1, p.2.1, p.2.2} ∈ H ∧ ¬ Hv H M p.1 p.2.1}
  let P₅ : Finset (V × V × V) := {p | p.2.2 ∉ X ∧ Hv H M p.1 p.2.2 ∧ Hv H M p.2.1 p.2.2}
  let P₆ : Finset (V × V × V) := {p | (p.1, p.2.1) ∈ lightPairs H M U ∧
    p.2.2 ∈ twoHv H M X p.1 p.2.1}
  let P₇ : Finset (V × V × V) := {p | (p.1, p.2.1) ∈ lightPairs H M U ∧
    p.2.2 ∈ oneHv H M U p.1 p.2.1}
  let P := P₁ ∪ P₂ ∪ P₃ ∪ P₄ ∪ P₅ ∪ P₆ ∪ P₇
  let rot : V × V × V → V × V × V := fun p => (p.2.1, p.2.2, p.1)
  have hrot : Function.Injective rot := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [rot, Prod.mk.injEq] at h ⊢; tauto
  have rotT : ∀ x y z : V, ({y, z, x} : Finset V) = {x, y, z} := by
    intro x y z; ext v; simp only [mem_insert, mem_singleton]; tauto
  -- a triple whose first pair is light and whose third vertex is arbitrary
  have hcase : ∀ x y z, {x, y, z} ∈ H → ¬ Hv H M x y →
      (Hv H M x z ∧ Hv H M y z) → (x, y, z) ∈ P := by
    intro x y z h hl ⟨h1, h2⟩
    simp only [P, mem_union]
    by_cases hx : x ∈ U
    · by_cases hy : y ∈ U
      · by_cases hz : z ∈ X
        · refine .inl (.inr ?_)
          simp only [P₆, mem_filter, mem_univ, true_and]
          exact ⟨mem_lightPairs.2 ⟨hx, hy, mem_oShadow.2 ⟨z, h⟩, hl⟩, mem_twoHv.2 ⟨hz, h, h1, h2⟩⟩
        · refine .inl (.inl (.inr ?_)); simp [P₅, hz, h1, h2]
      · refine .inl (.inl (.inl (.inr ?_))); simpa [P₄, hy, h] using hl
    · refine .inl (.inl (.inl (.inl (.inr ?_)))); simpa [P₃, hx, h] using hl
  have hcase1 : ∀ x y z, {x, y, z} ∈ H → ¬ Hv H M x y → Hv H M x z → ¬ Hv H M y z →
      (x, y, z) ∈ P ∨ (y, z, x) ∈ P := by
    intro x y z h hl h1 h2
    simp only [P, mem_union]
    by_cases hx : x ∈ U
    · by_cases hy : y ∈ U
      · by_cases hz : z ∈ U
        · refine .inl (.inr ?_)
          simp only [P₇, mem_filter, mem_univ, true_and]
          refine ⟨mem_lightPairs.2 ⟨hx, hy, mem_oShadow.2 ⟨z, h⟩, hl⟩, mem_oneHv.2
            ⟨mem_hnbr.2 ⟨hx, hz, h1⟩, by rwa [Finset.pair_comm], hl, fun h' => h2 h'.symm⟩⟩
        · refine .inr (.inl (.inl (.inl (.inr ?_))))
          simp only [P₄, mem_filter, mem_univ, true_and]
          exact ⟨hz, by rwa [rotT], h2⟩
      · refine .inl (.inl (.inl (.inl (.inr ?_)))); simpa [P₄, hy, h] using hl
    · refine .inl (.inl (.inl (.inl (.inl (.inr ?_))))); simpa [P₃, hx, h] using hl
  have hcov : O ⊆ (P ∪ ({p | rot p ∈ P} : Finset _)) ∪ ({p | rot (rot p) ∈ P} : Finset _) := by
    rintro ⟨x, y, z⟩ h
    replace h : {x, y, z} ∈ H := by simpa [O] using h
    have h' : {y, z, x} ∈ H := by rwa [rotT]
    have h'' : {z, x, y} ∈ H := by rwa [rotT, rotT]
    have goal : (x, y, z) ∈ P ∨ (y, z, x) ∈ P ∨ (z, x, y) ∈ P → (x, y, z) ∈
        (P ∪ ({p | rot p ∈ P} : Finset _)) ∪ ({p | rot (rot p) ∈ P} : Finset _) := by
      simp only [mem_union, mem_filter, mem_univ, true_and, rot]; tauto
    apply goal
    have hc : ∀ {u v}, Hv H M u v → Hv H M v u := fun h => h.symm
    by_cases a : Hv H M x y <;> by_cases b : Hv H M y z <;> by_cases c : Hv H M x z
    · left
      simp only [P, mem_union]
      refine .inl (.inl (.inl (.inl (.inl (.inl ?_)))))
      simp only [P₁, H₃, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      refine ⟨h, ?_⟩
      rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) huv
      all_goals first | exact absurd rfl huv | assumption | (apply hc; assumption)
    · exact .inr (.inr (hcase z x y h'' (fun h => c (hc h)) ⟨hc b, a⟩))
    · exact .inr (.inl (hcase y z x h' b ⟨hc a, hc c⟩))
    · -- only `x y` is heavy
      rcases hcase1 y z x h' b (hc a) (fun h => c (hc h)) with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · exact .inl (hcase x y z h a ⟨c, b⟩)
    · rcases hcase1 z x y h'' (fun h => c (hc h)) (hc b) a with h | h
      · exact .inr (.inr h)
      · exact .inl h
    · rcases hcase1 x y z h a c b with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · left
      simp only [P, mem_union]
      refine .inl (.inl (.inl (.inl (.inl (.inr ?_)))))
      simp only [P₂, H₀, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      refine ⟨h, ?_⟩
      rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) huv
      all_goals first | exact absurd rfl huv | assumption | (intro h; have := hc h; contradiction)
  have hO : #O = 6 * #H := card_ordered H hH
  have hr1 : #({p | rot p ∈ P} : Finset (V × V × V)) ≤ #P :=
    card_le_card_of_injOn rot (fun p hp => by simpa using hp) hrot.injOn
  have hr2 : #({p | rot (rot p) ∈ P} : Finset (V × V × V)) ≤ #P :=
    card_le_card_of_injOn (rot ∘ rot) (fun p hp => by simpa using hp) (hrot.comp hrot).injOn
  have h1 := (card_le_card hcov).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have hP : #P ≤ #P₁ + #P₂ + #P₃ + #P₄ + #P₅ + #P₆ + #P₇ := by
    simp only [P]
    iterate 5 refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact card_union_le _ _
  have c1 : #P₁ = 6 * #H₃ := card_ordered H₃ fun h hh => hH h (mem_filter.1 hh).1
  have c2 : #P₂ = 6 * #H₀ := card_ordered H₀ fun h hh => hH h (mem_filter.1 hh).1
  have cl : ∀ x y, #{z | {x, y, z} ∈ H ∧ ¬ Hv H M x y} ≤ M := by
    intro x y
    by_cases h : Hv H M x y
    · simp [h]
    · refine (card_le_card fun z hz => ?_).trans (not_le.1 h).le
      simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.1
  have c3 : #P₃ ≤ #Uᶜ * Fintype.card V * M := by
    calc #P₃ = ∑ x, #{q : V × V | x ∉ U ∧ {x, q.1, q.2} ∈ H ∧ ¬ Hv H M x q.1} :=
          card_filter_prod fun x (q : V × V) => x ∉ U ∧ {x, q.1, q.2} ∈ H ∧ ¬ Hv H M x q.1
      _ ≤ ∑ x, if x ∈ Uᶜ then Fintype.card V * M else 0 := by
          refine sum_le_sum fun x _ => ?_
          split_ifs with hx
          · rw [card_filter_prod fun y z => x ∉ U ∧ {x, y, z} ∈ H ∧ ¬ Hv H M x y]
            refine (sum_le_card_nsmul _ _ M fun y _ => ?_).trans (by simp)
            exact (card_le_card fun z hz => by
              simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.2).trans (cl x y)
          · rw [mem_compl] at hx
            rw [filter_eq_empty_iff.2 fun _ _ h => hx h.1]; simp
      _ = _ := by rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_assoc]
  have c4 : #P₄ ≤ #Uᶜ * Fintype.card V * M := by
    refine le_trans ?_ c3
    refine card_le_card_of_injOn (fun p => (p.2.1, p.1, p.2.2)) ?_ ?_
    · rintro ⟨x, y, z⟩ hp
      simp only [P₃, P₄, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      exact ⟨hp.1, by rw [Finset.insert_comm]; exact hp.2.1, fun h => hp.2.2 h.symm⟩
    · rintro ⟨x, y, z⟩ _ ⟨x', y', z'⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢; tauto
  have c5 : #P₅ ≤ ∑ w ∈ Xᶜ, hdeg H M w * hdeg H M w := by
    have : #P₅ ≤ #(Xᶜ.sigma fun w => ({y | Hv H M w y} : Finset V) ×ˢ
        ({y | Hv H M w y} : Finset V)) := by
      refine card_le_card_of_injOn (fun p => ⟨p.2.2, p.1, p.2.1⟩) ?_ ?_
      · rintro ⟨x, y, z⟩ hp
        simp only [P₅, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
        simp only [mem_coe, mem_sigma, mem_compl, mem_product, mem_filter, mem_univ, true_and]
        exact ⟨hp.1, hp.2.1.symm, hp.2.2.symm⟩
      · rintro ⟨x, y, z⟩ _ ⟨x', y', z'⟩ _ h
        simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h ⊢; tauto
    refine this.trans ?_
    rw [card_sigma]
    exact sum_le_sum fun w _ => by rw [card_product]; exact le_rfl
  have fib : ∀ (Q : Finset (V × V)) (F : V → V → Finset V),
      #({p | (p.1, p.2.1) ∈ Q ∧ p.2.2 ∈ F p.1 p.2.1} : Finset (V × V × V)) ≤
        ∑ q ∈ Q, #(F q.1 q.2) := by
    intro Q F
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun p => ⟨(p.1, p.2.1), p.2.2⟩) ?_ ?_
    · rintro ⟨x, y, z⟩ hp
      simpa using hp
    · rintro ⟨x, y, z⟩ _ ⟨x', y', z'⟩ _ h
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h ⊢; tauto
  have c6 : #P₆ ≤ _ := fib (lightPairs H M U) (twoHv H M X)
  have c7 : #P₇ ≤ _ := fib (lightPairs H M U) (oneHv H M U)
  rw [sum_add_distrib]
  omega

end ordered

end EdgeCriticalTreeTriples
