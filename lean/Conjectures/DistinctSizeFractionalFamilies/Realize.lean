import Conjectures.DistinctSizeFractionalFamilies.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From units to sets (Section 6.4)

Units with multiplicities `m` and incidence `K` are turned into a closed intersecting family.
-/

namespace DistinctSizeFractionalFamilies

open Finset

theorem card_filter_fin_lt {N a : ℕ} (h : a ≤ N) :
    (univ.filter fun i : Fin N => i.val < a).card = a := by
  rw [Fin.card_filter_val_lt, min_eq_right h]

theorem card_filter_sigma {τ : Type} [Fintype τ] (g : τ → ℕ) (q : τ → Prop) [DecidablePred q] :
    (univ.filter fun p : Σ x, Fin (g x) => q p.1).card = ∑ x ∈ univ.filter q, g x := by
  have : (univ.filter fun p : Σ x, Fin (g x) => q p.1) = (univ.filter q).sigma fun _ => univ := by
    ext p; simp
  rw [this, card_sigma]
  exact sum_congr rfl fun x _ => by simp

theorem card_filter_sum {X Y : Type} [Fintype X] [Fintype Y] (q : X ⊕ Y → Prop)
    [DecidablePred q] :
    (univ.filter q).card =
      (univ.filter fun x => q (Sum.inl x)).card + (univ.filter fun y => q (Sum.inr y)).card := by
  have : univ.filter q =
      (univ.filter fun x => q (Sum.inl x)).disjSum (univ.filter fun y => q (Sum.inr y)) := by
    ext p; rcases p with x | y <;> simp
  rw [this, card_disjSum]

section
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

open Classical in
/-- The multiplicity of the units that contain every node of `S`. -/
noncomputable def mult (m : τ → ℕ) (K : τ → ι → Prop) (S : Finset ι) : ℕ :=
  ∑ x ∈ univ.filter (fun x => ∀ v ∈ S, K x v), m x

/-- Units with multiplicities give a family of sets. The point set consists of a common part of
`a M` points, of `a` points for each unit, and of private points. -/
theorem realize (a g : ℕ) (s : ι → ℕ) (m : τ → ℕ) (K : τ → ι → Prop)
    (M : ℕ) (hM : ∀ v, s v ≤ M) (hs : Function.Injective s)
    (h2 : ∀ p q, s p < s q → (∃ x, K x p ∧ K x q) → mult m K {p, q} + s p = s q)
    (h3 : ∀ p q w, s p < s q → s q < s w → (∃ x, K x p ∧ K x q ∧ K x w) →
      ∀ x, K x p → K x q → K x w)
    (hY : ∀ v, a * mult m K {v} ≤ g * s v) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (A : ι → Finset Ω),
      (∀ v, (A v).card = (a + g) * s v) ∧
      Fintype.card Ω + ∑ v, a * mult m K {v} = a * M + a * ∑ x, m x + ∑ v, g * s v ∧
      ∀ S : Finset ι, 2 ≤ S.card → ∃ v ∈ S, (a + g) * (S.inf A).card = a * (A v).card := by
  classical
  set pr : ι → ℕ := fun v => g * s v - a * mult m K {v} with hpr
  set Ω := Fin (a * M) ⊕ ((Σ x : τ, Fin (a * m x)) ⊕ (Σ v : ι, Fin (pr v))) with hΩ
  obtain ⟨In, hIn1, hIn2, hIn3⟩ : ∃ In : Ω → ι → Prop,
      (∀ i v, In (Sum.inl i) v ↔ i.val < a * s v) ∧
      (∀ y v, In (Sum.inr (Sum.inl y)) v ↔ K y.1 v) ∧
      ∀ y v, In (Sum.inr (Sum.inr y)) v ↔ y.1 = v :=
    ⟨fun p v => match p with
      | Sum.inl i => i.val < a * s v
      | Sum.inr (Sum.inl y) => K y.1 v
      | Sum.inr (Sum.inr y) => y.1 = v,
      fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  set A : ι → Finset Ω := fun v => univ.filter fun p => In p v with hA
  have hinf : ∀ S : Finset ι, S.inf A = univ.filter fun p => ∀ v ∈ S, In p v := by
    intro S
    ext p
    simp only [Finset.mem_inf, hA, mem_filter, mem_univ, true_and]
  have hcount : ∀ S : Finset ι, ∀ v₁ ∈ S, (∀ v ∈ S, s v₁ ≤ s v) → (S.inf A).card =
      a * s v₁ + (a * mult m K S + ∑ v ∈ univ.filter (fun v => ∀ w ∈ S, v = w), pr v) := by
    intro S v₁ hv₁ hmin
    rw [hinf, card_filter_sum, card_filter_sum]
    congr 1
    · refine Eq.trans (congrArg card ?_) (card_filter_fin_lt (Nat.mul_le_mul_left a (hM v₁)))
      ext i
      rw [mem_filter, mem_filter]
      simp only [hIn1]
      refine and_congr_right fun _ => ⟨fun h => h v₁ hv₁, fun h v hv => ?_⟩
      exact lt_of_lt_of_le h (Nat.mul_le_mul_left a (hmin v hv))
    · congr 1
      · rw [mult, mul_sum]
        refine Eq.trans (congrArg card ?_)
          (card_filter_sigma (fun x => a * m x) (fun x => ∀ v ∈ S, K x v))
        ext y
        simp only [mem_filter, hIn2]
      · refine Eq.trans (congrArg card ?_) (card_filter_sigma pr (fun v => ∀ w ∈ S, v = w))
        ext y
        simp only [mem_filter, hIn3]
  have hcard : ∀ v, (A v).card = (a + g) * s v := by
    intro v
    have := hcount {v} v (mem_singleton_self v) (by simp)
    rw [inf_singleton] at this
    rw [this]
    have e : (univ.filter fun u : ι => ∀ w ∈ ({v} : Finset ι), u = w) = {v} := by
      ext u; simp
    rw [e, sum_singleton]
    have := hY v
    simp only [hpr]
    rw [add_mul]; omega
  refine ⟨Ω, inferInstance, inferInstance, A, hcard, ?_, ?_⟩
  · have e : Fintype.card Ω = a * M + (a * ∑ x, m x + ∑ v, pr v) := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
      simp [mul_sum]
    have e2 : ∑ v, pr v + ∑ v, a * mult m K {v} = ∑ v, g * s v := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v _ => Nat.sub_add_cancel (hY v)
    rw [e]; omega
  · intro S hS
    obtain ⟨v₁, hv₁, hmin₁⟩ := exists_min_image S s (card_pos.1 (by omega))
    have hS' : (S.erase v₁).Nonempty := by
      rw [← card_pos, card_erase_of_mem hv₁]; omega
    obtain ⟨v₂, hv₂, hmin₂⟩ := exists_min_image (S.erase v₁) s hS'
    obtain ⟨hne, hv₂S⟩ := mem_erase.1 hv₂
    have hlt : s v₁ < s v₂ := lt_of_le_of_ne (hmin₁ v₂ hv₂S) fun e => hne (hs e).symm
    have hc := hcount S v₁ hv₁ hmin₁
    have e : (univ.filter fun u : ι => ∀ w ∈ S, u = w) = ∅ := by
      ext u
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro h
      exact hne ((h v₂ hv₂S).symm.trans (h v₁ hv₁))
    rw [e, sum_empty, add_zero] at hc
    by_cases hex : ∃ x, ∀ v ∈ S, K x v
    · obtain ⟨x, hx⟩ := hex
      refine ⟨v₂, hv₂S, ?_⟩
      have hm : mult m K S = mult m K {v₁, v₂} := by
        rw [mult, mult]
        congr 1
        refine filter_congr fun y _ => ?_
        constructor
        · intro h v hv
          rcases mem_insert.1 hv with rfl | hv
          · exact h _ hv₁
          · rw [mem_singleton.1 hv]; exact h _ hv₂S
        · intro h v hv
          have k1 := h v₁ (mem_insert_self _ _)
          have k2 := h v₂ (mem_insert_of_mem (mem_singleton_self _))
          by_cases e1 : v = v₁
          · rw [e1]; exact k1
          by_cases e2 : v = v₂
          · rw [e2]; exact k2
          have hlt2 : s v₂ < s v := lt_of_le_of_ne (hmin₂ v (mem_erase.2 ⟨e1, hv⟩))
            fun e => e2 (hs e).symm
          exact h3 v₁ v₂ v hlt hlt2 ⟨x, hx _ hv₁, hx _ hv₂S, hx _ hv⟩ y k1 k2
      have := h2 v₁ v₂ hlt ⟨x, hx _ hv₁, hx _ hv₂S⟩
      rw [hc, hcard, hm, ← this]; ring
    · refine ⟨v₁, hv₁, ?_⟩
      have hm : mult m K S = 0 := by
        rw [mult, filter_false_of_mem fun x _ h => hex ⟨x, h⟩, sum_empty]
      rw [hc, hcard, hm]; ring

end

/-- Sets indexed by nodes with distinct sizes form a family that is closed for every `r`. -/
theorem family_of_index {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω]
    (a b : ℕ) (hb : 0 < b) (s : ι → ℕ) (hs : Function.Injective s) (A : ι → Finset Ω)
    (hA : ∀ v, (A v).card = b * s v)
    (hcl : ∀ S : Finset ι, 2 ≤ S.card → ∃ v ∈ S, b * (S.inf A).card = a * (A v).card) :
    (univ.image A).card = Fintype.card ι ∧ DistinctSizes (univ.image A) ∧
      ∀ r, IsClosedIntersecting ((a : ℚ) / b) r (univ.image A) := by
  have hsz : ∀ u v, (A u).card = (A v).card → u = v := by
    intro u v h
    rw [hA, hA] at h
    exact hs (Nat.eq_of_mul_eq_mul_left hb h)
  have hinj : Function.Injective A := fun u v h => hsz u v (by rw [h])
  refine ⟨by rw [card_image_of_injective _ hinj, card_univ], ?_, ?_⟩
  · intro P hP Q hQ h
    obtain ⟨u, -, rfl⟩ := mem_image.1 hP
    obtain ⟨v, -, rfl⟩ := mem_image.1 hQ
    rw [hsz u v h]
  · intro r S hS h2 _
    obtain ⟨S', -, rfl⟩ := subset_image_iff.1 hS
    rw [card_image_of_injective _ hinj] at h2
    obtain ⟨v, hv, h⟩ := hcl S' h2
    refine ⟨A v, mem_image_of_mem _ hv, ?_⟩
    rw [inf_image, Function.id_comp]
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have h' : (b : ℚ) * (S'.inf A).card = a * (A v).card := by exact_mod_cast h
    field_simp
    rw [mul_comm]
    exact h'

end DistinctSizeFractionalFamilies
