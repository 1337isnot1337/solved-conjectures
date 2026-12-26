import GrekosShortDefs

/-! # Projecting a dense class of rows

First fix a common label and an exact set of positions. Then count tuples
by their restrictions to those positions and to the complement. The argument
counts indices throughout, so equality of represented values is harmless. -/

namespace GrekosScalar
open Finset

private theorem dense_fiber {α β : Type*} [Fintype β] [Nonempty β] [DecidableEq β]
    (U : Finset α) (key : α → β) :
    ∃ b : β, U.card ≤ Fintype.card β * (U.filter (fun t => key t = b)).card := by
  obtain ⟨b, _, best⟩ := exists_max_image univ
    (fun b => (U.filter (fun t => key t = b)).card) univ_nonempty
  have bound := sum_le_sum best
  rw [sum_card_fiberwise_eq_card_filter] at bound
  exact ⟨b, by simpa using bound⟩

variable {Λ : Type*} {m n K : ℕ}

/-- A fixed label, the projection and the complementary coordinates
recover every original row. -/
private theorem projection_bound (V : Finset (Row Λ m n)) (I : Finset (Fin m))
    (e : Fin I.card ≃ I) (w : Λ) (fixed : ∀ t ∈ V, t.1 = w) :
    V.card ≤ (V.image (fun t i => t.2 (e i))).card * n ^ Iᶜ.card := by
  let p (t : Row Λ m n) (i : Fin I.card) := t.2 (e i)
  let q (t : Row Λ m n) (i : ↥(Iᶜ)) := t.2 i
  have h : V.card ≤ (V.image p ×ˢ (univ : Finset (↥(Iᶜ) → Fin n))).card := by
    refine card_le_card_of_injOn (fun t => (p t, q t))
      (fun t ht => mem_product.mpr ⟨mem_image_of_mem _ ht, mem_univ _⟩) ?_
    intro t ht u hu eq
    obtain ⟨hp, hq⟩ := Prod.mk.inj eq
    refine Prod.ext ((fixed t ht).trans (fixed u hu).symm) ?_
    funext i
    by_cases hi : i ∈ I
    · obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
      simpa [p,hj] using congrFun hp j
    · exact congrFun hq ⟨i,mem_compl.mpr hi⟩
  rwa [card_product, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at h

variable [Fintype Λ]

/-- Choose one label and one pattern. Projecting onto the pattern loses
no further density, even for patterns of size zero or m. -/
theorem project [Nonempty Λ] (hn : 0 < n) (U : Finset (Row Λ m n))
    (pattern : Row Λ m n → Finset (Fin m))
    (size : Fintype.card (Row Λ m n) ≤ 2*K*U.card) :
    ∃ (w : Λ) (I : Finset (Fin m)) (e : Fin I.card ≃ I)
        (S : Finset (Fin I.card → Fin n)), S.Nonempty ∧
        Fintype.card (Fin I.card → Fin n) ≤ compressed m K * S.card ∧
        ∀ u ∈ S, ∃ a : Fin m → Fin n, (w,a) ∈ U ∧ pattern (w,a) = I ∧
          u = fun i => a (e i) := by
  classical
  let key (t : Row Λ m n) := (t.1, pattern t)
  obtain ⟨⟨w,I⟩, many⟩ := dense_fiber U key
  let V := U.filter fun t => key t = (w,I)
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let S := V.image fun t i => t.2 (e i)
  have keep (t) (ht : t ∈ V) : t.1 = w ∧ pattern t = I :=
    Prod.mk.inj (mem_filter.mp ht).2
  have count := projection_bound V I e w (fun t ht => (keep t ht).1)
  have bound := size.trans (Nat.mul_le_mul_left _ (many.trans (Nat.mul_le_mul_left _ count)))
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, Fintype.card_finset,
    Fintype.card_fin, Fintype.card_fin] at bound
  have dense : n ^ I.card ≤ compressed m K * S.card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Fintype.card_pos (α := Λ)) (pow_pos hn Iᶜ.card))
    calc
      _ = Fintype.card Λ * n ^ m := by
        rw [mul_assoc, mul_comm (n ^ Iᶜ.card), ← pow_add, card_add_card_compl, Fintype.card_fin]
      _ ≤ 2*K*(Fintype.card Λ * 2^m*(S.card * n ^ Iᶜ.card)) := bound
      _ = _ := by unfold compressed; rw [pow_succ]; ring
  refine ⟨w,I,e,S,card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos hn _).trans_le dense)),
    by simpa only [Fintype.card_fun, Fintype.card_fin] using dense, ?_⟩
  intro u hu
  obtain ⟨⟨v,a⟩,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨rfl,eq⟩ := keep _ ha
  exact ⟨a, (mem_filter.mp ha).1, eq, rfl⟩

end GrekosScalar
