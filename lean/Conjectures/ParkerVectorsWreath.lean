import Conjectures.ParkerVectorsWreath.Wreath
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm

/-!
# Parker vectors of generalised wreath products

Let `G i` be permutation groups on finite nonempty sets `X i`, indexed by a finite partially ordered
set `I`, and let `W = genWreath G` be their generalised wreath product.

* `parker_genWreath`: `P_k(W)` is the sum of `∏ i, P_{κ i}(G i)` over all families `κ` of positive
  integers with `Λ(κ) = k`, where `Λ = chainProduct`.
* `parker_eq_productFormula_iff`: `P_k(W)` is for all `k` the same sum over the families with
  `∏ i, κ i = k` if and only if `|G i|` and `|G j|` are coprime for all incomparable `i, j`.
* `parker_independent_of_order` answers Problem 28 on Cameron's page: if the orders `|G i|` are
  pairwise coprime, all partial orders on `I` give the same Parker vector.
* `parker_independent_iff`: this condition is also necessary.
-/

open Equiv Function Finset

noncomputable section

namespace ParkerVectorsWreath

variable {I : Type*} [Fintype I] {X : I → Type*}

/-- `Q_k`: the sum of `∏ i, P_{κ i}(G i)` over all families `κ` of positive integers with product `k`.
It does not involve an order on `I`. -/
def productFormula (G : ∀ i, Subgroup (Perm (X i))) (k : ℕ) : ℕ :=
  ∑ᶠ κ ∈ {κ : I → ℕ | (∀ i, 0 < κ i) ∧ ∏ i, κ i = k}, ∏ i, parker (G i) (κ i)

/-- `R_k`: the sum of `∏ i, P_{κ i}(G i)` over all families `κ` of positive integers with
`Λ(κ) = k`. -/
def chainFormula [PartialOrder I] (G : ∀ i, Subgroup (Perm (X i))) (k : ℕ) : ℕ :=
  ∑ᶠ κ ∈ {κ : I → ℕ | (∀ i, 0 < κ i) ∧ chainProduct κ = k}, ∏ i, parker (G i) (κ i)

/-- The sum that defines `Q_k` has finitely many terms. -/
theorem finite_productFormula (k : ℕ) :
    {κ : I → ℕ | (∀ i, 0 < κ i) ∧ ∏ i, κ i = k}.Finite := by
  refine (Set.Finite.pi' fun _ : I => Set.finite_Iic k).subset ?_
  rintro κ ⟨h, rfl⟩ i
  exact Nat.le_of_dvd (prod_pos fun i _ => h i) (dvd_prod_of_mem κ (mem_univ i))

/-- The sum that defines `R_k` has finitely many terms. -/
theorem finite_chainFormula [PartialOrder I] (k : ℕ) :
    {κ : I → ℕ | (∀ i, 0 < κ i) ∧ chainProduct κ = k}.Finite := by
  refine (Set.Finite.pi' fun _ : I => Set.finite_Iic k).subset ?_
  rintro κ ⟨h, rfl⟩ i
  exact Nat.le_of_dvd (chainProduct_pos κ) (dvd_chainProduct h i)

/-- The families that can contribute: `1 ≤ κ i ≤ |G i|`. -/
def box (G : ∀ i, Subgroup (Perm (X i))) : Finset (I → ℕ) :=
  letI := Classical.decEq I
  Fintype.piFinset fun i => Icc 1 (Nat.card (G i))

theorem mem_box {G : ∀ i, Subgroup (Perm (X i))} {κ : I → ℕ} :
    κ ∈ box G ↔ ∀ i, 0 < κ i ∧ κ i ≤ Nat.card (G i) := by
  simp [box, Nat.succ_le_iff]

variable [∀ i, Finite (X i)]

theorem dvd_card_of_prod_ne_zero {G : ∀ i, Subgroup (Perm (X i))} {κ : I → ℕ}
    (h : ∏ i, parker (G i) (κ i) ≠ 0) (i : I) : 0 < κ i ∧ κ i ∣ Nat.card (G i) :=
  dvd_card_of_parker_ne_zero _ (prod_ne_zero_iff.1 h i (mem_univ i))

theorem finsum_eq_box (G : ∀ i, Subgroup (Perm (X i))) (w : (I → ℕ) → ℕ) (k : ℕ) :
    ∑ᶠ κ ∈ {κ : I → ℕ | (∀ i, 0 < κ i) ∧ w κ = k}, ∏ i, parker (G i) (κ i) =
      ∑ κ ∈ (box G).filter (fun κ => w κ = k), ∏ i, parker (G i) (κ i) := by
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  ext κ
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_support, coe_filter, mem_box]
  constructor
  · rintro ⟨⟨h, hw⟩, hne⟩
    exact ⟨⟨fun i => ⟨h i, Nat.le_of_dvd Nat.card_pos (dvd_card_of_prod_ne_zero hne i).2⟩, hw⟩, hne⟩
  · rintro ⟨⟨h, hw⟩, hne⟩
    exact ⟨⟨fun i => (h i).1, hw⟩, hne⟩

/-- Parker's formula for all factors at once: `∏ |G i|` times the sum of `∏ P_{κ i}(G i)` over the
families with `w κ = k` counts the pairs of `t ∈ ∏ G i` and `x ∈ ∏ X i` for which the cycle lengths of
`t i` through `x i` have `w`-value `k`. -/
theorem card_mul_sum (G : ∀ i, Subgroup (Perm (X i))) (w : (I → ℕ) → ℕ) (k : ℕ) :
    Nat.card (∀ i, G i) *
        ∑ κ ∈ (box G).filter (fun κ => w κ = k), ∏ i, parker (G i) (κ i) =
      Nat.card {q : ∀ i, G i × X i //
        w (fun i => cycleLength ((q i).1 : Perm (X i)) (q i).2) = k} := by
  classical
  let c : (∀ i, G i × X i) → I → ℕ := fun q i => cycleLength ((q i).1 : Perm (X i)) (q i).2
  have : Fintype (∀ i, G i × X i) := Fintype.ofFinite _
  have hc : ∀ q, c q ∈ box G := by
    intro q
    refine mem_box.2 fun i => ?_
    have h := (parker_pos_iff (G i) (c q i)).2 ⟨_, (q i).1.2, (q i).2, rfl⟩
    have h' := dvd_card_of_parker_ne_zero _ h.ne'
    exact ⟨h'.1, Nat.le_of_dvd Nat.card_pos h'.2⟩
  have h1 : Nat.card {q : ∀ i, G i × X i // w (c q) = k} =
      ∑ κ ∈ (box G).filter (fun κ => w κ = k), Nat.card {q : ∀ i, G i × X i // c q = κ} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_eq_sum_card_fiberwise (f := c) (t := (box G).filter fun κ => w κ = k)]
    · refine sum_congr rfl fun κ hκ => ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, filter_filter]
      congr 1
      ext q
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ (mem_filter.1 hκ).2, h⟩⟩
    · intro q hq
      exact mem_filter.2 ⟨hc q, (mem_filter.1 hq).2⟩
  refine Eq.trans ?_ h1.symm
  rw [mul_sum]
  refine sum_congr rfl fun κ _ => ?_
  rw [Nat.card_pi, ← prod_mul_distrib]
  simp_rw [card_mul_parker]
  rw [← Nat.card_pi]
  refine Nat.card_congr (Equiv.symm ?_)
  exact (Equiv.subtypeEquivRight fun q => funext_iff).trans
    (Equiv.subtypePiEquivPi (p := fun i (a : G i × X i) => cycleLength (a.1 : Perm (X i)) a.2 = κ i))

section Order

variable [PartialOrder I] [∀ i, Nonempty (X i)]

/-- **Theorem, part 1.** For every finite partially ordered set `I`, all permutation groups `G i` on
finite nonempty sets and all `k`,
`P_k(W) = ∑_{Λ(κ) = k} ∏ i, P_{κ i}(G i)`. -/
theorem parker_genWreath (G : ∀ i, Subgroup (Perm (X i))) (k : ℕ) :
    parker (genWreath G) k = chainFormula G k := by
  classical
  have hN : 0 < Nat.card (Family G) := Nat.card_pos
  have hD : 0 < Nat.card (∀ i, G i) := Nat.card_pos
  have : Fintype (∀ i, X i) := Fintype.ofFinite _
  -- a pair of an element of the group and a point, sorted by the point
  have h1 : Nat.card (Family G) * parker (genWreath G) k =
      ∑ x : ∀ i, X i, Nat.card {f : Family G // chainProduct (f.localLength x) = k} := by
    rw [Nat.card_congr (familyEquiv (G := G)), card_mul_parker, ← Nat.card_sigma]
    refine Nat.card_congr (Equiv.symm ?_)
    refine Equiv.trans
      (β := {p : Family G × (∀ i, X i) // chainProduct (p.1.localLength p.2) = k}) ?_ ?_
    · exact
        { toFun := fun p => ⟨(p.2.1, p.1), p.2.2⟩
          invFun := fun p => ⟨p.1.2, p.1.1, p.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    · refine (Equiv.prodCongrLeft fun _ => familyEquiv (G := G)).subtypeEquiv fun p => ?_
      rw [← Family.cycleLength_toPerm]
      rfl
  have h2 : Nat.card (Family G) * parker (genWreath G) k * Nat.card (∀ i, G i) =
      Nat.card (Family G) * (Nat.card (∀ i, G i) * chainFormula G k) := by
    rw [h1, sum_mul]
    have e : ∀ x : ∀ i, X i,
        Nat.card {f : Family G // chainProduct (f.localLength x) = k} * Nat.card (∀ i, G i) =
          Nat.card (Family G) * Nat.card {t : ∀ i, G i //
            chainProduct (fun i => cycleLength (t i : Perm (X i)) (x i)) = k} := fun x =>
      card_cycleProduct x fun t => chainProduct (fun i => cycleLength (t i : Perm (X i)) (x i)) = k
    rw [sum_congr rfl fun x _ => e x, ← mul_sum, chainFormula, finsum_eq_box, card_mul_sum,
      ← Nat.card_sigma]
    congr 1
    exact Nat.card_congr
      { toFun := fun p => ⟨fun i => (p.2.1 i, p.1 i), p.2.2⟩
        invFun := fun q => ⟨fun i => (q.1 i).2, fun i => (q.1 i).1, q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h3 : Nat.card (Family G) * (Nat.card (∀ i, G i) * parker (genWreath G) k) =
      Nat.card (Family G) * (Nat.card (∀ i, G i) * chainFormula G k) := by
    rw [← h2]; ring
  exact Nat.eq_of_mul_eq_mul_left hD (Nat.eq_of_mul_eq_mul_left hN h3)

/-- The Parker vector of the generalised wreath product is determined by the partially ordered set and
the Parker vectors of the factors. -/
theorem parker_genWreath_congr {Y : I → Type*} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (G : ∀ i, Subgroup (Perm (X i))) (H : ∀ i, Subgroup (Perm (Y i)))
    (h : ∀ i k, parker (G i) k = parker (H i) k) (k : ℕ) :
    parker (genWreath G) k = parker (genWreath H) k := by
  rw [parker_genWreath, parker_genWreath, chainFormula, chainFormula]
  simp_rw [h]

omit [∀ i, Finite (X i)] [PartialOrder I] [∀ i, Nonempty (X i)] in
/-- The weighted sum of `R_k` or `Q_k` over all `k`, written as a sum over families. -/
theorem sum_mul_box (G : ∀ i, Subgroup (Perm (X i))) (w : (I → ℕ) → ℕ) {n : ℕ}
    (hw : ∀ κ ∈ box G, w κ ≤ n) :
    ∑ k ∈ range (n + 1),
        k * ∑ κ ∈ (box G).filter (fun κ => w κ = k), ∏ i, parker (G i) (κ i) =
      ∑ κ ∈ box G, w κ * ∏ i, parker (G i) (κ i) := by
  rw [← sum_fiberwise_of_maps_to (g := w) (t := range (n + 1))
    fun κ hκ => mem_range.2 (Nat.lt_succ_of_le (hw κ hκ))]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun κ hκ => by rw [(mem_filter.1 hκ).2]

/-- **Theorem, part 2.** The equality `P_k(W) = ∑_{∏ κ i = k} ∏ i, P_{κ i}(G i)` holds for all `k` if
and only if `|G i|` and `|G j|` are coprime for any two incomparable elements `i, j` of `I`. -/
theorem parker_eq_productFormula_iff (G : ∀ i, Subgroup (Perm (X i))) :
    (∀ k, parker (genWreath G) k = productFormula G k) ↔
      ∀ i j, ¬ i ≤ j → ¬ j ≤ i → Nat.Coprime (Nat.card (G i)) (Nat.card (G j)) := by
  classical
  simp_rw [parker_genWreath, chainFormula, productFormula, finsum_eq_box]
  constructor
  · intro h a b hab hba
    by_contra hcop
    obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.1 hcop
    set n := ∏ i, Nat.card (G i) with hn
    have hQ : ∀ κ ∈ box G, ∏ i, κ i ≤ n := fun κ hκ =>
      prod_le_prod fun i _ => (mem_box.1 hκ i).2
    have hle : ∀ κ ∈ box G, chainProduct κ ≤ ∏ i, κ i := fun κ hκ =>
      Nat.le_of_dvd (prod_pos fun i _ => (mem_box.1 hκ i).1)
        (chainProduct_dvd_prod fun i => (mem_box.1 hκ i).1)
    have e1 := sum_mul_box G chainProduct fun κ hκ => (hle κ hκ).trans (hQ κ hκ)
    have e2 := sum_mul_box G (fun κ => ∏ i, κ i) hQ
    simp_rw [h] at e1
    refine absurd (e1.symm.trans e2) (ne_of_lt ?_)
    let κ₀ : I → ℕ := fun i => if i = a ∨ i = b then p else 1
    have hP : ∀ i, 0 < parker (G i) (κ₀ i) := by
      intro i
      simp only [κ₀]
      split_ifs with hi
      · rcases hi with rfl | rfl
        · exact parker_prime_pos _ hp hpa
        · exact parker_prime_pos _ hp hpb
      · exact parker_one_pos _
    refine sum_lt_sum (fun κ hκ => Nat.mul_le_mul_right _ (hle κ hκ)) ⟨κ₀, ?_, ?_⟩
    · refine mem_box.2 fun i => ?_
      have := dvd_card_of_parker_ne_zero _ (hP i).ne'
      exact ⟨this.1, Nat.le_of_dvd Nat.card_pos this.2⟩
    · exact Nat.mul_lt_mul_of_pos_right (chainProduct_lt_prod hab hba hp)
        (prod_pos fun i _ => hP i)
  · intro h k
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun κ _ => ?_
    by_cases h0 : ∏ i, parker (G i) (κ i) = 0
    · simp [h0]
    · have hd := dvd_card_of_prod_ne_zero h0
      rw [chainProduct_eq_prod fun i => (hd i).1]
      intro p hp i j hi hj
      by_contra hc
      push Not at hc
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hi.trans (hd i).2) (hj.trans (hd j).2)
        (h i j hc.1 hc.2)

/-- For a chain there is no condition: `P_k(W) = Q_k` for all factors. -/
theorem parker_of_total (hI : ∀ i j : I, i ≤ j ∨ j ≤ i) (G : ∀ i, Subgroup (Perm (X i))) (k : ℕ) :
    parker (genWreath G) k = productFormula G k :=
  (parker_eq_productFormula_iff G).2 (fun i j h h' => ((hI i j).elim h h').elim) k

omit [Fintype I] [∀ i, Nonempty (X i)] in
/-- If no two elements of `I` are comparable, the generalised wreath product is the direct product of
the factors in its product action. -/
theorem mem_genWreath_of_antichain [Finite I] (hI : ∀ i j : I, i ≤ j → i = j)
    (G : ∀ i, Subgroup (Perm (X i))) (σ : Perm (∀ i, X i)) :
    σ ∈ genWreath G ↔ ∃ g : ∀ i, G i, ∀ x i, σ x i = (g i : Perm (X i)) (x i) := by
  rw [mem_genWreath]
  constructor
  · rintro ⟨f, hf⟩
    have hE : ∀ i, IsEmpty (Set.Ioi i) := fun i => ⟨fun j => j.2.ne (hI _ _ (le_of_lt j.2))⟩
    refine ⟨fun i => f i fun j => ((hE i).false j).elim, fun x i => ?_⟩
    rw [hf, Family.act]
    congr 3
    exact funext fun j => ((hE i).false j).elim
  · rintro ⟨g, hg⟩
    exact ⟨fun i _ => g i, fun x => funext fun i => hg x i⟩

end Order

/-! ### Independence of the partial order -/

variable [∀ i, Nonempty (X i)]

/-- The generalised wreath product over the partial order `P`, with the order as an explicit
argument. -/
abbrev genWreathOver (P : PartialOrder I) (G : ∀ i, Subgroup (Perm (X i))) :
    Subgroup (Perm (∀ i, X i)) :=
  genWreath G

/-- The partial order without relations between different elements. -/
abbrev discreteOrder (I : Type*) : PartialOrder I where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

/-- **The answer to Problem 28 on Cameron's page.** If the orders of the factors are pairwise coprime,
the Parker vector of the generalised wreath product is the same for all partial orders on `I`: it is
`(Q_k)`, which depends only on the factors. -/
theorem parker_of_pairwise_coprime (G : ∀ i, Subgroup (Perm (X i)))
    (h : Pairwise fun i j => Nat.Coprime (Nat.card (G i)) (Nat.card (G j)))
    (P : PartialOrder I) (k : ℕ) : parker (genWreathOver P G) k = productFormula G k :=
  (parker_eq_productFormula_iff G).2 (fun _ _ hij _ => h fun e => hij e.le) k

/-- If the orders of the factors are pairwise coprime, any two partial orders on `I` give the same
Parker vector. -/
theorem parker_independent_of_order (G : ∀ i, Subgroup (Perm (X i)))
    (h : Pairwise fun i j => Nat.Coprime (Nat.card (G i)) (Nat.card (G j)))
    (P P' : PartialOrder I) (k : ℕ) :
    parker (genWreathOver P G) k = parker (genWreathOver P' G) k := by
  rw [parker_of_pairwise_coprime G h P, parker_of_pairwise_coprime G h P']

/-- The partial order without relations gives the vector `(Q_k)` if and only if the orders of the
factors are pairwise coprime. -/
theorem parker_discreteOrder_iff (G : ∀ i, Subgroup (Perm (X i))) :
    (∀ k, parker (genWreathOver (discreteOrder I) G) k = productFormula G k) ↔
      Pairwise fun i j => Nat.Coprime (Nat.card (G i)) (Nat.card (G j)) := by
  let _ := discreteOrder I
  refine (parker_eq_productFormula_iff G).trans ⟨fun h i j hij => h i j hij hij.symm, fun h => ?_⟩
  exact fun i j hij _ => h hij

/-- The Parker vector is the same for all partial orders on `I` if and only if the orders of the
factors are pairwise coprime. -/
theorem parker_independent_iff (G : ∀ i, Subgroup (Perm (X i))) :
    (∀ (P P' : PartialOrder I) (k : ℕ),
        parker (genWreathOver P G) k = parker (genWreathOver P' G) k) ↔
      Pairwise fun i j => Nat.Coprime (Nat.card (G i)) (Nat.card (G j)) := by
  refine ⟨fun h => (parker_discreteOrder_iff G).1 fun k => ?_, parker_independent_of_order G⟩
  let L : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  rw [h _ L.toPartialOrder]
  let _ := L
  exact parker_of_total le_total G k

/-- The Parker vector of an iterated wreath product does not depend on the order of the factors: any
two linear orders on `I` give the same vector, without a condition on the factors. -/
theorem parker_linearOrder (G : ∀ i, Subgroup (Perm (X i))) (L L' : LinearOrder I) (k : ℕ) :
    parker (genWreathOver L.toPartialOrder G) k = parker (genWreathOver L'.toPartialOrder G) k := by
  have h : ∀ L : LinearOrder I, parker (genWreathOver L.toPartialOrder G) k = productFormula G k :=
    fun L => by let _ := L; exact parker_of_total le_total G k
  rw [h L, h L']

/-! ### The example `C₂, C₂` -/

/-- The cyclic group of order `2` acting on two points. -/
abbrev C2 : Subgroup (Perm (Fin 2)) := ⊤

theorem card_C2 : Nat.card C2 = 2 := by
  rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm]; rfl

theorem parker_C2 {k : ℕ} (hk : k ∈ Icc 1 2) : parker C2 k = 1 := by
  have hlen : ∀ (g : Perm (Fin 2)) x, cycleLength g x = if g x = x then 1 else 2 := by
    intro g x
    split_ifs with h
    · exact minimalPeriod_eq_one_iff_isFixedPt.2 h
    · have h1 : minimalPeriod g x ∣ 2 := by
        apply IsPeriodicPt.minimalPeriod_dvd
        revert g x
        unfold IsPeriodicPt IsFixedPt
        decide
      exact ((Nat.dvd_prime Nat.prime_two).1 h1).resolve_left fun h' =>
        h (minimalPeriod_eq_one_iff_isFixedPt.1 h')
  have h := card_mul_parker C2 k
  have e : Nat.card {p : C2 × Fin 2 // cycleLength (p.1 : Perm (Fin 2)) p.2 = k} =
      Fintype.card {p : Perm (Fin 2) × Fin 2 // (if p.1 p.2 = p.2 then 1 else 2) = k} := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr ((Equiv.prodCongrLeft fun _ => Subgroup.topEquiv.toEquiv).subtypeEquiv
      fun p => ?_)
    rw [hlen]
    rfl
  have e' : ∀ k ∈ Icc 1 2,
      Fintype.card {p : Perm (Fin 2) × Fin 2 // (if p.1 p.2 = p.2 then 1 else 2) = k} = 2 := by
    decide
  rw [card_C2, e, e' k hk] at h
  omega

theorem sum_box_C2 (w : (Fin 2 → ℕ) → ℕ) (k : ℕ) :
    ∑ κ ∈ (box fun _ : Fin 2 => C2).filter (fun κ => w κ = k), ∏ i, parker C2 (κ i) =
      ((Fintype.piFinset fun _ : Fin 2 => Icc 1 2).filter fun κ => w κ = k).card := by
  have hb : (box fun _ : Fin 2 => C2) = Fintype.piFinset fun _ : Fin 2 => Icc 1 2 := by
    ext κ; rw [mem_box, card_C2]; simp [Nat.succ_le_iff]
  rw [hb, card_eq_sum_ones]
  refine sum_congr rfl fun κ hκ => prod_eq_one fun i _ => ?_
  exact parker_C2 (Fintype.mem_piFinset.1 (mem_filter.1 hκ).1 i)

/-- `C₂ ≀ C₂` has `(P_1, P_2, P_3, P_4) = (1, 2, 0, 1)`. Here `Fin 2` carries its usual order. -/
theorem parker_C2_wreath_C2 :
    [1, 2, 3, 4].map (parker (genWreath fun _ : Fin 2 => C2)) = [1, 2, 0, 1] := by
  have : ∀ k, parker (genWreath fun _ : Fin 2 => C2) k =
      ((Fintype.piFinset fun _ : Fin 2 => Icc 1 2).filter fun κ => ∏ i, κ i = k).card := by
    intro k
    rw [parker_of_total le_total, productFormula, finsum_eq_box, sum_box_C2]
  simp only [List.map, this]
  decide

/-- `C₂ × C₂` in its product action on four points has `(P_1, P_2, P_3, P_4) = (1, 3, 0, 0)`. -/
theorem parker_C2_prod_C2 :
    [1, 2, 3, 4].map (parker (genWreathOver (discreteOrder (Fin 2)) fun _ => C2)) =
      [1, 3, 0, 0] := by
  let _ := discreteOrder (Fin 2)
  have : ∀ k, parker (genWreathOver (discreteOrder (Fin 2)) fun _ => C2) k =
      ((Fintype.piFinset fun _ : Fin 2 => Icc 1 2).filter fun κ => univ.lcm κ = k).card := by
    intro k
    rw [parker_genWreath, chainFormula, finsum_eq_box, sum_box_C2]
    congr 1
    refine filter_congr fun κ hκ => ?_
    rw [chainProduct_of_antichain (fun _ _ h => h) fun i =>
      (mem_Icc.1 (Fintype.mem_piFinset.1 hκ i)).1]
  simp only [List.map, this]
  decide

/-! ### Further checks of the definitions -/

/-- The entries of the Parker vector of `G` add up to the degree of `G`. -/
theorem sum_parker {Y : Type*} [Finite Y] (G : Subgroup (Perm Y)) :
    ∑ k ∈ range (Nat.card Y + 1), parker G k = Nat.card Y := by
  classical
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite G
  have hG : 0 < Nat.card G := Nat.card_pos
  refine Nat.eq_of_mul_eq_mul_left hG ?_
  rw [mul_sum, sum_congr rfl fun k _ => card_mul_parker G k, ← Nat.card_prod]
  rw [Nat.card_eq_fintype_card (α := G × Y), ← Finset.card_univ,
    card_eq_sum_card_fiberwise (f := fun p : G × Y => cycleLength (p.1 : Perm Y) p.2)
      (t := range (Nat.card Y + 1))]
  · refine sum_congr rfl fun k _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · intro p _
    refine mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le ?_))
    change cycleLength (p.1 : Perm Y) p.2 ≤ _
    rw [← ncard_supp]
    exact Set.ncard_le_card _

/-- Over the chain `0 < 1`, the generalised wreath product is the wreath product in its imprimitive
action: an element of `G 1` permutes the blocks `{x | x 1 = b}`, and for every `b` an arbitrary
element of `G 0` acts on the first coordinate. -/
theorem mem_genWreath_fin_two {Y : Fin 2 → Type*} [∀ i, Finite (Y i)]
    (G : ∀ i, Subgroup (Perm (Y i))) (σ : Perm (∀ i, Y i)) :
    σ ∈ genWreath G ↔ ∃ (h : G 1) (g : Y 1 → G 0), ∀ x,
      σ x 1 = (h : Perm (Y 1)) (x 1) ∧ σ x 0 = (g (x 1) : Perm (Y 0)) (x 0) := by
  rw [mem_genWreath]
  have h1 : ∀ j : Set.Ioi (0 : Fin 2), (1 : Fin 2) = j := by
    rintro ⟨j, hj⟩
    have : (0 : Fin 2) < j := hj
    change 1 = j
    omega
  have h2 : ∀ j : Set.Ioi (1 : Fin 2), False := by
    rintro ⟨j, hj⟩
    have : (1 : Fin 2) < j := hj
    omega
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f 1 fun j => (h2 j).elim, fun b => f 0 fun j => h1 j ▸ b, fun x => ⟨?_, ?_⟩⟩
    · rw [hf, Family.act]
      congr 3
      exact funext fun j => (h2 j).elim
    · rw [hf, Family.act]
      congr 3
      funext j
      obtain ⟨j, hj⟩ := j
      obtain rfl : 1 = j := h1 ⟨j, hj⟩
      rfl
  · rintro ⟨h, g, H⟩
    refine ⟨Fin.cons (fun y => g (y ⟨1, by simp⟩)) (Fin.cons (fun _ => h) finZeroElim),
      fun x => funext fun i => ?_⟩
    fin_cases i
    · exact (H x).2
    · exact (H x).1

/-- `(Q_1, Q_2, Q_3, Q_4) = (1, 2, 0, 1)` for the factors `C₂, C₂`. -/
theorem productFormula_C2 :
    [1, 2, 3, 4].map (productFormula fun _ : Fin 2 => C2) = [1, 2, 0, 1] := by
  rw [← parker_C2_wreath_C2]
  exact List.map_congr_left fun k _ => (parker_of_total le_total _ k).symm

end ParkerVectorsWreath
