import Conjectures.AckelsbergRichterStability.Comparison
import Conjectures.AckelsbergRichterStability.Circle
import Conjectures.AckelsbergRichterStability.Griesmer
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Set.Card

/-!
# One step of the finite inverse argument

`fin_step` translates Griesmer's theorem into a statement on subsets of `[0, Q)`: if the second
set meets every class of bounded modulus and the sum does not nearly fill the group, then either
both sets lie in parallel arcs of a rotation, or the first set lies in one class of a bounded
modulus and the second nearly fills all the others.
-/

namespace AckelsbergRichterStability

open Finset
open scoped Pointwise

local notation "𝕋" => UnitAddCircle

/-- The residues of a finite set of integers. -/
def hat (Q : ℕ) (S : Finset ℕ) : Set (ZMod Q) := (Nat.cast : ℕ → ZMod Q) '' S

theorem mem_hat {Q : ℕ} [NeZero Q] {S : Finset ℕ} (hS : S ⊆ range Q) {t : ℕ} (ht : t < Q) :
    (t : ZMod Q) ∈ hat Q S ↔ t ∈ S := by
  constructor
  · rintro ⟨s, hs, h⟩
    rwa [← cast_inj_range (mem_range.1 (hS hs)) ht h]
  · exact fun h => ⟨t, h, rfl⟩

theorem ncard_hat {Q : ℕ} [NeZero Q] {S : Finset ℕ} (hS : S ⊆ range Q) : (hat Q S).ncard = #S := by
  have h : Set.InjOn (Nat.cast : ℕ → ZMod Q) S := fun x hx y hy h =>
    cast_inj_range (mem_range.1 (hS hx)) (mem_range.1 (hS hy)) h
  rw [hat, h.ncard_image, Set.ncard_coe_finset]

theorem cyc_subset {Q : ℕ} (hQ : 0 < Q) (X Y : Finset ℕ) : cyc Q X Y ⊆ range Q := by
  intro z hz
  obtain ⟨x, -, y, -, rfl⟩ := mem_cyc.1 hz
  exact mem_range.2 (Nat.mod_lt _ hQ)

theorem hat_cyc {Q : ℕ} (X Y : Finset ℕ) : hat Q (cyc Q X Y) = hat Q X + hat Q Y := by
  ext z
  rw [Set.mem_add]
  constructor
  · rintro ⟨_, hs, rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_cyc.1 hs
    exact ⟨x, ⟨x, hx, rfl⟩, y, ⟨y, hy, rfl⟩, by rw [ZMod.natCast_mod]; push_cast; rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, mem_cyc.2 ⟨x, hx, y, hy, rfl⟩, by rw [ZMod.natCast_mod]; push_cast; rfl⟩

theorem exists_rep {Q : ℕ} [NeZero Q] (g : ZMod Q) : ∃ t < Q, (t : ZMod Q) = g :=
  ⟨g.val, ZMod.val_lt g, ZMod.natCast_zmod_val g⟩

/-- A subgroup of a cyclic group consists of the multiples of its index. -/
theorem subgroup_spec {Q : ℕ} [NeZero Q] (K : AddSubgroup (ZMod Q)) :
    K.index ∣ Q ∧ (∀ t : ℤ, (t : ZMod Q) ∈ K ↔ (K.index : ℤ) ∣ t) ∧
      K.index * (K : Set (ZMod Q)).ncard = Q := by
  have hs : Function.Surjective (Int.castAddHom (ZMod Q)) := ZMod.intCast_surjective
  obtain ⟨⟨g, hg⟩, hg'⟩ := (AddSubgroup.isAddCyclic (K.comap (Int.castAddHom (ZMod Q)))).1
  have h1 : K.comap (Int.castAddHom (ZMod Q)) = AddSubgroup.zmultiples g := by
    ext t
    constructor
    · intro ht
      obtain ⟨k, hk⟩ := hg' ⟨t, ht⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    · rintro ⟨k, rfl⟩
      exact AddSubgroup.zsmul_mem _ hg k
  have h2 : K.index = g.natAbs := by
    rw [← AddSubgroup.index_comap_of_surjective K hs, h1, Int.index_zmultiples]
  have h3 : ∀ t : ℤ, (t : ZMod Q) ∈ K ↔ (K.index : ℤ) ∣ t := by
    intro t
    have : (t : ZMod Q) ∈ K ↔ t ∈ AddSubgroup.zmultiples g := by rw [← h1]; rfl
    rw [this, h2, Int.mem_zmultiples_iff, Int.natAbs_dvd]
  refine ⟨?_, h3, ?_⟩
  · have := (h3 Q).1 (by simp)
    exact_mod_cast this
  · have := K.index_mul_card
    rw [Nat.card_zmod] at this
    exact this

theorem mod_eq_iff_sub_mem {Q : ℕ} [NeZero Q] (K : AddSubgroup (ZMod Q)) (s t : ℕ) :
    (t : ZMod Q) - s ∈ K ↔ t % K.index = s % K.index := by
  have h := (subgroup_spec K).2.1 ((t : ℤ) - s)
  push_cast at h
  rw [h, ← Nat.modEq_iff_dvd]
  exact eq_comm

theorem index_pos {Q : ℕ} [NeZero Q] (K : AddSubgroup (ZMod Q)) : 0 < K.index :=
  Nat.pos_of_dvd_of_pos (subgroup_spec K).1 (NeZero.pos Q)

/-- A set that contains few less points than the coset it generates produces, together with a
complete system of residues, almost the whole group. -/
theorem nearly_full {Q : ℕ} [NeZero Q] (K : AddSubgroup (ZMod Q)) {A₁ B C : Set (ZMod Q)} {ε : ℝ}
    (h1 : ((A₁ + K).ncard : ℝ) - A₁.ncard ≤ ε * (K : Set (ZMod Q)).ncard) (hne : A₁.Nonempty)
    (hB : ∀ g : ZMod Q, ∃ y ∈ B, g - y ∈ K) (hC : A₁ + B ⊆ C) :
    (Q : ℝ) - C.ncard ≤ ε * Q := by
  classical
  obtain ⟨a, ha⟩ := hne
  have hsub : A₁ ⊆ A₁ + K := fun x hx => ⟨x, hx, 0, K.zero_mem, add_zero x⟩
  have hd : (((A₁ + K) \ A₁).ncard : ℝ) ≤ ε * (K : Set (ZMod Q)).ncard := by
    have h2 := Set.ncard_sdiff_add_ncard_of_subset hsub
    have h3 : (((A₁ + K) \ A₁).ncard : ℝ) + A₁.ncard = (A₁ + K).ncard := by exact_mod_cast h2
    linarith
  have hfib : ∀ r ∈ range K.index, #((univ.filter fun g : ZMod Q => g ∉ C).filter
      fun g => g.val % K.index = r) ≤ ((A₁ + K) \ A₁).ncard := by
    intro r hr
    obtain ⟨y, hy, hyr⟩ := hB ((r : ZMod Q) - a)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun g => g - y) ?_ (fun _ _ _ _ h => sub_left_injective h)
    intro g hg
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg
    have h3 : g - r ∈ K := by
      have := (mod_eq_iff_sub_mem K r g.val).2 (by
        rw [hg.2, Nat.mod_eq_of_lt (mem_range.1 hr)])
      rwa [ZMod.natCast_zmod_val] at this
    refine ⟨⟨a, ha, g - y - a, ?_, add_sub_cancel a (g - y)⟩,
      fun h => hg.1 (hC ⟨g - y, h, y, hy, sub_add_cancel g y⟩)⟩
    have := K.add_mem h3 hyr
    rwa [show g - r + (r - a - y) = g - y - a by abel] at this
  have h4 := card_eq_sum_card_fiberwise (f := fun g : ZMod Q => g.val % K.index)
    (s := univ.filter fun g : ZMod Q => g ∉ C) (t := range K.index)
    (fun g _ => mem_coe.2 (mem_range.2 (Nat.mod_lt _ (index_pos K))))
  have h5 := sum_le_sum hfib
  rw [← h4, sum_const, card_range, smul_eq_mul] at h5
  have h6 : (#(univ.filter fun g : ZMod Q => g ∉ C) : ℝ) = Q - C.ncard := by
    have e1 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod Q))) (fun g => g ∈ C)
    rw [card_univ, ZMod.card] at e1
    have e2 : #(univ.filter fun g : ZMod Q => g ∈ C) = C.ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext; simp
    rw [e2] at e1
    have : (C.ncard : ℝ) + #(univ.filter fun g : ZMod Q => g ∉ C) = Q := by exact_mod_cast e1
    linarith
  have h7 : (#(univ.filter fun g : ZMod Q => g ∉ C) : ℝ) ≤ K.index * ((A₁ + K) \ A₁).ncard := by
    exact_mod_cast h5
  have h8 : (K.index : ℝ) * (K : Set (ZMod Q)).ncard = Q := by exact_mod_cast (subgroup_spec K).2.2
  rw [← h6, ← h8]
  calc _ ≤ _ := h7
    _ ≤ K.index * (ε * (K : Set (ZMod Q)).ncard) := by gcongr
    _ = _ := by ring

/-- Parallel progressions of a cyclic quotient lie in parallel arcs. -/
theorem arcs_of_progressions {Q N : ℕ} [NeZero Q] [NeZero N] (τ : ZMod Q →+ ZMod N)
    (hτ : Function.Surjective τ) :
    N ∣ Q ∧ (∀ k : ℕ, k • (ZMod.toAddCircle (τ 1) : 𝕋) = 0 ↔ N ∣ k) ∧
      ∀ (A : Finset ℕ) (a : ZMod Q) (p : ZMod N) (l : ℕ),
        (∀ t ∈ A, τ (t - a) ∈ progression p l) → ∃ c : 𝕋, ∀ t ∈ A,
          ‖t • (ZMod.toAddCircle (τ 1) : 𝕋) - c‖
            ≤ ((τ ⁻¹' progression p l).ncard : ℝ) / Q / 2 := by
  classical
  have hQ : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hsm : ∀ t : ℕ, t • (ZMod.toAddCircle (τ 1) : 𝕋) = ZMod.toAddCircle (τ t) := by
    intro t
    rw [← map_nsmul, ← map_nsmul, nsmul_one]
  obtain ⟨u, hu⟩ := hτ 1
  obtain ⟨u, -, rfl⟩ := exists_rep u
  have hu' : (u : ZMod N) * τ 1 = 1 := by
    rw [← nsmul_eq_mul, ← map_nsmul, nsmul_one, hu]
  have h1 : ∀ k : ℕ, k • (ZMod.toAddCircle (τ 1) : 𝕋) = 0 ↔ N ∣ k := by
    intro k
    rw [← map_nsmul, ZMod.toAddCircle_eq_zero, nsmul_eq_mul, ← ZMod.natCast_eq_zero_iff]
    constructor
    · intro h
      have : (k : ZMod N) = u * (k * τ 1) := by
        rw [mul_left_comm, hu', mul_one]
      rw [this, h, mul_zero]
    · intro h; rw [h, zero_mul]
  have hNQ : N ∣ Q := by
    rw [← h1, hsm]; simp
  refine ⟨hNQ, h1, fun A a p l hA => ?_⟩
  have hfib : ∀ z : ZMod N, N * #(univ.filter fun g => τ g = z) = Q := by
    intro z
    have e := card_eq_sum_card_fiberwise (f := τ) (s := univ) (t := univ) fun _ _ => by simp
    rw [card_univ, ZMod.card, sum_congr rfl fun w _ =>
      AddMonoidHom.card_fiber_eq_of_mem_range τ (hτ w) (hτ z), sum_const, card_univ, ZMod.card,
      smul_eq_mul] at e
    exact e.symm
  by_cases hl : l + 1 ≤ N
  · refine ⟨ZMod.toAddCircle (τ a + p) + (((l : ℝ) / (2 * N) : ℝ) : 𝕋), fun t ht => ?_⟩
    obtain ⟨j, hj, hj'⟩ := hA t ht
    have e1 : τ t = τ a + p + (j : ℕ) := by
      have : τ t = τ (t - a) + τ a := by rw [← map_add, sub_add_cancel]
      rw [this, hj']; ring
    rw [hsm, e1, map_add (ZMod.toAddCircle) (τ a + p) (j : ZMod N), add_sub_add_left_eq_sub,
      ZMod.toAddCircle_natCast, ← AddCircle.coe_sub]
    refine (norm_coe_le _).trans ?_
    have hj2 : (j : ℝ) ≤ l := by exact_mod_cast hj
    have e2 : |(j : ℝ) / N - l / (2 * N)| ≤ l / (2 * N) := by
      have : (j : ℝ) / N - l / (2 * N) = (2 * j - l) / (2 * N) := by field_simp
      rw [this, abs_div, abs_of_pos (show (0 : ℝ) < 2 * N by positivity)]
      gcongr
      rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    refine e2.trans ?_
    have e3 : l * (Q / N) ≤ (τ ⁻¹' progression p l).ncard := by
      have hinj : Set.InjOn (fun j : ℕ => p + (j : ZMod N)) (range l) := by
        intro i hi j hj h
        have hi := mem_range.1 hi
        have hj := mem_range.1 hj
        exact cast_inj_range (by omega) (by omega) (add_left_cancel h)
      have e4 : #((range l).biUnion fun j => univ.filter fun g => τ g = p + (j : ZMod N))
          = l * (Q / N) := by
        rw [card_biUnion]
        · rw [sum_congr rfl fun j _ => ?_, sum_const, card_range, smul_eq_mul]
          have := hfib (p + (j : ZMod N))
          exact (Nat.div_eq_of_eq_mul_right (NeZero.pos N) this.symm).symm
        · intro i hi j hj hij
          rw [Function.onFun, disjoint_left]
          intro g hg hg'
          rw [mem_filter] at hg hg'
          exact hij (hinj hi hj (hg.2.symm.trans hg'.2))
      rw [← e4, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      intro g hg
      simp only [coe_biUnion, coe_range, Set.mem_iUnion, coe_filter, mem_univ, true_and,
        Set.mem_ofPred_eq, Set.mem_Iio] at hg
      obtain ⟨j, hj, h⟩ := hg
      exact ⟨j, hj.le, h⟩
    have e5 : (l : ℝ) * (Q / N) ≤ (τ ⁻¹' progression p l).ncard := by
      rw [← Nat.cast_div hNQ hN.ne']; exact_mod_cast e3
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have e6 : (l : ℝ) * Q ≤ (τ ⁻¹' progression p l).ncard * N := by
      have := mul_le_mul_of_nonneg_right e5 hN.le
      rwa [mul_assoc, div_mul_cancel₀ _ hN.ne'] at this
    nlinarith
  · refine ⟨0, fun t _ => ?_⟩
    have e1 : τ ⁻¹' progression p l = Set.univ := by
      refine Set.eq_univ_of_forall fun g => ?_
      obtain ⟨j, hj, hj'⟩ := exists_rep (τ g - p)
      exact ⟨j, by omega, by rw [hj']; abel⟩
    rw [e1, Set.ncard_univ, Nat.card_zmod, div_self hQ.ne']
    exact norm_le_half _

/-- The first outcome of one step: parallel arcs of a rotation of order `N`. -/
def ArcOutcome (Q : ℕ) (X Y : Finset ℕ) (ε : ℝ) : Prop :=
  ∃ (θ c e : 𝕋) (N : ℕ), N ∣ Q ∧ (∀ k : ℕ, k • θ = 0 ↔ N ∣ k) ∧
    (∀ t ∈ X, ‖t • θ - c‖ ≤ ((#X : ℝ) / Q + ε) / 2) ∧
    (∀ t ∈ Y, ‖t • θ - e‖ ≤ ((#Y : ℝ) / Q + ε) / 2) ∧
    ((∀ r < N, ∃ y ∈ Y, y % N = r) → 1 ≤ (#Y : ℝ) / Q + ε)

/-- The second outcome of one step: the first set lies in one class modulo `h ≥ 2`, and the second
nearly fills the other classes. -/
def ClassOutcome (Q : ℕ) (X Y : Finset ℕ) (ε : ℝ) : Prop :=
  ∃ h x y : ℕ, 2 ≤ h ∧ h ∣ Q ∧ x < h ∧ y < h ∧ (∀ t ∈ X, t % h = x) ∧
    (#((range Q).filter fun t => t % h ≠ y ∧ t ∉ Y) : ℝ) ≤ ε * Q ∧
    (#(cyc Q X (Y.filter fun t => t % h = y)) : ℝ)
      ≤ #X + #(Y.filter fun t => t % h = y) + ε * Q

theorem fin_step (hG : GriesmerTheorem) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ d : ℕ, ∀ (Q : ℕ) (X Y : Finset ℕ), 0 < Q → X ⊆ range Q → Y ⊆ range Q →
      ε * Q < #X → ε * Q < #Y → (#(cyc Q X Y) : ℝ) ≤ #X + #Y + δ * Q →
      ε * Q < Q - #(cyc Q X Y) → (∀ q ≤ d, q ∣ Q → ∀ r < q, ∃ y ∈ Y, y % q = r) →
      ArcOutcome Q X Y ε ∨ ClassOutcome Q X Y ε := by
  classical
  obtain ⟨δ, hδ, d, hd⟩ := hG.finite hε
  refine ⟨δ, hδ, d, fun Q X Y hQ hX hY hXc hYc hs hfull hmeet => ?_⟩
  have : NeZero Q := ⟨hQ.ne'⟩
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have hcyc := cyc_subset hQ X Y
  obtain ⟨K, hKd, hK⟩ := hd Q (hat Q X) (hat Q Y) (by rwa [ncard_hat hX]) (by rwa [ncard_hat hY])
    (by rwa [← hat_cyc, ncard_hat hX, ncard_hat hY, ncard_hat hcyc])
  have hKQ := (subgroup_spec K).1
  have hKc := (subgroup_spec K).2.2
  have hKle : ((K : Set (ZMod Q)).ncard : ℝ) ≤ Q := by
    have : (K : Set (ZMod Q)).ncard ≤ Q :=
      (Nat.le_mul_of_pos_left _ (index_pos K)).trans_eq hKc
    exact_mod_cast this
  have hsmall : ε * ((K : Set (ZMod Q)).ncard : ℝ) ≤ ε * Q := by gcongr
  have hBm : ∀ g : ZMod Q, ∃ y ∈ Y, g - (y : ZMod Q) ∈ K := by
    intro g
    obtain ⟨t, -, rfl⟩ := exists_rep g
    obtain ⟨y, hy, hyt⟩ := hmeet _ hKd hKQ (t % K.index) (Nat.mod_lt _ (index_pos K))
    exact ⟨y, hy, (mod_eq_iff_sub_mem K y t).2 hyt.symm⟩
  have hBm' : ∀ g : ZMod Q, ∃ y ∈ hat Q Y, g - y ∈ K := fun g => by
    obtain ⟨y, hy, h⟩ := hBm g
    exact ⟨y, ⟨y, hy, rfl⟩, h⟩
  have hXne : (hat Q X).Nonempty := by
    have h0 : (0 : ℝ) < #X := lt_of_le_of_lt (by positivity) hXc
    obtain ⟨x, hx⟩ := card_pos.1 (by exact_mod_cast h0 : 0 < #X)
    exact ⟨x, x, hx, rfl⟩
  have hfull' : ε * Q < Q - (hat Q X + hat Q Y).ncard := by rwa [← hat_cyc, ncard_hat hcyc]
  rcases hK with h1 | ⟨A₁, A₀, B₁, B₀, hA, hB, hne, h2⟩ |
    ⟨A', B', hA', hB', ⟨a, b, ha, hb⟩, N, hN, τ, hτ, p, q, k, l, rfl, rfl⟩
  · exfalso
    have e : hat Q X + hat Q Y + (K : Set (ZMod Q)) = Set.univ := by
      refine Set.eq_univ_of_forall fun g => ?_
      obtain ⟨x, hx⟩ := hXne
      obtain ⟨y, hy, h⟩ := hBm' (g - x)
      exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, _, h, by change x + y + (g - x - y) = g; abel⟩
    rw [e, Set.ncard_univ, Nat.card_zmod] at h1
    linarith
  · right
    have hA1 : A₁ = ∅ := by
      by_contra hcon
      have := nearly_full K hA.periodic (Set.nonempty_iff_ne_empty.2 hcon) hBm'
        (C := hat Q X + hat Q Y) (Set.add_subset_add_right (hA.union ▸ Set.subset_union_left))
      linarith
    subst hA1
    have hB1 : B₁.Nonempty := hne.resolve_left (by simp)
    obtain ⟨g, hg⟩ := hA.coset
    obtain ⟨g', hg'⟩ := hB.coset
    obtain ⟨x, -, rfl⟩ := exists_rep g
    obtain ⟨y, -, rfl⟩ := exists_rep g'
    have hh := index_pos K
    have hXA : hat Q X = A₀ := by rw [hA.union, Set.empty_union]
    have hcos : ∀ (S : Set (ZMod Q)) (x t : ℕ), S ⊆ (x : ZMod Q) +ᵥ (K : Set (ZMod Q)) →
        (t : ZMod Q) ∈ S → t % K.index = x % K.index := by
      intro S x t hS ht
      obtain ⟨k, hk, hk'⟩ := hS ht
      refine (mod_eq_iff_sub_mem K x t).1 ?_
      rw [← hk']; simpa using hk
    have hB0 : ∀ t ∈ Y, t % K.index = y % K.index → (t : ZMod Q) ∈ B₀ := by
      intro t ht hty
      have h3 : (t : ZMod Q) ∈ B₁ ∪ B₀ := hB.union ▸ ⟨t, ht, rfl⟩
      refine h3.resolve_left fun h4 => ?_
      obtain ⟨b, hb⟩ := hB.nonempty
      have h5 : b ∈ (B₁ + (K : Set (ZMod Q))) ∩ B₀ := by
        refine ⟨⟨t, h4, b - t, ?_, add_sub_cancel _ _⟩, hb⟩
        obtain ⟨b, -, rfl⟩ := exists_rep b
        exact (mod_eq_iff_sub_mem K t b).2 (by rw [hcos _ _ _ hg' hb, hty])
      rw [hB.disjoint] at h5
      exact h5
    have hBeq : hat Q (Y.filter fun t => t % K.index = y % K.index) = B₀ := by
      ext b
      constructor
      · rintro ⟨t, ht, rfl⟩
        have ht := mem_filter.1 (mem_coe.1 ht)
        exact hB0 t ht.1 ht.2
      · intro hb
        have h3 : b ∈ hat Q Y := hB.union ▸ Set.mem_union_right _ hb
        obtain ⟨t, ht, rfl⟩ := h3
        exact ⟨t, mem_coe.2 (mem_filter.2 ⟨ht, hcos _ _ _ hg' hb⟩), rfl⟩
    refine ⟨K.index, x % K.index, y % K.index, ?_, hKQ, Nat.mod_lt _ hh, Nat.mod_lt _ hh,
      fun t ht => hcos A₀ x t hg (hXA ▸ ⟨t, ht, rfl⟩), ?_, ?_⟩
    · by_contra hlt
      have h1 : K.index = 1 := by omega
      obtain ⟨b, hb⟩ := hB.nonempty
      obtain ⟨b1, hb1⟩ := hB1
      have h5 : b ∈ (B₁ + (K : Set (ZMod Q))) ∩ B₀ :=
        ⟨⟨b1, hb1, b - b1, by rw [AddSubgroup.index_eq_one.1 h1]; trivial, add_sub_cancel _ _⟩, hb⟩
      rw [hB.disjoint] at h5
      exact h5
    · have hsub : B₁ ⊆ B₁ + (K : Set (ZMod Q)) := fun x hx => ⟨x, hx, 0, K.zero_mem, add_zero x⟩
      have h3 := Set.ncard_sdiff_add_ncard_of_subset hsub
      have h4 : (((B₁ + (K : Set (ZMod Q))) \ B₁).ncard : ℝ) + B₁.ncard
          = (B₁ + (K : Set (ZMod Q))).ncard := by exact_mod_cast h3
      have h5 : #((range Q).filter fun t => t % K.index ≠ y % K.index ∧ t ∉ Y)
          ≤ ((B₁ + (K : Set (ZMod Q))) \ B₁).ncard := by
        rw [← ncard_hat (filter_subset _ _)]
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨h6, h7, h8⟩ := mem_filter.1 (mem_coe.1 ht)
        obtain ⟨b, hb, hbt⟩ := hBm t
        have h9 : (b : ZMod Q) ∈ B₁ ∪ B₀ := hB.union ▸ ⟨b, hb, rfl⟩
        have h10 : (b : ZMod Q) ∈ B₁ := h9.resolve_right fun h => h7 (by
          rw [← hcos _ _ _ hg' h]; exact (mod_eq_iff_sub_mem K b t).1 hbt)
        refine ⟨⟨b, h10, t - b, hbt, add_sub_cancel _ _⟩, fun h => h8 ?_⟩
        have h11 : (t : ZMod Q) ∈ hat Q Y := hB.union ▸ Set.mem_union_left _ h
        exact (mem_hat hY (mem_range.1 h6)).1 h11
      have h6 : (#((range Q).filter fun t => t % K.index ≠ y % K.index ∧ t ∉ Y) : ℝ)
          ≤ ((B₁ + (K : Set (ZMod Q))) \ B₁).ncard := by exact_mod_cast h5
      linarith [hB.periodic]
    · rw [← ncard_hat (cyc_subset hQ _ _), hat_cyc, hBeq, hXA]
      have e1 : (#X : ℝ) = A₀.ncard := by rw [← hXA, ncard_hat hX]
      have e2 : (#(Y.filter fun t => t % K.index = y % K.index) : ℝ) = B₀.ncard := by
        rw [← hBeq, ncard_hat ((filter_subset _ _).trans hY)]
      rw [e1, e2]
      linarith
  · left
    have : NeZero N := ⟨by omega⟩
    have hKtop : ∀ g : ZMod Q, g ∈ K := by
      have h3 : ∀ y ∈ Y, (y : ZMod Q) - b ∈ K := by
        intro y hy
        obtain ⟨-, ⟨x, -, rfl⟩, hx⟩ := hb ⟨y, hy, rfl⟩
        rw [← hx]; simp
      intro g
      obtain ⟨y, hy, h⟩ := hBm (g + b)
      have := K.add_mem h (h3 y hy)
      rwa [show g + b - y + (y - b) = g by abel] at this
    set σ : ZMod Q →+ ZMod N := τ.comp ((AddMonoidHom.id (ZMod Q)).codRestrict K hKtop)
    have hσ : ∀ g : K, σ g = τ g := fun g => rfl
    have hσs : Function.Surjective σ := fun z => by
      obtain ⟨g, hg⟩ := hτ z
      exact ⟨g, by rw [hσ, hg]⟩
    have himg : ∀ P : Set (ZMod N), ((↑) : K → ZMod Q) '' (τ ⁻¹' P) = σ ⁻¹' P := by
      intro P
      ext g
      constructor
      · rintro ⟨g, hg, rfl⟩
        rw [Set.mem_preimage, hσ]; exact hg
      · exact fun hg => ⟨⟨g, hKtop g⟩, hg, rfl⟩
    rw [himg] at hA' ha hB' hb
    obtain ⟨hNQ, hord, harc⟩ := arcs_of_progressions σ hσs
    have hmem : ∀ (S : Finset ℕ) (a : ZMod Q) (P : Set (ZMod N)), hat Q S ⊆ a +ᵥ σ ⁻¹' P →
        ∀ t ∈ S, σ (t - a) ∈ P := by
      intro S a P hS t ht
      obtain ⟨g, hg, hg'⟩ := hS ⟨t, ht, rfl⟩
      rw [← hg']; simpa using hg
    obtain ⟨c, hc⟩ := harc X a p k (hmem X a _ ha)
    obtain ⟨e, he⟩ := harc Y b q l (hmem Y b _ hb)
    rw [ncard_hat hX] at hA'
    rw [ncard_hat hY] at hB'
    refine ⟨_, c, e, N, hNQ, hord, fun t ht => (hc t ht).trans ?_, fun t ht => (he t ht).trans ?_,
      fun hall => ?_⟩
    · gcongr
      rw [div_le_iff₀ hQ', add_mul, div_mul_cancel₀ _ hQ'.ne']
      exact hA'.le
    · gcongr
      rw [div_le_iff₀ hQ', add_mul, div_mul_cancel₀ _ hQ'.ne']
      exact hB'.le
    · have e1 : σ ⁻¹' progression q l = Set.univ := by
        refine Set.eq_univ_of_forall fun g => ?_
        obtain ⟨t, -, ht⟩ := exists_rep (g + b)
        obtain ⟨y, hy, hyt⟩ := hall (t % N) (Nat.mod_lt _ (NeZero.pos N))
        have h3 := hmem Y b _ hb y hy
        have h4 : σ (y : ZMod Q) = σ t := by
          rw [← nsmul_one y, ← nsmul_one t, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
          congr 1
          exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hyt
        rw [map_sub, h4, ht, ← map_sub, add_sub_cancel_right] at h3
        exact h3
      rw [e1, Set.ncard_univ, Nat.card_zmod] at hB'
      rw [div_add' _ _ _ hQ'.ne', le_div_iff₀ hQ', one_mul]
      exact hB'.le

end AckelsbergRichterStability
