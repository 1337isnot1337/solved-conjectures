import Conjectures.RamaniPortCost.Decomposition
import Conjectures.RamaniPortCost.HostPair
import Conjectures.RamaniPortCost.Random
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Random typical partite graphs

The first step of Section 5: for large class sizes some partite graph supported on `J` has all
common neighborhoods of boundedly many vertices close to their expected sizes.
-/

namespace RamaniPortCost

open Finset

variable {V : Type*} [Fintype V]

theorem exists_small_union (t k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 2 * (((t * n) ^ k * t : ℕ) : ℝ) * Real.exp (-(c * n)) < 1 := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)
  have h2 := h1.const_mul (2 * (t : ℝ) ^ k * t / c ^ k)
  rw [mul_zero] at h2
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (h2.eventually (gt_mem_nhds one_pos))
  refine ⟨n₀, fun n hn => ?_⟩
  have h := hn₀ n hn
  simp only [Function.comp] at h
  refine lt_of_eq_of_lt ?_ h
  push_cast
  rw [mul_pow, mul_pow, div_mul_eq_mul_div, eq_div_iff (pow_pos hc k).ne']
  ring

theorem exists_range_eq {α : Type*} [DecidableEq α] {T : Finset α} (hT : T.Nonempty) {k : ℕ}
    (hk : T.card ≤ k) : ∃ f : Fin k → α, univ.image f = T := by
  have : Nonempty T := hT.to_subtype
  obtain ⟨e⟩ : Nonempty (T ↪ Fin k) := Function.Embedding.nonempty_of_card_le (by simpa using hk)
  refine ⟨fun i => (Function.invFun e i : T), ?_⟩
  ext x
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact (Function.invFun e i).2
  · intro hx
    obtain ⟨i, hi⟩ := Function.invFun_surjective e.injective ⟨x, hx⟩
    exact ⟨i, by rw [hi]⟩

open Classical in
/-- A partite graph in which common neighborhoods of at most `s` vertices are close to their
expected sizes. -/
theorem exists_random (J : SimpleGraph V) (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ a : V → ℕ, (∀ i, a i ≤ n) → ∀ D : V → V → ℝ,
      (∀ i j, D i j = D j i) → (∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) →
      ∃ G : SimpleGraph (Σ i, Fin (a i)), (∀ u v, G.Adj u v → J.Adj u.1 v.1) ∧
        ∀ T : Finset (Σ i, Fin (a i)), T.card ≤ s → ∀ i, (∀ v ∈ T, J.Adj v.1 i) →
          |((univ.filter fun y : Fin (a i) => ∀ v ∈ T, G.Adj v ⟨i, y⟩).card : ℝ) -
            a i * ∏ v ∈ T, D v.1 i| ≤ ε * n := by
  obtain ⟨n₀, hn₀⟩ := exists_small_union (Fintype.card V) s
    (show 0 < 2 * ε ^ 2 by positivity)
  refine ⟨n₀ + 1, fun n hn a ha D hsymm hD => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let σ := Σ i, Fin (a i)
  have hσ : Fintype.card σ ≤ Fintype.card V * n := by
    rw [Fintype.card_sigma]
    refine (sum_le_sum fun i _ => (Fintype.card_fin _).trans_le (ha i)).trans ?_
    simp
  let p : Sym2 σ → ℝ := Sym2.lift ⟨fun u v => D u.1 v.1, fun u v => hsymm _ _⟩
  let κ := {q : (Fin s → σ) × V // ∀ r, (q.1 r).1 ≠ q.2}
  let B : ∀ k : κ, Fin (a k.1.2) → Finset (Sym2 σ) := fun k y =>
    (univ.image k.1.1).image fun x => s(x, ⟨k.1.2, y⟩)
  have hκ : Fintype.card κ ≤ (Fintype.card V * n) ^ s * Fintype.card V := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hσ _)
  obtain ⟨F, hF⟩ := exists_concentrated p
    (fun e => by induction e with | _ u v => exact (hD _ _).1)
    (fun e => by induction e with | _ u v => exact (hD _ _).2)
    hn0 hε (fun k : κ => a k.1.2) (fun k => by exact_mod_cast ha _) B
    (fun k y z hyz => by
      refine Finset.disjoint_left.2 ?_
      intro e he he'
      obtain ⟨u, hu, rfl⟩ := mem_image.1 he
      obtain ⟨v, hv, h⟩ := mem_image.1 he'
      obtain ⟨r, -, rfl⟩ := mem_image.1 hu
      rcases Sym2.eq_iff.1 h with h | h
      · exact hyz (sigma_mk_injective (β := fun i => Fin (a i)) h.2.symm)
      · exact k.2 r (congrArg Sigma.fst h.2).symm)
    (by
      refine lt_of_le_of_lt ?_ (hn₀ n (by omega))
      gcongr)
  refine ⟨⟨fun u v => J.Adj u.1 v.1 ∧ s(u, v) ∈ F, ⟨fun u v h => ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩,
    ⟨fun u h => J.loopless.irrefl _ h.1⟩⟩, fun u v h => h.1, fun T hT i hTi => ?_⟩
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp only [notMem_empty, IsEmpty.forall_iff, implies_true, filter_true, card_univ,
      Fintype.card_fin, prod_empty, mul_one, sub_self, abs_zero]
    positivity
  obtain ⟨f, hf⟩ := exists_range_eq hne hT
  let k : κ := ⟨(f, i), fun r => (hTi (f r) (hf ▸ mem_image_of_mem f (mem_univ r))).ne⟩
  have h := (hF k).le
  have e1 : ∀ y, ∏ e ∈ B k y, p e = ∏ v ∈ T, D v.1 i := by
    intro y
    change ∏ e ∈ (univ.image f).image fun x => s(x, (⟨i, y⟩ : σ)), p e = _
    rw [hf, prod_image fun u _ v _ h => Sym2.congr_left.1 h]
    rfl
  have e2 : ∀ y : Fin (a i), B k y ⊆ F ↔ ∀ v ∈ T, J.Adj v.1 i ∧ s(v, (⟨i, y⟩ : σ)) ∈ F := by
    intro y
    change (univ.image f).image (fun x => s(x, (⟨i, y⟩ : σ))) ⊆ F ↔ _
    rw [hf, image_subset_iff]
    exact forall₂_congr fun v hv => (and_iff_right (hTi v hv)).symm
  rw [sum_congr rfl fun y _ => e1 y, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  refine le_of_eq_of_le (congrArg (fun m : ℕ => |(m : ℝ) - a i * ∏ v ∈ T, D v.1 i|) ?_) h
  refine congrArg card (Finset.ext fun y => ?_)
  simp only [mem_filter, mem_univ, true_and]
  exact (e2 y).symm

end RamaniPortCost
