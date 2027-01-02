import Conjectures.RelayInitialSlope.Model
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Reducing the alphabet of an auxiliary

Carathéodory's theorem replaces an auxiliary by one with at most `m + 3` values, where `m` is the
size of the base alphabet. The base marginal and three averages over the auxiliary are preserved,
and every conditional base law which remains is one of the original ones.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {Ω 𝔅 ι α β : Type*} [Fintype Ω] [Fintype 𝔅] [Fintype ι]

/-- The joint law of a base variable and an auxiliary with weights `w` and conditional laws `q`. -/
def mixLaw (w : ι → ℝ) (q : ι → 𝔅 → ℝ) (v : 𝔅 × ι) : ℝ := w v.2 * q v.2 v.1

lemma sum_mixLaw (w : ι → ℝ) (q : ι → 𝔅 → ℝ) (φ : 𝔅 × ι → ℝ) :
    ∑ v, mixLaw w q v * φ v = ∑ i, w i * ∑ b, q i b * φ (b, i) := by
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by simp only [mixLaw]; ring

lemma mixLaw_isLaw {w : ι → ℝ} {q : ι → 𝔅 → ℝ} (hw : IsLaw w) (hq : ∀ i, IsLaw (q i)) :
    IsLaw (mixLaw w q) where
  nonneg v := mul_nonneg (hw.nonneg _) ((hq _).nonneg _)
  sum_one := by
    have := sum_mixLaw w q (fun _ => 1)
    simpa [(hq _).sum_one, hw.sum_one] using this

lemma mass_mixLaw (w : ι → ℝ) (q : ι → 𝔅 → ℝ) (g : 𝔅 × ι → α)
    (hg : ∀ v v', g v = g v' → v.2 = v'.2) (b : 𝔅) (i : ι) :
    mass (mixLaw w q) g (b, i) = w i * mass (q i) (fun b => g (b, i)) b := by
  have := sum_mixLaw w q (fun v => if g v = g (b, i) then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  unfold mass
  rw [this, sum_eq_single i]
  · intro j _ hj
    have : ∀ c, g (c, j) ≠ g (b, i) := fun c h => hj (hg _ _ h)
    simp [this]
  · simp

/-- Conditional entropies given a variable which reveals the auxiliary are averages. -/
lemma Hc_mixLaw_gen {w : ι → ℝ} {q : ι → 𝔅 → ℝ} (hw : IsLaw w) (hq : ∀ i, IsLaw (q i))
    (f : 𝔅 × ι → α) (g : 𝔅 × ι → β) (hg : ∀ v v', g v = g v' → v.2 = v'.2) :
    Hc (mixLaw w q) f g = ∑ i, w i * Hc (q i) (fun b => f (b, i)) (fun b => g (b, i)) := by
  rw [Hc_eq (mixLaw_isLaw hw hq), sum_mixLaw, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases (hw.nonneg i).eq_or_lt with h0 | h0
  · simp [← h0]
  rw [Hc_eq (hq i), ← mul_neg]
  congr 2
  refine sum_congr rfl fun b _ => ?_
  rw [mass_mixLaw w q (f ⋈ g) fun _ _ h => hg _ _ (Prod.ext_iff.1 h).2, mass_mixLaw w q g hg,
    mul_div_mul_left _ _ h0.ne']
  rfl

/-- Conditional entropies given the auxiliary are averages. -/
lemma Hc_mixLaw {w : ι → ℝ} {q : ι → 𝔅 → ℝ} (hw : IsLaw w) (hq : ∀ i, IsLaw (q i))
    (f : 𝔅 → α) (g : 𝔅 → β) :
    Hc (mixLaw w q) (fun v => f v.1) ((fun v => g v.1) ⋈ Prod.snd) = ∑ i, w i * Hc (q i) f g := by
  rw [Hc_mixLaw_gen hw hq (fun v => f v.1) ((fun v => g v.1) ⋈ Prod.snd)
    fun _ _ h => (Prod.ext_iff.1 h).2]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  unfold Hc
  congr 1 <;> refine H_congr _ fun _ _ => ?_ <;> simp [pr]

lemma push_mixLaw (w : ι → ℝ) (q : ι → 𝔅 → ℝ) (b : 𝔅) :
    push (mixLaw w q) Prod.fst b = ∑ i, w i * q i b := by
  have := sum_mixLaw w q (fun v => if v.1 = b then 1 else 0)
  simpa [push] using this

lemma push_mixLaw_snd (w : ι → ℝ) {q : ι → 𝔅 → ℝ} (hq : ∀ i, IsLaw (q i)) :
    push (mixLaw w q) Prod.snd = w := by
  funext i
  have := sum_mixLaw w q (fun v => if v.2 = i then 1 else 0)
  simpa [push, ← sum_mul, (hq _).sum_one] using this

/-- Every joint law of a base variable and an auxiliary is a mixture. -/
lemma disintegrate {p : Ω → ℝ} (hp : IsLaw p) (b : Ω → 𝔅) (u : Ω → ι) :
    ∃ q : ι → 𝔅 → ℝ, (∀ i, IsLaw (q i)) ∧ push p (b ⋈ u) = mixLaw (push p u) q := by
  have hw := push_isLaw hp u
  have h1 : ∀ i, ∑ c, push p (b ⋈ u) (c, i) = push p u i := fun i => by
    unfold push
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : u ω = i <;> simp [h]
  have h2 := push_isLaw hp (b ⋈ u)
  refine ⟨fun i c => if 0 < push p u i then push p (b ⋈ u) (c, i) / push p u i else push p b c,
    fun i => ?_, ?_⟩
  · by_cases h : 0 < push p u i
    · simp only [h, ite_true]
      exact ⟨fun c => div_nonneg (h2.nonneg _) h.le, by rw [← sum_div, h1, div_self h.ne']⟩
    · simp only [h, ite_false]; exact push_isLaw hp b
  · funext ⟨c, i⟩
    unfold mixLaw
    by_cases h : 0 < push p u i
    · simp only [h, ite_true]; field_simp
    · have h0 : push p u i = 0 := le_antisymm (not_lt.1 h) (hw.nonneg i)
      have h3 := single_le_sum (f := fun c => push p (b ⋈ u) (c, i)) (fun c _ => h2.nonneg _)
        (mem_univ c)
      rw [h1, h0] at h3
      rw [le_antisymm h3 (h2.nonneg _)]; simp [h0]

/-- **Carathéodory reduction** of an auxiliary. -/
lemma caratheodory {w : ι → ℝ} {q : ι → 𝔅 → ℝ} (hw : IsLaw w) (hq : ∀ i, IsLaw (q i))
    (φ : Fin 3 → (𝔅 → ℝ) → ℝ) :
    ∃ (w' : Fin (Fintype.card 𝔅 + 3) → ℝ) (s : Fin (Fintype.card 𝔅 + 3) → ι), IsLaw w' ∧
      (∀ j, 0 < w (s j)) ∧ (∀ b, ∑ j, w' j * q (s j) b = ∑ i, w i * q i b) ∧
      ∀ k, ∑ j, w' j * φ k (q (s j)) = ∑ i, w i * φ k (q i) := by
  let P : ι → (𝔅 ⊕ Fin 3 → ℝ) := fun i => Sum.elim (q i) fun k => φ k (q i)
  have hx : ∑ i, w i • P i ∈ convexHull ℝ (P '' {i | 0 < w i}) := by
    have e : ∑ i, w i • P i = ∑ i ∈ univ.filter (0 < w ·), w i • P i := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · rw [le_antisymm (not_lt.1 h) (hw.nonneg i), zero_smul]
    rw [e]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => hw.nonneg i) ?_ fun i hi =>
      subset_convexHull ℝ _ ⟨i, (mem_filter.1 hi).2, rfl⟩
    rw [← hw.sum_one, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · exact (le_antisymm (not_lt.1 h) (hw.nonneg i)).symm
  obtain ⟨κ, hκ, v, w₀, hv, hai, hpos, hsum, hcomb⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hs : ∀ k, ∃ i, 0 < w i ∧ P i = v k := fun k => hv ⟨k, rfl⟩
  choose s hs1 hs2 using hs
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro t g hg
    refine affineIndependent_iff.1 hai t g ?_ hg
    have h1 := congrArg (fun f : 𝔅 ⊕ Fin 3 → ℝ => ∑ b, f (Sum.inl b)) hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sum_const_zero] at h1
    rw [sum_comm] at h1
    rw [← h1]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, ← hs2 k]
    change g k = g k * ∑ b, q (s k) b
    rw [(hq _).sum_one, mul_one]
  have hcard : Fintype.card κ ≤ Fintype.card (Fin (Fintype.card 𝔅 + 3)) := by
    have := hli.fintype_card_le_finrank
    simpa using this
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hne : Nonempty κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hsum
  have inv : ∀ k, Function.invFun emb (emb k) = k := Function.leftInverse_invFun emb.injective
  let w' : Fin (Fintype.card 𝔅 + 3) → ℝ := fun j =>
    if j ∈ Set.range emb then w₀ (Function.invFun emb j) else 0
  have hsw : ∀ ψ : Fin (Fintype.card 𝔅 + 3) → ℝ, ∑ j, w' j * ψ j = ∑ k, w₀ k * ψ (emb k) := by
    intro ψ
    have h1 : ∑ k, w₀ k * ψ (emb k) = ∑ j ∈ univ.map emb, w' j * ψ j := by
      rw [sum_map]
      exact sum_congr rfl fun k _ => by simp [w', inv]
    rw [h1]
    refine (sum_subset (subset_univ _) fun j _ hj => ?_).symm
    have : j ∉ Set.range emb := fun ⟨k, hk⟩ => hj (mem_map.2 ⟨k, mem_univ _, hk⟩)
    simp only [w', this, ite_false, zero_mul]
  refine ⟨w', fun j => s (Function.invFun emb j), ⟨fun j => ?_, ?_⟩, fun j => hs1 _, fun b => ?_,
    fun k => ?_⟩
  · simp only [w']; split_ifs; exacts [(hpos _).le, le_rfl]
  · have := hsw fun _ => 1
    simpa [hsum] using this
  · have h := congrFun hcomb (Sum.inl b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [hsw fun j => q (s (Function.invFun emb j)) b]
    simp only [inv]
    refine Eq.trans (sum_congr rfl fun k _ => ?_) h
    rw [← hs2 k]; rfl
  · have h := congrFun hcomb (Sum.inr k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [hsw fun j => φ k (q (s (Function.invFun emb j)))]
    simp only [inv]
    refine Eq.trans (sum_congr rfl fun k _ => ?_) h
    rw [← hs2 k]; rfl

/-- Conditional entropies given an auxiliary only depend on the disintegration. -/
lemma Hc_disintegrate {p : Ω → ℝ} (hp : IsLaw p) {b : Ω → 𝔅} {u : Ω → ι} {q : ι → 𝔅 → ℝ}
    (hq : ∀ i, IsLaw (q i)) (h : push p (b ⋈ u) = mixLaw (push p u) q) (f : 𝔅 → α) (g : 𝔅 → β) :
    Hc p (f ∘ b) ((g ∘ b) ⋈ u) = ∑ i, push p u i * Hc (q i) f g := by
  rw [← Hc_mixLaw (push_isLaw hp u) hq, ← h]
  unfold Hc
  rw [H_push, H_push]; rfl

lemma push_comp (p : Ω → ℝ) (F : Ω → 𝔅) (G : 𝔅 → ι) : push (push p F) G = push p (G ∘ F) := by
  funext i
  have := sum_push p F fun b => if G b = i then 1 else 0
  simpa [push] using this

/-- Entropies are continuous in the law. -/
lemma continuous_H (f : Ω → α) : Continuous fun p : Ω → ℝ => H p f := by
  have e : (fun p : Ω → ℝ => H p f) = fun p =>
      (∑ a : Set.range f, Real.negMulLog (push p (Set.rangeFactorization f) a)) /
        Real.log 2 := by
    funext p
    have h1 : H p f = H p (Set.rangeFactorization f) := H_congr _ fun _ _ => by
      rw [← Subtype.coe_inj]; rfl
    rw [h1, H_eq_sum_push, sum_div, ← sum_neg_distrib]
    exact sum_congr rfl fun a _ => by unfold Real.negMulLog Real.logb; ring
  rw [e]
  refine Continuous.div_const (continuous_finsetSum _ fun a _ => Real.continuous_negMulLog.comp ?_) _
  unfold push
  refine continuous_finsetSum _ fun ω _ => ?_
  split_ifs
  · exact continuous_apply ω
  · exact continuous_const

lemma continuous_Hc (f : Ω → α) (g : Ω → β) : Continuous fun p : Ω → ℝ => Hc p f g :=
  (continuous_H _).sub (continuous_H _)

/-- The simplex of laws is compact. -/
lemma isCompact_laws : IsCompact {p : Ω → ℝ | IsLaw p} := by
  have e : {p : Ω → ℝ | IsLaw p} =
      (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) ∩ {p : Ω → ℝ | ∑ ω, p ω = 1} := by
    ext p
    refine ⟨fun h => ⟨fun ω _ => ⟨h.nonneg ω, ?_⟩, h.sum_one⟩, fun h =>
      ⟨fun ω => (h.1 ω trivial).1, h.2⟩⟩
    rw [← h.sum_one]
    exact single_le_sum (fun i _ => h.nonneg i) (mem_univ ω)
  rw [e]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_eq (continuous_finsetSum _ fun ω _ => continuous_apply ω) continuous_const)

end RelayInitialSlope
