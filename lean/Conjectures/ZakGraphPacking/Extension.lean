import Conjectures.ZakGraphPacking.Exchange
import Conjectures.ZakGraphPacking.Prescribe
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Two extension facts

* `first_extension`: a partial packing extends when its size and the two edge counts sum to less
  than the order minus one.
* `second_extension`: two graphs of bounded relative maximum degree, the first with fewer edges
  than vertices, pack while avoiding a rectangle with one small side.
* `glue`: a packing of the free parts extends a partial packing.
-/

open Finset

namespace ZakGraphPacking

open SimpleGraph
open scoped Classical

universe u v

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {α β : Type*} [Fintype α] [Fintype β]
variable {G : SimpleGraph α} {H : SimpleGraph β} {P : Finset (α × β)}

/-- Vertices outside `N` joined to `N` use up distinct edges. -/
lemma card_reach_le {N S : Finset α} {E : Finset (Sym2 α)}
    (h : ∀ y ∈ S, y ∉ N ∧ ∃ z ∈ N, s(y, z) ∈ E) : S.card ≤ E.card := by
  choose! g hg using fun y hy => (h y hy).2
  refine card_le_card_of_injOn (fun y => s(y, g y)) (fun y hy => (hg y hy).2) ?_
  intro y hy y' hy' e
  rcases Sym2.eq_iff.mp e with ⟨e1, -⟩ | ⟨e1, -⟩
  · exact e1
  · exact absurd ((hg y' hy').1) (e1 ▸ (h y hy).1)

lemma card_reach_add_degree {N S : Finset α} {x : α} (hx : x ∉ N) (hS : x ∉ S)
    (h : ∀ y ∈ S, y ∉ N ∧ ∃ z ∈ N, G.Adj y z) : S.card + G.degree x ≤ G.edgeFinset.card := by
  have h1 : S.card ≤ (G.edgeFinset \ G.incidenceFinset x).card := by
    refine card_reach_le (N := N) fun y hy => ?_
    obtain ⟨h1, z, hz, h2⟩ := h y hy
    refine ⟨h1, z, hz, mem_sdiff.mpr ⟨by simpa using h2, fun h3 => ?_⟩⟩
    rw [mem_incidenceFinset] at h3
    rcases Sym2.mem_iff.mp h3.2 with e | e
    · exact hS (e ▸ hy)
    · exact hx (e ▸ hz)
  have h2 := card_le_card (G.incidenceFinset_subset x)
  rw [card_sdiff_of_subset (G.incidenceFinset_subset x)] at h1
  rw [card_incidenceFinset_eq_degree] at h1 h2
  omega

/-- **First extension fact.** -/
theorem first_extension (h : IsPP G H P) (hc : Fintype.card α = Fintype.card β)
    (hn : P.card + G.edgeFinset.card + H.edgeFinset.card + 1 < Fintype.card α) :
    ∃ f : α ≃ β, (∀ p ∈ P, f p.1 = p.2) ∧ ∀ x y, G.Adj x y → ¬ H.Adj (f x) (f y) := by
  refine exchange h hc fun f _ x _ x' hxx' _ => ?_
  set N := (G.neighborFinset x).image f
  have mN : ∀ y, f y ∈ N ↔ G.Adj x y := fun y => by
    simp only [N, mem_image, mem_neighborFinset]
    exact ⟨fun ⟨z, h1, h2⟩ => f.injective h2 ▸ h1, fun h => ⟨y, h, rfl⟩⟩
  set A := univ.filter fun w => w ≠ f x ∧ w ∉ N ∧ ∃ z ∈ N, H.Adj w z
  set N' := (H.neighborFinset (f x)).image f.symm
  have mN' : ∀ y, y ∈ N' ↔ H.Adj (f x) (f y) := fun y => by
    simp only [N', mem_image, mem_neighborFinset]
    exact ⟨fun ⟨z, h1, h2⟩ => by rw [← h2, f.apply_symm_apply]; exact h1,
      fun h => ⟨f y, h, f.symm_apply_apply y⟩⟩
  set B := univ.filter fun w => w ≠ x ∧ w ∉ N' ∧ ∃ z ∈ N', G.Adj w z
  have hA : A.card + H.degree (f x) ≤ H.edgeFinset.card :=
    card_reach_add_degree (N := N) (by rw [mN]; exact G.irrefl)
      (fun h => (mem_filter.mp h).2.1 rfl) fun y hy => (mem_filter.mp hy).2.2
  have hB : B.card + G.degree x ≤ G.edgeFinset.card :=
    card_reach_add_degree (N := N') (by rw [mN']; exact H.irrefl)
      (fun h => (mem_filter.mp h).2.1 rfl) fun y hy => (mem_filter.mp hy).2.2
  have cL := h.card_freeL
  have hlt : (insert x (G.neighborFinset x ∪ N' ∪ (A.image f.symm ∪ B))).card <
      (freeL P).card := by
    have a1 := card_insert_le x (G.neighborFinset x ∪ N' ∪ (A.image f.symm ∪ B))
    have a2 := card_union_le (G.neighborFinset x ∪ N') (A.image f.symm ∪ B)
    have a3 := card_union_le (G.neighborFinset x) N'
    have a4 := card_union_le (A.image f.symm) B
    have a5 := card_image_le (s := A) (f := f.symm)
    have a6 : N'.card ≤ _ := card_image_le (s := H.neighborFinset (f x)) (f := f.symm)
    rw [card_neighborFinset_eq_degree] at a3 a6
    omega
  obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_insert, mem_union, not_or, mem_neighborFinset] at hy'
  obtain ⟨y1, ⟨y2, y3⟩, y4, y5⟩ := hy'
  refine ⟨y, hy, y1, fun e => y2 (e ▸ hxx'), fun z _ _ h1 h2 => ?_, fun z _ _ h1 h2 => ?_⟩
  · exact y4 (mem_image.mpr ⟨f y, mem_filter.mpr ⟨mem_univ _, f.injective.ne y1,
      fun h => y2 ((mN y).mp h), f z, (mN z).mpr h1, h2⟩, f.symm_apply_apply y⟩)
  · exact y5 (mem_filter.mpr ⟨mem_univ _, y1, y3, z, (mN' z).mpr h2, h1⟩)

/-- A packing of the free parts, without clashes with the pairs already made, gives a packing. -/
lemma glue (h : IsPP G H P) (f : {x // x ∈ freeL P} ≃ {y // y ∈ freeR P})
    (h1 : ∀ x y, G.Adj x.1 y.1 → ¬ H.Adj (f x).1 (f y).1)
    (h2 : ∀ p ∈ P, ∀ x, G.Adj p.1 x.1 → ¬ H.Adj p.2 (f x).1) : Packs G H := by
  have hc : Fintype.card α = Fintype.card β := by
    have a1 := h.card_freeL
    have a2 := h.card_freeR
    have a3 := Fintype.card_congr f
    rw [Fintype.card_coe, Fintype.card_coe] at a3
    omega
  obtain ⟨g, hg, -⟩ := exists_equiv h hc (A := ∅) (B := ∅) (by simp) (by simp) le_rfl
  let F : α → β := fun x => if hx : x ∈ freeL P then (f ⟨x, hx⟩).1 else g x
  have F1 : ∀ x (hx : x ∈ freeL P), F x = (f ⟨x, hx⟩).1 := fun x hx => dite_eq_left hx
  have F2 : ∀ x, x ∉ freeL P → (x, F x) ∈ P := fun x hx => by
    have e : F x = g x := dite_eq_right hx
    obtain ⟨y, hy⟩ := not_mem_freeL.mp hx
    have := hg _ hy
    simp only at this
    rw [e, this]; exact hy
  have Finj : Function.Injective F := by
    intro x y e
    by_cases hx : x ∈ freeL P <;> by_cases hy : y ∈ freeL P
    · rw [F1 x hx, F1 y hy] at e
      exact congrArg Subtype.val (f.injective (Subtype.ext e))
    · exact absurd (e.symm.trans (F1 x hx)) (mem_freeR.mp (f ⟨x, hx⟩).2 _ (F2 y hy))
    · exact absurd (e.trans (F1 y hy)) (mem_freeR.mp (f ⟨y, hy⟩).2 _ (F2 x hx))
    · exact congrArg Prod.fst (h.snd_inj _ (F2 x hx) _ (F2 y hy) e)
  have Fb : Function.Bijective F := (Fintype.bijective_iff_injective_and_card F).mpr ⟨Finj, hc⟩
  refine ⟨Equiv.ofBijective F Fb, fun x y hxy => ?_⟩
  change ¬ H.Adj (F x) (F y)
  by_cases hx : x ∈ freeL P <;> by_cases hy : y ∈ freeL P
  · rw [F1 x hx, F1 y hy]; exact h1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
  · rw [F1 x hx]; exact fun h' => h2 _ (F2 y hy) ⟨x, hx⟩ hxy.symm h'.symm
  · rw [F1 y hy]; exact h2 _ (F2 x hx) ⟨y, hy⟩ hxy
  · exact h.no_clash _ (F2 x hx) _ (F2 y hy) hxy

/-! ## A common level of decay -/

lemma sum_half_pow (m : ℕ) : ∑ i ∈ range m, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, pow_succ]; ring

lemma sum_level (m : ℕ) : ∀ a : ℝ, 0 ≤ a →
    ∑ i ∈ range m, (if 1 < 2 ^ i * a then (1 / 2 : ℝ) ^ i else 0) ≤ 2 * a := by
  induction m with
  | zero => intro a ha; simpa using ha
  | succ m ih =>
    intro a ha
    by_cases h : 1 < a
    · calc _ ≤ ∑ i ∈ range (m + 1), (1 / 2 : ℝ) ^ i :=
            sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; positivity]
        _ ≤ 2 := by
          rw [sum_half_pow]
          have : (0 : ℝ) ≤ 2 * (1 / 2) ^ (m + 1) := by positivity
          linarith
        _ ≤ 2 * a := by linarith
    · rw [sum_range_succ', pow_zero, one_mul, ite_eq_right h, add_zero]
      have h1 := ih (2 * a) (by positivity)
      have h2 : ∀ i, (if 1 < 2 ^ (i + 1) * a then (1 / 2 : ℝ) ^ (i + 1) else 0) =
          1 / 2 * if 1 < 2 ^ i * (2 * a) then (1 / 2 : ℝ) ^ i else 0 := fun i => by
        rw [show (2 : ℝ) ^ (i + 1) * a = 2 ^ i * (2 * a) by ring]
        split_ifs <;> ring
      rw [sum_congr rfl fun i _ => h2 i, ← mul_sum]
      linarith

/-- The vertices of degree above `κ n / 2 ^ i`. -/
def level (G : SimpleGraph α) (κ : ℝ) (n i : ℕ) : Finset α :=
  univ.filter fun x => κ * n < 2 ^ i * G.degree x

lemma sum_card_level {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) (hs : ∑ x, G.degree x ≤ 6 * n)
    (m : ℕ) : ∑ i ∈ range m, ((level G κ n i).card * (1 / 2) ^ i : ℝ) ≤ 12 / κ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : 0 < κ * n := by positivity
  have h1 : ∀ i, ((level G κ n i).card * (1 / 2) ^ i : ℝ) =
      ∑ x, if 1 < 2 ^ i * (G.degree x / (κ * n) : ℝ) then (1 / 2 : ℝ) ^ i else 0 := by
    intro i
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    unfold level
    refine filter_congr fun x _ => ?_
    rw [← mul_div_assoc, one_lt_div hkn]
  rw [sum_congr rfl fun i _ => h1 i, sum_comm]
  have hs' : (∑ x, (G.degree x : ℝ)) ≤ 6 * n := by exact_mod_cast hs
  calc _ ≤ ∑ x, 2 * (G.degree x / (κ * n) : ℝ) := sum_le_sum fun x _ => sum_level m _ (by positivity)
    _ = 2 / (κ * n) * ∑ x, (G.degree x : ℝ) := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ ≤ 2 / (κ * n) * (6 * n) := by gcongr
    _ = 12 / κ := by field_simp; norm_num

lemma exists_level {κ : ℝ} (hκ : 0 < κ) : ∃ m : ℕ, ∀ (α : Type u) (β : Type v) [Fintype α]
    [Fintype β] (G : SimpleGraph α) (H : SimpleGraph β) (n : ℕ), 1 ≤ n →
    ∑ x, G.degree x ≤ 6 * n → ∑ x, H.degree x ≤ 6 * n →
    ∃ i ∈ range m, (level G κ n i).card ≤ 2 ^ i ∧ (level H κ n i).card ≤ 2 ^ i := by
  obtain ⟨m, hm⟩ := exists_nat_gt (24 / κ)
  refine ⟨m, fun α β _ _ G H n hn hG hH => ?_⟩
  by_contra hc
  push Not at hc
  have h1 := sum_card_level hκ hn hG m
  have h2 := sum_card_level hκ hn hH m
  have h3 : ∑ i ∈ range m, (1 : ℝ) ≤ ∑ i ∈ range m,
      ((level G κ n i).card * (1 / 2) ^ i + (level H κ n i).card * (1 / 2) ^ i : ℝ) := by
    refine sum_le_sum fun i hi => ?_
    have h4 : 2 ^ i ≤ (level G κ n i).card + (level H κ n i).card := by
      by_cases h5 : (level G κ n i).card ≤ 2 ^ i
      · have := hc i hi h5; omega
      · omega
    have h5 : (2 : ℝ) ^ i ≤ (level G κ n i).card + (level H κ n i).card := by exact_mod_cast h4
    rw [← add_mul]
    calc (1 : ℝ) = 2 ^ i * (1 / 2) ^ i := by rw [← mul_pow]; norm_num
      _ ≤ _ := by gcongr
  rw [sum_const, card_range, nsmul_eq_mul, mul_one, sum_add_distrib] at h3
  have : 24 / κ = 12 / κ + 12 / κ := by ring
  linarith

/-! ## The second extension fact -/

/-- **Second extension fact.** -/
theorem second_extension {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ (α : Type u) (β : Type v) [Fintype α] [Fintype β]
      (G : SimpleGraph α) (H : SimpleGraph β) (n : ℕ),
      N ≤ n → Fintype.card α = n → Fintype.card β = n →
      G.edgeFinset.card ≤ 3 * n → H.edgeFinset.card ≤ 3 * n →
      (∀ x, (G.degree x : ℝ) ≤ (1 - γ) * n) → (∀ y, (H.degree y : ℝ) ≤ (1 - γ) * n) →
      (G.edgeFinset.card : ℝ) ≤ (1 - γ) * n →
      ∀ (Y : Finset α) (F : Finset β), (Y.card : ℝ) ≤ η * n → (F.card : ℝ) ≤ (1 - γ) * n →
      ∃ f : α ≃ β, (∀ x y, G.Adj x y → ¬ H.Adj (f x) (f y)) ∧ ∀ y ∈ Y, f y ∉ F := by
  obtain ⟨κ, κ0, hκ⟩ := prescribe.{u, v} h0 h1 (ρ := γ / 4) (by positivity)
  obtain ⟨m, hm⟩ := exists_level.{u, v} κ0
  choose N hN using fun i : ℕ => hκ (2 ^ i) (Nat.one_le_two_pow)
  obtain ⟨N1, hN1⟩ := exists_nat_ge (2 ^ m / (γ / 2))
  refine ⟨min κ (γ / 4), lt_min κ0 (by positivity), max ((range m).sup N) (N1 + 1), ?_⟩
  intro α β _ _ G H n hn cα cβ eG eH dG dH eG' Y F cY cF
  have hnN := (le_max_left _ _).trans hn
  have hnN1 : N1 + 1 ≤ n := (le_max_right _ _).trans hn
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have sG : ∑ x, G.degree x ≤ 6 * n := by rw [G.sum_degrees_eq_twice_card_edges]; omega
  have sH : ∑ x, H.degree x ≤ 6 * n := by rw [H.sum_degrees_eq_twice_card_edges]; omega
  obtain ⟨i, hi, cG, cH⟩ := hm α β G H n (by omega) sG sH
  have hL : (2 : ℝ) ^ i ≤ γ / 2 * n := by
    have a1 : (2 : ℝ) ^ i ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (mem_range.mp hi).le
    have a2 : (N1 : ℝ) ≤ n := by exact_mod_cast (by omega : N1 ≤ n)
    have a3 := hN1.trans a2
    rw [div_le_iff₀ (by positivity)] at a3
    linarith
  set CG := level G κ n i with hCG
  set CH := level H κ n i with hCH
  have cY1 : (Y.card : ℝ) ≤ κ * n :=
    cY.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) n0)
  have cY2 : (Y.card : ℝ) ≤ γ / 4 * n :=
    cY.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) n0)
  set A := univ.filter fun a => a ∉ CG ∪ Y ∧ ∀ y ∈ CG ∪ Y, ¬ G.Adj a y with hA
  have cA : γ / 4 * n ≤ (A.card : ℝ) := by
    have b1 : ((univ.filter fun a => a ∉ CG ∪ Y).filter fun a => ∃ y ∈ CG ∪ Y, G.Adj a y).card ≤
        G.edgeFinset.card := card_reach_le (N := CG ∪ Y) fun y hy => by
      obtain ⟨h1, z, h2, h3⟩ := mem_filter.mp hy
      exact ⟨(mem_filter.mp h1).2, z, h2, by simpa using h3⟩
    have b2 := card_filter_add_card_filter_not (s := univ.filter fun a => a ∉ CG ∪ Y)
      fun a => ∃ y ∈ CG ∪ Y, G.Adj a y
    have b3 : (univ.filter fun a => a ∉ CG ∪ Y).filter (fun a => ¬ ∃ y ∈ CG ∪ Y, G.Adj a y) = A := by
      rw [filter_filter]; exact filter_congr fun a _ => by push Not; rfl
    have b4 := card_filter_add_card_filter_not (s := (univ : Finset α)) (· ∈ CG ∪ Y)
    have b5 : (univ.filter (· ∈ CG ∪ Y)) = CG ∪ Y := by ext; simp
    have b6 := card_union_le CG Y
    rw [b3] at b2
    rw [b5, card_univ, cα] at b4
    have b7 : n ≤ 2 ^ i + Y.card + G.edgeFinset.card + A.card := by omega
    have b8 : (n : ℝ) ≤ 2 ^ i + Y.card + G.edgeFinset.card + A.card := by exact_mod_cast b7
    linarith
  refine hN i α β G H n ((le_sup (f := N) hi).trans hnN) cα cβ sG sH dG dH CG CH cG cH ?_ ?_
    (fun _ => univ.filter (· ∉ F)) (fun _ => A) (fun _ _ => ?_) (fun _ _ => cA) ?_ Y F cY1 cF
    (fun _ _ _ b hb => (mem_filter.mp hb).2) ?_
  · intro x hx
    rw [hCG, level, mem_filter, not_and, not_lt] at hx
    push_cast
    exact hx (mem_univ _)
  · intro x hx
    rw [hCH, level, mem_filter, not_and, not_lt] at hx
    push_cast
    exact hx (mem_univ _)
  · have b1 := card_filter_add_card_filter_not (s := (univ : Finset β)) (· ∈ F)
    have b2 : (univ.filter (· ∈ F)) = F := by ext; simp
    rw [b2, card_univ, cβ] at b1
    have b3 : (F.card : ℝ) + (univ.filter (· ∉ F)).card = n := by exact_mod_cast b1
    have : 0 ≤ γ * n := by positivity
    linarith
  · intro c hc b _ d _ a ha hca
    exact absurd hca.symm ((mem_filter.mp ha).2.2 c (mem_union_left _ hc))
  · intro d _ a ha
    obtain ⟨-, a1, a2⟩ := mem_filter.mp ha
    exact ⟨fun h => a1 (mem_union_right _ h), fun y hy => a2 y (mem_union_right _ hy)⟩

end

end ZakGraphPacking
