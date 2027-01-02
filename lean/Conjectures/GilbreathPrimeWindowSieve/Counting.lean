import Conjectures.GilbreathPrimeWindowSieve.Defs

/-!
# Counting gap templates

Read the `k` gaps of a window in order. At an unmarked right endpoint there are at most
`M + 1` choices; at the right endpoint of a condition of depth `r` with target of size `≤ T`
there are at most `2^r T` choices, because the entry is a composition of `r` maps
`u ↦ |u - c|` of the last gap (corner-fold recursion).
-/

namespace GilbreathPrimeWindowSieve

open Finset
open scoped Classical

/-- Sequential counting: if at each position `t` the admissible values, given the earlier
ones, number at most `c t`, then there are at most `∏_{t<k} c t` admissible sequences. -/
theorem seq_count (M : ℕ) (P : ℕ → (ℕ → ℕ) → Prop) (c : ℕ → ℕ)
    (hloc : ∀ t g g', (∀ u, u ≤ t → g u = g' u) → P t g → P t g')
    (hc : ∀ t g, ((range (M + 1)).filter fun v => P t (Function.update g t v)).card ≤ c t) :
    ∀ k, ∃ S : Finset (ℕ → ℕ), S.card ≤ ∏ t ∈ range k, c t ∧
      ∀ g : ℕ → ℕ, (∀ u, k ≤ u → g u = 0) → (∀ t, t < k → g t ≤ M ∧ P t g) → g ∈ S := by
  intro k
  induction k with
  | zero =>
    refine ⟨{fun _ => 0}, by simp, fun g hg _ => ?_⟩
    rw [mem_singleton]; funext u; exact hg u (Nat.zero_le u)
  | succ k ih =>
    obtain ⟨S, hS, hmem⟩ := ih
    refine ⟨S.biUnion fun g => ((range (M + 1)).filter fun v => P k (Function.update g k v)).image
      fun v => Function.update g k v, ?_, ?_⟩
    · calc _ ≤ ∑ g ∈ S, (((range (M + 1)).filter fun v => P k (Function.update g k v)).image
            fun v => Function.update g k v).card := card_biUnion_le
        _ ≤ ∑ _g ∈ S, c k := sum_le_sum fun g _ => le_trans card_image_le (hc k g)
        _ = S.card * c k := by rw [sum_const, smul_eq_mul]
        _ ≤ (∏ t ∈ range k, c t) * c k := Nat.mul_le_mul_right _ hS
        _ = ∏ t ∈ range (k + 1), c t := (prod_range_succ _ _).symm
    · intro g hg hP
      set g0 := Function.update g k 0
      have hg0 : g0 ∈ S := by
        apply hmem
        · intro u hu
          by_cases h : u = k
          · subst h; simp [g0]
          · simp only [g0, Function.update_of_ne h]; exact hg u (by omega)
        · intro t ht
          have hagree : ∀ u, u ≤ t → g u = g0 u := by
            intro u hu; simp only [g0, Function.update_of_ne (show u ≠ k by omega)]
          obtain ⟨h1, h2⟩ := hP t (by omega)
          exact ⟨by rw [← hagree t le_rfl]; exact h1, hloc t g g0 hagree h2⟩
      rw [mem_biUnion]
      have hupd : Function.update g0 k (g k) = g := by simp [g0]
      refine ⟨g0, hg0, mem_image.2 ⟨g k, ?_, hupd⟩⟩
      obtain ⟨h1, h2⟩ := hP k (by omega)
      rw [mem_filter, mem_range, hupd]
      exact ⟨by omega, h2⟩

/-- Integer values of a natural template. -/
def toZ (g : ℕ → ℕ) : ℕ → ℤ := fun t => (g t : ℤ)

/-- Fold bound: with the gaps before `t` fixed, at most `2^r |T|` values of the gap at `t`
put the depth-`r` entry with right endpoint `t` into `T`. -/
theorem preimage_card (M : ℕ) (g : ℕ → ℕ) (t : ℕ) :
    ∀ r, r ≤ t → ∀ T : Finset ℤ,
      ((range (M + 1)).filter fun v =>
        absDiff (toZ (Function.update g t v)) r (t - r) ∈ T).card ≤ 2 ^ r * T.card := by
  intro r
  induction r with
  | zero =>
    intro _ T
    simp only [pow_zero, one_mul, Nat.sub_zero, absDiff, toZ, Function.update_self]
    apply card_le_card_of_injOn (fun v : ℕ => (v : ℤ))
    · intro v hv; exact (mem_filter.1 hv).2
    · intro a _ b _ h; exact Nat.cast_injective h
  | succ r ih =>
    intro hr T
    set c := absDiff (toZ g) r (t - (r + 1))
    set T' := T.image (fun y => c + y) ∪ T.image (fun y => c - y)
    have hstep : ∀ v, absDiff (toZ (Function.update g t v)) (r + 1) (t - (r + 1)) =
        |absDiff (toZ (Function.update g t v)) r (t - r) - c| := by
      intro v
      have e : t - (r + 1) + 1 = t - r := by omega
      simp only [absDiff, e]
      congr 2
      apply absDiff_congr
      intro u _ hu2
      simp only [toZ, Function.update_of_ne (show u ≠ t by omega)]
    have hT' : T'.card ≤ 2 * T.card := by
      have h1 := card_image_le (s := T) (f := fun y => c + y)
      have h2 := card_image_le (s := T) (f := fun y => c - y)
      have h3 := card_union_le (T.image (fun y => c + y)) (T.image (fun y => c - y))
      have : T'.card = (T.image (fun y => c + y) ∪ T.image (fun y => c - y)).card := rfl
      omega
    calc _ ≤ ((range (M + 1)).filter fun v =>
            absDiff (toZ (Function.update g t v)) r (t - r) ∈ T').card := by
          apply card_le_card
          intro v hv
          rw [mem_filter] at hv ⊢
          refine ⟨hv.1, ?_⟩
          have hv2 := hv.2
          rw [hstep] at hv2
          set x := absDiff (toZ (Function.update g t v)) r (t - r)
          rcases abs_cases (x - c) with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h] at hv2
            exact mem_union_left _ (mem_image.2 ⟨x - c, hv2, by ring⟩)
          · rw [h] at hv2
            exact mem_union_right _ (mem_image.2 ⟨-(x - c), hv2, by ring⟩)
      _ ≤ 2 ^ r * T'.card := ih (by omega) T'
      _ ≤ 2 ^ r * (2 * T.card) := Nat.mul_le_mul_left _ hT'
      _ = 2 ^ (r + 1) * T.card := by ring

/-- A condition only depends on the window up to its right endpoint. -/
theorem Cond.holds_congr {k : ℕ} (c : Cond k) {f f' : ℕ → ℤ}
    (h : ∀ u, u ≤ c.endpoint → f u = f' u) (hc : c.holds f) : c.holds f' := by
  unfold Cond.holds at hc ⊢
  have e1 : absDiff f c.depth (c.endpoint - c.depth) =
      absDiff f' c.depth (c.endpoint - c.depth) :=
    absDiff_congr _ _ fun t _ h2 => h t (by have := c.depth_le; omega)
  have e2 : (List.ofFn fun u : Fin c.endpoint => f u) =
      List.ofFn fun u : Fin c.endpoint => f' u := by
    congr 1; funext u; exact h u (le_of_lt u.2)
  rw [← e1, ← e2]; exact hc

/-- **Template count.** The gap templates `g` (zero from position `k` on, entries `≤ M`)
satisfying conditions with distinct right endpoints number at most
`(M+1)^{k-s} ∏_j 2^{r_j} T_j`. -/
theorem template_count {k s : ℕ} (cs : Fin s → Cond k)
    (hinj : Function.Injective fun j => (cs j).endpoint)
    (T : Fin s → ℕ) (hT : ∀ j l, ((cs j).target l).card ≤ T j) (M : ℕ) :
    ∃ S : Finset (ℕ → ℕ), S.card ≤ (M + 1) ^ (k - s) * ∏ j, (2 ^ (cs j).depth * T j) ∧
      ∀ g : ℕ → ℕ, (∀ u, k ≤ u → g u = 0) → (∀ t, t < k → g t ≤ M) →
        (∀ j, (cs j).holds (toZ g)) → g ∈ S := by
  let P : ℕ → (ℕ → ℕ) → Prop := fun t g => ∀ j, (cs j).endpoint = t → (cs j).holds (toZ g)
  let c : ℕ → ℕ := fun t =>
    if h : ∃ j, (cs j).endpoint = t then 2 ^ (cs h.choose).depth * T h.choose else M + 1
  have hloc : ∀ t g g', (∀ u, u ≤ t → g u = g' u) → P t g → P t g' := by
    intro t g g' h hP j hj
    exact (cs j).holds_congr (fun u hu => by simp only [toZ]; rw [h u (by omega)]) (hP j hj)
  have hc : ∀ t g, ((range (M + 1)).filter fun v => P t (Function.update g t v)).card ≤ c t := by
    intro t g
    by_cases h : ∃ j, (cs j).endpoint = t
    · simp only [c, h, dite_true]
      set j := h.choose
      have hj : (cs j).endpoint = t := h.choose_spec
      set Tset := (cs j).target (List.ofFn fun u : Fin (cs j).endpoint => toZ g u)
      have hdep : (cs j).depth ≤ t := hj ▸ (cs j).depth_le
      calc _ ≤ ((range (M + 1)).filter fun v =>
              absDiff (toZ (Function.update g t v)) (cs j).depth (t - (cs j).depth) ∈ Tset).card := by
            apply card_le_card
            intro v hv
            rw [mem_filter] at hv ⊢
            refine ⟨hv.1, ?_⟩
            have h2 := hv.2 j hj
            unfold Cond.holds at h2
            have e2 : (List.ofFn fun u : Fin (cs j).endpoint => toZ (Function.update g t v) u) =
                List.ofFn fun u : Fin (cs j).endpoint => toZ g u := by
              congr 1; funext u
              simp only [toZ, Function.update_of_ne (show (u : ℕ) ≠ t by have := u.2; omega)]
            have e3 : (cs j).endpoint - (cs j).depth = t - (cs j).depth := by rw [hj]
            rw [e2, e3] at h2
            exact h2
        _ ≤ 2 ^ (cs j).depth * Tset.card := preimage_card M g t _ hdep Tset
        _ ≤ 2 ^ (cs j).depth * T j := Nat.mul_le_mul_left _ (hT j _)
    · simp only [c, h, dite_false]
      calc _ ≤ (range (M + 1)).card := card_le_card (filter_subset _ _)
        _ = M + 1 := card_range _
  obtain ⟨S, hS, hmem⟩ := seq_count M P c hloc (fun t g => by convert hc t g) k
  refine ⟨S, le_trans hS (le_of_eq ?_), fun g hg hM hcs => hmem g hg fun t ht =>
    ⟨hM t ht, fun j _ => hcs j⟩⟩
  -- evaluate the product
  set E := (univ : Finset (Fin s)).image fun j => (cs j).endpoint
  have hE : E ⊆ range k := by
    intro t ht
    obtain ⟨j, _, rfl⟩ := mem_image.1 ht
    exact mem_range.2 (cs j).endpoint_lt
  have hEcard : E.card = s := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  rw [← prod_filter_mul_prod_filter_not (range k) (fun t => t ∈ E)]
  have hf1 : (range k).filter (fun t => t ∈ E) = E := by
    ext t; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hE h, h⟩⟩
  have hcard2 : ((range k).filter (fun t => t ∉ E)).card = k - s := by
    have := card_filter_add_card_filter_not (s := range k) (fun t => t ∈ E)
    rw [hf1, hEcard, card_range] at this
    omega
  have hp2 : ∏ t ∈ (range k).filter (fun t => t ∉ E), c t = (M + 1) ^ (k - s) := by
    rw [← hcard2, ← prod_const]
    apply prod_congr rfl
    intro t ht
    have htE := (mem_filter.1 ht).2
    have h : ¬ ∃ j, (cs j).endpoint = t := by
      rintro ⟨j, hj⟩; exact htE (mem_image.2 ⟨j, mem_univ _, hj⟩)
    simp only [c, h, dite_false]
  have hp1 : ∏ t ∈ E, c t = ∏ j, (2 ^ (cs j).depth * T j) := by
    rw [prod_image (fun a _ b _ h => hinj h)]
    apply prod_congr rfl
    intro j _
    have h : ∃ j', (cs j').endpoint = (cs j).endpoint := ⟨j, rfl⟩
    have hch : h.choose = j := hinj h.choose_spec
    simp only [c, h, dite_true, hch]
  rw [hf1, hp1, hp2, mul_comm]

end GilbreathPrimeWindowSieve
