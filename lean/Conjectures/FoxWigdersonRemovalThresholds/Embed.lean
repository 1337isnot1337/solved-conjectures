import Conjectures.FoxWigdersonRemovalThresholds.Cluster

/-!
# Counting blow-ups and embedding a graph

If a positive proportion of the `w`-tuples of vertices of a large graph have a property `B`, then a
positive proportion of all maps from a finite set to the vertex set is injective, avoids a given
bounded set, and restricts to tuples with property `B`.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph PolynomialRemovalThresholdsDense

local notation "‖" s "‖" => ((Finset.card s : ℕ) : ℝ)

/-! ## Tuples of adjacent vertices in regular pairs -/

open Classical in
theorem count_tuples (m : ℕ) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) : ∀ {ρ : ℝ}, 0 < ρ →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
      (Q A : Fin m → Finset V) (Γ : Fin m → Fin m → Prop) (ε : ℝ), ε ≤ ε₀ →
      (∀ a b, a < b → Γ a b → LowerReg G ε d (Q a) (Q b)) → (∀ a, A a ⊆ Q a) →
      (∀ a, ρ * ‖Q a‖ ≤ ‖A a‖) →
      c * ∏ a, ‖Q a‖ ≤ ‖univ.filter fun s : Fin m → V =>
        (∀ a, s a ∈ A a) ∧ ∀ a b, a < b → Γ a b → G.Adj (s a) (s b)‖ := by
  induction m with
  | zero =>
    intro ρ _
    refine ⟨1, one_pos, 1, one_pos, fun V _ G Q A Γ ε _ _ _ _ => ?_⟩
    simp
  | succ m ih =>
    intro ρ hρ
    obtain ⟨ε₁, hε₁, c₁, hc₁, ih⟩ := ih (mul_pos hd hρ)
    refine ⟨min ε₁ (min ρ (ρ / (2 * (m + 1)))), by positivity, ρ / 2 * c₁, by positivity,
      fun V _ G Q A Γ ε hε hR hA hρA => ?_⟩
    have e1 := hε.trans (min_le_left _ _)
    have e2 := (hε.trans (min_le_right _ _)).trans (min_le_left _ _)
    have e3 := (hε.trans (min_le_right _ _)).trans (min_le_right _ _)
    let bad : Fin m → Finset V := fun b => if Γ 0 b.succ then
      (Q 0).filter fun a => ‖(A b.succ).filter fun v => G.Adj a v‖ < d * ‖A b.succ‖ else ∅
    have hbad : ∀ b, ‖bad b‖ ≤ ρ / (2 * (m + 1)) * ‖Q 0‖ := by
      intro b
      simp only [bad]
      split_ifs with h
      · refine (hR 0 b.succ (Fin.succ_pos b) h (A b.succ) (hA _) ?_).trans (by gcongr)
        exact le_trans (by gcongr) (hρA b.succ)
      · simp only [card_empty, Nat.cast_zero]; positivity
    let good := A 0 \ univ.biUnion bad
    have hgood : ρ / 2 * ‖Q 0‖ ≤ ‖good‖ := by
      have h1 : ‖univ.biUnion bad‖ ≤ ρ / 2 * ‖Q 0‖ := by
        have h2 : ‖univ.biUnion bad‖ ≤ ∑ b, ‖bad b‖ := by exact_mod_cast card_biUnion_le
        refine h2.trans ((sum_le_card_nsmul _ _ _ fun b _ => hbad b).trans ?_)
        rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h3 : (m : ℝ) * (ρ / (2 * (m + 1))) ≤ ρ / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        rw [← mul_assoc]
        gcongr
      have h2 : ‖A 0‖ ≤ ‖good‖ + ‖univ.biUnion bad‖ := by
        exact_mod_cast (card_le_card_sdiff_add_card)
      have h3 := hρA 0
      linarith
    let F : V → Finset (Fin m → V) := fun x => univ.filter fun s : Fin m → V =>
      (∀ a, s a ∈ (if Γ 0 a.succ then (A a.succ).filter fun v => G.Adj x v else A a.succ)) ∧
        ∀ a b, a < b → Γ a.succ b.succ → G.Adj (s a) (s b)
    have hF : ∀ x ∈ good, c₁ * ∏ a : Fin m, ‖Q a.succ‖ ≤ ‖F x‖ := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      refine ih V G (fun a => Q a.succ) _ (fun a b => Γ a.succ b.succ) ε e1
        (fun a b hab h => hR _ _ (Fin.succ_lt_succ_iff.2 hab) h) (fun a => ?_) (fun a => ?_)
      · split_ifs
        · exact (filter_subset _ _).trans (hA _)
        · exact hA _
      · split_ifs with h
        · have h3 : x ∉ bad a := fun h => hx2 (mem_biUnion.2 ⟨a, mem_univ _, h⟩)
          simp only [bad, h, ite_true, mem_filter, not_and, not_lt] at h3
          refine le_trans ?_ (h3 (hA 0 hx1))
          rw [mul_assoc]
          gcongr
          exact hρA _
        · refine le_trans ?_ (hρA a.succ)
          have : d * ρ ≤ 1 * ρ := by gcongr
          rw [one_mul] at this
          gcongr
    have hsum : ∑ x ∈ good, ‖F x‖ ≤ ‖univ.filter fun s : Fin (m + 1) → V =>
        (∀ a, s a ∈ A a) ∧ ∀ a b, a < b → Γ a b → G.Adj (s a) (s b)‖ := by
      have : (good.sigma F).card ≤ (univ.filter fun s : Fin (m + 1) → V =>
        (∀ a, s a ∈ A a) ∧ ∀ a b, a < b → Γ a b → G.Adj (s a) (s b)).card := by
        refine card_le_card_of_injOn (fun p => Fin.cons p.1 p.2) (fun p hp => ?_)
          fun p _ q _ h => ?_
        · obtain ⟨h1, h2⟩ := mem_sigma.1 hp
          obtain ⟨h3, h4⟩ := (mem_filter.1 h2).2
          refine mem_filter.2 ⟨mem_univ _, fun a => ?_, fun a b => ?_⟩
          · refine Fin.cases ?_ (fun a => ?_) a
            · exact (mem_sdiff.1 h1).1
            · have := h3 a
              split_ifs at this
              · exact (mem_filter.1 this).1
              · exact this
          · refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
            · exact fun h => absurd h (lt_irrefl _)
            · intro _ h
              have := h3 b
              rw [ite_eq_left h] at this
              exact (mem_filter.1 this).2
            · exact fun h => absurd h (Fin.not_lt_zero _)
            · exact fun hab h => h4 a b (Fin.succ_lt_succ_iff.1 hab) h
        · obtain ⟨h1, h2⟩ := Fin.cons_injective2 h
          exact Sigma.ext h1 (heq_of_eq h2)
      rw [card_sigma] at this
      exact_mod_cast this
    refine le_trans ?_ hsum
    refine le_trans ?_ (card_nsmul_le_sum _ _ _ hF)
    rw [nsmul_eq_mul, Fin.prod_univ_succ (fun a => ‖Q a‖)]
    have : (0 : ℝ) ≤ ∏ a : Fin m, ‖Q a.succ‖ := prod_nonneg fun _ _ => Nat.cast_nonneg _
    calc _ = ρ / 2 * ‖Q 0‖ * (c₁ * ∏ a : Fin m, ‖Q a.succ‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hgood (mul_nonneg hc₁.le this)

/-! ## Blow-ups -/

section Blowup

variable {W V : Type*} [Fintype W] [Fintype V]

open Classical in
/-- A positive proportion of `w`-tuples gives a positive proportion of blow-ups. -/
theorem blowup_count [Nonempty V] {w : ℕ} (f : W → Fin w) (B : (Fin w → V) → Prop) {β : ℝ}
    (hβ : 0 ≤ β) (h : β * (Fintype.card V : ℝ) ^ w ≤ ‖univ.filter B‖) :
    β ^ (Fintype.card W ^ w) * (Fintype.card V : ℝ) ^ Fintype.card W ≤
      ‖univ.filter fun ψ : W → V => ∀ u v, (f u = f v → u = v) →
        ∃ s, B s ∧ s (f u) = ψ u ∧ s (f v) = ψ v‖ := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h2 := box_count (C := W) w B β hβ h
  let P : (W → V) → Prop := fun ψ => ∀ u v, (f u = f v → u = v) →
    ∃ s, B s ∧ s (f u) = ψ u ∧ s (f v) = ψ v
  let j : W → Fin w × W := fun u => (f u, u)
  have hj : Function.Injective j := fun u v h => congrArg Prod.snd h
  have h3 : (univ.filter fun y : Fin w → W → V => ∀ σ : Fin w → W, B fun i => y i (σ i)).card ≤
      (univ.filter fun y : Fin w × W → V => P (y ∘ j)).card := by
    refine card_le_card_of_injOn (fun y x => y x.1 x.2) (fun y hy => ?_) (fun y _ y' _ he => ?_)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
      intro u v huv
      refine ⟨_, hy fun x => if x = f u then u else v, by simp [j], ?_⟩
      by_cases hfv : f v = f u
      · have := huv hfv.symm
        subst this
        simp [j]
      · simp [j, hfv]
    · funext a b
      exact congrFun he (a, b)
  have h4 := card_filter_comp (V := V) j hj P
  rw [Fintype.card_prod, Fintype.card_fin] at h4
  have hle : Fintype.card W ≤ w * Fintype.card W := by
    rcases isEmpty_or_nonempty W with hW | ⟨⟨u⟩⟩
    · simp
    · exact Nat.le_mul_of_pos_left _ ((Nat.zero_le _).trans_lt (f u).2)
  refine le_of_mul_le_mul_right ?_ (pow_pos hn (w * Fintype.card W - Fintype.card W))
  calc _ = β ^ (Fintype.card W ^ w) * (((Fintype.card V : ℝ) ^ Fintype.card W) ^ w) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hle, ← pow_mul, mul_comm w]
    _ ≤ _ := h2
    _ ≤ ‖univ.filter fun y : Fin w × W → V => P (y ∘ j)‖ := by exact_mod_cast h3
    _ = _ := by rw [h4]; push_cast; rfl

/-- Maps that agree in two points are rare. -/
theorem card_filter_eq_mul_le [DecidableEq W] [DecidableEq V] {u v : W} (huv : u ≠ v) :
    (univ.filter fun ψ : W → V => ψ u = ψ v).card * Fintype.card V ≤
      Fintype.card V ^ Fintype.card W := by
  classical
  rw [← Fintype.card_fun, ← card_univ (α := W → V), ← card_univ (α := V), ← card_product]
  refine card_le_card_of_injOn (fun p => Function.update p.1 v p.2) (fun _ _ => mem_univ _) ?_
  rintro ⟨ψ, x⟩ hψ ⟨ψ', x'⟩ hψ' h
  have h1 : ψ u = ψ v := (mem_filter.1 (mem_product.1 hψ).1).2
  have h2 : ψ' u = ψ' v := (mem_filter.1 (mem_product.1 hψ').1).2
  have h3 : ∀ y, y ≠ v → ψ y = ψ' y := fun y hy => by
    simpa [Function.update_of_ne hy] using congrFun h y
  refine Prod.ext (funext fun y => ?_) (by simpa using congrFun h v)
  by_cases hy : y = v
  · change ψ y = ψ' y
    rw [hy, ← h1, ← h2]
    exact h3 u huv
  · exact h3 y hy

/-- Maps that send a point to a given point are rare. -/
theorem card_filter_apply_eq_mul_le [DecidableEq W] [DecidableEq V] (u : W) (a : V) :
    (univ.filter fun ψ : W → V => ψ u = a).card * Fintype.card V ≤
      Fintype.card V ^ Fintype.card W := by
  classical
  rw [← Fintype.card_fun, ← card_univ (α := W → V), ← card_univ (α := V), ← card_product]
  refine card_le_card_of_injOn (fun p => Function.update p.1 u p.2) (fun _ _ => mem_univ _) ?_
  rintro ⟨ψ, x⟩ hψ ⟨ψ', x'⟩ hψ' h
  have h1 : ψ u = a := (mem_filter.1 (mem_product.1 hψ).1).2
  have h2 : ψ' u = a := (mem_filter.1 (mem_product.1 hψ').1).2
  refine Prod.ext (funext fun y => ?_) (by simpa using congrFun h u)
  by_cases hy : y = u
  · change ψ y = ψ' y
    rw [hy, h1, h2]
  · simpa [Function.update_of_ne hy] using congrFun h y

open Classical in
theorem card_bad_mul_le (A : Finset V) :
    (univ.filter fun ψ : W → V => ¬ (Function.Injective ψ ∧ ∀ u, ψ u ∉ A)).card * Fintype.card V ≤
      (Fintype.card W ^ 2 + Fintype.card W * A.card) * Fintype.card V ^ Fintype.card W := by
  have h1 : (univ.filter fun ψ : W → V => ¬ (Function.Injective ψ ∧ ∀ u, ψ u ∉ A)) ⊆
      ((univ.filter fun p : W × W => p.1 ≠ p.2).biUnion fun p =>
        univ.filter fun ψ : W → V => ψ p.1 = ψ p.2) ∪
      ((univ ×ˢ A).biUnion fun p : W × V => univ.filter fun ψ : W → V => ψ p.1 = p.2) := by
    intro ψ hψ
    have hψ := (mem_filter.1 hψ).2
    rw [not_and_or] at hψ
    rcases hψ with h | h
    · unfold Function.Injective at h
      push Not at h
      obtain ⟨u, v, h1, h2⟩ := h
      exact mem_union_left _ (mem_biUnion.2 ⟨(u, v), by simpa using h2, by simpa using h1⟩)
    · push Not at h
      obtain ⟨u, h⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨(u, ψ u), by simpa using h, by simp⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  refine (Nat.mul_le_mul_right _ h2).trans ?_
  rw [add_mul, add_mul]
  refine add_le_add ?_ ?_
  · refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul]
    refine (sum_le_card_nsmul _ _ _ fun p hp =>
      card_filter_eq_mul_le (mem_filter.1 hp).2).trans ?_
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
    rw [card_univ, Fintype.card_prod, sq]
  · refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul]
    refine (sum_le_card_nsmul _ _ _ fun p _ => card_filter_apply_eq_mul_le p.1 p.2).trans ?_
    rw [smul_eq_mul, card_product, card_univ]

open Classical in
/-- A positive proportion of `w`-tuples gives a positive proportion of injective blow-ups that avoid
a small set. -/
theorem blowup_count_injective [Nonempty V] {w : ℕ} (f : W → Fin w) (B : (Fin w → V) → Prop)
    {β : ℝ} (hβ : 0 ≤ β) (h : β * (Fintype.card V : ℝ) ^ w ≤ ‖univ.filter B‖) (A : Finset V)
    (hA : 2 * ((Fintype.card W : ℝ) ^ 2 + Fintype.card W * ‖A‖) ≤
      β ^ (Fintype.card W ^ w) * Fintype.card V) :
    β ^ (Fintype.card W ^ w) / 2 * (Fintype.card V : ℝ) ^ Fintype.card W ≤
      ‖univ.filter fun ψ : W → V => (Function.Injective ψ ∧ ∀ u, ψ u ∉ A) ∧
        ∀ u v, (f u = f v → u = v) → ∃ s, B s ∧ s (f u) = ψ u ∧ s (f v) = ψ v‖ := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  set β' := β ^ (Fintype.card W ^ w)
  have h1 := blowup_count f B hβ h
  have h2 : ‖univ.filter fun ψ : W → V => ¬ (Function.Injective ψ ∧ ∀ u, ψ u ∉ A)‖ * n ≤
      ((Fintype.card W : ℝ) ^ 2 + Fintype.card W * ‖A‖) * n ^ Fintype.card W := by
    rw [hndef]
    exact_mod_cast card_bad_mul_le (W := W) A
  let P : (W → V) → Prop := fun ψ => ∀ u v, (f u = f v → u = v) →
    ∃ s, B s ∧ s (f u) = ψ u ∧ s (f v) = ψ v
  let I : (W → V) → Prop := fun ψ => Function.Injective ψ ∧ ∀ u, ψ u ∉ A
  have h3 : ‖univ.filter P‖ ≤ ‖univ.filter fun ψ => I ψ ∧ P ψ‖ + ‖univ.filter fun ψ => ¬ I ψ‖ := by
    have : univ.filter P ⊆ (univ.filter fun ψ => I ψ ∧ P ψ) ∪ univ.filter fun ψ => ¬ I ψ := by
      intro ψ hψ
      by_cases h : I ψ
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h, (mem_filter.1 hψ).2⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  have h4 : ‖univ.filter fun ψ => ¬ I ψ‖ ≤ β' / 2 * n ^ Fintype.card W := by
    refine le_of_mul_le_mul_right (h2.trans ?_) hn
    calc _ ≤ β' * n / 2 * n ^ Fintype.card W := by gcongr; linarith
      _ = _ := by ring
  linarith

open Classical in
theorem exists_blowup [Nonempty V] {w : ℕ} (f : W → Fin w) (B : (Fin w → V) → Prop)
    {β : ℝ} (hβ : 0 < β) (h : β * (Fintype.card V : ℝ) ^ w ≤ ‖univ.filter B‖) (A : Finset V)
    (hA : 2 * ((Fintype.card W : ℝ) ^ 2 + Fintype.card W * ‖A‖) ≤
      β ^ (Fintype.card W ^ w) * Fintype.card V) :
    ∃ ψ : W → V, Function.Injective ψ ∧ (∀ u, ψ u ∉ A) ∧
      ∀ u v, (f u = f v → u = v) → ∃ s, B s ∧ s (f u) = ψ u ∧ s (f v) = ψ v := by
  have hc : (0 : ℝ) < β ^ (Fintype.card W ^ w) / 2 *
      (Fintype.card V : ℝ) ^ Fintype.card W := by positivity
  obtain ⟨ψ, hψ⟩ := card_pos.1 (Nat.cast_pos.1
    (hc.trans_le (blowup_count_injective f B hβ.le h A hA)))
  obtain ⟨-, ⟨h1, h2⟩, h3⟩ := mem_filter.1 hψ
  exact ⟨ψ, h1, h2, h3⟩

/-- Gluing a map on `S` and an injective map on the complement of `S`. -/
theorem isContained_of_glue {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V} {S : Set W}
    {φ : W → V} {ψ : {u : W // u ∉ S} → V} (hφ : Set.InjOn φ S) (g1 : Function.Injective ψ)
    (g2 : ∀ u v, ψ u ≠ φ v) (h1 : ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → G.Adj (φ u) (φ v))
    (h2 : ∀ u ∈ S, ∀ v (hv : v ∉ S), H.Adj u v → G.Adj (φ u) (ψ ⟨v, hv⟩))
    (h3 : ∀ u v : {u : W // u ∉ S}, H.Adj u v → G.Adj (ψ u) (ψ v)) : H ⊑ G := by
  classical
  let χ : W → V := fun u => if hu : u ∈ S then φ u else ψ ⟨u, hu⟩
  have x1 : ∀ u, u ∈ S → χ u = φ u := fun u hu => dite_eq_left hu
  have x2 : ∀ u (hu : u ∉ S), χ u = ψ ⟨u, hu⟩ := fun u hu => dite_eq_right hu
  have mixed : ∀ u ∈ S, ∀ v ∉ S, H.Adj u v → G.Adj (χ u) (χ v) := by
    intro u hu v hv huv
    rw [x1 u hu, x2 v hv]
    exact h2 u hu v hv huv
  refine ⟨⟨⟨χ, fun {u v} huv => ?_⟩, fun u v huv => ?_⟩⟩
  · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · rw [x1 u hu, x1 v hv]; exact h1 u hu v hv huv
    · exact mixed u hu v hv huv
    · exact (mixed v hv u hu huv.symm).symm
    · rw [x2 u hu, x2 v hv]
      exact h3 ⟨u, hu⟩ ⟨v, hv⟩ huv
  · change χ u = χ v at huv
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · rw [x1 u hu, x1 v hv] at huv; exact hφ hu hv huv
    · rw [x1 u hu, x2 v hv] at huv
      exact absurd huv.symm (g2 ⟨v, hv⟩ u)
    · rw [x2 u hu, x1 v hv] at huv
      exact absurd huv (g2 ⟨u, hu⟩ v)
    · rw [x2 u hu, x2 v hv] at huv
      exact congrArg Subtype.val (g1 huv)

/-- Embedding a graph: the vertices in `S` have fixed images, and the others are blown up from a
positive proportion of `w`-tuples. -/
theorem exists_embedding (h w : ℕ) {β : ℝ} (hβ : 0 < β) : ∃ n₀ : ℕ, ∀ (W V : Type) [Fintype W]
    [Fintype V] (H : SimpleGraph W) (G : SimpleGraph V) (S : Set W) (φ : W → V) (f : W → Fin w)
    (B : (Fin w → V) → Prop), Fintype.card W = h → n₀ ≤ Fintype.card V → 0 < Fintype.card V →
    Set.InjOn φ S → (∀ u ∈ S, ∀ v ∈ S, H.Adj u v → G.Adj (φ u) (φ v)) →
    (∀ s, B s → ∀ u ∈ S, ∀ v ∉ S, H.Adj u v → G.Adj (φ u) (s (f v))) →
    (∀ u ∉ S, ∀ v ∉ S, H.Adj u v → f u ≠ f v) →
    (∀ s, B s → ∀ u ∉ S, ∀ v ∉ S, H.Adj u v → G.Adj (s (f u)) (s (f v))) →
    (∃ C : Finset (Fin w → V), (∀ s ∈ C, B s) ∧ β * (Fintype.card V : ℝ) ^ w ≤ ‖C‖) →
    H ⊑ G := by
  classical
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * ((h : ℝ) ^ 2 + h * h) / (min β 1) ^ (h ^ w))
  have hm : 0 < min β 1 := lt_min hβ one_pos
  rw [div_lt_iff₀ (by positivity)] at hn₀
  refine ⟨n₀, fun W V _ _ H G S φ f B hW hn hn' hφ h1 h2 h3 h4 ⟨C, hC, hCβ⟩ => ?_⟩
  have : Nonempty V := Fintype.card_pos_iff.1 hn'
  let W' := {u : W // u ∉ S}
  have hW' : Fintype.card W' ≤ h := by
    rw [← hW]
    exact Fintype.card_subtype_le _
  have hB : min β 1 * (Fintype.card V : ℝ) ^ w ≤ ‖univ.filter B‖ := by
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hCβ.trans ?_)
    have : C ⊆ univ.filter B := fun s hs => mem_filter.2 ⟨mem_univ _, hC s hs⟩
    exact_mod_cast card_le_card this
  have hA : ‖univ.image φ‖ ≤ h := by
    have := card_image_le (s := (univ : Finset W)) (f := φ)
    rw [card_univ, hW] at this
    exact_mod_cast this
  have hp : (min β 1) ^ (h ^ w) ≤ (min β 1) ^ (Fintype.card W' ^ w) :=
    pow_le_pow_of_le_one hm.le (min_le_right _ _) (Nat.pow_le_pow_left hW' w)
  obtain ⟨ψ, g1, g2, g3⟩ := exists_blowup (fun u : W' => f u) B hm (by convert hB)  (univ.image φ) (by
    have e1 : (n₀ : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    have e2 : (Fintype.card W' : ℝ) ≤ h := by exact_mod_cast hW'
    calc _ ≤ 2 * ((h : ℝ) ^ 2 + h * h) := by gcongr
      _ ≤ n₀ * (min β 1) ^ (h ^ w) := hn₀.le
      _ ≤ Fintype.card V * (min β 1) ^ (Fintype.card W' ^ w) := by gcongr
      _ = _ := mul_comm _ _)
  refine isContained_of_glue hφ g1 (fun u v he => g2 u (mem_image.2 ⟨v, mem_univ _, he.symm⟩)) h1
    (fun u hu v hv huv => ?_) fun u v huv => ?_
  · obtain ⟨s, hs, hs1, -⟩ := g3 ⟨v, hv⟩ ⟨v, hv⟩ fun _ => rfl
    rw [← hs1]
    exact h2 s hs u hu v hv huv
  · obtain ⟨s, hs, hs1, hs2⟩ := g3 u v fun h => absurd h (h3 u u.2 v v.2 huv)
    rw [← hs1, ← hs2]
    exact h4 s hs u u.2 v v.2 huv

end Blowup

end FoxWigdersonRemovalThresholds
