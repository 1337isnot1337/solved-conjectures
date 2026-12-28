import Conjectures.LaneMorrisonIsolated.Extension

/-!
# The deletion claim and the extension theorem
-/

namespace LaneMorrisonIsolated

open Finset Function SimpleGraph Filter Real

universe u v w

/-- **Deleting vertices and colours.**  From a host which forces `K_k` one may delete a set `U` of
at most `a k ^ 3 / log k` vertices and then a subgraph `B` of maximum degree at most
`a k ^ 3 / log k`, and an ordinary `K_s` remains. -/
theorem exists_clique_after_deletion {s : ℕ} (hs : 2 ≤ s) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ k : ℕ in atTop, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      Forces G (⊤ : SimpleGraph (Fin k)) → ∀ (U : Set V) (B : SimpleGraph V),
      (U.ncard : ℝ) ≤ a * k ^ 3 / log k → B ≤ G → (∀ x ∈ U, ∀ y, ¬ B.Adj x y) →
      (∀ x, ((B.neighborSet x).ncard : ℝ) ≤ a * k ^ 3 / log k) →
      ∃ Y : Finset V, (∀ y ∈ Y, y ∉ U) ∧ #Y = s ∧ (G \ B).IsClique Y := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  have hr : 1 ≤ r := by omega
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr3 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ hr'
  obtain ⟨a, ha, hcol⟩ := exists_coloring.{u} (η := 1 / (16 * r ^ 3)) (by positivity) (by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
  refine ⟨a, ha, ?_⟩
  filter_upwards [hcol, eventually_ge_atTop (4 * r ^ 2)] with k hcol hk V _ G hG U B hU hBG hBU hB
  classical
  have := Fintype.ofFinite V
  by_contra hno
  push Not at hno
  let GU : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ a ∈ U ∧ b ∈ U
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  obtain ⟨c₁, hc₁, h₁⟩ := hcol V GU fun x => by
    refine le_trans ?_ hU
    have h : GU.neighborSet x ⊆ U := fun y hy => hy.2.2
    exact_mod_cast Set.ncard_le_ncard h (Set.toFinite _)
  obtain ⟨c₂, hc₂, h₂⟩ := hcol V B hB
  let c : Sym2 V → ℕ ⊕ ℕ ⊕ Sym2 V := fun e =>
    if ∀ v ∈ e, v ∈ U then Sum.inl (c₁ e) else
      if e ∈ B.edgeSet then Sum.inr (Sum.inl (c₂ e)) else Sum.inr (Sum.inr e)
  have hc : IsProper G c := by
    intro u v w huv huw hvw h
    have hne : s(u, v) ≠ s(u, w) := fun h => hvw (Sym2.congr_right.1 h)
    simp only [c, Sym2.forall_mem_pair, mem_edgeSet] at h
    by_cases h1 : u ∈ U ∧ v ∈ U <;> by_cases h2 : u ∈ U ∧ w ∈ U
    · rw [ite_eq_left h1, ite_eq_left h2] at h
      exact hc₁ u v w ⟨huv, h1⟩ ⟨huw, h2⟩ hvw (Sum.inl_injective h)
    · rw [ite_eq_left h1, ite_eq_right h2] at h
      split_ifs at h
    · rw [ite_eq_right h1, ite_eq_left h2] at h
      split_ifs at h
    rw [ite_eq_right h1, ite_eq_right h2] at h
    by_cases h3 : B.Adj u v <;> by_cases h4 : B.Adj u w
    · rw [ite_eq_left h3, ite_eq_left h4] at h
      exact hc₂ u v w h3 h4 hvw (Sum.inl_injective (Sum.inr_injective h))
    · rw [ite_eq_left h3, ite_eq_right h4] at h
      simp at h
    · rw [ite_eq_right h3, ite_eq_left h4] at h
      simp at h
    · rw [ite_eq_right h3, ite_eq_right h4] at h
      exact hne (Sum.inr_injective (Sum.inr_injective h))
  obtain ⟨φ, hφ⟩ := hG.exists_copy c hc
  rw [isRainbowCopy_top] at hφ
  obtain ⟨hinj, hadj, hrb⟩ := hφ
  -- a large part of the clique without a large independent set gives a contradiction
  have main : ∀ (B₀ : SimpleGraph V) (c₀ : Sym2 V → ℕ) (tag : ℕ → ℕ ⊕ ℕ ⊕ Sym2 V),
      (∀ X : Set V, X.ncard ≤ k → (B₀.induce X).Connected →
        1 / (16 * (r : ℝ) ^ 3) * k ^ 2 ≤ {e ∈ B₀.edgeSet | ∀ v ∈ e, v ∈ X}.ncard →
        ¬ Set.InjOn c₀ {e ∈ B₀.edgeSet | ∀ v ∈ e, v ∈ X}) →
      (∀ e ∈ B₀.edgeSet, c e = tag (c₀ e)) →
      ∀ Y ⊆ univ.image φ, k ≤ 2 * #Y →
      (∀ Z ⊆ Y, #Z = r + 1 → ∃ a ∈ Z, ∃ b ∈ Z, a ≠ b ∧ B₀.Adj a b) → False := by
    intro B₀ c₀ tag hB₀ htag Y hYφ hYk hY
    obtain ⟨X, hXY, hXc, hXe⟩ := exists_dense_component hr hY (by omega)
    refine hB₀ X ?_ hXc ?_ ?_
    · rw [Set.ncard_coe_finset]
      refine (card_le_card (hXY.trans hYφ)).trans (card_image_le.trans ?_)
      simp
    · set e := {e ∈ B₀.edgeSet | ∀ v ∈ e, v ∈ (X : Set V)}.ncard
      have h1 : k ^ 2 ≤ 16 * r ^ 3 * e := by nlinarith
      have h2 : (k : ℝ) ^ 2 ≤ 16 * r ^ 3 * e := by exact_mod_cast h1
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      exact h2
    · intro e he f hf hef
      have hlift : ∀ e ∈ {e ∈ B₀.edgeSet | ∀ v ∈ e, v ∈ (X : Set V)},
          ∃ i j, i ≠ j ∧ e = s(φ i, φ j) := by
        intro e he
        induction e with
        | _ x y =>
          obtain ⟨i, -, hi⟩ := mem_image.1 (hYφ (hXY (he.2 x (Sym2.mem_mk_left _ _))))
          obtain ⟨j, -, hj⟩ := mem_image.1 (hYφ (hXY (he.2 y (Sym2.mem_mk_right _ _))))
          refine ⟨i, j, fun h => ?_, by rw [hi, hj]⟩
          have hxy : B₀.Adj x y := he.1
          exact hxy.ne (by rw [← hi, ← hj, h])
      obtain ⟨i, j, hij, rfl⟩ := hlift e he
      obtain ⟨i', j', hij', rfl⟩ := hlift f hf
      have := hrb i j i' j' hij hij' (by rw [htag _ he.1, htag _ hf.1, hef])
      simpa using congrArg (Sym2.map φ) this
  let W : Finset V := {x ∈ univ.image φ | x ∈ U}
  let Y : Finset V := {x ∈ univ.image φ | x ∉ U}
  have hWY : #W + #Y = k := by
    rw [card_filter_add_card_filter_not, card_image_of_injective _ hinj]
    simp
  have hclique : ∀ x ∈ univ.image φ, ∀ y ∈ univ.image φ, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := mem_image.1 hy
    exact hadj i j fun h => hxy (h ▸ rfl)
  rcases le_total (#Y) (#W) with h | h
  · refine main GU c₁ Sum.inl h₁ ?_ W (filter_subset _ _) (by omega) ?_
    · intro e he
      have : ∀ v ∈ e, v ∈ U := by
        induction e with
        | _ x y =>
          have hxy : GU.Adj x y := he
          rw [Sym2.forall_mem_pair]
          exact hxy.2
      simp only [c, ite_eq_left this]
    · intro Z hZ hZc
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < #Z by omega)
      have hx' := mem_filter.1 (hZ hx)
      have hy' := mem_filter.1 (hZ hy)
      exact ⟨x, hx, y, hy, hxy, hclique x hx'.1 y hy'.1 hxy, hx'.2, hy'.2⟩
  · refine main B c₂ (fun n => Sum.inr (Sum.inl n)) h₂ ?_ Y (filter_subset _ _) (by omega) ?_
    · intro e he
      have : ¬ ∀ v ∈ e, v ∈ U := by
        induction e with
        | _ x y =>
          have hxy : B.Adj x y := he
          rw [Sym2.forall_mem_pair]
          exact fun h => hBU x h.1 y hxy
      simp only [c, ite_eq_right this, ite_eq_left he]
    · intro Z hZ hZc
      have h1 := hno Z (fun z hz => (mem_filter.1 (hZ hz)).2) hZc
      by_contra h2
      push Not at h2
      refine h1 fun x hx y hy hxy => ?_
      rw [sdiff_adj]
      exact ⟨hclique x (mem_filter.1 (hZ hx)).1 y (mem_filter.1 (hZ hy)).1 hxy,
        h2 x hx y hy hxy⟩

/-! ## Adding components one by one -/

section Partial

variable {V : Type u} {T : Type v} {C : Type*}

/-- `Φ` is a rainbow copy of the part of `K` spanned by `S`. -/
structure IsPartialCopy (G : SimpleGraph V) (c : Sym2 V → C) (K : SimpleGraph T) (S : Finset T)
    (Φ : T → V) : Prop where
  inj : ∀ a ∈ S, ∀ b ∈ S, Φ a = Φ b → a = b
  adj : ∀ a ∈ S, ∀ b ∈ S, K.Adj a b → G.Adj (Φ a) (Φ b)
  rainbow : ∀ a ∈ S, ∀ b ∈ S, ∀ a' ∈ S, ∀ b' ∈ S, K.Adj a b → K.Adj a' b' →
    c s(Φ a, Φ b) = c s(Φ a', Φ b') → s(a, b) = s(a', b')

variable [DecidableEq T]

lemma IsPartialCopy.extend {G : SimpleGraph V} {c : Sym2 V → C} {K : SimpleGraph T}
    {S A : Finset T} {Φ : T → V} (h : IsPartialCopy G c K S Φ) (hSA : Disjoint S A)
    (hK : ∀ a ∈ S, ∀ b ∈ A, ¬ K.Adj a b) {Z : Finset V} (hZG : G.IsClique Z)
    (hZ : RainbowOn c Z) (hAZ : #A ≤ #Z) (hZS : ∀ a ∈ S, Φ a ∉ Z)
    (hnew : ∀ a ∈ S, ∀ b ∈ S, K.Adj a b → ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y →
      c s(x, y) ≠ c s(Φ a, Φ b)) :
    ∃ Ψ : T → V, IsPartialCopy G c K (S ∪ A) Ψ ∧ ∀ a ∈ S, Ψ a = Φ a := by
  obtain ⟨ι⟩ : Nonempty (A ↪ Z) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using hAZ
  let Ψ : T → V := fun t => if ht : t ∈ A then ι ⟨t, ht⟩ else Φ t
  have hΨS : ∀ a ∈ S, Ψ a = Φ a := fun a ha => dite_eq_right (disjoint_left.1 hSA ha)
  have hΨA : ∀ a ∈ A, Ψ a ∈ Z := fun a ha => by simp [Ψ, ha]
  have hΨi : ∀ a ∈ A, ∀ b ∈ A, Ψ a = Ψ b → a = b := by
    intro a ha b hb hab
    simp only [Ψ, ha, hb, dite_true] at hab
    simpa using ι.injective (Subtype.val_injective hab)
  have hcases : ∀ a ∈ S ∪ A, ∀ b ∈ S ∪ A, K.Adj a b → (a ∈ S ∧ b ∈ S) ∨ (a ∈ A ∧ b ∈ A) := by
    intro a ha b hb hab
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact Or.inl ⟨ha, hb⟩
    · exact absurd hab (hK a ha b hb)
    · exact absurd hab.symm (hK b hb a ha)
    · exact Or.inr ⟨ha, hb⟩
  refine ⟨Ψ, ⟨?_, ?_, ?_⟩, hΨS⟩
  · intro a ha b hb hab
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact h.inj a ha b hb (by rw [← hΨS a ha, ← hΨS b hb, hab])
    · exact absurd (hΨA b hb) (by rw [← hab, hΨS a ha]; exact hZS a ha)
    · exact absurd (hΨA a ha) (by rw [hab, hΨS b hb]; exact hZS b hb)
    · exact hΨi a ha b hb hab
  · intro a ha b hb hab
    rcases hcases a ha b hb hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [hΨS a ha, hΨS b hb]
      exact h.adj a ha b hb hab
    · exact hZG (hΨA a ha) (hΨA b hb) fun e => hab.ne (hΨi a ha b hb e)
  · intro a ha b hb a' ha' b' hb' hab hab' hcc
    rcases hcases a ha b hb hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases hcases a' ha' b' hb' hab' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · rw [hΨS a ha, hΨS b hb, hΨS a' ha', hΨS b' hb'] at hcc
      exact h.rainbow a ha b hb a' ha' b' hb' hab hab' hcc
    · rw [hΨS a ha, hΨS b hb] at hcc
      exact absurd hcc.symm (hnew a ha b hb hab _ (hΨA a' ha') _ (hΨA b' hb')
        fun e => hab'.ne (hΨi a' ha' b' hb' e))
    · rw [hΨS a' ha', hΨS b' hb'] at hcc
      exact absurd hcc (hnew a' ha' b' hb' hab' _ (hΨA a ha) _ (hΨA b hb)
        fun e => hab.ne (hΨi a ha b hb e))
    · have h1 := hZ _ (hΨA a ha) _ (hΨA b hb) _ (hΨA a' ha') _ (hΨA b' hb')
        (fun e => hab.ne (hΨi a ha b hb e)) (fun e => hab'.ne (hΨi a' ha' b' hb' e)) hcc
      rcases Sym2.eq_iff.1 h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [hΨi a ha a' ha' e1, hΨi b hb b' hb' e2]
      · rw [hΨi a ha b' hb' e1, hΨi b hb a' ha' e2, Sym2.eq_swap]

end Partial

/-- **The extension theorem.**  In every proper colouring of a finite host `G` which forces `K_k`,
every rainbow `K_k` extends to a rainbow `K_k ⊔ F`, for every `F` with components of order at
most `h` and at most `b k ^ 3 / log k` vertices. -/
theorem extension {h : ℕ} (hh : 2 ≤ h) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ k : ℕ in atTop, ∀ (W : Type v) [Finite W] (F : SimpleGraph W),
      (Nat.card W : ℝ) ≤ b * k ^ 3 / log k →
      (∀ K : F.ConnectedComponent, K.supp.ncard ≤ h) →
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V), Forces G (⊤ : SimpleGraph (Fin k)) →
      ∀ (C : Type w) (c : Sym2 V → C), IsProper G c →
      ∀ φ : Fin k → V, IsRainbowCopy G c (⊤ : SimpleGraph (Fin k)) φ →
      ∃ ψ : Fin k ⊕ W → V, IsRainbowCopy G c ((⊤ : SimpleGraph (Fin k)) ⊕g F) ψ ∧
        ∀ i, ψ (Sum.inl i) = φ i := by
  obtain ⟨a, ha, hdel⟩ := exists_clique_after_deletion.{u} (s := h ^ 3 + h) (by omega)
  refine ⟨a / (2 * h), by positivity, ?_⟩
  filter_upwards [hdel, eventually_numbers (η := 1) one_pos, eventually_numbers (η := a) ha,
    eventually_ge_atTop 1] with k hdel hk1 hk2 hk3 W _ F hW hF V _ G hG C c hc φ hφ
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  have hh1 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk3
  have hl0 : 0 < log k := by linarith [hk1.1]
  set R := a * k ^ 3 / log k with hR
  have hR0 : 0 < R := by positivity
  rw [Nat.card_eq_fintype_card] at hW
  have hWR : 2 * h * (Fintype.card W : ℝ) ≤ R := by
    calc 2 * h * (Fintype.card W : ℝ) ≤ 2 * h * (a / (2 * h) * k ^ 3 / log k) := by gcongr
      _ = R := by rw [hR]; field_simp
  have hkR : (k : ℝ) ^ 2 ≤ R / 2 := by
    rw [hR, div_div, le_div_iff₀ (by positivity)]
    have h1 : 10 ^ 5 * log k ≤ a * k := hk2.2.2.1
    nlinarith [sq_nonneg (k : ℝ)]
  let K : SimpleGraph (Fin k ⊕ W) := (⊤ : SimpleGraph (Fin k)) ⊕g F
  let S₀ : Finset (Fin k ⊕ W) := univ.image Sum.inl
  let part : Finset F.ConnectedComponent → Finset (Fin k ⊕ W) := fun 𝒞 =>
    S₀ ∪ ({w | F.connectedComponentMk w ∈ 𝒞} : Finset W).image Sum.inr
  have mem_inl : ∀ 𝒞 i, Sum.inl i ∈ part 𝒞 := fun 𝒞 i => by simp [part, S₀]
  have mem_inr : ∀ 𝒞 w, Sum.inr w ∈ part 𝒞 ↔ F.connectedComponentMk w ∈ 𝒞 := fun 𝒞 w => by
    simp [part, S₀]
  suffices hall𝒞 : ∀ 𝒞 : Finset F.ConnectedComponent, ∃ Φ : Fin k ⊕ W → V,
      IsPartialCopy G c K (part 𝒞) Φ ∧ ∀ i, Φ (Sum.inl i) = φ i by
    have : Fintype F.ConnectedComponent := Fintype.ofFinite _
    obtain ⟨Φ, hΦ, hi⟩ := hall𝒞 univ
    have hall : ∀ t, t ∈ part univ := by
      rintro (i | w)
      · exact mem_inl _ i
      · exact (mem_inr _ w).2 (mem_univ _)
    exact ⟨Φ, ⟨fun a b => hΦ.inj a (hall a) b (hall b), fun a b => hΦ.adj a (hall a) b (hall b),
      fun a b a' b' => hΦ.rainbow a (hall a) b (hall b) a' (hall a') b' (hall b')⟩, hi⟩
  intro 𝒞
  induction 𝒞 using Finset.induction_on with
  | empty =>
    refine ⟨Sum.elim φ fun _ => φ ⟨0, hk3⟩, ⟨?_, ?_, ?_⟩, fun i => rfl⟩
    · rintro (i | w) ha (j | w') hb hab
      · exact congrArg _ (hφ.inj hab)
      all_goals simp [mem_inr] at ha hb
    · rintro (i | w) ha (j | w') hb hab
      · exact hφ.adj (by simpa [K] using hab)
      all_goals simp [mem_inr] at ha hb
    · rintro (i | w) ha (j | w') hb (i' | w'') ha' (j' | w''') hb' hab hab' hcc
      · have := hφ.rainbow (by simpa [K] using hab) (by simpa [K] using hab') hcc
        simpa using congrArg (Sym2.map (Sum.inl : Fin k → Fin k ⊕ W)) this
      all_goals simp [mem_inr] at ha hb ha' hb'
  | insert D 𝒞 hD ih =>
    obtain ⟨Φ, hΦ, hi⟩ := ih
    let S := part 𝒞
    let A : Finset (Fin k ⊕ W) :=
      ({w | F.connectedComponentMk w = D} : Finset W).image Sum.inr
    have hpart : part (insert D 𝒞) = S ∪ A := by
      ext (i | w)
      · simp [S, A, mem_inl]
      · rw [mem_inr, mem_union, mem_inr]
        simp [A, or_comm]
    have hAc : #A ≤ h := by
      refine card_image_le.trans ?_
      refine le_trans (le_of_eq ?_) (hF D)
      rw [← Set.ncard_coe_finset]
      congr 1
      ext w
      simp
    have hSA : Disjoint S A := by
      rw [Finset.disjoint_left]
      rintro (i | w) h1 h2
      · simp [A] at h2
      · rw [mem_inr] at h1
        simp only [A, mem_image, mem_filter, mem_univ, true_and, Sum.inr.injEq,
          exists_eq_right] at h2
        exact hD (h2 ▸ h1)
    -- edges with an end in `S`
    have hKS : ∀ x ∈ S, ∀ w, K.Adj x (Sum.inr w) → ∃ w', x = Sum.inr w' ∧ F.Adj w' w ∧
        F.connectedComponentMk w' = F.connectedComponentMk w := by
      rintro (i | w') _ w hxw
      · simp [K] at hxw
      · have : F.Adj w' w := by simpa [K] using hxw
        exact ⟨w', rfl, this, ConnectedComponent.sound this.reachable⟩
    have hKSA : ∀ x ∈ S, ∀ y ∈ A, ¬ K.Adj x y := by
      intro x hx y hy hxy
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
      obtain ⟨w', rfl, -, h2⟩ := hKS x hx w hxy
      rw [mem_inr] at hx
      rw [mem_filter] at hw
      exact hD (hw.2 ▸ h2 ▸ hx)
    let U : Finset V := S.image Φ
    -- the used colours
    let P₁ : Finset C := (univ : Finset (Fin k × Fin k)).image
      fun p => c s(Φ (Sum.inl p.1), Φ (Sum.inl p.2))
    let P₂ : Finset C := (univ : Finset W).biUnion fun w =>
      (F.neighborFinset w).image fun w' => c s(Φ (Sum.inr w), Φ (Sum.inr w'))
    let P := P₁ ∪ P₂
    have hP : ∀ x ∈ S, ∀ y ∈ S, K.Adj x y → c s(Φ x, Φ y) ∈ P := by
      rintro (i | w) _ (j | w') _ hxy
      · exact mem_union_left _ (mem_image.2 ⟨(i, j), mem_univ _, rfl⟩)
      · simp [K] at hxy
      · simp [K] at hxy
      · refine mem_union_right _ (mem_biUnion.2 ⟨w, mem_univ _, mem_image.2 ⟨w', ?_, rfl⟩⟩)
        simpa [K] using hxy
    have hUc : #U ≤ k + Fintype.card W := by
      refine card_image_le.trans ((card_le_univ _).trans ?_)
      simp
    have hPc : #P ≤ k ^ 2 + Fintype.card W * h := by
      refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · refine card_image_le.trans ?_
        simp [sq]
      · refine card_biUnion_le_card_mul _ _ _ fun w _ => card_image_le.trans ?_
        refine le_trans ?_ (hF (F.connectedComponentMk w))
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard (fun w' hw' => ?_) (Set.toFinite _)
        rw [coe_neighborFinset] at hw'
        exact (ConnectedComponent.sound (Adj.reachable hw')).symm
    let B : SimpleGraph V :=
      { Adj := fun x y => G.Adj x y ∧ x ∉ U ∧ y ∉ U ∧ c s(x, y) ∈ P
        symm := ⟨fun x y h => ⟨h.1.symm, h.2.2.1, h.2.1, by rw [Sym2.eq_swap]; exact h.2.2.2⟩⟩
        loopless := ⟨fun _ h => h.1.ne rfl⟩ }
    have key := hdel V G hG U B ?_ (fun x y h => h.1) (fun x hx y h => h.2.1 hx) ?_
    · obtain ⟨Y, hYU, hYc, hYG⟩ := key
      have hYG' : G.IsClique Y := fun x hx y hy hxy => (hYG hx hy hxy).1
      obtain ⟨Z, hZY, hZc, hZ⟩ := exists_rainbowOn hc hYG' hYc.ge
      have hZnew : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → c s(x, y) ∉ P := by
        intro x hx y hy hxy hmem
        have h1 := hYG (hZY hx) (hZY hy) hxy
        rw [sdiff_adj] at h1
        exact h1.2 ⟨h1.1, hYU x (hZY hx), hYU y (hZY hy), hmem⟩
      obtain ⟨Ψ, hΨ, hΨS⟩ := hΦ.extend (S := S) (A := A) hSA hKSA (Z := Z)
        (fun x hx y hy hxy => hYG' (hZY hx) (hZY hy) hxy) hZ (by omega)
        (fun x hx hxZ => hYU _ (hZY hxZ) (mem_image_of_mem _ hx))
        (fun x hx y hy hxy z hz z' hz' hzz heq => hZnew z hz z' hz' hzz (heq ▸ hP x hx y hy hxy))
      exact ⟨Ψ, hpart ▸ hΨ, fun i => (hΨS _ (mem_inl _ i)).trans (hi i)⟩
    · rw [Set.ncard_coe_finset]
      have h1 : (#U : ℝ) ≤ k + Fintype.card W := by exact_mod_cast hUc
      have h2 : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
      nlinarith
    · intro x
      have h1 : (B.neighborSet x).ncard ≤ #P := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard_of_injOn (fun y => c s(x, y)) (fun y hy => hy.2.2.2) ?_
          (Set.toFinite _)
        intro y hy z hz hyz
        by_contra hne
        exact hc x y z hy.1 hz.1 hne hyz
      have h2 : ((B.neighborSet x).ncard : ℝ) ≤ k ^ 2 + Fintype.card W * h := by
        exact_mod_cast h1.trans hPc
      nlinarith

/-- `K_k` and `K_k ⊔ F` have the same finite forcing hosts. -/
theorem forces_sum_iff {h : ℕ} (hh : 2 ≤ h) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ k : ℕ in atTop, ∀ (W : Type v) [Finite W] (F : SimpleGraph W),
      (Nat.card W : ℝ) ≤ b * k ^ 3 / log k →
      (∀ K : F.ConnectedComponent, K.supp.ncard ≤ h) →
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        Forces G (⊤ : SimpleGraph (Fin k)) ↔ Forces G ((⊤ : SimpleGraph (Fin k)) ⊕g F) := by
  obtain ⟨b, hb, h⟩ := extension.{u, v, 0} hh
  refine ⟨b, hb, ?_⟩
  filter_upwards [h] with k h W _ F hW hF V _ G
  constructor
  · intro hG c hc
    obtain ⟨φ, hφ⟩ := hG c hc
    obtain ⟨ψ, hψ, -⟩ := h W F hW hF V G hG ℕ c hc φ hφ
    exact ⟨ψ, hψ⟩
  · exact fun hG => hG.of_target Sum.inl Sum.inl_injective fun a b hab => by simpa using hab

end LaneMorrisonIsolated
