import Conjectures.LaneMorrisonIsolated.AntiRamsey
import Conjectures.LaneMorrisonIsolated.Forcing
import Conjectures.LaneMorrisonIsolated.Saturation

/-!
# Lane–Morrison on isolated edges in proper rainbow saturation

`Forces G H` says that every proper edge-colouring of `G` contains a rainbow copy of `H`.  For all
large `k` the graphs `K_k` and `K_k ⊔ K_2` are forced by the same finite hosts.  They therefore have
the same properly rainbow saturated graphs and the same saturation numbers, which grow linearly.
This answers Question 5.7 of Lane and Morrison (arXiv:2409.15444v2) in the negative.

The extension theorem replaces the isolated edge by any graph with at most `b k ^ 3 / log k`
vertices whose components have bounded order.  The order `k ^ 3 / log k` is best possible even for
matchings.

Disjoint unions are Mathlib's `G ⊕g H`, and `K_k` is `(⊤ : SimpleGraph (Fin k))`.  No published
theorem is assumed: the colouring lemma, the deletion claim and the bounds for proper colourings of
complete graphs are proved in the submodules.
-/

namespace LaneMorrisonIsolated

open Finset SimpleGraph Filter Real

universe u v w

/-- **Extension theorem.**  Fix `h ≥ 2`.  For some `b > 0` and all large `k` the following holds
for every graph `F` with at most `b k ^ 3 / log k` vertices and with components of order at most
`h`.  If `G` forces `K_k`, then in every proper colouring of `G` every rainbow `K_k` extends to a
rainbow `K_k ⊔ F`.  The two graphs `K_k` and `K_k ⊔ F` have the same forcing hosts, the same
properly rainbow saturated graphs and the same proper rainbow saturation numbers. -/
theorem extension_theorem {h : ℕ} (hh : 2 ≤ h) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ k : ℕ in atTop, ∀ (W : Type v) [Finite W] (F : SimpleGraph W),
      (Nat.card W : ℝ) ≤ b * k ^ 3 / log k →
      (∀ K : F.ConnectedComponent, K.supp.ncard ≤ h) →
      (∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        (Forces G (⊤ : SimpleGraph (Fin k)) →
          ∀ (C : Type w) (c : Sym2 V → C), IsProper G c →
          ∀ φ : Fin k → V, IsRainbowCopy G c (⊤ : SimpleGraph (Fin k)) φ →
          ∃ ψ : Fin k ⊕ W → V, IsRainbowCopy G c ((⊤ : SimpleGraph (Fin k)) ⊕g F) ψ ∧
            ∀ i, ψ (Sum.inl i) = φ i) ∧
        (Forces G (⊤ : SimpleGraph (Fin k)) ↔ Forces G ((⊤ : SimpleGraph (Fin k)) ⊕g F)) ∧
        (IsSaturated G (⊤ : SimpleGraph (Fin k)) ↔
          IsSaturated G ((⊤ : SimpleGraph (Fin k)) ⊕g F))) ∧
      ∀ n, satNumber n ((⊤ : SimpleGraph (Fin k)) ⊕g F) =
        satNumber n (⊤ : SimpleGraph (Fin k)) := by
  obtain ⟨b₁, hb₁, h₁⟩ := extension.{u, v, w} hh
  obtain ⟨b₂, hb₂, h₂⟩ := forces_sum_iff.{u, v} hh
  obtain ⟨b₃, hb₃, h₃⟩ := forces_sum_iff.{0, v} hh
  refine ⟨min b₁ (min b₂ b₃), lt_min hb₁ (lt_min hb₂ hb₃), ?_⟩
  filter_upwards [h₁, h₂, h₃] with k h₁ h₂ h₃ W _ F hW hF
  have hle : ∀ b, min b₁ (min b₂ b₃) ≤ b → (Nat.card W : ℝ) ≤ b * k ^ 3 / log k := fun b hb =>
    hW.trans (by have := log_natCast_nonneg k; gcongr)
  have h₂' := h₂ W F (hle b₂ ((min_le_right _ _).trans (min_le_left _ _))) hF
  have h₃' := h₃ W F (hle b₃ ((min_le_right _ _).trans (min_le_right _ _))) hF
  exact ⟨fun V _ G => ⟨h₁ W F (hle b₁ (min_le_left _ _)) hF V G, h₂' V G,
    isSaturated_congr (h₂' V) G⟩, fun n => (satNumber_congr (h₃' (Fin n))).symm⟩

/-- A fixed graph satisfies the hypothesis on the number of vertices for all large `k`. -/
lemma eventually_card_le {b : ℝ} (hb : 0 < b) (m : ℕ) :
    ∀ᶠ k : ℕ in atTop, (m : ℝ) ≤ b * k ^ 3 / log k := by
  filter_upwards [eventually_numbers one_pos, eventually_ge_atTop ⌈m / b⌉₊] with k ⟨hl, hk, h1, _⟩ hm
  have hm' : (m : ℝ) ≤ b * k := by
    have := Nat.ceil_le.1 hm
    rwa [div_le_iff₀' hb] at this
  rw [le_div_iff₀ (by linarith)]
  have h2 : log k ≤ k := by linarith
  calc (m : ℝ) * log k ≤ b * k * k := by gcongr
    _ ≤ b * k * k * k := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hk)
    _ = _ := by ring

/-- **One isolated edge.**  For all large `k`, the graphs `K_k` and `K_k ⊔ K_2` have the same
finite forcing hosts and the same properly rainbow saturated graphs, and
`sat*(n, K_k ⊔ K_2) = sat*(n, K_k)` for every `n`. -/
theorem isolated_edge :
    ∀ᶠ k : ℕ in atTop,
      (∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        (Forces G (⊤ : SimpleGraph (Fin k)) ↔
          Forces G ((⊤ : SimpleGraph (Fin k)) ⊕g (⊤ : SimpleGraph (Fin 2)))) ∧
        (IsSaturated G (⊤ : SimpleGraph (Fin k)) ↔
          IsSaturated G ((⊤ : SimpleGraph (Fin k)) ⊕g (⊤ : SimpleGraph (Fin 2))))) ∧
      ∀ n, satNumber n ((⊤ : SimpleGraph (Fin k)) ⊕g (⊤ : SimpleGraph (Fin 2))) =
        satNumber n (⊤ : SimpleGraph (Fin k)) := by
  obtain ⟨b, hb, h⟩ := extension_theorem.{u, 0, 0} le_rfl
  filter_upwards [h, eventually_card_le hb 2] with k h h2
  have := h (Fin 2) ⊤ (by simpa using h2) fun K => by
    simpa using Set.ncard_le_card K.supp
  exact ⟨fun V _ G => (this.1 V G).2, this.2⟩

/-- For all large `k`, if `G` forces `K_k`, then every rainbow `K_k` in every proper colouring of
`G` extends by a disjoint edge of an unused colour. -/
theorem exists_disjoint_edge :
    ∀ᶠ k : ℕ in atTop, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      Forces G (⊤ : SimpleGraph (Fin k)) →
      ∀ (C : Type w) (c : Sym2 V → C), IsProper G c →
      ∀ φ : Fin k → V, IsRainbowCopy G c (⊤ : SimpleGraph (Fin k)) φ →
      ∃ x y, G.Adj x y ∧ x ∉ Set.range φ ∧ y ∉ Set.range φ ∧
        ∀ i j, i ≠ j → c s(x, y) ≠ c s(φ i, φ j) := by
  obtain ⟨b, hb, h⟩ := extension.{u, 0, w} le_rfl
  filter_upwards [h, eventually_card_le hb 2] with k h h2 V _ G hG C c hc φ hφ
  obtain ⟨ψ, hψ, hψφ⟩ := h (Fin 2) ⊤ (by simpa using h2) (fun K => by
    simpa using Set.ncard_le_card K.supp) V G hG C c hc φ hφ
  refine ⟨ψ (Sum.inr 0), ψ (Sum.inr 1), hψ.adj (by simp), ?_, ?_, fun i j hij hcc => ?_⟩
  · rintro ⟨i, hi⟩
    exact Sum.inl_ne_inr (hψ.inj ((hψφ i).trans hi))
  · rintro ⟨i, hi⟩
    exact Sum.inl_ne_inr (hψ.inj ((hψφ i).trans hi))
  · rw [← hψφ i, ← hψφ j] at hcc
    have := hψ.rainbow (a := Sum.inr 0) (b := Sum.inr 1) (a' := Sum.inl i) (b' := Sum.inl j)
      (by simp) (by simpa using hij) hcc
    simp at this

/-- **Linear growth.**  For all large `k`, the common saturation number of `K_k ⊔ K_2` and `K_k`
is at least `(k - 2) n / 2` for every `n ≥ k`, and at most a constant, depending on `k`,
times `n`. -/
theorem satNumber_linear :
    ∀ᶠ k : ℕ in atTop,
      (∀ n, k ≤ n → (k - 2) * n ≤
        2 * satNumber n ((⊤ : SimpleGraph (Fin k)) ⊕g (⊤ : SimpleGraph (Fin 2)))) ∧
      ∃ C : ℕ, ∀ n,
        satNumber n ((⊤ : SimpleGraph (Fin k)) ⊕g (⊤ : SimpleGraph (Fin 2))) ≤ C * n := by
  filter_upwards [isolated_edge.{0}, eventually_ge_atTop 2] with k h hk
  simp only [h.2]
  exact ⟨fun n hn => le_satNumber hk hn, exists_satNumber_le hk⟩

/-- The graph `H` has a component which is a single edge. -/
def HasIsolatedEdge {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ x y, H.Adj x y ∧ ∀ z, (H.Adj x z → z = y) ∧ (H.Adj y z → z = x)

/-- **Question 5.7 of Lane and Morrison has a negative answer.**  An isolated edge in a finite
graph `H` does not always make `sat*(n, H)` bounded as `n` varies. -/
theorem lane_morrison_question_5_7 :
    ¬ ∀ (W : Type) [Finite W] (H : SimpleGraph W), HasIsolatedEdge H →
      ∃ C, ∀ n, satNumber n H ≤ C := by
  intro hall
  obtain ⟨k, hk, hk3⟩ := (satNumber_linear.and (eventually_ge_atTop 3)).exists
  obtain ⟨C, hC⟩ := hall (Fin k ⊕ Fin 2) (⊤ ⊕g ⊤) ⟨Sum.inr 0, Sum.inr 1, by simp, fun z => by
    rcases z with z | z
    · simp
    · fin_cases z <;> simp⟩
  have h1 := hk.1 (k + 2 * C + 1) (by omega)
  have h2 := hC (k + 2 * C + 1)
  have h3 : 1 * (k + 2 * C + 1) ≤ (k - 2) * (k + 2 * C + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-! ### The order of the extension theorem is best possible -/

/-- The least `n` such that every proper colouring of `K_n` contains a rainbow `K_k`. -/
noncomputable def forcingOrder (k : ℕ) : ℕ :=
  sInf {n | Forces (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin k))}

/-- The least order of a complete graph forcing `K_k` has order of magnitude `k ^ 3 / log k`. -/
theorem forcingOrder_bounds :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      Forces (⊤ : SimpleGraph (Fin (forcingOrder k))) (⊤ : SimpleGraph (Fin k)) ∧
      a * k ^ 3 / log k ≤ forcingOrder k ∧ forcingOrder k ≤ C * k ^ 3 / log k := by
  obtain ⟨a, ha, h⟩ := exists_clique_after_deletion.{0} (s := 2) le_rfl
  refine ⟨a, 20001, ha, by norm_num, ?_⟩
  filter_upwards [h, exists_forces_top, eventually_card_le one_pos 1] with k h hup h1
  have hne : {n | Forces (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin k))}.Nonempty :=
    ⟨_, hup _ (Nat.le_ceil _)⟩
  have hF : Forces (⊤ : SimpleGraph (Fin (forcingOrder k))) (⊤ : SimpleGraph (Fin k)) :=
    Nat.sInf_mem hne
  have hl := log_natCast_nonneg k
  refine ⟨hF, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨Y, hY, hY2, -⟩ := h _ _ hF Set.univ ⊥ (by simpa using hlt.le) bot_le (by simp)
      (fun x => by
        have : (⊥ : SimpleGraph (Fin (forcingOrder k))).neighborSet x = ∅ := by ext; simp
        rw [this]
        simp only [Set.ncard_empty, Nat.cast_zero]
        positivity)
    obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < #Y)
    exact hY y hy (Set.mem_univ y)
  · have h2 : forcingOrder k ≤ ⌈20000 * (k : ℝ) ^ 3 / log k⌉₊ :=
      Nat.sInf_le (hup _ (Nat.le_ceil _))
    have h3 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 20000 * (k : ℝ) ^ 3 / log k)
    have h4 : (forcingOrder k : ℝ) ≤ ⌈20000 * (k : ℝ) ^ 3 / log k⌉₊ := by exact_mod_cast h2
    have h5 : (20001 : ℝ) * k ^ 3 / log k = 20000 * k ^ 3 / log k + 1 * k ^ 3 / log k := by ring
    push_cast at h1
    linarith

/-- The matching with `m` edges. -/
def matching (m : ℕ) : SimpleGraph (Fin m × Fin 2) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- The components of a matching have order at most two. -/
lemma matching_component {m : ℕ} (K : (matching m).ConnectedComponent) : K.supp.ncard ≤ 2 := by
  classical
  obtain ⟨x, rfl⟩ := K.exists_rep
  have hr : ∀ y, (matching m).Reachable x y → x.1 = y.1 := by
    rintro y ⟨p⟩
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact hadj.1.trans ih
  have hsub : ((matching m).connectedComponentMk x).supp ⊆
      (fun i : Fin 2 => (x.1, i)) '' Set.univ := by
    intro y hy
    exact ⟨y.2, Set.mem_univ _, Prod.ext (hr y (ConnectedComponent.exact hy).symm) rfl⟩
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_image_le).trans ?_)
  simp

/-- A complete graph on fewer than `k + 2 m` vertices does not force `K_k` together with a
disjoint matching of `m` edges. -/
lemma not_forces_matching {n k m : ℕ} (h : n < k + 2 * m) :
    ¬ Forces (⊤ : SimpleGraph (Fin n)) ((⊤ : SimpleGraph (Fin k)) ⊕g matching m) := by
  intro hF
  obtain ⟨φ, hφ⟩ := hF.exists_copy (id : Sym2 (Fin n) → _) fun u v w _ _ hvw h =>
    hvw (Sym2.congr_right.1 h)
  have := Fintype.card_le_of_injective φ hφ.inj
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
  omega

/-- **The order `k ^ 3 / log k` is best possible even for matchings.**  Up to
`b k ^ 3 / log k` disjoint edges can be added to `K_k` without changing the finite forcing hosts.
On the other hand some complete graph forces `K_k`, but not `K_k` together with a matching of
`C k ^ 3 / log k` or more edges. -/
theorem matching_threshold :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      (∀ m : ℕ, (m : ℝ) ≤ b * k ^ 3 / log k → ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        Forces G (⊤ : SimpleGraph (Fin k)) ↔
          Forces G ((⊤ : SimpleGraph (Fin k)) ⊕g matching m)) ∧
      ∃ n : ℕ, Forces (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin k)) ∧
        ∀ m : ℕ, C * k ^ 3 / log k ≤ m →
          ¬ Forces (⊤ : SimpleGraph (Fin n)) ((⊤ : SimpleGraph (Fin k)) ⊕g matching m) := by
  obtain ⟨b, hb, h₁⟩ := forces_sum_iff.{u, 0} le_rfl
  obtain ⟨a, C, ha, hC, h₂⟩ := forcingOrder_bounds
  refine ⟨b / 2, C, by positivity, hC, ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop 1] with k h₁ h₂ hk
  refine ⟨fun m hm V _ G => h₁ _ _ ?_ matching_component V G, forcingOrder k, h₂.1, fun m hm =>
    not_forces_matching ?_⟩
  · have : b / 2 * (k : ℝ) ^ 3 / log k = b * k ^ 3 / log k / 2 := by ring
    rw [this] at hm
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    push_cast
    linarith
  · have : forcingOrder k ≤ m := by exact_mod_cast h₂.2.2.trans hm
    omega

/-- **Alon's degree bound.**  For some `a > 0` and all large `k`, every finite graph of maximum
degree at most `a k ^ 3 / log k` has a proper colouring without a rainbow `K_k`. -/
theorem exists_not_forces_of_degree_le :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ k : ℕ in atTop, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      (∀ x, ((G.neighborSet x).ncard : ℝ) ≤ a * k ^ 3 / log k) →
      ¬ Forces G (⊤ : SimpleGraph (Fin k)) := by
  obtain ⟨a, ha, h⟩ := exists_clique_after_deletion.{u} (s := 2) le_rfl
  refine ⟨a, ha, ?_⟩
  filter_upwards [h] with k h V _ G hG hF
  classical
  have hl := log_natCast_nonneg k
  obtain ⟨Y, -, hY2, hY⟩ := h V G hF ∅ G (by simp only [Set.ncard_empty, Nat.cast_zero]; positivity)
    le_rfl (by simp) hG
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hY2
  have := hY (by simp) (by simp) hxy
  simp at this

end LaneMorrisonIsolated
