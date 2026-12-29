import Conjectures.FoxWigdersonRemovalThresholds.CriticalGadget
import Conjectures.FoxWigdersonRemovalThresholds.Template
import Conjectures.FoxWigdersonRemovalThresholds.Vega

/-!
# The graphs `H_i` and the lower bound

The graphs `H_i` of the second text and Proposition 6. The number of vertices of `Z` is `m`, so
`r = m + 4`.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph PolynomialRemovalThresholdsDense

/-- The graph `(A × K_3)[3]`: every vertex of `A × K_3` becomes an independent set of size three. -/
def tripleBlowup {F : Type*} (A : SimpleGraph F) : SimpleGraph ((F × Fin 3) × Fin 3) :=
  (catProd A (completeGraph (Fin 3))).comap Prod.fst

/-- Two colour classes of `(A × K_3)[3]` induce a connected graph. -/
theorem isTriConnected_tripleBlowup {F : Type*} {A : SimpleGraph F}
    (hA : ∀ p q, ¬ A.Adj p q → ∃ s, A.Adj p s ∧ A.Adj q s) (h5 : cycleGraph 5 ⊑ A) :
    IsTriConnected (tripleBlowup A) fun x => x.1.2 := by
  obtain ⟨g⟩ := h5
  refine ⟨fun h => h.2, fun k => ⟨((g 0, k), 0), rfl⟩, fun k => ?_⟩
  set B := (tripleBlowup A).induce {w | w.1.2 ≠ k} with hB
  have flip : ∀ {v w : F} {d d' : Fin 3} (hd : d ≠ k) (hd' : d' ≠ k) (s s' : Fin 3), A.Adj v w →
      d ≠ d' → B.Reachable ⟨((v, d), s), hd⟩ ⟨((w, d'), s'), hd'⟩ := fun hd hd' s s' h h' =>
    Adj.reachable (show (tripleBlowup A).Adj _ _ from ⟨h, h'⟩)
  obtain ⟨l, n, hl, hn, hln, hall⟩ : ∃ l n : Fin 3, l ≠ k ∧ n ≠ k ∧ l ≠ n ∧
      ∀ d, d ≠ k → d = l ∨ d = n := by
    have : ∀ k : Fin 3, ∃ l n : Fin 3, l ≠ k ∧ n ≠ k ∧ l ≠ n ∧ ∀ d, d ≠ k → d = l ∨ d = n := by
      decide
    exact this k
  have same : ∀ {v w : F} {d d' : Fin 3} (hd : d ≠ k) (_ : d' ≠ k) (_ : d ≠ d') (s s' : Fin 3),
      ¬ A.Adj v w → B.Reachable ⟨((v, d), s), hd⟩ ⟨((w, d), s'), hd⟩ := by
    intro v w d d' hd hd' hdd s s' h
    obtain ⟨u, h1, h2⟩ := hA v w h
    exact (flip hd hd' s 0 h1 hdd).trans (flip hd' hd 0 s' h2.symm hdd.symm)
  have hg : ∀ {a b : Fin 5}, (cycleGraph 5).Adj a b → A.Adj (g a) (g b) := fun h =>
    g.toHom.map_adj h
  have h0 : B.Reachable ⟨((g 0, n), 0), hn⟩ ⟨((g 0, l), 0), hl⟩ :=
    (flip hn hl 0 0 (hg (by decide : (cycleGraph 5).Adj 0 1)) hln.symm).trans <|
    (flip hl hn 0 0 (hg (by decide : (cycleGraph 5).Adj 1 2)) hln).trans <|
    (flip hn hl 0 0 (hg (by decide : (cycleGraph 5).Adj 2 3)) hln.symm).trans <|
    (flip hl hn 0 0 (hg (by decide : (cycleGraph 5).Adj 3 4)) hln).trans <|
      flip hn hl 0 0 (hg (by decide : (cycleGraph 5).Adj 4 0)) hln.symm
  have key : ∀ x, B.Reachable x ⟨((g 0, l), 0), hl⟩ := by
    rintro ⟨⟨⟨v, d⟩, s⟩, hd⟩
    by_cases h : A.Adj v (g 0)
    · rcases hall d hd with rfl | rfl
      · exact (flip hd hn s 0 h hln).trans h0
      · exact flip hd hl s 0 h hln.symm
    · rcases hall d hd with rfl | rfl
      · exact same hd hn hln s 0 h
      · exact (same hd hl hln.symm s 0 h).trans h0
  have : Nonempty {w : (F × Fin 3) × Fin 3 | w.1.2 ≠ k} := ⟨⟨((g 0, l), 0), hl⟩⟩
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- The graph `J_i`. -/
abbrev vegaTriple (i : ℕ) : SimpleGraph ((VegaVertex i × Fin 3) × Fin 3) := tripleBlowup (vega i)

/-- The vertices of `H_i` for `r = m + 4`. -/
abbrev SpecVertex (m i : ℕ) : Type :=
  Fin m ⊕ (((VegaVertex i × Fin 3) × Fin 3) ⊕ Option (Fin 3))

/-- The graph `H_i` for `r = m + 4`. The vertex `q` is a copy of `(y, 1)`. -/
def specGraph (m i : ℕ) : SimpleGraph (SpecVertex m i) :=
  critGraph m (vegaTriple i) (fun x => x.1.2) ((.inr (.inr true), 0), 0)

theorem isTriConnected_vegaTriple {i : ℕ} (hi : 2 ≤ i) :
    IsTriConnected (vegaTriple i) fun x => x.1.2 :=
  isTriConnected_tripleBlowup (vega_common hi) (vega_five hi)

theorem chromaticNumber_specGraph (m : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    (specGraph m i).chromaticNumber = (m + 4 : ℕ) :=
  chromaticNumber_critGraph (isTriConnected_vegaTriple hi) rfl

theorem specGraph_critical (m : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    ∃ x y, IsCriticalEdge (specGraph m i) x y :=
  ⟨_, _, critGraph_critical (isTriConnected_vegaTriple hi) rfl⟩

/-- A homomorphism from `(A × K_3)[3]` to a triangle-free graph gives one from `A × K_3`. -/
def restrictCopy {F T : Type*} {A : SimpleGraph F} {Q : SimpleGraph T} (s : Fin 3)
    (φ : tripleBlowup A →g Q) : catProd A (completeGraph (Fin 3)) →g Q where
  toFun x := φ (x, s)
  map_rel' h := φ.map_adj h

/-- A triangle-free graph that receives `Υ_i × K_3` has at least `3 i + 7` vertices. -/
theorem card_of_vega_hom {i : ℕ} (hi : 2 ≤ i) {T : Type*} [Fintype T] {Q : SimpleGraph T}
    (hQ : Q.CliqueFree 3) (ψ : catProd (vega i) (completeGraph (Fin 3)) →g Q) :
    3 * i + 7 ≤ Fintype.card T := by
  rw [← card_vegaVertex hi]
  refine card_le_of_catProd_hom (fun p => ?_) (fun p q _ => vega_common hi p q) (vega_twinFree hi)
    hQ ψ
  obtain ⟨s, hs, -⟩ := vega_common hi p p fun h => h.ne rfl
  exact ⟨s, hs⟩

/-- A homomorphism from `H_i` to a join of `K_{r-3}` and a triangle-free graph `Q` maps `J_i` into
`Q`. -/
theorem exists_restrict {m i : ℕ} (hi : 2 ≤ i) {T : Type*} {Q : SimpleGraph T}
    (hQ : Q.CliqueFree 3) (f : specGraph m i →g joinClique (m + 1) Q) :
    ∃ φ : vegaTriple i →g Q, ∀ w, f (.inr (.inl w)) = .inr (φ w) := by
  have h : ∀ w, ∃ t, f (.inr (.inl w)) = .inr t :=
    critGraph_hom_inr (isTriConnected_vegaTriple hi) rfl hQ f
  choose φ hφ using h
  refine ⟨⟨φ, fun {u v} h => ?_⟩, hφ⟩
  have h1 : (joinClique (m + 1) Q).Adj (f (.inr (.inl u))) (f (.inr (.inl v))) := f.map_adj h
  rwa [hφ, hφ, joinClique_inr_inr] at h1

/-- The number `t_i`. -/
noncomputable def vegaRatio (i : ℕ) : ℝ := (9 * i - 5) / (27 * i - 16)

/-- The number `ρ_i`, for a graph `H_i` with chromatic number `r`. -/
noncomputable def specRatio (r i : ℕ) : ℝ := 1 - 1 / (1 / (1 - vegaRatio i) + r - 3)

theorem vegaRatio_lt_one {i : ℕ} (hi : 2 ≤ i) : vegaRatio i < 1 := by
  have : (2 : ℝ) ≤ i := by exact_mod_cast hi
  rw [vegaRatio, div_lt_one (by linarith)]
  linarith

/-- The last inequality of **Proposition 6**. -/
theorem lt_specRatio {r i : ℕ} (hr : 4 ≤ r) (hi : 2 ≤ i) :
    ((2 * r - 5) / (2 * r - 3) : ℝ) < specRatio r i := by
  have h1 : 1 / 3 < vegaRatio i := third_lt_ratio hi
  have h2 := vegaRatio_lt_one hi
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have h3 : 3 / 2 < 1 / (1 - vegaRatio i) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have h4 : ((2 * r - 5) / (2 * r - 3) : ℝ) = 1 - 1 / (3 / 2 + r - 3) := by
    have h5 : (2 * r - 3 : ℝ) ≠ 0 := by linarith
    have h6 : (3 / 2 + r - 3 : ℝ) = (2 * r - 3) / 2 := by ring
    rw [h6]
    field_simp
    ring
  rw [h4, specRatio]
  have : 1 / (1 / (1 - vegaRatio i) + r - 3) < 1 / (3 / 2 + r - 3) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  linarith

/-- Every homomorphism from `H_i` to `K_{r-3} ∨ Υ_i` maps three vertices to `x`. -/
theorem three_le_card_x {m i : ℕ} (hi : 2 ≤ i) (f : specGraph m i →g joinClique (m + 1) (vega i)) :
    3 ≤ (univ.filter fun u => f u = .inr (.inr (.inr false))).card := by
  classical
  obtain ⟨φ, hφ⟩ := exists_restrict hi (vega_cliqueFree i) f
  have key : ∀ s : Fin 3, ∃ z : VegaVertex i × Fin 3, φ (z, s) = .inr (.inr false) := by
    intro s
    by_contra! hs
    have h1 := card_of_vega_hom hi (Q := (vega i).induce {v | v ≠ .inr (.inr false)})
      ((vega_cliqueFree i).comap (Embedding.induce _).toCopy.isContained)
      ⟨fun z => ⟨φ (z, s), hs z⟩, fun h => φ.map_adj h⟩
    have h2 : Fintype.card {v : VegaVertex i | v ≠ .inr (.inr false)} <
        Fintype.card (VegaVertex i) := Fintype.card_subtype_lt (x := .inr (.inr false)) (by simp)
    rw [card_vegaVertex hi] at h2
    omega
  choose z hz using key
  calc 3 = (univ : Finset (Fin 3)).card := by simp
    _ ≤ _ := card_le_card_of_injOn (fun s => .inr (.inl (z s, s)))
      (fun s _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [hφ, hz]⟩)) fun s _ s' _ h => by
        simpa using congrArg (fun u => u.elim (fun _ => 0) (Sum.elim Prod.snd fun _ => 0)) h

/-- **Proposition 6.** -/
theorem prop_6 (m : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    specRatio (m + 4) i ≤ linRemovalThreshold (specGraph m i) := by
  classical
  have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
  set t := vegaRatio i with ht
  have ht1 : 0 < 1 - t := by linarith [vegaRatio_lt_one hi]
  set E := 1 / (1 - t) with hE
  have hE0 : 0 < E := by positivity
  set κ := 1 / (E + (m + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hρ : specRatio (m + 4) i = 1 - κ := by
    rw [specRatio, hκ]
    push_cast
    congr 2
    ring
  have hκE : κ * E + (m + 1) * κ = 1 := by
    rw [hκ]
    field_simp
  have hEt : E * (1 - t) = 1 := by
    rw [hE]
    field_simp
  have hD : (0 : ℝ) < 27 * i - 16 := by linarith
  have hsum : ∑ v, (vegaWeight i v : ℝ) = 27 * i - 16 := by
    rw [← Nat.cast_sum, sum_vegaWeight hi, Nat.cast_sub (by omega)]
    push_cast
    ring
  let θ' : VegaVertex i → ℝ := fun v => vegaWeight i v * (κ * E / (27 * i - 16))
  have hθ' : ∑ v, θ' v = κ * E := by
    rw [← sum_mul, hsum]
    field_simp
  let θ : Fin (m + 1) ⊕ VegaVertex i → ℝ := Sum.elim (fun _ => κ) θ'
  have h0 : ∀ v, θ v = 0 ↔ v = .inr (.inr (.inr false)) := by
    have hq : (κ * E / (27 * i - 16)) ≠ 0 := by positivity
    have hw : ∀ v, vegaWeight i v = 0 ↔ v = .inr (.inr false) := by
      rintro (j | (s | s) | b)
      · simp only [vegaWeight, gammaWeight]
        split_ifs <;> simp
      · fin_cases s <;> simp [vegaWeight] <;> omega
      · fin_cases s <;> simp [vegaWeight] <;> omega
      · cases b <;> simp [vegaWeight]
    rintro (j | v)
    · simp [θ, hκ0.ne']
    · simp only [θ, θ', Sum.elim_inr, mul_eq_zero, hq, or_false, Nat.cast_eq_zero, hw,
        Sum.inr.injEq]
  obtain ⟨f₀, -⟩ := critGraph_hom (m := m) (c := fun x : (VegaVertex i × Fin 3) × Fin 3 => x.1.2)
    (q := ((.inr (.inr true), 0), 0)) (J := vegaTriple i) (Q := vega i)
    ⟨fun x => x.1.1, fun h => h.1⟩
  refine le_linRemovalThreshold_of_template (joinClique (m + 1) (vega i)) θ ?_ ?_ ?_ f₀ fun f => ?_
  · rintro (j | v)
    · exact hκ0.le
    · exact mul_nonneg (Nat.cast_nonneg _) (by positivity)
  · rw [Fintype.sum_sum_type]
    simp only [θ, Sum.elim_inl, Sum.elim_inr, hθ', sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    linarith
  · rw [hρ]
    rintro (j | v)
    · rw [sum_filter, Fintype.sum_sum_type]
      have h1 : ∑ x : Fin (m + 1), (if (joinClique (m + 1) (vega i)).Adj (.inl j) (.inl x) then
          θ (.inl x) else 0) = m * κ := by
        simp only [joinClique_inl_inl, θ, Sum.elim_inl]
        rw [← sum_filter, sum_const, filter_ne, card_erase_of_mem (mem_univ _), card_univ,
          Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [h1]
      simp only [joinClique_inl_inr, ite_true, θ, Sum.elim_inr, hθ']
      linarith
    · rw [sum_filter, Fintype.sum_sum_type]
      simp only [joinClique_inr_inl, ite_true, θ, Sum.elim_inl, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, joinClique_inr_inr, Sum.elim_inr]
      rw [← sum_filter]
      have h1 : (9 * i - 5 : ℝ) ≤ ∑ w with (vega i).Adj v w, (vegaWeight i w : ℝ) := by
        have := le_sum_vegaWeight hi v
        have h2 : ((9 * i - 5 : ℕ) : ℝ) = 9 * i - 5 := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
        rw [← h2, ← Nat.cast_sum, Nat.cast_le]
        convert this
      have h2 : t * (κ * E) ≤ ∑ w with (vega i).Adj v w, θ' w := by
        rw [← sum_mul]
        calc t * (κ * E) = (9 * i - 5) * (κ * E / (27 * i - 16)) := by
              rw [ht, vegaRatio]
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : t * (κ * E) = κ * E - κ := by
        have : κ * (E * (1 - t)) = κ := by rw [hEt, mul_one]
        linarith
      push_cast
      linarith
  · refine (three_le_card_x hi f).trans (le_of_eq ?_)
    congr 1
    ext u
    simp only [mem_filter, h0]

end FoxWigdersonRemovalThresholds
