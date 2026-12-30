import Conjectures.MultiWordRepresentability.Random
import Conjectures.MultiWordRepresentability.Selection
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Theorem 1

There are triangle-free minimal non-word-representable graphs with arbitrarily large
fractional chromatic number.

The parameters differ from those in the written proof. With `D = t ^ 8` and `τ = t ^ 2` the
graph has `n = 16 D ^ (2 τ + 1)` vertices and edge probability `D / n`, and two disjoint sets of
`t n / D` vertices are joined by an edge.
-/

namespace MultiWordRepresentability

open Finset SimpleGraph Relation

universe u

/-- **(F4)** If `G` has a proper colouring with `m` colours and no cycle of length at most `m`,
then `G` is word-representable: all edges are directed to the larger colour. -/
theorem semi_of_no_short_cycle {V : Type u} {G : SimpleGraph V} {m : ℕ} (hc : G.Colorable m)
    (hG : ∀ l, 3 ≤ l → l ≤ m → ∀ v : Fin l → V, ¬ IsCyc G v) : Semi G := by
  obtain ⟨C⟩ := hc
  let D : V → V → Prop := fun x y => G.Adj x y ∧ C x < C y
  have mono : ∀ {x y}, TransGen D x y → C x < C y := by
    intro x y h
    induction h with
    | single h => exact h.2
    | tail _ h ih => exact ih.trans h.2
  refine ⟨D, fun x y => ⟨fun h => ?_, ?_⟩, fun x h => lt_irrefl _ (mono h), ?_⟩
  · exact (lt_or_gt_of_ne (C.valid h)).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h.symm, h'⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1.symm
  · intro p hp a b ha hb hab
    have hlt : p.Pairwise fun x y => C x < C y :=
      (List.isChain_iff_pairwise.1 (hp.imp fun _ _ h => h.2))
    by_cases h3 : 3 ≤ p.length
    · exfalso
      have hinj : Function.Injective fun i : Fin p.length => C p[i] := by
        have : StrictMono fun i : Fin p.length => C p[i] := fun i j hij =>
          List.pairwise_iff_getElem.1 hlt i j i.2 j.2 hij
        exact this.injective
      have hle : p.length ≤ m := by simpa using Fintype.card_le_of_injective _ hinj
      refine hG _ h3 hle (fun i => p[i]) ⟨fun i j h => hinj (congrArg C h), fun i => ?_⟩
      unfold nxt
      split_ifs with hi
      · exact (List.isChain_iff_getElem.1 hp i hi).1
      · have h1 : p[i] = b := by
          rw [List.getLast?_eq_getElem?] at hb
          have : i.val = p.length - 1 := by have := i.2; omega
          simp only [Fin.getElem_fin, this]
          exact (List.getElem?_eq_some_iff.1 hb).2
        have h2 : p[0] = a := by
          rw [List.head?_eq_getElem?] at ha
          exact (List.getElem?_eq_some_iff.1 ha).2
        simp only [Fin.getElem_fin] at h1 ⊢
        rw [h1, h2]
        exact hab.1.symm
    · match p, hp with
      | [], _ => simp
      | [x], _ => simp
      | [x, y], hp => simpa using hp
      | _ :: _ :: _ :: _, _ => simp at h3

theorem triangleFree_of_no_cycle {V : Type u} {G : SimpleGraph V}
    (hG : ∀ v : Fin 3 → V, ¬ IsCyc G v) : G.CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨a, b, c, h1, h2, h3, -⟩ := is3Clique_iff.1 ht
  refine hG ![a, b, c] ⟨?_, ?_⟩
  · intro i j
    have := h1.ne; have := h2.ne; have := h3.ne
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i
    · exact h1
    · exact h3
    · exact h2.symm

open Classical in
/-- The deterministic conclusion from the three properties of the random graph. -/
theorem exists_minimal_of_graph {n s τ m : ℕ} (G : SimpleGraph (Fin n)) (hτ : 2 ≤ τ)
    (hd : EdgeDense G s) (hs : 1 ≤ s)
    (hsp : ∀ S : Finset (Fin n), S.Nonempty → #S ≤ m →
      ∃ x ∈ S, #(S.filter fun y => G.Adj x y) < 2 * τ)
    (W : Finset (Fin n))
    (hcyc : ∀ l, 3 ≤ l → l ≤ 2 * τ → ∀ v : Fin l → Fin n, (∀ i, v i ∈ W) → ¬ IsCyc G v)
    {h K : ℕ} (hh : 1 ≤ h) (hK : 1 ≤ K) (hKh : s ≤ K ^ h)
    (hn : (2 * h + 1) * ((2 * K + 2) * s) ≤ #W) :
    ∃ (V : Type) (_ : Finite V) (M : SimpleGraph V), M.CliqueFree 3 ∧ IsMinimalNonWordRep M ∧
      (m : ℝ) / (2 * s) ≤ chif M := by
  classical
  have hW : ¬ Semi (G.induce (W : Set (Fin n))) := by
    refine not_semi_of_edgeDense (s := s) ?_ ?_ hh hs hK hKh (by simpa using hn)
    · intro X Y hXY hX hY
      obtain ⟨x, hx, y, hy, hxy⟩ := hd (X.map (Function.Embedding.subtype _))
        (Y.map (Function.Embedding.subtype _)) ((disjoint_map _).2 hXY) (by simpa using hX)
        (by simpa using hY)
      obtain ⟨x, hx', rfl⟩ := mem_map.1 hx
      obtain ⟨y, hy', rfl⟩ := mem_map.1 hy
      exact ⟨x, hx', y, hy', hxy⟩
    · refine triangleFree_of_no_cycle fun v hv => ?_
      exact hcyc 3 le_rfl (by omega) (fun i => (v i).1) (fun i => (v i).2)
        ⟨Subtype.val_injective.comp hv.1, hv.2⟩
  obtain ⟨M, hM, hmin⟩ := exists_min_image
    (W.powerset.filter fun M : Finset (Fin n) => ¬ Semi (G.induce (M : Set (Fin n)))) card
    ⟨W, mem_filter.2 ⟨mem_powerset_self W, hW⟩⟩
  obtain ⟨hMW, hMs⟩ := mem_filter.1 hM
  have hMW := mem_powerset.1 hMW
  have hcycM : ∀ l, 3 ≤ l → l ≤ 2 * τ → ∀ v : Fin l → (M : Set (Fin n)),
      ¬ IsCyc (G.induce (M : Set (Fin n))) v := fun l h1 h2 v hv =>
    hcyc l h1 h2 (fun i => (v i).1) (fun i => hMW (v i).2)
      ⟨Subtype.val_injective.comp hv.1, hv.2⟩
  refine ⟨_, inferInstance, G.induce (M : Set (Fin n)),
    triangleFree_of_no_cycle (hcycM 3 le_rfl (by omega)), ⟨?_, fun A hA => ?_⟩, ?_⟩
  · rwa [isWordRep_iff_semi]
  · rw [isWordRep_iff_semi]
    let B : Finset (Fin n) :=
      M.filter fun x => ∃ h : x ∈ (M : Set (Fin n)), (⟨x, h⟩ : (M : Set _)) ∈ A
    have hBM : B ⊂ M := by
      refine (filter_subset _ _).ssubset_of_ne fun h => hA (Set.eq_univ_of_forall fun x => ?_)
      have hx : x.1 ∈ B := (Finset.ext_iff.1 h x.1).2 x.2
      exact (mem_filter.1 hx).2.snd
    have hB : Semi (G.induce (B : Set (Fin n))) := by
      by_contra hB
      have := hmin B (mem_filter.2 ⟨mem_powerset.2 (hBM.subset.trans hMW), hB⟩)
      exact absurd (card_lt_card hBM) (not_lt.2 this)
    exact hB.comap fun x : A => (⟨x.1.1, mem_filter.2 ⟨x.1.2, x.1.2, x.2⟩⟩ : (B : Set (Fin n)))
  · -- `M` has no colouring with `2 τ` colours, so it is large; independent sets are small
    have hMc : m < #M := by
      by_contra hle
      push Not at hle
      refine hMs (semi_of_no_short_cycle (m := 2 * τ) ?_ hcycM)
      refine FractionalErdosHajnal.colorable_of_degenerate _ _ fun S hS => ?_
      obtain ⟨x, hx, hdeg⟩ := hsp (S.map (Function.Embedding.subtype _)) (hS.map)
        (by
          rw [card_map]
          refine le_trans (card_le_univ S) ?_
          simpa using hle)
      obtain ⟨x, hx', rfl⟩ := mem_map.1 hx
      refine ⟨x, hx', ?_⟩
      rw [filter_map, card_map] at hdeg
      exact hdeg
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have h1 := FractionalErdosHajnal.le_fracChromaticNumber (G.induce (M : Set (Fin n)))
      (fun _ => 1) (fun _ => zero_le_one) (2 * s) (by positivity) fun I hI => by
        rw [sum_const, nsmul_eq_mul, mul_one]
        by_contra hlt
        push Not at hlt
        have hlt' : 2 * s < #I := by exact_mod_cast hlt
        obtain ⟨X, hXI, hX⟩ := exists_subset_card_eq (s := I) (n := s) (by omega)
        obtain ⟨x, hx, y, hy, hxy⟩ := hd (X.map (Function.Embedding.subtype _))
          ((I \ X).map (Function.Embedding.subtype _)) ((disjoint_map _).2 disjoint_sdiff)
          (by rw [card_map, hX]) (by
            rw [card_map]
            have := card_sdiff_add_card_eq_card hXI
            omega)
        obtain ⟨x, hx', rfl⟩ := mem_map.1 hx
        obtain ⟨y, hy', rfl⟩ := mem_map.1 hy
        exact hI (hXI hx') (sdiff_subset hy') (fun h => hxy.ne (congrArg _ h)) hxy
    refine le_trans ?_ h1
    gcongr
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
    have : Fintype.card (M : Set (Fin n)) = #M := by simp
    rw [this]
    exact_mod_cast hMc.le

open Classical in
/-- The probabilistic step: a graph with the three properties exists. -/
theorem exists_graph {D q t τ : ℕ} (hD : 2 ≤ D) (hτ : 2 ≤ τ) (ht : 1 ≤ t)
    (hq : q = 16 * D ^ (2 * τ))
    (h1 : 9 * (D : ℝ) ^ 2 * Real.exp (-t) ≤ 1 / 4) (h2 : 9 * (D : ℝ) / 2 ^ τ ≤ 1 / 8) :
    ∃ G : SimpleGraph (Fin (D * q)), EdgeDense G (t * q) ∧
      (∀ S : Finset (Fin (D * q)), S.Nonempty → 4 * #S ≤ τ * q →
        ∃ x ∈ S, #(S.filter fun y => G.Adj x y) < 2 * τ) ∧
      ∃ W : Finset (Fin (D * q)), D * q ≤ 2 * #W ∧
        ∀ l, 3 ≤ l → l ≤ 2 * τ → ∀ v : Fin l → Fin (D * q), (∀ i, v i ∈ W) → ¬ IsCyc G v := by
  classical
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : (0 : ℝ) < q := by exact_mod_cast hq0
  have hDr : (2 : ℝ) ≤ D := by exact_mod_cast hD
  let n := D * q
  have hn : (0 : ℝ) < (n : ℕ) := by
    simp only [n]; push_cast; positivity
  -- all cycles of length between `3` and `2 τ`
  let I : Finset (Σ l : ℕ, Fin l → Fin n) := (Icc 3 (2 * τ)).sigma fun _ => univ
  let A : (Sym2 (Fin n) → Fin q) → Prop := fun ω => ¬ EdgeDense (gr ω) (t * q)
  let B : (Sym2 (Fin n) → Fin q) → Prop := fun ω =>
    ∃ S : Finset (Fin n), S.Nonempty ∧ 4 * #S ≤ τ * q ∧ Heavy ω τ S
  let C : (Sym2 (Fin n) → Fin q) → Prop := fun ω =>
    ∃ T ⊆ I, (∀ i ∈ T, IsCyc (gr ω) i.2) ∧ n ≤ 2 * #T
  have hA : pr A ≤ 1 / 4 := (pr_not_edgeDense hq0 _).trans (estimate_dense hq0 ht h1)
  have hB : pr B ≤ 1 / 4 := by
    set ρ : ℝ := 9 * D / 2 ^ τ with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    let g : ℕ → ℝ := fun a => if 1 ≤ a ∧ 4 * a ≤ τ * q then
      ((a.choose 2).choose (τ * a) : ℝ) * (1 / (q : ℝ)) ^ (τ * a) else 0
    have hg0 : ∀ a, 0 ≤ g a := fun a => by simp only [g]; split_ifs <;> positivity
    calc pr B ≤ ∑ S ∈ (univ : Finset (Fin n)).powerset with S.Nonempty ∧ 4 * #S ≤ τ * q,
          pr (fun ω => Heavy ω τ S) := pr_le_sum _ _ _ fun ω ⟨S, h1, h2, h3⟩ =>
            ⟨S, mem_filter.2 ⟨by simp, h1, h2⟩, h3⟩
      _ ≤ ∑ S ∈ (univ : Finset (Fin n)).powerset with S.Nonempty ∧ 4 * #S ≤ τ * q, g #S := by
          refine sum_le_sum fun S hS => ?_
          obtain ⟨-, h1, h2⟩ := mem_filter.1 hS
          simp only [g]
          rw [ite_eq_left ⟨h1.card_pos, h2⟩]
          exact pr_heavy hq0 τ S
      _ ≤ ∑ S ∈ (univ : Finset (Fin n)).powerset, g #S :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hg0 _
      _ = ∑ a ∈ range (n + 1), (n.choose a : ℝ) * g a := by
          rw [sum_powerset_apply_card]
          simp [nsmul_eq_mul]
      _ = ∑ a ∈ range n, (n.choose (a + 1) : ℝ) * g (a + 1) := by
          rw [sum_range_succ']
          simp [g]
      _ ≤ ∑ a ∈ range n, ρ * (1 / 2) ^ a := by
          refine sum_le_sum fun a _ => ?_
          simp only [g]
          split_ifs with h
          · refine (estimate_heavy_term hq0 h.1 (by omega) h.2).trans ?_
            rw [← hρ, pow_succ']
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 (by linarith) a) hρ0
          · rw [mul_zero]; positivity
      _ = ρ * ∑ a ∈ range n, (1 / 2 : ℝ) ^ a := by rw [mul_sum]
      _ ≤ ρ * 2 := by
          gcongr
          exact sum_geometric_two_le n
      _ ≤ 1 / 4 := by linarith
  have hC : pr C ≤ 1 / 8 := by
    have h := pr_markov I (fun i ω => IsCyc (gr ω) i.2) n C fun ω h => h
    have h3 : ∑ i ∈ I, pr (fun ω : Sym2 (Fin n) → Fin q => IsCyc (gr ω) i.2) ≤
        (D : ℝ) ^ (2 * τ + 1) := by
      rw [sum_sigma]
      calc _ ≤ ∑ l ∈ Icc 3 (2 * τ), ∑ _v : Fin l → Fin n, (1 / (q : ℝ)) ^ l :=
            sum_le_sum fun l hl => sum_le_sum fun v _ => pr_isCyc hq0 (mem_Icc.1 hl).1 v
        _ = ∑ l ∈ Icc 3 (2 * τ), (D : ℝ) ^ l := by
            refine sum_congr rfl fun l _ => ?_
            rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
            congr 1
            simp only [n]
            push_cast
            field_simp
        _ ≤ (D : ℝ) ^ (2 * τ + 1) := by
            have := Nat.geomSum_lt (s := Icc 3 (2 * τ)) (n := 2 * τ + 1) hD fun k hk => by
              have := (mem_Icc.1 hk).2
              omega
            exact_mod_cast this.le
    have h4 : (n : ℝ) = 16 * (D : ℝ) ^ (2 * τ + 1) := by
      simp only [n, hq]
      push_cast
      ring
    have h5 : pr C * n ≤ 1 / 8 * n := by
      rw [h4] at h ⊢
      linarith
    exact le_of_mul_le_mul_right h5 hn
  obtain ⟨ω, hA, hB, hC⟩ := exists_of_pr hq0 A B C (by linarith)
  refine ⟨gr ω, not_not.1 hA, fun S hS hc => ?_, ?_⟩
  · by_contra h
    push Not at h
    exact hB ⟨S, hS, hc, fun x hx => by
      convert h x hx
      exact Iff.rfl⟩
  · let T := I.filter fun i => IsCyc (gr ω) i.2
    let X := T.biUnion fun i => if h : 0 < i.1 then {i.2 ⟨0, h⟩} else ∅
    have hT : 2 * #T < n := by
      by_contra h
      exact hC ⟨T, filter_subset _ _, fun i hi => (mem_filter.1 hi).2, not_lt.1 h⟩
    have hX : #X ≤ #T := by
      refine card_biUnion_le.trans ?_
      calc _ ≤ ∑ _i ∈ T, 1 := sum_le_sum fun i _ => by split_ifs <;> simp
        _ = #T := by simp
    refine ⟨Xᶜ, ?_, fun l h3 hl v hv hcyc => ?_⟩
    · rw [card_compl, Fintype.card_fin]
      change n ≤ 2 * (n - #X)
      omega
    · refine mem_compl.1 (hv ⟨0, by omega⟩) (mem_biUnion.2 ⟨⟨l, v⟩, mem_filter.2
        ⟨mem_sigma.2 ⟨mem_Icc.2 ⟨h3, hl⟩, mem_univ _⟩, hcyc⟩, ?_⟩)
      rw [dite_eq_left (by omega : 0 < l)]
      exact mem_singleton_self _

/-- **Theorem 1.** For every `K` there is a finite triangle-free minimal
non-word-representable graph `M` with `χ_f(M) ≥ K`. -/
theorem exists_minimal_nonWordRep (K : ℝ) :
    ∃ (V : Type) (_ : Finite V) (M : SimpleGraph V), M.CliqueFree 3 ∧ IsMinimalNonWordRep M ∧
      K ≤ chif M := by
  have e1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 16
  have e1 := e1.comp tendsto_natCast_atTop_atTop
  have e2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8
  have e2 := e2.comp tendsto_natCast_atTop_atTop
  have e1 := e1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 36 by norm_num))
  have e2 := e2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 72 by norm_num))
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := (e1.and (e2.and ((Filter.eventually_ge_atTop 100).and
    (tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (8 * K + 1)))))).exists
  simp only [Function.comp_apply] at ht1 ht2
  have htr : (100 : ℝ) ≤ t := by exact_mod_cast ht3
  set q := 16 * (t ^ 8) ^ (2 * t ^ 2) with hq
  have hq0 : 0 < q := by positivity
  have hD : 2 ≤ t ^ 8 := by
    calc 2 ≤ t := by omega
      _ ≤ t ^ 8 := Nat.le_self_pow (by norm_num) t
  have hτ : 2 ≤ t ^ 2 := by nlinarith
  obtain ⟨G, hd, hsp, W, hW, hcyc⟩ := exists_graph (D := t ^ 8) (q := q) (t := t) (τ := t ^ 2)
    hD hτ (by omega) hq (by push_cast; rw [← pow_mul]; linarith) (by
      have h1 : Real.exp t ≤ 2 ^ t ^ 2 := by
        have : Real.exp t ≤ 4 ^ t := by
          rw [← Real.exp_one_pow]
          gcongr
          linarith [Real.exp_one_lt_three]
        refine this.trans ?_
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
      rw [Real.exp_neg, ← div_eq_mul_inv] at ht2
      push_cast
      calc 9 * (t : ℝ) ^ 8 / 2 ^ t ^ 2 ≤ 9 * t ^ 8 / Real.exp t := by gcongr
        _ = 9 * (t ^ 8 / Real.exp t) := by ring
        _ ≤ 1 / 8 := by linarith)
  obtain ⟨V, hV, M, h1, h2, h3⟩ := exists_minimal_of_graph (m := t ^ 2 * q / 4) G hτ hd
    (Nat.mul_pos (by omega) hq0) (fun S hS hc => hsp S hS (by omega)) W hcyc
    (h := 4 * t ^ 2 + 1) (K := t ^ 4) (by omega) (Nat.pow_pos (by omega)) (by
      calc t * q = 16 * t ^ (16 * t ^ 2 + 1) := by rw [hq, ← pow_mul]; ring
        _ ≤ t ^ 2 * t ^ (16 * t ^ 2 + 1) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = t ^ (16 * t ^ 2 + 3) := by ring
        _ ≤ t ^ (4 * (4 * t ^ 2 + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = _ := by rw [pow_mul]) (by
      have h1 : 2 * ((2 * (4 * t ^ 2 + 1) + 1) * ((2 * t ^ 4 + 2) * t)) ≤ t ^ 8 := by
        have a1 : 2 * (4 * t ^ 2 + 1) + 1 ≤ 9 * t ^ 2 := by nlinarith
        have a2 : 2 * t ^ 4 + 2 ≤ 3 * t ^ 4 := by
          have : 2 ≤ t ^ 4 := (by omega : 2 ≤ t).trans (Nat.le_self_pow (by norm_num) t)
          omega
        calc _ ≤ 2 * ((9 * t ^ 2) * ((3 * t ^ 4) * t)) := by gcongr
          _ = 54 * t ^ 7 := by ring
          _ ≤ t * t ^ 7 := Nat.mul_le_mul_right _ (by omega)
          _ = t ^ 8 := by ring
      have h2 := Nat.mul_le_mul_right q h1
      have h3 : 2 * ((2 * (4 * t ^ 2 + 1) + 1) * ((2 * t ^ 4 + 2) * t)) * q =
        2 * ((2 * (4 * t ^ 2 + 1) + 1) * ((2 * t ^ 4 + 2) * (t * q))) := by ring
      omega)
  refine ⟨V, hV, M, h1, h2, le_trans ?_ h3⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have h4 : (t : ℝ) ^ 2 * q / 4 - 1 ≤ ((t ^ 2 * q / 4 : ℕ) : ℝ) := by
    have : t ^ 2 * q ≤ 4 * (t ^ 2 * q / 4) + 4 := by omega
    have : ((t ^ 2 * q : ℕ) : ℝ) ≤ ((4 * (t ^ 2 * q / 4) + 4 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  have ht4 : 8 * K + 1 ≤ t := ht4
  rw [le_div_iff₀ (by push_cast; positivity)]
  refine le_trans ?_ h4
  push_cast
  have h5 : (0 : ℝ) < t * q := by positivity
  have h6 := mul_le_mul_of_nonneg_right ht4 h5.le
  nlinarith [mul_le_mul htr hq1 (by norm_num) (by linarith)]

end MultiWordRepresentability
