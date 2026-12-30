import Conjectures.OrderedStarCliques.Stability

/-!
# Theorem 2 for every number of layers
-/

namespace OrderedStarCliques

open Finset

/-! ### Transport to `Fin n` -/

section transport
variable {V W : Type*} [Fintype V] [Fintype W]

open scoped Classical in
theorem gDist_comap (e : V ≃ W) (G H : SimpleGraph W) :
    gDist (G.comap e) (H.comap e) = gDist G H := by
  classical
  have h1 := two_mul_gDist G H
  have h2 := two_mul_gDist (G.comap e) (H.comap e)
  have h3 : (univ.filter fun z : V × V => ¬ ((G.comap e).Adj z.1 z.2 ↔ (H.comap e).Adj z.1 z.2)).card =
      (univ.filter fun z : W × W => ¬ (G.Adj z.1 z.2 ↔ H.Adj z.1 z.2)).card := by
    refine card_equiv (e.prodCongr e) fun z => ?_
    simp [SimpleGraph.comap_adj]
  have h4 : 2 * gDist (G.comap e) (H.comap e) = 2 * gDist G H :=
    h2.trans (Eq.trans (by convert h3) h1.symm)
  omega

theorem ncard_comap (e : V ≃ W) (G : SimpleGraph W) :
    (G.comap e).edgeSet.ncard = G.edgeSet.ncard := by
  classical
  rw [ncard_edgeSet, ncard_edgeSet]
  exact (SimpleGraph.Iso.comap e G).card_edgeFinset_eq

theorem Balanced.comp {h : ℕ} {p : W → Fin h} (hp : Balanced p) (e : V ≃ W) : Balanced (p ∘ e) := by
  classical
  have : ∀ a, (univ.filter fun x => (p ∘ e) x = a).card = (univ.filter fun x => p x = a).card :=
    fun a => card_equiv e fun x => by simp
  intro a b; rw [this, this]; exact hp a b

/-- The case `s = q`. -/
theorem stability_eq {κ : Type*} [Fintype κ] {q : ℕ} (hq : 2 ≤ q) (hκ : Fintype.card κ = q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ n₀ : ℕ, ∀ (V : Type*) [Fintype V], n₀ ≤ Fintype.card V → ∀ G : κ → SimpleGraph V,
      ¬ HasOrderedPattern q G →
      (q * SimpleGraph.turanNumber (Fintype.card V) q : ℝ) - δ * (Fintype.card V : ℝ) ^ 2 ≤
        totalEdges G →
      ∃ h, 1 ≤ h ∧ h ≤ q ∧ ∃ (p : V → Fin h) (I : Finset κ), Balanced p ∧ I.card = h ∧
        (sysDist G (modelSys p I) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨δ, hδ, n₀, H⟩ := stability_eq_fin hq hκ hε
  refine ⟨δ, hδ, n₀, fun V _ hV G hG hnear => ?_⟩
  let e := Fintype.equivFin V
  obtain ⟨h, h1, h2, p, I, h3, h4, h5⟩ := H (Fintype.card V) hV (fun i => (G i).comap e.symm)
    (not_hasOrderedPattern_comap hG e.symm) (by
      refine hnear.trans_eq ?_
      unfold totalEdges
      simp only [ncard_comap])
  refine ⟨h, h1, h2, p ∘ e, I, h3.comp e, h4, ?_⟩
  refine le_of_eq_of_le ?_ h5
  unfold sysDist
  push_cast
  refine sum_congr rfl fun i _ => ?_
  have h6 : modelSys (p ∘ e) I i = (modelSys p I i).comap e := by
    ext x y; simp [modelSys]
  have h7 : G i = ((G i).comap e.symm).comap e := by
    ext x y; simp
  have h8 := gDist_comap e ((G i).comap e.symm) (modelSys p I i)
  rw [← h6, ← h7] at h8
  unfold gDist at h8
  exact_mod_cast h8

end transport

/-! ### The models themselves -/

section models
variable {V ι : Type*}

/-- The models have no ordered pattern: a star in a partite layer has its center at the last
occurrence of its part. -/
theorem modelSys_free [Fintype ι] [DecidableEq ι] {q h : ℕ} (p : V → Fin h) {I : Finset ι}
    (hI : Iᶜ.card + h ≤ q) : ¬ HasOrderedPattern q (modelSys p I) := by
  classical
  rintro ⟨w, c, hw, hc, ha⟩
  let J : Finset (Fin q) := univ.filter fun i => c i ∈ I
  have hJ : h ≤ J.card := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin q))) (fun i => c i ∈ I)
    have h2 : (univ.filter fun i => ¬ c i ∈ I).card ≤ Iᶜ.card :=
      card_le_card_of_injOn c (fun i hi => by simpa using hi) hc.injOn
    rw [card_univ, Fintype.card_fin] at h1
    change J.card + _ = q at h1
    omega
  let T : Finset (Fin (q + 1)) := insert (Fin.last q) (J.map Fin.castSuccEmb)
  have hT : T.card = J.card + 1 := by
    rw [card_insert_of_notMem, card_map]
    simp only [mem_map, not_exists, not_and]
    intro i _ hi; exact (Fin.castSucc_lt_last i).ne hi
  obtain ⟨a, ha', b, hb', hab, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := T)
    (t := (univ : Finset (Fin h))) (f := fun i => p (w i))
    (by rw [hT, card_univ, Fintype.card_fin]; omega) (fun _ _ => mem_univ _)
  have key : ∀ a ∈ T, ∀ b ∈ T, a < b → p (w a) ≠ p (w b) := by
    intro a ha₁ b _ hlt
    rcases mem_insert.1 ha₁ with rfl | ha₁
    · exact absurd hlt (not_lt.2 (Fin.le_last _))
    · obtain ⟨i, hi, rfl⟩ := mem_map.1 ha₁
      exact (ha i b hlt).2 (mem_filter.1 hi).2
  rcases lt_or_gt_of_ne hab with h1 | h1
  · exact key a ha' b hb' h1 he
  · exact key b hb' a ha' h1 he.symm

variable [Fintype V]

theorem two_mul_top : 2 * ((⊤ : SimpleGraph V).edgeSet.ncard : ℝ) =
    (Fintype.card V : ℝ) ^ 2 - Fintype.card V := by
  classical
  have h1 : (⊤ : SimpleGraph V).edgeSet.ncard = (Fintype.card V).choose 2 := by
    rw [ncard_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  rw [h1, Nat.cast_choose_two]; ring

omit [Fintype V] in
theorem modelSys_notMem {h : ℕ} (p : V → Fin h) {I : Finset ι} {i : ι} (hi : i ∉ I) :
    modelSys p I i = ⊤ := by
  ext x y; simp [modelSys, hi]

theorem two_mul_turan_real {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (2 * q * SimpleGraph.turanNumber n q : ℝ) ≤ (q - 1) * (n : ℝ) ^ 2 ∧
    (q - 1) * (n : ℝ) ^ 2 - q ^ 2 ≤ 2 * q * SimpleGraph.turanNumber n q := by
  have h1 := two_mul_turan hq n
  have h2 := phi_le q n
  have h3 : (2 * q * SimpleGraph.turanNumber n q + ((n : ℝ) ^ 2 + phi q n)) = q * (n : ℝ) ^ 2 := by
    exact_mod_cast h1
  have h4 : (phi q n : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast h2
  have h5 : (0 : ℝ) ≤ phi q n := Nat.cast_nonneg _
  constructor <;> linarith

/-- The size of a balanced complete `h`-partite graph. -/
theorem modelSys_mem_size {h : ℕ} (hh : 1 ≤ h) {p : V → Fin h} (hp : Balanced p) {I : Finset ι}
    {i : ι} (hi : i ∈ I) :
    2 * h * ((modelSys p I i).edgeSet.ncard : ℝ) ≤ (h - 1) * (Fintype.card V : ℝ) ^ 2 ∧
    (h - 1) * (Fintype.card V : ℝ) ^ 2 - h * Fintype.card V ≤
      2 * h * (modelSys p I i).edgeSet.ncard := by
  classical
  set n := Fintype.card V
  constructor
  · have h1 : (modelSys p I i).CliqueFree (h + 1) := by
      intro K hK
      obtain ⟨x, hx, y, hy, hxy, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
        (s := K) (t := (univ : Finset (Fin h))) (by rw [hK.card_eq]; simp) (f := p)
        (fun _ _ => mem_univ _)
      exact (hK.isClique hx hy hxy).2 hi he
    have h2 := h1.card_edgeFinset_le
    rw [← ncard_edgeSet] at h2
    have h3 : ((modelSys p I i).edgeSet.ncard : ℝ) ≤ SimpleGraph.turanNumber n h := by
      exact_mod_cast h2
    have h4 := (two_mul_turan_real hh n).1
    have h5 : (0 : ℝ) ≤ 2 * h := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h5]
  · let a : Fin h → ℕ := fun j => (univ.filter fun x => p x = j).card
    have hsum : ∑ j, a j = n := by
      rw [← card_eq_sum_card_fiberwise (f := p) (s := univ) (t := univ) (fun _ _ => mem_univ _)]
      exact card_univ
    have ha : ∀ j, h * a j ≤ n + h := by
      intro j
      calc h * a j = ∑ _k : Fin h, a j := by simp
        _ ≤ ∑ k, (a k + 1) := sum_le_sum fun k _ => hp j k
        _ = n + h := by rw [sum_add_distrib, hsum]; simp
    have h1 : 2 * (modelSys p I i).edgeSet.ncard + ∑ x, a (p x) = n * n := by
      rw [two_mul_edges, ← sum_add_distrib]
      have : ∀ x ∈ (univ : Finset V),
          (∑ y, if (modelSys p I i).Adj x y then 1 else 0) + a (p x) = n := by
        intro x _
        rw [← card_filter]
        have h2 := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun y => p y = p x)
        rw [card_univ] at h2
        have h3 : (univ.filter fun y => (modelSys p I i).Adj x y) =
            univ.filter fun y => ¬ p y = p x := by
          ext y
          simp only [modelSys, mem_filter, mem_univ, true_and, hi, forall_const]
          constructor
          · rintro ⟨_, h⟩ h'; exact h h'.symm
          · intro h; exact ⟨fun h' => h (h' ▸ rfl), fun h' => h h'.symm⟩
        rw [h3]; change _ + (univ.filter fun y => p y = p x).card = n
        omega
      rw [sum_congr rfl this]; simp [n]
    have h2 : h * ∑ x, a (p x) ≤ n * (n + h) := by
      rw [mul_sum]
      calc _ ≤ ∑ _x : V, (n + h) := sum_le_sum fun x _ => ha _
        _ = _ := by simp [n]
    have h3 : (2 * ((modelSys p I i).edgeSet.ncard : ℝ) + ((∑ x, a (p x) : ℕ) : ℝ)) = n * n := by
      exact_mod_cast h1
    have h4 : (h : ℝ) * ((∑ x, a (p x) : ℕ) : ℝ) ≤ n * (n + h) := by exact_mod_cast h2
    have h5 : (h : ℝ) * (2 * ((modelSys p I i).edgeSet.ncard : ℝ) + ((∑ x, a (p x) : ℕ) : ℝ)) =
      h * (n * n) := by rw [h3]
    nlinarith

/-- The models have total size `s t(n, q)` up to a linear error. -/
theorem modelSys_total [Fintype ι] {q h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) {p : V → Fin h}
    (hp : Balanced p) {I : Finset ι}
    (hI : (Fintype.card ι = q ∧ I.card = h) ∨ (h = q ∧ I = univ)) :
    |(totalEdges (modelSys p I) : ℝ) -
      Fintype.card ι * SimpleGraph.turanNumber (Fintype.card V) q| ≤
        Fintype.card ι * (Fintype.card V + q) := by
  classical
  set n := Fintype.card V
  set s := Fintype.card ι
  have ht := two_mul_turan_real hq n
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  -- a common description of the layer sizes
  have hin : ∀ i ∈ I, |2 * ((modelSys p I i).edgeSet.ncard : ℝ) - (1 - 1 / h) * (n : ℝ) ^ 2| ≤ (n : ℝ) := by
    intro i hi
    obtain ⟨h1, h2⟩ := modelSys_mem_size hh hp hi
    have e1 : (1 - 1 / (h : ℝ)) * (n : ℝ) ^ 2 = ((h - 1) * (n : ℝ) ^ 2) / h := by field_simp
    have e2 : 2 * ((modelSys p I i).edgeSet.ncard : ℝ) =
      (2 * h * (modelSys p I i).edgeSet.ncard) / h := by field_simp
    rw [e1, e2, ← sub_div, abs_le, le_div_iff₀ hh0, div_le_iff₀ hh0]
    constructor <;> nlinarith
  have hout : ∀ i, i ∉ I → 2 * ((modelSys p I i).edgeSet.ncard : ℝ) = (n : ℝ) ^ 2 - n := by
    intro i hi; rw [modelSys_notMem p hi]; exact two_mul_top
  have hT : |2 * (SimpleGraph.turanNumber n q : ℝ) - (1 - 1 / q) * (n : ℝ) ^ 2| ≤ (q : ℝ) := by
    have e1 : (1 - 1 / (q : ℝ)) * (n : ℝ) ^ 2 = ((q - 1) * (n : ℝ) ^ 2) / q := by field_simp
    have e2 : 2 * (SimpleGraph.turanNumber n q : ℝ) =
      (2 * q * SimpleGraph.turanNumber n q) / q := by field_simp
    rw [e1, e2, ← sub_div, abs_le, le_div_iff₀ hq0, div_le_iff₀ hq0]
    constructor <;> nlinarith
  have hsum : ∑ i, (if i ∈ I then (1 - 1 / (h : ℝ)) * (n : ℝ) ^ 2 else (n : ℝ) ^ 2) =
      s * ((1 - 1 / q) * (n : ℝ) ^ 2) := by
    rcases hI with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
    · have e : ∀ i : ι, (if i ∈ I then (1 - 1 / (h : ℝ)) * (n : ℝ) ^ 2 else (n : ℝ) ^ 2) =
          (n : ℝ) ^ 2 - if i ∈ I then (1 / (h : ℝ)) * (n : ℝ) ^ 2 else 0 := by
        intro i; split_ifs <;> ring
      simp_rw [e]
      rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, sum_const,
        card_univ, h2, nsmul_eq_mul, nsmul_eq_mul]
      change (s : ℝ) * _ - _ = _
      rw [show (s : ℝ) = q by exact_mod_cast h1]
      field_simp
    · simp [s]
  have hdiff : |2 * (totalEdges (modelSys p I) : ℝ) - s * ((1 - 1 / q) * (n : ℝ) ^ 2)| ≤ (s * n : ℝ) := by
    rw [← hsum, totalEdges]
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : ι, (n : ℝ) := by
          refine sum_le_sum fun i _ => ?_
          by_cases hi : i ∈ I
          · rw [ite_eq_left hi]; exact hin i hi
          · rw [ite_eq_right hi, hout i hi, abs_le]; constructor <;> linarith
      _ = _ := by simp [s]
  have hT' : |2 * (s * (SimpleGraph.turanNumber n q : ℝ)) - s * ((1 - 1 / q) * (n : ℝ) ^ 2)| ≤
      (s * q : ℝ) := by
    rw [show 2 * (s * (SimpleGraph.turanNumber n q : ℝ)) - s * ((1 - 1 / q) * (n : ℝ) ^ 2) =
      s * (2 * (SimpleGraph.turanNumber n q : ℝ) - (1 - 1 / q) * (n : ℝ) ^ 2) by ring, abs_mul,
      abs_of_nonneg hs0]
    exact mul_le_mul_of_nonneg_left hT hs0
  have p1 : 0 ≤ (s : ℝ) * n := by positivity
  have p2 : 0 ≤ (s : ℝ) * q := by positivity
  rw [abs_le] at hdiff hT' ⊢
  constructor <;> nlinarith

end models

/-! ### More layers than colors in the pattern -/

theorem exists_embedding_pair {ι : Type*} [Fintype ι] {q : ℕ} (hq : 2 ≤ q)
    (hqs : q ≤ Fintype.card ι) (a b : ι) : ∃ f : Fin q ↪ ι, (∃ i, f i = a) ∧ ∃ i, f i = b := by
  classical
  obtain ⟨J, hJ, -, hJc⟩ := exists_subsuperset_card_eq (s := {a, b}) (t := univ) (n := q)
    (subset_univ _) ((card_le_two).trans hq) (by rwa [card_univ])
  let e : Fin q ≃ J := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJc])).symm
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _), ⟨e.symm ⟨a, hJ (by simp)⟩, ?_⟩,
    ⟨e.symm ⟨b, hJ (by simp)⟩, ?_⟩⟩ <;> simp

theorem HasOrderedPattern.of_comp {V ι κ : Type*} {q : ℕ} {G : ι → SimpleGraph V} (f : κ → ι)
    (hf : Function.Injective f) (h : HasOrderedPattern q fun k => G (f k)) :
    HasOrderedPattern q G := by
  obtain ⟨w, c, h1, h2, h3⟩ := h
  exact ⟨w, f ∘ c, h1, hf.comp h2, h3⟩

/-- **Theorem 2**, as a finite statement. For every `ε` there are `δ` and `n₀` such that a
pattern-free system of `s ≥ q` graphs on `n ≥ n₀` vertices with at least `s t(n, q) - δ n ^ 2` edges
is within `ε n ^ 2` of a model. If `s > q` the model consists of `s` copies of one balanced complete
`q`-partite graph. If `s = q` it has `h` copies of a balanced complete `h`-partite graph and `q - h`
complete graphs, for some `1 ≤ h ≤ q`. -/
theorem near_extremal {ι : Type*} [Fintype ι] {q : ℕ} (hq : 2 ≤ q) (hqs : q ≤ Fintype.card ι)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ n₀ : ℕ, ∀ (V : Type*) [Fintype V], n₀ ≤ Fintype.card V → ∀ G : ι → SimpleGraph V,
      ¬ HasOrderedPattern q G →
      (Fintype.card ι * SimpleGraph.turanNumber (Fintype.card V) q : ℝ) -
        δ * (Fintype.card V : ℝ) ^ 2 ≤ totalEdges G →
      ∃ h, 1 ≤ h ∧ h ≤ q ∧ ∃ (p : V → Fin h) (I : Finset ι), Balanced p ∧
        ((Fintype.card ι = q ∧ I.card = h) ∨ (q < Fintype.card ι ∧ h = q ∧ I = univ)) ∧
        (sysDist G (modelSys p I) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  classical
  rcases hqs.eq_or_lt with hs | hs
  · obtain ⟨δ, hδ, n₀, H⟩ := stability_eq hq hs.symm hε
    refine ⟨δ, hδ, n₀, fun V _ hV G hG hn => ?_⟩
    rw [← hs] at hn
    obtain ⟨h, h1, h2, p, I, h3, h4, h5⟩ := H V hV G hG hn
    exact ⟨h, h1, h2, p, I, h3, Or.inl ⟨hs.symm, h4⟩, h5⟩
  set s := Fintype.card ι with hsdef
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  set ε' : ℝ := min (ε / (3 * s)) (1 / (8 * q)) with hε'
  have hε'0 : 0 < ε' := lt_min (by positivity) (by positivity)
  obtain ⟨δ', hδ', n₀, H⟩ := stability_eq (κ := Fin q) hq (by simp) hε'0
  refine ⟨min (δ' / q) (1 / (8 * q * s)), lt_min (by positivity) (by positivity), max n₀ (8 * q),
    fun V _ hV G hG hn => ?_⟩
  set δ : ℝ := min (δ' / q) (1 / (8 * q * s))
  set n := Fintype.card V
  have hn1 : n₀ ≤ n := (le_max_left _ _).trans hV
  have hn2 : (8 * q : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hV
  have hnpos : (0 : ℝ) < n := by linarith [show (0 : ℝ) < 8 * q by positivity]
  set T : ℝ := (SimpleGraph.turanNumber n q : ℝ) with hT
  let E : ι → ℝ := fun i => (G i).edgeSet.ncard
  have htot : (totalEdges G : ℝ) = ∑ i, E i := by simp [totalEdges, E]
  have hlow : ∀ i, T - δ * (n : ℝ) ^ 2 ≤ E i := by
    intro i
    have h1 := (ordered_star_bound (ι := {j // j ≠ i}) (q := q) (by omega)
      (by rw [Fintype.card_subtype_compl]; simp; omega) (G := fun j => G j.1)
      (fun h => hG (h.of_comp _ Subtype.val_injective))).1
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at h1
    have h2 : (totalEdges (fun j : {j // j ≠ i} => G j.1) : ℝ) ≤ (s - 1) * T := by
      have h3 : ((s - 1 : ℕ) : ℝ) = s - 1 := by push_cast [show 1 ≤ s by omega]; ring
      rw [← h3, hT]; exact_mod_cast h1
    have h4 : (totalEdges (fun j : {j // j ≠ i} => G j.1) : ℝ) = ∑ j, E j - E i := by
      rw [totalEdges]; push_cast
      rw [← sum_erase_eq_sub (mem_univ i)]
      exact (sum_subtype (univ.erase i) (by simp) E).symm
    rw [htot] at hn
    nlinarith
  have hhigh : ∀ i, E i ≤ T + s * (δ * (n : ℝ) ^ 2) := by
    intro i
    have h1 := (ordered_star_bound (by omega) hqs hG).1
    have h2 : ∑ j, E j ≤ s * T := by rw [← htot, hT]; exact_mod_cast h1
    rw [← add_sum_erase _ _ (mem_univ i)] at h2
    have h3 : ∑ _j ∈ univ.erase i, (T - δ * (n : ℝ) ^ 2) ≤ ∑ j ∈ univ.erase i, E j :=
      sum_le_sum fun j _ => hlow j
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
      show ((Fintype.card ι - 1 : ℕ) : ℝ) = s - 1 by
        rw [Nat.cast_sub (by omega)]; simp [hsdef]] at h3
    have h4 : 0 ≤ δ * (n : ℝ) ^ 2 := by
      have : 0 < δ := lt_min (by positivity) (by positivity)
      positivity
    nlinarith
  have hsδ : s * (δ * (n : ℝ) ^ 2) ≤ 1 / (8 * q) * (n : ℝ) ^ 2 := by
    have : s * δ ≤ 1 / (8 * q) := by
      calc s * δ ≤ s * (1 / (8 * q * s)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hs0.le
        _ = _ := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (n : ℝ))]
  -- each choice of `q` layers is close to a common `q`-partite graph
  have hsub : ∀ f : Fin q ↪ ι, ∃ p : V → Fin q, Balanced p ∧
      ∀ j, (gDist (G (f j)) (modelSys p (univ : Finset ι) (f j)) : ℝ) ≤ ε' * (n : ℝ) ^ 2 := by
    intro f
    obtain ⟨h, hh1, hh2, p, I, hp, hI, hd⟩ := H V hn1 (fun j => G (f j))
      (fun h => hG (h.of_comp _ f.injective)) (by
        have h1 : (totalEdges (fun j => G (f j)) : ℝ) = ∑ j, E (f j) := by simp [totalEdges, E]
        have h2 : ∑ _j : Fin q, (T - δ * (n : ℝ) ^ 2) ≤ ∑ j, E (f j) :=
          sum_le_sum fun j _ => hlow _
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
        have h3 : q * δ ≤ δ' := by
          calc q * δ ≤ q * (δ' / q) := mul_le_mul_of_nonneg_left (min_le_left _ _) hq0.le
            _ = _ := by field_simp
        have := mul_le_mul_of_nonneg_right h3 (sq_nonneg (n : ℝ))
        rw [h1]; nlinarith)
    have hdj : ∀ j, (gDist (G (f j)) (modelSys p I j) : ℝ) ≤ ε' * (n : ℝ) ^ 2 := by
      intro j
      refine le_trans ?_ hd
      rw [sysDist]
      exact_mod_cast single_le_sum (f := fun j => gDist (G (f j)) (modelSys p I j))
        (fun _ _ => Nat.zero_le _) (mem_univ j)
    have hhq : h = q := by
      by_contra hne
      obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
        by_contra! hall
        have := card_le_card (fun j _ => hall j : (univ : Finset (Fin q)) ⊆ I)
        rw [card_univ, Fintype.card_fin, hI] at this; omega
      have h1 := hdj j
      rw [modelSys_notMem p hj, gDist_comm] at h1
      have h2 : ((⊤ : SimpleGraph V).edgeSet.ncard : ℝ) ≤ E (f j) + gDist ⊤ (G (f j)) := by
        simp only [E]; exact_mod_cast edges_le_add_gDist ⊤ (G (f j))
      have h3 := two_mul_top (V := V)
      have h4 := hhigh (f j)
      have h5 := (two_mul_turan_real (show 1 ≤ q by omega) n).1
      have h6 : ε' * (n : ℝ) ^ 2 ≤ 1 / (8 * q) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      have h7 : (n : ℝ) ^ 2 - n ≤ 2 * T + 4 * (1 / (8 * q) * (n : ℝ) ^ 2) := by linarith
      have h8 : q * (4 * (1 / (8 * q) * (n : ℝ) ^ 2)) = (n : ℝ) ^ 2 / 2 := by field_simp; ring
      have h9 := mul_le_mul_of_nonneg_left h7 hq0.le
      rw [mul_add, h8] at h9
      nlinarith
    subst hhq
    refine ⟨p, hp, fun j => ?_⟩
    have hIu : I = univ := eq_univ_of_card I (by rw [hI]; simp)
    have := hdj j
    have h1 : modelSys p I j = modelSys p (univ : Finset ι) (f j) := by
      rw [hIu]; ext x y; simp [modelSys]
    rwa [h1] at this
  obtain ⟨c₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨f₀, ⟨a₀, ha₀⟩, -⟩ := exists_embedding_pair hq hqs c₀ c₀
  obtain ⟨p₀, hp₀, hd₀⟩ := hsub f₀
  have h0 := hd₀ a₀
  rw [ha₀] at h0
  have hu : ∀ (p : V → Fin q) (i j : ι), modelSys p (univ : Finset ι) i = modelSys p univ j := by
    intro p i j; ext x y; simp [modelSys]
  refine ⟨q, by omega, le_rfl, p₀, univ, hp₀, Or.inr ⟨hs, rfl, rfl⟩, ?_⟩
  have hall : ∀ c, (gDist (G c) (modelSys p₀ (univ : Finset ι) c) : ℝ) ≤ 3 * (ε' * (n : ℝ) ^ 2) := by
    intro c
    obtain ⟨f, ⟨a, ha⟩, ⟨b, hb⟩⟩ := exists_embedding_pair hq hqs c₀ c
    obtain ⟨p, -, hd⟩ := hsub f
    have h1 := hd a
    have h2 := hd b
    rw [ha, gDist_comm] at h1
    rw [hb, hu p c c₀] at h2
    rw [hu p₀ c c₀]
    have t1 := gDist_triangle (G c) (modelSys p univ c₀) (modelSys p₀ (univ : Finset ι) c₀)
    have t2 := gDist_triangle (modelSys p univ c₀) (G c₀) (modelSys p₀ (univ : Finset ι) c₀)
    have t3 : (gDist (G c) (modelSys p₀ (univ : Finset ι) c₀) : ℝ) ≤
        gDist (G c) (modelSys p univ c₀) + (gDist (modelSys p univ c₀) (G c₀) +
          gDist (G c₀) (modelSys p₀ (univ : Finset ι) c₀)) := by
      exact_mod_cast t1.trans (Nat.add_le_add_left t2 _)
    linarith
  calc (sysDist G (modelSys p₀ univ) : ℝ) = ∑ c, (gDist (G c) (modelSys p₀ (univ : Finset ι) c) : ℝ) := by
        rw [sysDist]; push_cast; rfl
    _ ≤ ∑ _c : ι, 3 * (ε' * (n : ℝ) ^ 2) := sum_le_sum fun c _ => hall c
    _ = (3 * s * ε') * (n : ℝ) ^ 2 := by simp [hsdef]; ring
    _ ≤ ε * (n : ℝ) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        calc 3 * s * ε' ≤ 3 * s * (ε / (3 * s)) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
          _ = ε := by field_simp

end OrderedStarCliques
