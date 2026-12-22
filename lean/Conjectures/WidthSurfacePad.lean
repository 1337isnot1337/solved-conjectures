import Conjectures.WidthSurfaceMain

/-!
# Adding disjoint edges

Disjoint edges change neither the chromatic number nor the short cycles, so the number of edges,
and with it the genus, can be prescribed.
-/

namespace WidthSurface

open Finset

/-- The graph `G` with `t` further disjoint edges. -/
def pad {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) : SimpleGraph (Fin (n + 2 * t)) where
  Adj a b := (∃ x y, G.Adj x y ∧ a = Fin.castAdd (2 * t) x ∧ b = Fin.castAdd (2 * t) y) ∨
    (n ≤ (a : ℕ) ∧ n ≤ (b : ℕ) ∧ a ≠ b ∧ ((a : ℕ) - n) / 2 = ((b : ℕ) - n) / 2)
  symm := ⟨by
    rintro a b (⟨x, y, h, h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
    · exact .inl ⟨y, x, h.symm, h2, h1⟩
    · exact .inr ⟨h2, h1, h3.symm, h4.symm⟩⟩
  loopless := ⟨by
    rintro a (⟨x, y, h, h1, h2⟩ | ⟨_, _, h3, _⟩)
    · exact h.ne (Fin.castAdd_injective n (2 * t) (h1.symm.trans h2))
    · exact h3 rfl⟩

variable {n t : ℕ} {G : SimpleGraph (Fin n)}

theorem pad_small {a b : Fin (n + 2 * t)} (h : (pad G t).Adj a b) (ha : (a : ℕ) < n) :
    (b : ℕ) < n := by
  rcases h with ⟨x, y, _, _, rfl⟩ | ⟨h1, _⟩
  · exact y.2
  · omega

theorem pad_adj {x y : Fin n} (h : (pad G t).Adj (Fin.castAdd (2 * t) x) (Fin.castAdd (2 * t) y)) :
    G.Adj x y := by
  rcases h with ⟨u, v, h, h1, h2⟩ | ⟨h1, _⟩
  · rwa [Fin.castAdd_injective n (2 * t) h1, Fin.castAdd_injective n (2 * t) h2]
  · exact absurd x.2 (not_lt.2 h1)

theorem pad_noShort {r : ℕ} (h : NoShort G.Adj r) : NoShort (pad G t).Adj r := by
  intro m m3 mr q q0 qa qi
  have h0 : (q 0 : ℕ) < n := by
    by_contra hc
    have a1 := qa 0 (by omega)
    have a2 := qa (m - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega), q0] at a2
    rcases a1 with ⟨x, _, _, e, _⟩ | ⟨h1, h2, h3, h4⟩
    · exact hc (by rw [e]; exact x.2)
    · rcases a2 with ⟨_, y, _, _, e⟩ | ⟨h5, h6, h7, h8⟩
      · exact hc (by rw [e]; exact y.2)
      · have : q (0 + 1) = q (m - 1) := by
          have h3 : (q 0 : ℕ) ≠ q (0 + 1) := fun e => h3 (Fin.ext e)
          have h7 : (q (m - 1) : ℕ) ≠ q 0 := fun e => h7 (Fin.ext e)
          exact Fin.ext (by omega)
        have := qi _ (by omega) _ (by omega) this
        omega
  have hs : ∀ i ≤ m, (q i : ℕ) < n := by
    intro i
    induction i with
    | zero => exact fun _ => h0
    | succ i ih => exact fun hi => pad_small (qa i hi) (ih (by omega))
  let p : ℕ → Fin n := fun i => if hi : i ≤ m then ⟨q i, hs i hi⟩ else ⟨q 0, h0⟩
  have hp : ∀ i ≤ m, q i = Fin.castAdd (2 * t) (p i) := by
    intro i hi
    refine Fin.ext ?_
    simp only [p, dite_eq_left hi, Fin.val_castAdd]
  refine h m m3 mr p ?_ (fun i hi => ?_) fun i hi j hj e => ?_
  · refine Fin.castAdd_injective n (2 * t) ?_
    rw [← hp m le_rfl, ← hp 0 (Nat.zero_le _), q0]
  · have := qa i hi
    rw [hp i hi.le, hp (i + 1) hi] at this
    exact pad_adj this
  · exact qi i hi j hj (by rw [hp i hi.le, hp j hj.le, e])

theorem pad_chromatic {k : ℕ} (hk : 2 ≤ k) (h : G.chromaticNumber = k) :
    (pad G t).chromaticNumber = k := by
  refine le_antisymm (SimpleGraph.chromaticNumber_le_iff_colorable.2 ?_) ?_
  · obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.1 h.le
    refine ⟨SimpleGraph.Coloring.mk (fun a => if h : (a : ℕ) < n then c ⟨a, h⟩ else
      ⟨((a : ℕ) - n) % 2, by omega⟩) ?_⟩
    intro a b hab
    rcases hab with ⟨x, y, hxy, rfl, rfl⟩ | ⟨h1, h2, h3, h4⟩
    · rw [dite_eq_left (show ((Fin.castAdd (2 * t) x : Fin _) : ℕ) < n from x.2),
        dite_eq_left (show ((Fin.castAdd (2 * t) y : Fin _) : ℕ) < n from y.2)]
      exact c.valid hxy
    · rw [dite_eq_right (not_lt.2 h1), dite_eq_right (not_lt.2 h2)]
      intro e
      have e := congrArg Fin.val e
      simp only at e
      exact h3 (Fin.ext (by omega))
  · rw [← h]
    exact SimpleGraph.chromaticNumber_mono_of_hom
      (⟨Fin.castAdd (2 * t), fun h => .inl ⟨_, _, h, rfl, rfl⟩⟩ : G →g pad G t)

open Classical in
theorem pad_degree {D : ℕ} (hD : 1 ≤ D) (h : ∀ a, (univ.filter fun b => G.Adj a b).card ≤ D)
    (a : Fin (n + 2 * t)) : (univ.filter fun b => (pad G t).Adj a b).card ≤ D := by
  by_cases ha : (a : ℕ) < n
  · refine le_trans (card_le_card (t := (univ.filter fun b => G.Adj ⟨a, ha⟩ b).image
      (Fin.castAdd (2 * t))) fun b hb => ?_) (card_image_le.trans (h ⟨a, ha⟩))
    have hb := (mem_filter.1 hb).2
    rcases hb with ⟨x, y, hxy, rfl, rfl⟩ | ⟨h1, _⟩
    · exact mem_image.2 ⟨y, mem_filter.2 ⟨mem_univ _, hxy⟩, rfl⟩
    · omega
  · refine le_trans (card_le_one.2 fun b hb c hc => ?_) hD
    have hb := (mem_filter.1 hb).2
    have hc := (mem_filter.1 hc).2
    rcases hb with ⟨x, _, _, rfl, _⟩ | ⟨h1, h2, h3, h4⟩
    · exact absurd x.2 ha
    rcases hc with ⟨x, _, _, rfl, _⟩ | ⟨_, h6, h7, h8⟩
    · exact absurd x.2 ha
    have h3 : (a : ℕ) ≠ b := fun e => h3 (Fin.ext e)
    have h7 : (a : ℕ) ≠ c := fun e => h7 (Fin.ext e)
    exact Fin.ext (by omega)

open Classical in
theorem pad_pairs : (pairs (pad G t)).card = (pairs G).card + t := by
  let e : Fin n × Fin n → Fin (n + 2 * t) × Fin (n + 2 * t) := fun p =>
    (Fin.castAdd (2 * t) p.1, Fin.castAdd (2 * t) p.2)
  let f : Fin t → Fin (n + 2 * t) × Fin (n + 2 * t) := fun i =>
    (⟨n + 2 * i, by omega⟩, ⟨n + 2 * i + 1, by omega⟩)
  have he : pairs (pad G t) = (pairs G).image e ∪ univ.image f := by
    ext ⟨a, b⟩
    simp only [pairs, mem_union, mem_image, mem_filter, mem_univ, true_and, Prod.exists, e, f,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hab, ⟨x, y, hxy, rfl, rfl⟩ | ⟨h1, h2, h3, h4⟩⟩
      · exact .inl ⟨x, y, ⟨hab, hxy⟩, rfl, rfl⟩
      · have hab : (a : ℕ) < b := hab
        have := b.2
        exact .inr ⟨⟨((a : ℕ) - n) / 2, by omega⟩, Fin.ext (by simp only; omega),
          Fin.ext (by simp only; omega)⟩
    · rintro (⟨x, y, ⟨h1, h2⟩, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
      · exact ⟨h1, .inl ⟨x, y, h2, rfl, rfl⟩⟩
      · refine ⟨Fin.mk_lt_mk.2 (by omega), .inr ⟨by simp only; omega, by simp only; omega, ?_, ?_⟩⟩
        · intro h; have := congrArg Fin.val h; simp only at this; omega
        · simp only; omega
  rw [he, card_union_of_disjoint, card_image_of_injective, card_image_of_injective, card_univ,
    Fintype.card_fin]
  · intro i j h
    have := congrArg (fun p : Fin (n + 2 * t) × Fin (n + 2 * t) => (p.1 : ℕ)) h
    simp only [f] at this
    exact Fin.ext (by omega)
  · intro p q h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (Fin.castAdd_injective n (2 * t) h.1) (Fin.castAdd_injective n (2 * t) h.2)
  · rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨x, _, rfl⟩ := mem_image.1 hp
    obtain ⟨i, _, h⟩ := mem_image.1 hq
    have := congrArg (fun p : Fin (n + 2 * t) × Fin (n + 2 * t) => (p.1 : ℕ)) h
    simp only [e, f, Fin.val_castAdd] at this
    omega

/-- The number of edges is bounded through the degrees. -/
theorem pairs_le {n D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : ∀ a, (univ.filter fun b => G.Adj a b).card ≤ D) : 2 * (pairs G).card ≤ n * D := by
  have h1 : (univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card ≤ n * D := by
    rw [← univ_product_univ, card_filter, sum_product]
    calc ∑ x : Fin n, ∑ y : Fin n, (if G.Adj x y then 1 else 0) ≤ ∑ _x : Fin n, D := by
          refine sum_le_sum fun x _ => ?_
          rw [← card_filter]; exact h x
      _ = n * D := by simp
  have h2 : ((pairs G).image Prod.swap).card = (pairs G).card :=
    card_image_of_injective _ Prod.swap_injective
  have h3 : Disjoint (pairs G) ((pairs G).image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hp hq
    obtain ⟨⟨c, d⟩, hq', e⟩ := mem_image.1 hq
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact lt_asymm (mem_filter.1 hp).2.1 (mem_filter.1 hq').2.1
  have h4 : pairs G ∪ (pairs G).image Prod.swap ⊆
      univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2 := by
    refine union_subset (fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.2⟩) ?_
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2.2.symm⟩
  have := card_le_card h4
  rw [card_union_of_disjoint h3, h2] at this
  omega

end WidthSurface
