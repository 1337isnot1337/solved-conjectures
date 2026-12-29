import Conjectures.FoxWigdersonRemovalThresholds.LowerBounds
import Conjectures.FoxWigdersonRemovalThresholds.UpperForestBound
import Conjectures.FoxWigdersonRemovalThresholds.UpperTuran

/-!
# The chromatic threshold is at most the linear removal threshold

The three upper bounds for the chromatic threshold, for graphs with a colouring, for graphs whose
decomposition family contains a forest and for near-acyclic graphs, are compared with the lower bounds
for the linear removal threshold.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph

variable {W : Type} [Fintype W] {H : SimpleGraph W}

omit [Fintype W] in
theorem chromaticThreshold_le {v : ℝ} (h0 : 0 ≤ v) (h : ∀ α : ℝ, 0 < α → ChromBounded H (v + α)) :
    chromaticThreshold H ≤ v := by
  refine le_of_forall_pos_le_add fun α hα => ?_
  exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨by positivity, h α hα⟩

/-- A graph with chromatic number at most `q + 2` has chromatic threshold at most `q / (q + 1)`. -/
theorem chromaticThreshold_le_of_colorable (q : ℕ) (h : H.Colorable (q + 2)) :
    chromaticThreshold H ≤ (q : ℝ) / (q + 1) := by
  refine chromaticThreshold_le (by positivity) fun α hα => ?_
  convert chromBounded_of_colorable H (Nat.succ_pos q) h hα using 2
  push_cast
  field_simp
  ring

/-- If the decomposition family contains a forest, `r = p + 3`, the chromatic threshold is at most
`(2 r - 5) / (2 r - 3)`. -/
theorem chromaticThreshold_le_of_hasForest (p : ℕ) (h : DecompositionHasForest (p + 3) H) :
    chromaticThreshold H ≤ (2 * p + 1 : ℝ) / (2 * p + 3) := by
  classical
  obtain ⟨c, i, j, hij, hF⟩ := h
  refine chromaticThreshold_le (by positivity) fun α hα => ?_
  have h1 : Fintype.card {k : Fin (p + 3) // k ∉ ({i, j} : Finset (Fin (p + 3)))} = p + 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, card_pair hij]
    omega
  let e := Fintype.equivFinOfCardEq h1
  let τ : W → Fin (p + 1) := fun u => if hu : c u ∉ ({i, j} : Finset _) then e ⟨c u, hu⟩ else 0
  refine chromBounded_of_forest H p _ τ hF (fun u hu v hv huv he => ?_) hα
  have hu' : c u ∉ ({i, j} : Finset (Fin (p + 3))) := by simpa using hu
  have hv' : c v ∉ ({i, j} : Finset (Fin (p + 3))) := by simpa using hv
  simp only [τ, hu', hv', not_false_eq_true, dite_true] at he
  exact c.valid huv (Subtype.ext_iff.1 (e.injective he))

omit [Fintype W] in
/-- A graph with a critical edge has a forest in its decomposition family. -/
theorem hasForest_of_critical {r : ℕ} (hr : H.chromaticNumber = (r + 1 : ℕ)) {u v : W}
    (h : IsCriticalEdge H u v) : DecompositionHasForest (r + 1) H := by
  classical
  obtain ⟨huv, hlt⟩ := h
  rw [hr] at hlt
  obtain ⟨c⟩ : (H.deleteEdges {s(u, v)}).Colorable r := by
    rw [← chromaticNumber_le_iff_colorable]
    exact Order.le_of_lt_add_one (by exact_mod_cast hlt)
  have hval : ∀ a b, H.Adj a b → c a = c b → s(a, b) = s(u, v) := by
    intro a b hab he
    by_contra hne
    exact c.valid (show (H.deleteEdges {s(u, v)}).Adj a b by
      rw [deleteEdges_adj]; exact ⟨hab, hne⟩) he
  have hcuv : c u = c v := by
    by_contra hne
    refine not_colorable_of_lt hr (Nat.lt_succ_self r) ⟨Coloring.mk c fun {a b} hab he => hne ?_⟩
    have := hval a b hab he
    rcases Sym2.eq_iff.1 this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he
    · exact he.symm
  let c' : H.Coloring (Fin (r + 1)) :=
    Coloring.mk (fun a => if a = u then Fin.last r else (c a).castSucc) fun {a b} hab he => by
      by_cases ha : a = u <;> by_cases hb : b = u
      · exact hab.ne (ha.trans hb.symm)
      · simp only [ha, hb, ite_true, ite_false] at he
        exact (Fin.castSucc_lt_last _).ne' he
      · simp only [ha, hb, ite_true, ite_false] at he
        exact (Fin.castSucc_lt_last _).ne he
      · simp only [ha, hb, ite_false] at he
        have := hval a b hab (Fin.castSucc_injective _ he)
        rcases Sym2.eq_iff.1 this with ⟨h, -⟩ | ⟨-, h⟩
        · exact ha h
        · exact hb h
  have hcu : c' u = Fin.last r := ite_eq_left rfl
  have hcv : c' v = (c v).castSucc := ite_eq_right huv.ne'
  refine ⟨c', Fin.last r, (c v).castSucc, (Fin.castSucc_lt_last _).ne', ?_⟩
  refine isAcyclic_of_edge (x := ⟨u, .inl hcu⟩) (y := ⟨v, .inr hcv⟩) fun a b hab => ?_
  have hab' : H.Adj a b := hab
  by_cases ha : (a : W) = u
  · exact .inl (Subtype.ext ha)
  refine .inr (Subtype.ext ?_)
  have hac : ∀ x : {w | c' w = Fin.last r ∨ c' w = (c v).castSucc}, (x : W) ≠ u → c x = c v := by
    intro x hx
    have h1 : c' x = (c x).castSucc := ite_eq_right hx
    rcases x.2 with h2 | h2
    · exact absurd (h1.symm.trans h2) (Fin.castSucc_lt_last _).ne
    · exact Fin.castSucc_injective _ (h1.symm.trans h2)
  have hb : c a = c b := by
    rw [hac a ha]
    by_cases hb : (b : W) = u
    · rw [hb, hcuv]
    · rw [hac b hb]
  rcases Sym2.eq_iff.1 (hval a b hab' hb) with ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h ha
  · exact h

/-- The chromatic threshold of an `r`-near-acyclic graph, `r = p + 3`, is at most
`(r - 3) / (r - 2)`. -/
theorem chromaticThreshold_le_of_near (p : ℕ) (h : IsRNearAcyclic (p + 3) H) :
    chromaticThreshold H ≤ (p : ℝ) / (p + 1) := by
  classical
  obtain ⟨-, -, I, hI, -, h⟩ := h
  generalize hX : (⋃ i, I i)ᶜ = X at h
  obtain ⟨S, hS, hF, hodd⟩ := h
  refine chromaticThreshold_le (by positivity) fun α hα => ?_
  let F : Set W := {u | ∃ h : u ∈ X, (⟨u, h⟩ : X) ∉ S}
  have hXc : ∀ v, v ∉ X → ∃ i, v ∈ I i := fun v hv => by
    rw [← hX] at hv
    exact Set.mem_iUnion.1 (Set.notMem_compl_iff.1 hv)
  let τ : W → Option (Fin p) := fun u => if h : u ∈ X then none else some (hXc u h).choose
  have hτS : ∀ v ∉ F, τ v = none → ∃ h : v ∈ X, (⟨v, h⟩ : X) ∈ S := by
    intro v hv hτ
    have h1 : v ∈ X := by
      by_contra h
      simp [τ, h] at hτ
    exact ⟨h1, by_contra fun h => hv ⟨h1, h⟩⟩
  -- the inclusion of `F` in the graph without the sets `I i`
  let ι : H.induce F →g H.induce X := ⟨fun u => ⟨u, u.2.choose⟩, fun {a b} hab => hab⟩
  have hι : Function.Injective ι := fun a b hab => Subtype.ext (congrArg (fun x : X => (x : W)) hab)
  have hιS : ∀ u, ι u ∉ S := fun u => u.2.choose_spec
  refine chromBounded_of_near H p F τ ?_ (fun u hu v hv huv he => ?_) ?_ hα
  · let ι' : H.induce F →g (H.induce X).induce Sᶜ := ⟨fun u => ⟨ι u, hιS u⟩, fun {a b} hab => hab⟩
    exact hF.comap ι' fun a b hab => hι (Subtype.ext_iff.1 hab)
  · by_cases hu' : u ∈ X
    · have h1 : τ u = none := dite_eq_left hu'
      obtain ⟨h2, h3⟩ := hτS u hu h1
      obtain ⟨h4, h5⟩ := hτS v hv (he ▸ h1)
      exact hS h3 h5 (fun h => huv.ne (congrArg Subtype.val h)) huv
    · have h1 : τ u = some (hXc u hu').choose := dite_eq_right hu'
      by_cases hv' : v ∈ X
      · have h2 : τ v = none := dite_eq_left hv'
        rw [h1, h2] at he
        cases he
      · have h2 : τ v = some (hXc v hv').choose := dite_eq_right hv'
        rw [h1, h2, Option.some.injEq] at he
        have h3 := (hXc u hu').choose_spec
        rw [he] at h3
        exact hI _ h3 (hXc v hv').choose_spec huv.ne huv
  · intro s hs v hv hτ a b hva hvb hab
    obtain ⟨hvX, hvS⟩ := hτS v hv hτ
    by_contra hsab
    obtain ⟨q, hq⟩ := hab.exists_isPath
    have h1 := (even_length_iff_of_bool s q fun x _ y _ h => hs x y h).not.2 hsab
    let v' : X := ⟨v, hvX⟩
    have hva' : (H.induce X).Adj v' (ι a) := hva
    have hbv' : (H.induce X).Adj (ι b) v' := hvb.symm
    have hsupp : ∀ x ∈ (q.map ι).support, x ∉ S := by
      intro x hx
      rw [Walk.support_map] at hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact hιS y
    have hv'q : v' ∉ (q.map ι).support := fun h => hsupp _ h hvS
    have hab' : a ≠ b := fun h => hsab (h ▸ rfl)
    have hc : (Walk.cons hva' ((q.map ι).concat hbv')).IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨(hq.map hι).concat hv'q hbv', ?_⟩
      rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
      rintro (h | h)
      · exact hv'q (Walk.fst_mem_support_of_mem_edges _ h)
      · rcases Sym2.eq_iff.1 h with ⟨h2, -⟩ | ⟨-, h2⟩
        · exact hbv'.ne h2.symm
        · exact hab' (hι h2)
    obtain ⟨x, hx, y, hy, hxy, hx', hy'⟩ := hodd v' _ hc (by
      rw [Walk.length_cons, Walk.length_concat, Walk.length_map]
      rw [Nat.not_even_iff_odd] at h1
      exact (h1.add_one).add_one)
    have h2 : ∀ x ∈ S, x ∈ (Walk.cons hva' ((q.map ι).concat hbv')).support → x = v' := by
      intro x hx hx'
      rw [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append] at hx'
      rcases hx' with h | h | h
      · exact h
      · exact absurd hx (hsupp x h)
      · simpa using h
    exact hxy ((h2 x hx hx').trans (h2 y hy hy').symm)

/-- **Theorem 1.** The chromatic threshold of a finite graph is at most its linear removal
threshold. -/
theorem chromaticThreshold_le_linRemovalThreshold (H : SimpleGraph W) :
    chromaticThreshold H ≤ linRemovalThreshold H := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ℕ, H.chromaticNumber = r :=
    ⟨_, (ENat.natCast_toNat (chromaticNumber_ne_top_iff_exists.2 ⟨_, H.colorable_of_fintype⟩)).symm⟩
  rcases lt_or_ge r 3 with h3 | h3
  · have h1 := chromaticThreshold_le_of_colorable 0 ((colorable_of_eq hr).mono (by omega))
    simp only [Nat.cast_zero, zero_div] at h1
    exact h1.trans (linRemovalThreshold_nonneg H)
  obtain ⟨p, rfl⟩ : ∃ p, r = p + 3 := ⟨r - 3, by omega⟩
  by_cases hN : IsRNearAcyclic (p + 3) H
  · exact (chromaticThreshold_le_of_near p hN).trans (le_linRemovalThreshold_general p hr)
  by_cases hF : DecompositionHasForest (p + 3) H
  · exact (chromaticThreshold_le_of_hasForest p hF).trans (le_linRemovalThreshold_of_not_near p hr hN)
  · have h1 := chromaticThreshold_le_of_colorable (p + 1) (colorable_of_eq hr)
    exact h1.trans (le_linRemovalThreshold_of_no_critical (p + 1) hr fun u v huv =>
      hF (hasForest_of_critical (r := p + 2) hr huv))

end FoxWigdersonRemovalThresholds
