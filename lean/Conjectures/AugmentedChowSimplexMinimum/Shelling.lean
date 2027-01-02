import Conjectures.AugmentedChowSimplexMinimum.Fan
import Conjectures.AugmentedChowSimplexMinimum.Star
import Conjectures.AugmentedChowSimplexMinimum.Pairing
import Mathlib.GroupTheory.CosetCover
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Line shellings

The definition of a line shelling, the `cd`-index of the semisuspension of a union of facets, and the existence of a
line shelling in which the facets that contain a given vertex come first.
-/

namespace AugmentedChowSimplexMinimum

open Polynomial Finset Module Filter Topology

set_option linter.unusedSectionVars false

/-- A line shelling of the polytope `P` with `m` facets. The line passes through the point `q` of `P`
and has direction `dir`. The facet `i` is the set where the linear function `a i`, which is at most
`1` on `P - q`, takes the value `1`; in particular `q` is in no facet. The line meets the hyperplane of
facet `i` at the parameter `1 / a i dir`. Going from `q` along the line to infinity and coming back from the
other side, it meets the hyperplanes in the order of decreasing `a i dir`. -/
structure LineShelling {N : ℕ} (P : Polytope N) (m : ℕ) where
  /-- The facets, in the order of the shelling. -/
  facet : Fin m → Face P
  injective : Function.Injective facet
  isFacet : ∀ F : Face P, F ⋖ ⊤ ↔ ∃ i, facet i = F
  /-- The base point. -/
  q : Eu N
  q_mem : q ∈ P.carrier
  /-- The direction. -/
  dir : Eu N
  dir_mem : dir ∈ vectorSpan ℝ P.carrier
  /-- The normals of the facets. -/
  a : Fin m → Eu N →ₗ[ℝ] ℝ
  le_one : ∀ i, ∀ x ∈ P.carrier, a i (x - q) ≤ 1
  eq_one : ∀ i, ∀ x ∈ P.carrier, a i (x - q) = 1 ↔ x ∈ (facet i).1
  ne_zero : ∀ i, a i dir ≠ 0
  strictAnti : StrictAnti fun i => a i dir

open scoped Classical in
/-- The `cd`-index of the semisuspension of the union of the facets in `S`. -/
noncomputable def semiCD {N : ℕ} (P : Polytope N) (S : Set (Face P)) : CD :=
  if h : ∃ F ∈ S, ⊥ ≤ F then
    cdx (Semi.rank (frank P) (frank P ⊤)) (Semi.face ⊥ h) (Semi.top : Semi S)
  else 0

/-! ### A line shelling that begins with the star of a vertex -/

lemma face_hinf {N : ℕ} (P : Polytope N) (x y : Face P) : ∃ m, m ≤ x ∧ m ≤ y ∧ ∀ z, z ≤ x → z ≤ y → z ≤ m := by
  obtain ⟨H, hH⟩ := face_inf P x y
  exact ⟨H, fun a ha => ((hH a).1 ha).1, fun a ha => ((hH a).1 ha).2, fun z h1 h2 a ha => (hH a).2 ⟨h1 ha, h2 ha⟩⟩

section

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [OrderBot α] [OrderTop α] {r : α → ℕ}

/-- Some facet does not contain a given atom. -/
lemma exists_coatom_not_ge (hr : IsEulerian r) (hinf : ∀ x y : α, ∃ m, m ≤ x ∧ m ≤ y ∧ ∀ z, z ≤ x → z ≤ y → z ≤ m)
    {V : α} (hV : ⊥ < V) (hVt : V < ⊤) : ∃ F, F ⋖ (⊤ : α) ∧ ¬ V ≤ F := by
  classical
  obtain ⟨y, hy⟩ := ({y ∈ Ico (⊥ : α) ⊤ | ¬ V ≤ y} : Finset α).exists_maximal
    ⟨⊥, mem_filter.2 ⟨mem_Ico.2 ⟨le_rfl, hV.trans hVt⟩, hV.not_ge⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 hy.1
  have h3 := (mem_Ico.1 h1).2
  have hmax : ∀ z, y < z → z < ⊤ → V ≤ z := fun z hz hzt => by
    by_contra h
    exact hz.not_ge (hy.2 (mem_filter.2 ⟨mem_Ico.2 ⟨bot_le, hzt⟩, h⟩) hz.le)
  obtain ⟨u, h4, h5⟩ := exists_cover h3
  rcases h5.eq_or_lt with rfl | h5
  · exact ⟨y, h4, h2⟩
  · exfalso
    obtain ⟨z, h6, h7, h8⟩ := exists_other hr h4.lt h5
    have h9 : z < ⊤ := lt_of_le_of_ne h7 (by rintro rfl; exact h8 le_top)
    obtain ⟨m, h10, h11, h12⟩ := hinf u z
    have h13 : y < m := lt_of_le_of_ne (h12 y h4.le h6.le) (by
      rintro rfl; exact h2 (h12 V (hmax u h4.lt h5) (hmax z h6 h9)))
    rcases h10.eq_or_lt with rfl | h10
    · exact h8 h11
    · exact h4.2 h13 h10

end

lemma eventually_ne {α β : ℝ} (h : β ≠ 0) : ∀ᶠ ε : ℝ in 𝓝[>] 0, α + ε * β ≠ 0 := by
  by_cases hα : α = 0
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hα, zero_add]; exact mul_ne_zero (ne_of_gt hε) h
  · have h1 : Tendsto (fun ε : ℝ => α + ε * β) (𝓝[>] 0) (𝓝 (α + 0 * β)) :=
      ((by fun_prop : Continuous fun ε : ℝ => α + ε * β).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [zero_mul, add_zero] at h1
    exact h1.eventually_ne hα

lemma eventually_pos {α β : ℝ} (h : 0 < α) : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < α + ε * β := by
  have h1 : Tendsto (fun ε : ℝ => α + ε * β) (𝓝[>] 0) (𝓝 (α + 0 * β)) :=
    ((by fun_prop : Continuous fun ε : ℝ => α + ε * β).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [zero_mul, add_zero] at h1
  exact h1.eventually (lt_mem_nhds h)

lemma exists_interior {N : ℕ} (P : Polytope N) : ∃ q ∈ P.carrier, ∀ F : Face P, q ∈ F.1 → F = ⊤ := by
  obtain ⟨y, hy⟩ := P.nonempty
  obtain ⟨s, hs⟩ := P.exists_family
  let p : s → Eu N := fun i => i.1
  have hne : 0 < Fintype.card s := by
    rw [Fintype.card_pos_iff]
    by_contra h
    rw [not_nonempty_iff] at h
    exact P.nonempty.ne_empty (by rw [hs, Set.range_eq_empty, convexHull_empty])
  have hp : ∀ i, p i ∈ P.carrier := fun i => by rw [hs]; exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hc : (0 : ℝ) < Fintype.card s := Nat.cast_pos.2 hne
  let w : s → ℝ := fun _ => (Fintype.card s : ℝ)⁻¹
  have hw : ∑ i, w i = 1 := by rw [sum_const, nsmul_eq_mul, card_univ, mul_inv_cancel₀ hc.ne']
  refine ⟨∑ i, w i • p i, by rw [hs]; exact (mem_hull_range p _).2 ⟨w, fun _ => by positivity, hw, rfl⟩, fun F hF => ?_⟩
  obtain ⟨ψ, h1, h2⟩ := face_fun P F
  have h3 := ((h2 _).1 hF).2
  rw [← hw, ← sum_lift, map_sum, sum_eq_zero_iff_of_nonpos fun i _ => by
    rw [map_smul, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h1 _ (hp i))] at h3
  refine le_antisymm le_top ?_
  refine hs.le.trans (convexHull_min ?_ (face_convex P F))
  rintro _ ⟨i, rfl⟩
  have h4 := h3 i (mem_univ i)
  rw [map_smul, smul_eq_mul] at h4
  exact (h2 _).2 ⟨hp i, (mul_eq_zero.1 h4).resolve_left (by positivity)⟩

/-- **Directions in general position.** For given normals of the facets there is a direction close to `y` on which the
normals have distinct nonzero values, such that strict inequalities between the values at `y` are preserved. -/
theorem exists_perturb {N : ℕ} (P : Polytope N) (hP : 2 ≤ frank P ⊤) {q : Eu N} (hq : q ∈ P.carrier)
    {a : {F : Face P // F ⋖ ⊤} → Eu N →ₗ[ℝ] ℝ}
    (ha : ∀ F, ∀ x ∈ P.carrier, a F (x - q) ≤ 1 ∧ (a F (x - q) = 1 ↔ x ∈ F.1.1)) {y : Eu N} (hy : y ∈ vectorSpan ℝ P.carrier)
    (c : ℝ) : ∃ dir ∈ vectorSpan ℝ P.carrier, (∀ F, a F dir ≠ 0) ∧ (∀ F G, a F dir = a G dir → F = G) ∧
      (∀ F G, a G y < a F y → a G dir < a F dir) ∧ (∀ F, c < a F y → c < a F dir) ∧ ∀ F, a F y < c → a F dir < c := by
  classical
  let T := {F : Face P // F ⋖ ⊤}
  have hsub : ∀ x ∈ P.carrier, x - q ∈ vectorSpan ℝ P.carrier := fun x hx => vsub_mem_vectorSpan ℝ hx hq
  have hTne : ∀ F : T, F.1.1.Nonempty := fun F => by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    have h1 : F.1 = ⊥ := Subtype.ext h
    have h2 := (isEulerian_face P).cov _ _ F.2
    rw [h1, frank_bot] at h2; omega
  -- a direction in general position
  obtain ⟨w, hw, hw1, hw2⟩ : ∃ w ∈ vectorSpan ℝ P.carrier, (∀ F, a F w ≠ 0) ∧ ∀ F G, F ≠ G → a F w ≠ a G w := by
    by_contra hcon
    push Not at hcon
    let K : T ⊕ {p : T × T // p.1 ≠ p.2} → Submodule ℝ (vectorSpan ℝ P.carrier) := fun j =>
      Sum.elim (fun F => LinearMap.ker ((a F).domRestrict _)) (fun p => LinearMap.ker ((a p.1.1 - a p.1.2).domRestrict _)) j
    have h1 : ⋃ j, (K j : Set (vectorSpan ℝ P.carrier)) = Set.univ := by
      refine Set.eq_univ_of_forall fun w => ?_
      rw [Set.mem_iUnion]
      by_cases h : ∀ F, a F w.1 ≠ 0
      · obtain ⟨F, G, h2, h3⟩ := hcon w.1 w.2 h
        exact ⟨Sum.inr ⟨(F, G), h2⟩, sub_eq_zero.2 h3⟩
      · push Not at h
        obtain ⟨F, hF⟩ := h
        exact ⟨Sum.inl F, hF⟩
    obtain ⟨j, hj⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h1
    rcases j with F | ⟨⟨F, G⟩, hFG⟩
    · obtain ⟨x, hx⟩ := hTne F
      have h2 : (⟨x - q, hsub x (F.1.2.subset hx)⟩ : vectorSpan ℝ P.carrier) ∈ K (Sum.inl F) := by rw [hj]; trivial
      have h3 : a F (x - q) = 0 := h2
      rw [((ha F x (F.1.2.subset hx)).2).2 hx] at h3
      exact one_ne_zero h3
    · refine hFG (Subtype.ext (Subtype.ext (Set.ext fun x => ?_)))
      have h2 : ∀ x ∈ P.carrier, a F (x - q) = a G (x - q) := fun x hx => by
        have h2 : (⟨x - q, hsub x hx⟩ : vectorSpan ℝ P.carrier) ∈ K (Sum.inr ⟨(F, G), hFG⟩) := by rw [hj]; trivial
        exact sub_eq_zero.1 h2
      constructor
      · intro hx
        have hxP := F.1.2.subset hx
        exact ((ha G x hxP).2).1 (by rw [← h2 x hxP]; exact ((ha F x hxP).2).2 hx)
      · intro hx
        have hxP := G.1.2.subset hx
        exact ((ha F x hxP).2).1 (by rw [h2 x hxP]; exact ((ha G x hxP).2).2 hx)
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∀ F, a F y + ε * a F w ≠ 0) ∧
      (∀ p : T × T, p.1 ≠ p.2 → (a p.1 y - a p.2 y) + ε * (a p.1 w - a p.2 w) ≠ 0) ∧
      (∀ p : T × T, a p.2 y < a p.1 y → 0 < (a p.1 y - a p.2 y) + ε * (a p.1 w - a p.2 w)) ∧
      (∀ F, c < a F y → 0 < (a F y - c) + ε * a F w) ∧ ∀ F, a F y < c → 0 < (c - a F y) + ε * -a F w := by
    refine (eventually_all.2 fun F => eventually_ne (hw1 F)).and ((eventually_all.2 fun p => ?_).and
      ((eventually_all.2 fun p => ?_).and ((eventually_all.2 fun F => ?_).and (eventually_all.2 fun F => ?_))))
    · by_cases h : p.1 = p.2
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact (eventually_ne (sub_ne_zero.2 (hw2 _ _ h))).mono fun _ h _ => h
    · by_cases h : a p.2 y < a p.1 y
      · exact (eventually_pos (sub_pos.2 h)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h' => absurd h' h
    · by_cases h : c < a F y
      · exact (eventually_pos (sub_pos.2 h)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h' => absurd h' h
    · by_cases h : a F y < c
      · exact (eventually_pos (sub_pos.2 h)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨ε, h2, h3, h4, h5, h6⟩ := h1.exists
  have hd : ∀ F, a F (y + ε • w) = a F y + ε * a F w := fun F => by simp
  refine ⟨y + ε • w, Submodule.add_mem _ hy (Submodule.smul_mem _ _ hw), fun F => by rw [hd]; exact h2 F, fun F G h => ?_,
    fun F G h => ?_, fun F h => ?_, fun F h => ?_⟩
  · by_contra hne
    refine h3 (F, G) hne ?_
    rw [hd, hd] at h; simp only; linarith
  · have := h4 (F, G) h
    rw [hd, hd]; simp only at this; linarith
  · have := h5 F h
    rw [hd]; linarith
  · have := h6 F h
    rw [hd]; linarith

/-- **A line shelling in which the facets containing a given vertex come first.** -/
theorem exists_shelling {N : ℕ} (P : Polytope N) {V : Face P} (hV : frank P V = 1) (hVt : V < ⊤) :
    ∃ (m : ℕ) (S : LineShelling P m) (r : ℕ), 1 ≤ r ∧ r < m ∧ S.facet '' {i | i.1 < r} = {F | F ⋖ ⊤ ∧ V ≤ F} := by
  classical
  have hE := isEulerian_face P
  have hbV : ⊥ < V := bot_lt_atom hE (frank_bot P) hV
  obtain ⟨v, hv, hVv⟩ := exists_vertex P hV
  obtain ⟨q, hq, hq'⟩ := exists_interior P
  let T := {F : Face P // F ⋖ ⊤}
  have hT : ∀ F : T, ∃ a : Eu N →ₗ[ℝ] ℝ, ∀ x ∈ P.carrier, a (x - q) ≤ 1 ∧ (a (x - q) = 1 ↔ x ∈ F.1.1) := fun F =>
    exists_normal hq fun h => F.2.ne (hq' _ h)
  choose a ha using hT
  have hsub : ∀ x ∈ P.carrier, x - q ∈ vectorSpan ℝ P.carrier := fun x hx => vsub_mem_vectorSpan ℝ hx hq
  obtain ⟨dir, hdir, hd0, hdinj, hdlt, -, -⟩ := exists_perturb P (by
    have := hE.mono hVt
    omega) hq ha (hsub v hv) 0
  have hinj : Function.Injective fun F : T => -a F dir := by
    intro F G h
    exact hdinj _ _ (neg_injective h)
  obtain ⟨m, ⟨e₀⟩⟩ : ∃ m, Nonempty (Fin m ≃ T) := ⟨_, ⟨(Fintype.equivFin T).symm⟩⟩
  let e : Fin m ≃ T := (Tuple.sort fun i => -a (e₀ i) dir).trans e₀
  have hanti : StrictAnti fun i => a (e i) dir := by
    have h5 : Monotone fun i => -a (e i) dir := Tuple.monotone_sort fun i => -a (e₀ i) dir
    have h6 := h5.strictMono_of_injective (hinj.comp e.injective)
    exact fun i j hij => neg_lt_neg_iff.1 (h6 hij)
  let S : LineShelling P m :=
    { facet := fun i => (e i).1
      injective := Subtype.val_injective.comp e.injective
      isFacet := fun F => ⟨fun h => ⟨e.symm ⟨F, h⟩, by rw [e.apply_symm_apply]⟩, by rintro ⟨i, rfl⟩; exact (e i).2⟩
      q := q
      q_mem := hq
      dir := dir
      dir_mem := hdir
      a := fun i => a (e i)
      le_one := fun i x hx => (ha _ x hx).1
      eq_one := fun i x hx => (ha _ x hx).2
      ne_zero := fun i => hd0 _
      strictAnti := hanti }
  have hVle : ∀ F : Face P, V ≤ F ↔ v ∈ F.1 := fun F => V_le_iff hv hVv F
  have hdown : ∀ i j, i ≤ j → V ≤ (e j).1 → V ≤ (e i).1 := by
    intro i j hij hj
    by_contra hi
    rw [hVle] at hi hj
    refine (hanti.antitone hij).not_gt (hdlt (e j) (e i) ?_)
    rw [((ha (e j) v hv).2).2 hj]
    exact lt_of_le_of_ne (ha (e i) v hv).1 fun h => hi (((ha (e i) v hv).2).1 h)
  obtain ⟨F₁, h5, h6⟩ := exists_coatom_not_ge hE (face_hinf P) hbV hVt
  obtain ⟨F₂, h7, h8⟩ := exists_coatom_le hVt
  have hex : ∃ n, ∃ i : Fin m, i.1 = n ∧ ¬ V ≤ (e i).1 := ⟨_, e.symm ⟨F₁, h5⟩, rfl, by rw [e.apply_symm_apply]; exact h6⟩
  obtain ⟨i₀, hi₀, hi₀'⟩ := Nat.find_spec hex
  have hiff : ∀ i : Fin m, i.1 < Nat.find hex ↔ V ≤ (e i).1 := by
    intro i
    constructor
    · intro hi
      by_contra h
      exact Nat.find_min hex hi ⟨i, rfl, h⟩
    · intro hi
      by_contra h
      exact hi₀' (hdown i₀ i (Fin.le_def.2 (by omega)) hi)
  refine ⟨m, S, Nat.find hex, ?_, by rw [← hi₀]; exact i₀.2, ?_⟩
  · have := (hiff (e.symm ⟨F₂, h7⟩)).2 (by rw [e.apply_symm_apply]; exact h8)
    omega
  · ext F
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(e i).2, (hiff i).1 hi⟩
    · rintro ⟨h9, h10⟩
      exact ⟨e.symm ⟨F, h9⟩, (hiff _).2 (by rw [e.apply_symm_apply]; exact h10), by
        change (e (e.symm _)).1 = F; rw [e.apply_symm_apply]⟩

end AugmentedChowSimplexMinimum
