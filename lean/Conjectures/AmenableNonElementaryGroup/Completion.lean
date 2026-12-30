import Conjectures.AmenableNonElementaryGroup.ProP

/-!
# Completion of a sequence of split inclusions

`lemma_5`: a sequence of split inclusions `(H i, U i) → (H (i + 1), U (i + 1))` of groups in `𝒜` has a
completion `(L, V)` in `𝒜` with compatible split inclusions `(H i, U i) → (L, V)`.  The group `L` is
constructed from germs at infinity of sequences in `∏ n, H n`.
-/

namespace AmenableNonElementaryGroup

open Topology Filter

universe u

namespace SplitInclusion

variable {H G : Type u} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
  {U : Subgroup H} {K : Subgroup G} {j : H →* G} {r : K →* U}

/-- The open subgroup `K H = D ⋊ H`. -/
def hull (h : SplitInclusion U K j r) : Subgroup G where
  carrier := {g | ∃ x : H, ∃ k : K, r k = 1 ∧ g = j x * k}
  one_mem' := ⟨1, 1, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨x, k, hk, rfl⟩ ⟨y, l, hl, rfl⟩
    obtain ⟨k', hk', h1⟩ := h.normalises y⁻¹ k hk
    refine ⟨x * y, k' * l, by rw [map_mul, h1, hl, one_mul], ?_⟩
    rw [Subgroup.coe_mul, hk']
    simp [mul_assoc]
  inv_mem' := by
    rintro _ ⟨x, k, hk, rfl⟩
    obtain ⟨k', hk', h1⟩ := h.normalises x k⁻¹ (by rw [map_inv, hk, inv_one])
    refine ⟨x⁻¹, k', h1, ?_⟩
    rw [hk']
    simp [mul_assoc]

theorem mem_hull (h : SplitInclusion U K j r) {g : G} :
    g ∈ h.hull ↔ ∃ x : H, ∃ k : K, r k = 1 ∧ g = j x * k := Iff.rfl

theorem hull_eq (h : SplitInclusion U K j r) : h.hull = K ⊔ j.range := by
  apply le_antisymm
  · rintro _ ⟨x, k, -, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right ⟨x, rfl⟩) (Subgroup.mem_sup_left k.2)
  · refine sup_le (fun k hk => ?_) ?_
    · obtain ⟨d, hd, hdk⟩ := h.exists_retract_mul ⟨k, hk⟩
      obtain ⟨d', hd', h1⟩ := h.normalises (r ⟨k, hk⟩ : H)⁻¹ d hd
      refine ⟨r ⟨k, hk⟩, d', h1, ?_⟩
      refine hdk.trans ?_
      rw [hd']
      simp [mul_assoc]
    · rintro _ ⟨x, rfl⟩
      exact ⟨x, 1, by simp, by simp⟩

/-- If `(H, U) → (G, K)` is a split inclusion and `H ∈ 𝒜`, then `K H ∈ 𝒜`. -/
theorem classA_hull [TDLCSC G] (h : SplitInclusion U K j r) (hK : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) (hH : ClassA H) : IsOpen (h.hull : Set G) ∧ ClassA h.hull := by
  have := hH.tdlcsc
  have hle : K ≤ h.hull := by rw [h.hull_eq]; exact le_sup_left
  have ho : IsOpen (h.hull : Set G) := Subgroup.isOpen_mono hle hK
  refine ⟨ho, ?_⟩
  have := TDLCSC.of_isOpen ho
  let D : Subgroup h.hull := (r.ker.map K.subtype).subgroupOf h.hull
  have hD : ∀ g : h.hull, g ∈ D ↔ ∃ k : K, r k = 1 ∧ (k : G) = g := fun g => by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]; rfl
  have hDn : D.Normal := by
    refine ⟨fun d hd g => ?_⟩
    obtain ⟨k, hk, hkd⟩ := (hD d).1 hd
    obtain ⟨x, l, hl, hg⟩ := h.mem_hull.1 g.2
    obtain ⟨k', hk', h1⟩ := h.normalises x (l * k * l⁻¹) (by simp [hl, hk])
    refine (hD _).2 ⟨k', h1, ?_⟩
    rw [hk']
    simp [hg, ← hkd, mul_assoc]
  have hDc : IsCompact (D : Set h.hull) := by
    have h1 : IsCompact ((↑) '' (r.ker : Set K) : Set G) := by
      have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
      have : IsClosed (r.ker : Set K) := isClosed_singleton.preimage h.continuous
      exact this.isCompact.image continuous_subtype_val
    exact (Subgroup.isClosed_of_isOpen _ ho).isClosedEmbedding_subtypeVal.isCompact_preimage h1
  refine .of_compact_normal hDc hH (j.codRestrict h.hull fun x => ⟨x, 1, by simp, by simp⟩)
    (h.isClosedEmbedding.continuous.subtype_mk _) fun g => ?_
  obtain ⟨x, l, hl, hg⟩ := h.mem_hull.1 g.2
  exact ⟨x, (hD _).2 ⟨l, hl, by
    rw [Subgroup.coe_mul, hg]; exact (inv_mul_cancel_left (j x) (l : G)).symm⟩⟩

end SplitInclusion

namespace Completion

variable {H : ℕ → Type u} [∀ i, Group (H i)] (U : ∀ i, Subgroup (H i))
  (j : ∀ i, H i →* H (i + 1)) (r : ∀ i, U (i + 1) →* U i)

/-- The inverse limit of the groups `U i` with respect to the retractions. -/
def limU : Subgroup (∀ i, U i) where
  carrier := {x | ∀ i, r i (x (i + 1)) = x i}
  one_mem' i := map_one _
  mul_mem' hx hy i := by
    change r i (_ * _) = _
    rw [map_mul, hx i, hy i]; rfl
  inv_mem' hx i := by
    change r i (_)⁻¹ = _
    rw [map_inv, hx i]; rfl

/-- Sequences that are eventually 1. -/
def null (H : ℕ → Type u) [∀ i, Group (H i)] : Subgroup (∀ i, H i) where
  carrier := {x | ∀ᶠ i in atTop, x i = 1}
  one_mem' := .of_forall fun _ => rfl
  mul_mem' hx hy := by
    filter_upwards [hx, hy] with i h1 h2
    rw [Pi.mul_apply, h1, h2, one_mul]
  inv_mem' hx := by
    filter_upwards [hx] with i h1
    rw [Pi.inv_apply, h1, inv_one]

instance : (null H).Normal := ⟨fun x hx g => by
  change ∀ᶠ i in atTop, _
  filter_upwards [hx] with i h1
  simp [h1]⟩

/-- The group of germs at infinity of sequences. -/
abbrev Germs (H : ℕ → Type u) [∀ i, Group (H i)] : Type u := (∀ i, H i) ⧸ null H

theorem mk_eq_mk {x y : ∀ i, H i} (h : ∀ᶠ i in atTop, x i = y i) : (x : Germs H) = y := by
  refine QuotientGroup.eq.2 ?_
  change ∀ᶠ i in atTop, _
  filter_upwards [h] with i hi
  simp [hi]

theorem eventually_eq {x y : ∀ i, H i} (h : (x : Germs H) = y) : ∀ᶠ i in atTop, x i = y i := by
  have h1 : ∀ᶠ i in atTop, (x⁻¹ * y) i = 1 := QuotientGroup.eq.1 h
  filter_upwards [h1] with i hi
  exact inv_mul_eq_one.1 hi

/-- The germ of a sequence in the inverse limit. -/
def limGerm : limU U r →* Germs H :=
  (QuotientGroup.mk' (null H)).comp
    { toFun := fun x i => (x.1 i : H i)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

/-- The maps `H i → H n`; they are 1 for `n < i`. -/
def tr (i : ℕ) : ∀ n, H i →* H n
  | 0 => if h : i = 0 then h ▸ MonoidHom.id (H i) else 1
  | n + 1 => if h : i = n + 1 then h ▸ MonoidHom.id (H i) else (j n).comp (tr i n)

theorem tr_self (i : ℕ) : tr j i i = MonoidHom.id (H i) := by
  cases i <;> simp [tr]

theorem tr_succ {i n : ℕ} (h : i ≤ n) (x : H i) :
    tr j i (n + 1) x = j n (tr j i n x) := by
  rw [tr, dite_eq_right (by omega)]
  rfl

theorem tr_step (i : ℕ) {n : ℕ} (h : i + 1 ≤ n) (x : H i) :
    tr j (i + 1) n (j i x) = tr j i n x := by
  induction n, h using Nat.le_induction with
  | base => rw [tr_self, tr_succ j le_rfl, tr_self]; rfl
  | succ n hn ih => rw [tr_succ j hn, tr_succ j (by omega), ih]

/-- The germ of the constant sequence of an element of `H i`. -/
def constGerm (i : ℕ) : H i →* Germs H :=
  (QuotientGroup.mk' (null H)).comp
    { toFun := fun x n => tr j i n x
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _ }

theorem constGerm_step (i : ℕ) (x : H i) : constGerm j (i + 1) (j i x) = constGerm j i x :=
  mk_eq_mk ((eventually_ge_atTop (i + 1)).mono fun _ hn => tr_step j i hn x)

variable {U r}

theorem lim_eq {x y : ∀ i, U i} (hx : x ∈ limU U r) (hy : y ∈ limU U r) {n m : ℕ} (hmn : m ≤ n)
    (h : x n = y n) : x m = y m := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n hn ih => exact ih (by rw [← hx n, ← hy n, h])

theorem limGerm_injective : Function.Injective (limGerm U r) := by
  intro x y h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_eq h)
  refine Subtype.ext (funext fun m => ?_)
  exact lim_eq x.2 y.2 (le_max_left m N) (Subtype.ext (hN _ (le_max_right m N)))

/-- A sequence that is compatible from the index `i` on agrees there with an element of the limit. -/
theorem exists_lim (i : ℕ) (x : ∀ n, U n) (hx : ∀ n ≥ i, r n (x (n + 1)) = x n) :
    ∃ y : limU U r, ∀ n ≥ i, y.1 n = x n := by
  induction i generalizing x with
  | zero => exact ⟨⟨x, fun n => hx n n.zero_le⟩, fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨y, hy⟩ := ih (Function.update x i (r i (x (i + 1)))) (fun n hn => by
      rw [Function.update_of_ne (by omega : n + 1 ≠ i)]
      rcases hn.eq_or_lt with rfl | hn
      · rw [Function.update_self]
      · rw [Function.update_of_ne (by omega), hx n hn])
    exact ⟨y, fun n hn => by rw [hy n (by omega), Function.update_of_ne (by omega)]⟩

variable [∀ i, TopologicalSpace (H i)]

theorem exists_mem_nhds (hr : ∀ i, Continuous (r i)) {W : Set (limU U r)} (hW : W ∈ 𝓝 1) (i : ℕ) :
    ∃ n ≥ i, ∃ O ∈ 𝓝 (1 : H n), ∀ x : limU U r, (x.1 n : H n) ∈ O → x ∈ W := by
  have hρ : ∀ m n, m ≤ n → ∃ ρ : U n →* U m, Continuous ρ ∧ ∀ x ∈ limU U r, ρ (x n) = x m := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => exact ⟨MonoidHom.id _, continuous_id, fun _ _ => rfl⟩
    | succ n hn ih =>
      obtain ⟨ρ, hρ, h1⟩ := ih
      exact ⟨ρ.comp (r n), hρ.comp (hr n), fun x hx => by
        rw [MonoidHom.comp_apply, hx n, h1 x hx]⟩
  rw [nhds_subtype_eq_comap] at hW
  obtain ⟨W', hW', hWW⟩ := hW
  rw [nhds_pi, mem_pi] at hW'
  obtain ⟨I, hI, t, ht, htW⟩ := hW'
  obtain ⟨N, hN⟩ := hI.bddAbove
  refine ⟨max i N, le_max_left _ _, ?_⟩
  have h1 : ∀ᶠ y : U (max i N) in 𝓝 1, ∀ m ∈ I, ∀ x ∈ limU U r, x (max i N) = y → x m ∈ t m := by
    refine (eventually_all_finite hI).2 fun m hm => ?_
    obtain ⟨ρ, hρ, h2⟩ := hρ m (max i N) ((hN hm).trans (le_max_right _ _))
    have h3 : ρ ⁻¹' t m ∈ 𝓝 1 := hρ.continuousAt.preimage_mem_nhds (by rw [map_one]; exact ht m)
    filter_upwards [h3] with y hy x hx hxy
    rw [← h2 x hx, hxy]
    exact hy
  rw [nhds_subtype_eq_comap] at h1
  obtain ⟨O, hO, hO1⟩ := h1
  exact ⟨O, hO, fun x hx => hWW (htW fun m hm => hO1 (a := x.1 (max i N)) hx m hm x.1 x.2 rfl)⟩

end Completion

open Completion in
/-- Lemma 5 (completion).  Let `(H i, U i) → (H (i + 1), U (i + 1))` be split inclusions with
`H i ∈ 𝒜`.  There are a pair `(L, V)` with `L ∈ 𝒜` and split inclusions `(H i, U i) → (L, V)`,
compatible with the given ones, such that `L` is the union of the sets `V H i`.  If all `U i` are
pro-`p`, then `V` is pro-`p`. -/
theorem lemma_5 {H : ℕ → Type u} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    {U : ∀ i, Subgroup (H i)} {j : ∀ i, H i →* H (i + 1)} {r : ∀ i, U (i + 1) →* U i}
    (hH : ∀ i, ClassA (H i)) (hU : ∀ i, IsOpen (U i : Set (H i)))
    (hUc : ∀ i, IsCompact (U i : Set (H i)))
    (h : ∀ i, SplitInclusion (U i) (U (i + 1)) (j i) (r i)) :
    ∃ (L : Type u) (_ : Group L) (_ : TopologicalSpace L) (V : Subgroup L)
      (e : ∀ i, H i →* L) (s : ∀ i, V →* U i), ClassA L ∧ IsOpen (V : Set L) ∧
        IsCompact (V : Set L) ∧ (∀ i, SplitInclusion (U i) V (e i) (s i)) ∧
        (∀ i, (e (i + 1)).comp (j i) = e i) ∧ (∀ i, (r i).comp (s (i + 1)) = s i) ∧
        (∀ x : L, ∃ i, ∃ v ∈ V, ∃ y : H i, x = v * e i y) ∧
        ∀ p : ℕ, (∀ i, ProP p (U i)) → ProP p V := by
  have hT : ∀ i, TDLCSC (H i) := fun i => (hH i).tdlcsc
  have hr : ∀ i, Continuous (r i) := fun i => (h i).continuous
  have hUT : ∀ i, TDLCSC (U i) := fun i => TDLCSC.of_isOpen (hU i)
  have hUK : ∀ i, CompactSpace (U i) := fun i => isCompact_iff_compactSpace.1 (hUc i)
  have hPi : TDLCSC (∀ i, U i) := .pi
  -- the inverse limit
  have hVcl : IsClosed (limU U r : Set (∀ i, U i)) := by
    have : (limU U r : Set (∀ i, U i)) = ⋂ i, {x | r i (x (i + 1)) = x i} := by
      ext x
      exact ⟨fun h => Set.mem_iInter.2 h, fun h => Set.mem_iInter.1 h⟩
    rw [this]
    exact isClosed_iInter fun i => isClosed_eq ((hr i).comp (continuous_apply _)) (continuous_apply i)
  have hVT : TDLCSC (limU U r) := TDLCSC.of_isClosed hVcl
  have hVK : CompactSpace (limU U r) := isCompact_iff_compactSpace.1 hVcl.isCompact
  have hev : ∀ i, Continuous fun x : limU U r => (x.1 i : H i) := fun i =>
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)
  -- the group
  let Λ : Subgroup (Germs H) :=
    Subgroup.closure (Set.range (limGerm U r) ∪ ⋃ i, Set.range (constGerm j i))
  let κ : limU U r →* Λ := (limGerm U r).codRestrict Λ fun x =>
    Subgroup.subset_closure (.inl ⟨x, rfl⟩)
  let e : ∀ i, H i →* Λ := fun i => (constGerm j i).codRestrict Λ fun x =>
    Subgroup.subset_closure (.inr (Set.mem_iUnion.2 ⟨i, x, rfl⟩))
  have hκ : Function.Injective κ := fun x y hxy => limGerm_injective (congrArg Subtype.val hxy)
  have he : ∀ i x, e (i + 1) (j i x) = e i x := fun i x => Subtype.ext (constGerm_step j i x)
  have het : ∀ i n (_ : i ≤ n) y, e i y = e n (tr j i n y) := by
    intro i n hn y
    induction n, hn using Nat.le_induction with
    | base => rw [tr_self]; rfl
    | succ n hn ih => rw [tr_succ j hn, he, ih]
  have hU' : ∀ i (n) (_ : i ≤ n) (u : U i), tr j i n u ∈ U n := by
    intro i n hn u
    induction n, hn using Nat.le_induction with
    | base => rw [tr_self]; exact u.2
    | succ n hn ih => rw [tr_succ j hn]; exact (h n).mem_iff.2 ih
  -- the constant sequences of elements of `U i`
  have hconst : ∀ i (u : U i), ∃ x : limU U r, κ x = e i u ∧ x.1 i = u := by
    intro i u
    obtain ⟨x, hx⟩ := exists_lim (r := r) i
      (fun n => if hn : i ≤ n then ⟨tr j i n u, hU' i n hn u⟩ else 1) (fun n hn => by
        rw [dite_eq_left (by omega : i ≤ n + 1), dite_eq_left hn]
        have h1 := (h n).retract ⟨_, hU' i n hn u⟩ (by
          rw [← tr_succ j hn]; exact hU' i (n + 1) (by omega) u)
        rw [← h1]
        exact congrArg (r n) (Subtype.ext (tr_succ j hn _)))
    refine ⟨x, Subtype.ext (mk_eq_mk ((eventually_ge_atTop i).mono fun n hn => ?_)), ?_⟩
    · change (x.1 n : H n) = _
      rw [hx n hn, dite_eq_left hn]
      rfl
    · rw [hx i le_rfl, dite_eq_left le_rfl]
      exact Subtype.ext (by simp [tr_self])
  -- conjugation by elements of `H i`
  have hconj : ∀ i (y : H i) (x : limU U r), y * x.1 i * y⁻¹ ∈ U i →
      ∃ z : limU U r, κ z = e i y * κ x * (e i y)⁻¹ ∧
        ∀ n ≥ i, (z.1 n : H n) = tr j i n y * x.1 n * (tr j i n y)⁻¹ := by
    intro i y x hx
    have h1 : ∀ n (_ : i ≤ n), tr j i n y * x.1 n * (tr j i n y)⁻¹ ∈ U n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simpa [tr_self] using hx
      | succ n hn ih =>
        have h2 := x.2 n
        obtain ⟨k, hk, -⟩ := (h n).conj_mem (tr j i n y) (x.1 (n + 1)) (by rw [h2]; exact ih)
        rw [tr_succ j hn, ← hk]
        exact k.2
    obtain ⟨z, hz⟩ := exists_lim (r := r) i
      (fun n => if hn : i ≤ n then ⟨_, h1 n hn⟩ else 1) (fun n hn => by
        rw [dite_eq_left (by omega : i ≤ n + 1), dite_eq_left hn]
        have h2 := x.2 n
        obtain ⟨k, hk, hk1⟩ := (h n).conj_mem (tr j i n y) (x.1 (n + 1))
          (by rw [h2]; exact h1 n hn)
        rw [h2] at hk1
        refine Subtype.ext (Eq.trans ?_ hk1)
        exact congrArg (fun u => (r n u : H n)) (Subtype.ext (by rw [hk, ← tr_succ j hn])))
    have h3 : ∀ n ≥ i, (z.1 n : H n) = tr j i n y * x.1 n * (tr j i n y)⁻¹ := fun n hn => by
      rw [hz n hn, dite_eq_left hn]
    refine ⟨z, Subtype.ext (mk_eq_mk ?_), h3⟩
    exact (eventually_ge_atTop i).mono h3
  have hnear : ∀ i (y : H i), ConjNear κ (e i y) := by
    intro i y W hW
    obtain ⟨n, hn, O, hO, hOW⟩ := exists_mem_nhds hr hW i
    have h1 : ∀ᶠ x : limU U r in 𝓝 1, y * x.1 i * y⁻¹ ∈ U i := by
      have : Continuous fun x : limU U r => y * x.1 i * y⁻¹ := ((hev i).const_mul y).mul_const _
      exact this.continuousAt.eventually_mem ((hU i).mem_nhds (by
        change y * ((1 : U i) : H i) * y⁻¹ ∈ U i; simp [(U i).one_mem]))
    have h2 : ∀ᶠ x : limU U r in 𝓝 1, tr j i n y * x.1 n * (tr j i n y)⁻¹ ∈ O := by
      have : Continuous fun x : limU U r => tr j i n y * x.1 n * (tr j i n y)⁻¹ :=
        ((hev n).const_mul _).mul_const _
      refine this.continuousAt.eventually_mem ?_
      convert hO
      change tr j i n y * ((1 : U n) : H n) * (tr j i n y)⁻¹ = 1
      simp
    filter_upwards [h1, h2] with x hx hx2
    obtain ⟨z, hz, hz2⟩ := hconj i y x hx
    exact ⟨z, hOW z (by rw [hz2 n hn]; exact hx2), hz⟩
  -- generation
  have hgen : Subgroup.closure (Set.range κ ∪ ⋃ i, Set.range (e i)) = ⊤ := by
    have h1 := Subgroup.closure_closure_coe_preimage
      (k := Set.range (limGerm U r) ∪ ⋃ i, Set.range (constGerm j i))
    refine eq_top_iff.2 (h1.symm.le.trans (Subgroup.closure_mono ?_))
    rintro ⟨x, hx⟩ (⟨y, hy⟩ | hy)
    · exact .inl ⟨y, Subtype.ext hy⟩
    · obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 hy
      exact .inr (Set.mem_iUnion.2 ⟨i, y, Subtype.ext hy⟩)
  choose D hD hDd using fun i => TopologicalSpace.exists_countable_dense (H i)
  obtain ⟨τ, hL, hκo⟩ := exists_glue κ hκ (C := ⋃ i, e i '' D i)
    (Set.countable_iUnion fun i => (hD i).image _) (by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro x (hx | hx)
      · exact Subgroup.subset_closure (.inl hx)
      · obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 hx
        have hn : (fun x => x⁻¹ * y) ⁻¹' (U i : Set (H i)) ∈ 𝓝 y :=
          ((hU i).preimage (by fun_prop)).mem_nhds (by simp [(U i).one_mem])
        obtain ⟨c, hc, hcD⟩ := mem_closure_iff_nhds.1 (hDd i y) _ hn
        obtain ⟨z, hz, -⟩ := hconst i ⟨_, hc⟩
        have := Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_union_right (Set.range κ)
          (Set.mem_iUnion.2 ⟨i, c, hcD, rfl⟩ : e i c ∈ ⋃ i, e i '' D i)))
          (Subgroup.subset_closure (Set.mem_union_left _ ⟨z, hz⟩))
        rwa [← map_mul, mul_inv_cancel_left] at this) (by
      intro s hs
      obtain ⟨i, y, -, rfl⟩ := Set.mem_iUnion.1 hs
      exact ⟨hnear i y, by rw [← map_inv]; exact hnear i _⟩)
  let V : Subgroup Λ := κ.range
  have hVo : IsOpen (V : Set Λ) := by simpa [V] using hκo.isOpen_range
  have hVc : IsCompact (V : Set Λ) := by simpa [V] using isCompact_range hκo.continuous
  have hκe : ∀ i (x : limU U r) (y : H i), κ x = e i y → y = x.1 i := by
    intro i x y hxy
    have h1 : ∀ᶠ n in atTop, (x.1 n : H n) = tr j i n y :=
      eventually_eq (congrArg Subtype.val hxy)
    obtain ⟨n, h2, hn⟩ := (h1.and (eventually_ge_atTop i)).exists
    clear h1
    induction n, hn using Nat.le_induction with
    | base => rw [h2, tr_self]; rfl
    | succ n hn ih =>
      refine ih ?_
      rw [tr_succ j hn] at h2
      have h3 : tr j i n y ∈ U n := (h n).mem_iff.1 (by rw [← h2]; exact (x.1 (n + 1)).2)
      rw [← x.2 n]
      have h4 := (h n).retract ⟨_, h3⟩ (by rw [← h2]; exact (x.1 (n + 1)).2)
      exact (congrArg (fun u => (r n u : H n)) (Subtype.ext h2)).trans (congrArg Subtype.val h4)
  have hcomap : ∀ i, V.comap (e i) = U i := by
    intro i
    ext y
    constructor
    · rintro ⟨x, hx⟩
      rw [hκe i x y hx]
      exact (x.1 i).2
    · intro hy
      obtain ⟨z, hz, -⟩ := hconst i ⟨y, hy⟩
      exact ⟨z, hz⟩
  have hemb : ∀ i, IsClosedEmbedding (e i) := by
    intro i
    have hinj : Function.Injective (e i) := by
      refine (injective_iff_map_eq_one _).2 fun y hy => ?_
      have := hκe i 1 y (by rw [hy, map_one])
      exact this
    refine isClosedEmbedding_of_compactOpen (e i) hinj ?_ hVo (by rw [hcomap]; exact hUc i)
    rw [ContinuousAt, map_one]
    intro W hW
    have h1 : κ ⁻¹' W ∈ 𝓝 1 := hκo.continuous.continuousAt.preimage_mem_nhds (by rwa [map_one])
    obtain ⟨n, hn, O, hO, hOW⟩ := exists_mem_nhds hr h1 i
    have h2 : ∀ n (_ : i ≤ n), Continuous (tr j i n) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rw [tr_self]; exact continuous_id
      | succ n hn ih =>
        exact ((h n).isClosedEmbedding.continuous.comp ih).congr fun y => (tr_succ j hn y).symm
    have h3 : tr j i n ⁻¹' O ∈ 𝓝 1 :=
      (h2 n hn).continuousAt.preimage_mem_nhds (by rwa [map_one])
    refine mem_map.2 ?_
    filter_upwards [h3, (hU i).mem_nhds (U i).one_mem] with y hy hyU
    obtain ⟨z, hz, -⟩ := hconst i ⟨y, hyU⟩
    have hzn : (z.1 n : H n) = tr j i n y := by
      exact (hκe n z _ (by rw [hz, het i n hn])).symm
    rw [Set.mem_preimage, ← hz]
    exact hOW z (by rw [hzn]; exact hy)
  -- the retractions
  have hsplit' : ∀ i, ∃ s : V →* U i, SplitInclusion (U i) V (e i) s ∧
      ∀ (v : V) x, κ x = v → s v = x.1 i := by
    intro i
    refine SplitInclusion.of_model κ hκo.isEmbedding
      ((Pi.evalMonoidHom (fun i => U i) i).comp (limU U r).subtype)
      ((continuous_apply i).comp continuous_subtype_val) (hemb i)
      (fun u => (hconst i u).imp fun _ h => h.1) (hκe i) fun y x hx1 => ?_
    obtain ⟨z, hz, hzn⟩ := hconj i y x (by
      rw [show x.1 i = 1 from hx1]; simp [(U i).one_mem])
    exact ⟨z, hz, Subtype.ext ((hzn i le_rfl).trans (by
      rw [show x.1 i = 1 from hx1]; simp))⟩
  choose s hsplit hs using hsplit'
  have hmono : Monotone fun i => (hsplit i).hull := by
    refine monotone_nat_of_le_succ fun i => ?_
    rw [(hsplit i).hull_eq, (hsplit (i + 1)).hull_eq]
    refine sup_le le_sup_left ?_
    rintro _ ⟨y, rfl⟩
    exact Subgroup.mem_sup_right ⟨j i y, he i y⟩
  have hcov : ∀ x : Λ, ∃ i, x ∈ (hsplit i).hull := by
    have h1 : ⨆ i, (hsplit i).hull = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro x (⟨y, rfl⟩ | hx)
      · refine Subgroup.mem_iSup_of_mem 0 ?_
        rw [(hsplit 0).hull_eq]
        exact Subgroup.mem_sup_left ⟨y, rfl⟩
      · obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 hx
        refine Subgroup.mem_iSup_of_mem i ?_
        rw [(hsplit i).hull_eq]
        exact Subgroup.mem_sup_right ⟨y, rfl⟩
    intro x
    exact (Subgroup.mem_iSup_of_directed hmono.directed_le).1 (h1 ▸ Subgroup.mem_top x)
  have hA := fun i => (hsplit i).classA_hull hVo hVc (hH i)
  refine ⟨Λ, _, τ, V, e, s, ?_, hVo, hVc, hsplit, fun i => MonoidHom.ext (he i), fun i => ?_,
    fun x => ?_, fun p hp => ?_⟩
  · refine .of_directed (ι := ULift ℕ) (fun i => (hsplit i.down).hull) (fun i => (hA _).1)
      (fun a b => ⟨⟨max a.down b.down⟩, hmono (le_max_left _ _), hmono (le_max_right _ _)⟩)
      (fun x => ?_) fun i => (hA _).2
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨⟨i⟩, hi⟩
  · refine MonoidHom.ext fun v => ?_
    obtain ⟨x, hx⟩ := v.2
    rw [MonoidHom.comp_apply, hs _ v x hx, hs _ v x hx]
    exact x.2 i
  · obtain ⟨i, y, k, hk, hx⟩ := hcov x
    obtain ⟨k', hk', -⟩ := (hsplit i).normalises y k hk
    exact ⟨i, k', k'.2, y, by rw [hk', hx]; simp⟩
  · have h1 : ProP p (limU U r) := by
      refine .of_pow_mem fun x W hW => ?_
      obtain ⟨n, -, O, hO, hOW⟩ := exists_mem_nhds hr hW 0
      obtain ⟨m, hm⟩ := (hp n).exists_pow_mem (x.1 n)
        (continuous_subtype_val.continuousAt.preimage_mem_nhds hO : ((↑) : U n → H n) ⁻¹' O ∈ 𝓝 1)
      exact ⟨m, hOW _ hm⟩
    exact h1.of_surjective κ.rangeRestrict (hκo.continuous.subtype_mk _) κ.rangeRestrict_surjective

end AmenableNonElementaryGroup
