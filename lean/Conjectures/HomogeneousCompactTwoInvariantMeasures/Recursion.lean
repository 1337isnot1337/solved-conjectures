import Conjectures.HomogeneousCompactTwoInvariantMeasures.Halves
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Order

/-!
# The choice of the set `A`

Section 6 of the written proof. For a countable dense set `Q` and a map `δ : Q → B`, the set
`Dom δ` consists of the points `x` at which `δ` has a limit `limit δ x` along `Q \ {x}`, and `Mov δ`
consists of the points of `Dom δ` whose limit is not in the orbit `Λ x`. Lemma 6 (`exists_set`)
gives a `Λ`-invariant set `A` by a transfinite recursion over at most continuum many tasks.
-/

open MeasureTheory Set TopologicalSpace Filter Topology Cardinal

namespace HomogeneousCompactTwoInvariantMeasures

/-! ### The recursion -/

/-- The transfinite recursion. Every task `t` asks for a pair in `G t` whose first component lies in
`A` and whose second component does not. -/
theorem exists_set_of_tasks {Y T : Type} (hT : #T ≤ 𝔠) {Y₀ : Set Y} (h0 : Y₀.Countable)
    (G : T → Set (Y × Y)) (hG : ∀ t, ∀ p ∈ G t, p.1 ≠ p.2)
    (hbig : ∀ t, ∀ S S' : Set Y, #S < 𝔠 → #S' < 𝔠 → ∃ p ∈ G t, p.1 ∉ S ∧ p.2 ∉ S') :
    ∃ A : Set Y, Disjoint A Y₀ ∧ ∀ t, ∃ p ∈ G t, p.1 ∈ A ∧ p.2 ∉ A := by
  obtain ⟨r, hr, hrT⟩ := exists_ord_eq T
  have hcard : ∀ t, #{u // r u t} < 𝔠 := fun t ↦ by
    refine lt_of_lt_of_le ?_ hT
    rw [← Ordinal.card_typein (r := r)]
    exact card_typein_lt t hrT
  have step : ∀ t (prev : ∀ u, r u t → Y × Y), ∃ p ∈ G t,
      p.1 ∉ Y₀ ∪ range (fun u : {u // r u t} ↦ (prev u.1 u.2).2) ∧
        p.2 ∉ range (fun u : {u // r u t} ↦ (prev u.1 u.2).1) := by
    intro t prev
    refine hbig t _ _ ((mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_le_continuum ?_ ?_)) ?_
    · exact h0.le_aleph0.trans_lt aleph0_lt_continuum
    · exact mk_range_le.trans_lt (hcard t)
    · exact mk_range_le.trans_lt (hcard t)
  choose F hF1 hF2 hF3 using step
  let c : T → Y × Y := hr.wf.fix F
  have hc : ∀ t, c t = F t fun u _ ↦ c u := fun t ↦ hr.wf.fix_eq F t
  have h1 : ∀ t, c t ∈ G t := fun t ↦ by rw [hc]; exact hF1 _ _
  have h2 : ∀ t, (c t).1 ∉ Y₀ := fun t h ↦ by
    rw [hc] at h
    exact hF2 t _ (Or.inl h)
  have h3 : ∀ t u, r u t → (c t).1 ≠ (c u).2 := fun t u hu h ↦ by
    rw [hc t] at h
    exact hF2 t (fun u _ ↦ c u) (Or.inr ⟨⟨u, hu⟩, h.symm⟩)
  have h4 : ∀ t u, r u t → (c t).2 ≠ (c u).1 := fun t u hu h ↦ by
    rw [hc t] at h
    exact hF3 t (fun u _ ↦ c u) ⟨⟨u, hu⟩, h.symm⟩
  refine ⟨range fun t ↦ (c t).1, ?_, fun t ↦ ⟨c t, h1 t, mem_range_self t, ?_⟩⟩
  · rw [disjoint_left]
    rintro _ ⟨t, rfl⟩
    exact h2 t
  · rintro ⟨u, hu⟩
    rcases trichotomous_of r u t with h | rfl | h
    · exact h4 t u h hu.symm
    · exact hG u _ (h1 u) hu
    · exact h3 u t h hu

/-- Preimages of small sets under maps with countable fibres are small. -/
lemma mk_preimage_lt {X Y : Type} {E : Set X} {f : X → Y} (hf : ∀ y, {x ∈ E | f x = y}.Countable)
    {S : Set Y} (hS : #S < 𝔠) : #{x ∈ E | f x ∈ S} < 𝔠 := by
  have h1 : {x ∈ E | f x ∈ S} = ⋃ y : S, {x ∈ E | f x = y} := by
    ext x
    simp
  rw [h1]
  refine (mk_iUnion_le _).trans_lt ?_
  refine (mul_le_mul_right (ciSup_le' fun y : S ↦ (hf y).le_aleph0) _).trans_lt ?_
  exact mul_lt_of_lt aleph0_le_continuum hS aleph0_lt_continuum

/-- An uncountable Borel set has the cardinality of the continuum. -/
lemma mk_eq_continuum {E : Set B} (hE : MeasurableSet E) (hE' : ¬ E.Countable) : #E = 𝔠 := by
  have := hE.standardBorel
  have h1 : ¬ Countable E := hE'
  have h2 := Cardinal.mk_congr (PolishSpace.measurableEquivNatBoolOfNotCountable h1).toEquiv
  rw [h2]
  simp

lemma mk_B_le : #B ≤ 𝔠 := by
  have h1 : Function.Injective fun (x : B) (n : ℕ) ↦ (x n).val := fun x y h ↦
    funext fun n ↦ Fin.ext (congrFun h n)
  refine (mk_le_of_injective h1).trans ?_
  simp

/-! ### Limits along a countable dense set -/

variable {Q : Set B}

/-- The trace on `Q` of the punctured neighbourhoods of `x`. -/
def nbq (Q : Set B) (x : B) : Filter Q := comap Subtype.val (𝓝[≠] x)

lemma nbq_hasBasis (x : B) :
    (nbq Q x).HasBasis (fun _ : ℕ ↦ True) fun n ↦ {q | q.1 ∈ cell n x ∧ q.1 ≠ x} :=
  (nhdsWithin_hasBasis (nhds_hasBasis_cell x) _).comap _

lemma nbq_neBot (hQ : Dense Q) (x : B) : (nbq Q x).NeBot := by
  refine (nbq_hasBasis x).neBot_iff.2 fun {n} _ ↦ ?_
  obtain ⟨y, hy, hy'⟩ : (cell n x \ cell (n + 1) x).Nonempty := by
    obtain ⟨g, hg, h⟩ := exists_mem_diff n x
    exact ⟨g, hg, h⟩
  obtain ⟨q, hq, hqQ⟩ := hQ.inter_open_nonempty _
    ((isClopen_cell n x).diff (isClopen_cell (n + 1) x)).isOpen ⟨y, hy, hy'⟩
  exact ⟨⟨q, hqQ⟩, hq.1, fun h ↦ hq.2 (by rw [show q = x from h]; exact mem_cell_self _ _)⟩

/-- The points at which `δ` has a limit along `Q`. -/
def Dom (δ : Q → B) : Set B := {x | ∃ y, Tendsto δ (nbq Q x) (𝓝 y)}

/-- The limit `f_δ(x)` of `δ` at `x`. -/
noncomputable def limit (δ : Q → B) (x : B) : B := limUnder (nbq Q x) δ

lemma tendsto_limit {δ : Q → B} {x : B} (hx : x ∈ Dom δ) :
    Tendsto δ (nbq Q x) (𝓝 (limit δ x)) := tendsto_nhds_limUnder hx

lemma limit_eq (hQ : Dense Q) {δ : Q → B} {x y : B} (h : Tendsto δ (nbq Q x) (𝓝 y)) :
    limit δ x = y := by
  have := nbq_neBot hQ x
  exact h.limUnder_eq

/-- The points of `Dom δ` that are not mapped to a point of their orbit. -/
def Mov (δ : Q → B) : Set B := {x ∈ Dom δ | ∀ g ∈ Lam, limit δ x ≠ g x}

/-- The points near which `δ` varies only inside one cell of level `n`. -/
def smallOsc (δ : Q → B) (n : ℕ) : Set B :=
  {x | ∃ k, ∀ p q : Q, p.1 ∈ cell k x → p.1 ≠ x → q.1 ∈ cell k x → q.1 ≠ x → δ p ∈ cell n (δ q)}

lemma isOpen_smallOsc (δ : Q → B) (n : ℕ) : IsOpen (smallOsc δ n) := by
  refine isOpen_iff_mem_nhds.2 fun x ⟨k, hk⟩ ↦ ?_
  filter_upwards [cell_mem_nhds k x] with y hy
  by_cases hxy : y = x
  · rw [hxy]
    exact ⟨k, hk⟩
  · obtain ⟨j, hj⟩ := exists_cell_notMem hxy
    have h1 : ∀ p ∈ cell (max j k) y, p ∈ cell k x ∧ p ≠ x := fun p hp ↦
      ⟨cell_eq_of_mem hy ▸ cell_anti (le_max_right j k) y hp, by
        rintro rfl
        exact hj (cell_anti (le_max_left j k) y hp)⟩
    exact ⟨max j k, fun p q hp _ hq _ ↦
      hk p q (h1 _ hp).1 (h1 _ hp).2 (h1 _ hq).1 (h1 _ hq).2⟩

lemma Dom_eq (hQ : Dense Q) (δ : Q → B) : Dom δ = ⋂ n, smallOsc δ n := by
  ext x
  rw [mem_iInter]
  constructor
  · rintro ⟨y, hy⟩ n
    obtain ⟨k, -, hk⟩ := ((nbq_hasBasis x).tendsto_iff (nhds_hasBasis_cell y)).1 hy n trivial
    refine ⟨k, fun p q hp hp' hq hq' ↦ ?_⟩
    rw [cell_eq_of_mem (hk q ⟨hq, hq'⟩)]
    exact hk p ⟨hp, hp'⟩
  · intro h
    have := nbq_neBot hQ x
    obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map δ (nbq Q x))
    refine ⟨y, ((nbq_hasBasis x).tendsto_iff (nhds_hasBasis_cell y)).2 fun n _ ↦ ?_⟩
    obtain ⟨k, hk⟩ := h n
    refine ⟨k, trivial, fun q hq ↦ ?_⟩
    have h1 : cell n (δ q) ∈ map δ (nbq Q x) := by
      refine mem_map.2 (mem_of_superset ((nbq_hasBasis x).mem_of_mem (i := k) trivial) ?_)
      exact fun p hp ↦ hk p q hp.1 hp.2 hq.1 hq.2
    have h2 : y ∈ cell n (δ q) :=
      (isClopen_cell n (δ q)).isClosed.closure_subset (hy.mem_closure_of_mem _ h1)
    exact mem_cell_comm.1 h2

/-- `Dom δ` is a Borel set. It is even a `G_δ` set. -/
lemma measurableSet_Dom (hQ : Dense Q) (δ : Q → B) : MeasurableSet (Dom δ) := by
  rw [Dom_eq hQ]
  exact MeasurableSet.iInter fun n ↦ (isOpen_smallOsc δ n).measurableSet

lemma continuousOn_limit (hQ : Dense Q) (δ : Q → B) : ContinuousOn (limit δ) (Dom δ) := by
  intro x hx
  refine (nhds_hasBasis_cell _).tendsto_right_iff.2 fun n _ ↦ ?_
  obtain ⟨k, -, hk⟩ := ((nbq_hasBasis x).tendsto_iff (nhds_hasBasis_cell _)).1
    (tendsto_limit hx) n trivial
  filter_upwards [mem_nhdsWithin_of_mem_nhds (cell_mem_nhds k x), self_mem_nhdsWithin] with y hy hyD
  by_cases hxy : y = x
  · rw [hxy]
    exact mem_cell_self _ _
  · have := nbq_neBot hQ y
    refine (isClopen_cell n _).isClosed.mem_of_tendsto (tendsto_limit hyD) ?_
    obtain ⟨j, hj⟩ := exists_cell_notMem hxy
    filter_upwards [(nbq_hasBasis y).mem_of_mem (i := max j k) trivial] with q hq
    refine hk q ⟨cell_eq_of_mem hy ▸ cell_anti (le_max_right j k) y hq.1, ?_⟩
    intro h
    exact hj (h ▸ cell_anti (le_max_left j k) y hq.1)

/-- The set of points at which the limit agrees with a continuous map is a Borel set. -/
lemma measurableSet_agree (hQ : Dense Q) (δ : Q → B) {g : B → B} (hg : Continuous g) :
    MeasurableSet {x ∈ Dom δ | limit δ x = g x} := by
  have h1 : IsClosed {x : Dom δ | limit δ x.1 = g x.1} :=
    isClosed_eq (continuousOn_limit hQ δ).domRestrict (hg.comp continuous_subtype_val)
  have h2 := MeasurableSet.subtype_image (measurableSet_Dom hQ δ) h1.measurableSet
  convert h2 using 1
  ext x
  simp [and_comm]

lemma measurableSet_Mov (hQ : Dense Q) (δ : Q → B) : MeasurableSet (Mov δ) := by
  have : Mov δ = Dom δ \ ⋃ g : Lam, {x ∈ Dom δ | limit δ x = g.1 x} := by
    ext x
    simp only [Mov, mem_ofPred_eq, Set.mem_sdiff, mem_iUnion, not_exists, not_and, Subtype.forall]
    exact ⟨fun h ↦ ⟨h.1, fun g hg _ ↦ h.2 g hg⟩, fun h ↦ ⟨h.1, fun g hg ↦ h.2 g hg h.1⟩⟩
  rw [this]
  exact (measurableSet_Dom hQ δ).diff
    (MeasurableSet.iUnion fun g ↦ measurableSet_agree hQ δ g.1.continuous)

/-! ### Lemma 6 -/

lemma countable_orbit (y : Quotient orb) : {x | Quotient.mk orb x = y}.Countable := by
  induction y using Quotient.inductionOn with
  | h y =>
    refine (countable_range fun g : Lam ↦ g.1 y).mono fun x hx ↦ ?_
    obtain ⟨g, hg, h⟩ := Quotient.exact (show Quotient.mk orb x = Quotient.mk orb y from hx).symm
    exact ⟨⟨g, hg⟩, h⟩

/-- **Lemma 6.** There is a `Λ`-invariant set `A` that is disjoint from `Q` such that every Borel
subset of `A` is countable, and such that for every `δ : Q → B` for which `Mov δ` is uncountable and
all fibres of `limit δ` are countable, some point of `A ∩ Mov δ` has its limit outside `A`. -/
theorem exists_set (hQc : Q.Countable) (hQ : Dense Q) :
    ∃ A : Set B, (∀ g ∈ Lam, ∀ x ∈ A, g x ∈ A) ∧ Disjoint A Q ∧
      (∀ E ⊆ A, MeasurableSet E → E.Countable) ∧
      ∀ δ : Q → B, ¬ (Mov δ).Countable → (∀ y, {x ∈ Dom δ | limit δ x = y}.Countable) →
        ∃ a ∈ A ∩ Mov δ, limit δ a ∉ A := by
  let T₁ := {E : Set B // MeasurableSet E ∧ ¬ E.Countable}
  let T₂ := {δ : Q → B // ¬ (Mov δ).Countable ∧ ∀ y, {x ∈ Dom δ | limit δ x = y}.Countable}
  have hT₁ : #T₁ ≤ 𝔠 := by
    have h1 : Function.Injective fun E : T₁ ↦ (⟨E.1, E.2.1⟩ : {E : Set B | MeasurableSet E}) :=
      fun E F h ↦ Subtype.ext (congrArg (fun q : {E : Set B | MeasurableSet E} ↦ q.1) h)
    refine (mk_le_of_injective h1).trans ?_
    obtain ⟨g, hg, hm⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := B)
    rw [hm]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum
      (hg.le_aleph0.trans aleph0_le_continuum)
  have hT₂ : #T₂ ≤ 𝔠 := by
    refine (mk_subtype_le _).trans ?_
    rw [← Cardinal.power_def]
    calc #B ^ #Q ≤ 𝔠 ^ #Q := power_le_power_right mk_B_le
      _ ≤ 𝔠 ^ ℵ₀ := power_le_power_left continuum_ne_zero hQc.le_aleph0
      _ = 𝔠 := continuum_power_aleph0
  let mk : B → Quotient orb := Quotient.mk orb
  have hfib : ∀ (E : Set B) y, {x ∈ E | mk x = y}.Countable := fun E y ↦
    (countable_orbit y).mono fun x hx ↦ hx.2
  let G : T₁ ⊕ T₂ → Set (Quotient orb × Quotient orb) := fun t ↦
    t.elim (fun E ↦ {p | p.1 ≠ p.2 ∧ ∃ x ∈ E.1, p.2 = mk x})
      fun δ ↦ {p | ∃ x ∈ Mov δ.1, p = (mk x, mk (limit δ.1 x))}
  obtain ⟨A', hA1, hA2⟩ := exists_set_of_tasks (T := T₁ ⊕ T₂) (Y₀ := mk '' Q) (by
      rw [mk_sum, lift_id, lift_id]
      exact (add_le_add hT₁ hT₂).trans continuum_add_self.le) (hQc.image _) G (by
      rintro (E | δ) p hp
      · exact hp.1
      · obtain ⟨x, hx, rfl⟩ := hp
        intro h
        obtain ⟨g, hg, h'⟩ := Quotient.exact h
        exact hx.2 g hg h'.symm) (by
      rintro (E | δ) S S' hS hS'
      · have h1 : ∃ x ∈ E.1, mk x ∉ S' := by
          by_contra! h
          have h2 := mk_preimage_lt (hfib E.1) hS'
          rw [sep_eq_self_iff_mem_true.2 (by simpa using h), mk_eq_continuum E.2.1 E.2.2] at h2
          exact lt_irrefl _ h2
        obtain ⟨x, hx, hxS⟩ := h1
        have h3 : ∃ x' ∈ E.1, mk x' ∉ insert (mk x) S := by
          by_contra! h
          have h2 := mk_preimage_lt (hfib E.1) (S := insert (mk x) S)
            ((mk_insert_le).trans_lt (add_lt_of_lt aleph0_le_continuum hS
              (one_lt_aleph0.trans aleph0_lt_continuum)))
          rw [sep_eq_self_iff_mem_true.2 (by simpa using h), mk_eq_continuum E.2.1 E.2.2] at h2
          exact lt_irrefl _ h2
        obtain ⟨x', -, hx'⟩ := h3
        rw [mem_insert_iff, not_or] at hx'
        exact ⟨(mk x', mk x), ⟨hx'.1, x, hx, rfl⟩, hx'.2, hxS⟩
      · by_contra! h
        have h1 := mk_preimage_lt (hfib (Mov δ.1)) hS
        have h2 : #{x ∈ Mov δ.1 | mk (limit δ.1 x) ∈ S'} < 𝔠 := by
          have h3 : #{y : B | y ∈ (univ : Set B) ∧ mk y ∈ S'} < 𝔠 := mk_preimage_lt (hfib univ) hS'
          have h6 := mk_preimage_lt (E := Mov δ.1) (f := limit δ.1) (fun y ↦
            Set.Countable.mono (s₂ := {x ∈ Dom δ.1 | limit δ.1 x = y})
              (fun x hx ↦ ⟨hx.1.1, hx.2⟩) (δ.2.2 y)) h3
          refine lt_of_le_of_lt (mk_le_mk_of_subset ?_) h6
          exact fun x hx ↦ ⟨hx.1, trivial, hx.2⟩
        have h4 : Mov δ.1 ⊆ {x ∈ Mov δ.1 | mk x ∈ S} ∪ {x ∈ Mov δ.1 | mk (limit δ.1 x) ∈ S'} := by
          intro x hx
          by_cases hxS : mk x ∈ S
          · exact Or.inl ⟨hx, hxS⟩
          · exact Or.inr ⟨hx, h _ ⟨x, hx, rfl⟩ hxS⟩
        have h5 := (mk_le_mk_of_subset h4).trans_lt ((mk_union_le _ _).trans_lt
          (add_lt_of_lt aleph0_le_continuum h1 h2))
        rw [mk_eq_continuum (measurableSet_Mov hQ δ.1) δ.2.1] at h5
        exact lt_irrefl _ h5)
  refine ⟨mk ⁻¹' A', fun g hg x hx ↦ ?_, ?_, fun E hE hEm ↦ ?_, fun δ h1 h2 ↦ ?_⟩
  · rw [mem_preimage, show mk (g x) = mk x from mk_orb hg x]
    exact hx
  · exact disjoint_left.2 fun x hx hxQ ↦ disjoint_left.1 hA1 hx (mem_image_of_mem _ hxQ)
  · by_contra hc
    obtain ⟨p, ⟨-, x, hx, h1⟩, -, h2⟩ := hA2 (Sum.inl ⟨E, hEm, hc⟩)
    exact h2 (h1 ▸ hE hx)
  · obtain ⟨p, ⟨x, hx, rfl⟩, h3, h4⟩ := hA2 (Sum.inr ⟨δ, h1, h2⟩)
    exact ⟨x, ⟨h3, hx⟩, h4⟩

end HomogeneousCompactTwoInvariantMeasures
