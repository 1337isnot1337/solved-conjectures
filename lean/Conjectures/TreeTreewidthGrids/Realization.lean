import Conjectures.TreeTreewidthGrids.Hitting
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.ZMod

/-!
# Simply connected complexes

* `realization K`: the geometric realization of a finite abstract simplicial complex, as a set of
  functions on the vertices.
* `ofComplex K`: the complex of all ordered pairs and triples of vertices that span a face of `K`.
* `good_of_simplyConnected`: if the realization is simply connected, then `ofComplex K` is connected with
  vanishing first cohomology modulo two. A cocycle defines a covering with two sheets, and the end points
  of lifted paths define a potential.
-/

namespace TreeTreewidthGrids

open scoped Classical unitInterval

variable {V : Type*}

section

variable [Fintype V]

/-- The geometric realization of an abstract simplicial complex with vertices in the finite set `V`: all
functions on `V` that are the barycentric coordinates of a point in a face. -/
def realization (K : PreAbstractSimplicialComplex V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∃ s ∈ K.faces, ∀ v, v ∉ s → x v = 0}

end

/-- The complex of all ordered pairs and triples of vertices that span a face. -/
def ofComplex (K : PreAbstractSimplicialComplex V) : Sub (flag V) where
  S₀ := {v | {v} ∈ K.faces}
  S₁ := {e | {e.1, e.2} ∈ K.faces}
  S₂ := {f | {f.1, f.2.1, f.2.2} ∈ K.faces}
  hs e h := (K.isRelLowerSet_faces h).2 (by simp [flag]) (Finset.singleton_nonempty _)
  ht e h := (K.isRelLowerSet_faces h).2 (by simp [flag]) (Finset.singleton_nonempty _)
  he f h i := by
    refine (K.isRelLowerSet_faces h).2 ?_ (Finset.insert_nonempty _ _)
    fin_cases i <;> intro x <;> simp [flag] <;> tauto

variable {K : PreAbstractSimplicialComplex V}

lemma face_mono {s t : Finset V} (h : s ∈ K.faces) (hts : t ⊆ s) (ht : t.Nonempty) : t ∈ K.faces :=
  (K.isRelLowerSet_faces h).2 hts ht

/-- A vertex as a point of the realization. -/
noncomputable def pt (v : V) : V → ℝ := Pi.single v 1

lemma pt_self (v : V) : pt v v = 1 := Pi.single_eq_same v 1

lemma pt_ne {v w : V} (h : w ≠ v) : pt v w = 0 := Pi.single_eq_of_ne h 1

lemma pt_nonneg (v w : V) : 0 ≤ pt v w := by
  by_cases h : w = v
  · rw [h, pt_self]; exact zero_le_one
  · rw [pt_ne h]

/-- The segment between two vertices of a face. -/
noncomputable def seg (v w : V) (t : I) : V → ℝ := fun u => (1 - t.1) * pt v u + t.1 * pt w u

lemma continuous_seg (v w : V) : Continuous (seg v w) :=
  continuous_pi fun _ => ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)

variable [Fintype V]

lemma sum_pt (v : V) : ∑ w, pt v w = 1 := by simp [pt]

lemma pt_mem {v : V} (h : {v} ∈ K.faces) : pt v ∈ realization K :=
  ⟨pt_nonneg v, sum_pt v, {v}, h, fun w hw => pt_ne (by simpa using hw)⟩

lemma exists_ne_zero {x : V → ℝ} (hx : x ∈ realization K) : ∃ v, x v ≠ 0 := by
  by_contra h
  push Not at h
  have := hx.2.1
  simp [h] at this

lemma singleton_mem {x : V → ℝ} (hx : x ∈ realization K) {v : V} (hv : x v ≠ 0) : {v} ∈ K.faces := by
  obtain ⟨-, -, s, hs, h⟩ := hx
  refine face_mono hs ?_ (Finset.singleton_nonempty _)
  rw [Finset.singleton_subset_iff]
  by_contra h'
  exact hv (h v h')

lemma seg_mem {v w : V} (h : {v, w} ∈ K.faces) (t : I) : seg v w t ∈ realization K := by
  refine ⟨fun u => ?_, ?_, _, h, fun u hu => ?_⟩
  · exact add_nonneg (mul_nonneg (by linarith [t.2.2]) (pt_nonneg v u))
      (mul_nonneg t.2.1 (pt_nonneg w u))
  · simp only [seg, Finset.sum_add_distrib, ← Finset.mul_sum, sum_pt]
    ring
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    simp [seg, pt_ne hu.1, pt_ne hu.2]

/-! ## The covering that belongs to a cocycle -/

section Cover

variable (K) (c : V × V → F)

/-- The total space of the covering. A point of it is a point of the realization with a sheet at every
vertex of its carrier. -/
def Cover : Set (V × F → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ (fun v => ∑ a, y (v, a)) ∈ realization K ∧
    ∀ v a w b, y (v, a) ≠ 0 → y (w, b) ≠ 0 → a + b = c (v, w)}

/-- The projection. -/
def proj (y : Cover K c) : realization K := ⟨_, y.2.2.1⟩

variable {K}

/-- The sheet that is `a` at `v`. -/
noncomputable def sheet (v : V) (a : F) (x : V → ℝ) : V × F → ℝ := fun i =>
  if i.2 = a + c (v, i.1) then x i.1 else 0

omit [Fintype V] in
lemma sum_sheet (v : V) (a : F) (x : V → ℝ) : (fun w => ∑ b, sheet c v a x (w, b)) = x := by
  ext w
  simp [sheet]

variable {c} (hc : ∀ f ∈ (ofComplex K).S₂, (flag V).δ' c f = 0)
include hc

omit [Fintype V] in
lemma tri {s : Finset V} (hs : s ∈ K.faces) {u v w : V} (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    c (v, w) + c (u, w) + c (u, v) = 0 :=
  hc (u, v, w) (face_mono hs (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption) (Finset.insert_nonempty _ _))

omit [Fintype V] in
lemma loop {s : Finset V} (hs : s ∈ K.faces) {v : V} (hv : v ∈ s) : c (v, v) = 0 := by
  have := tri hc hs hv hv hv
  grind

lemma sheet_mem {s : Finset V} (hs : s ∈ K.faces) {v : V} (hv : v ∈ s) (a : F) {x : V → ℝ}
    (hx : ∀ w, 0 ≤ x w) (hx' : ∑ w, x w = 1) (hxs : ∀ w, w ∉ s → x w = 0) : sheet c v a x ∈ Cover K c := by
  refine ⟨fun i => ?_, by rw [sum_sheet]; exact ⟨hx, hx', s, hs, hxs⟩, fun u b w d h h' => ?_⟩
  · rw [sheet]; split_ifs
    exacts [hx _, le_rfl]
  · simp only [sheet, ne_eq, ite_eq_right_iff, not_forall] at h h'
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := h'
    have hu : u ∈ s := by by_contra hu; exact h2 (hxs u hu)
    have hw : w ∈ s := by by_contra hw; exact h4 (hxs w hw)
    have := tri hc hs hv hu hw
    grind

omit hc in
lemma eq_sheet {y : V × F → ℝ} (hy : y ∈ Cover K c) {v : V} {a : F} (h : y (v, a) ≠ 0) :
    y = sheet c v a fun v => ∑ b, y (v, b) := by
  have key : ∀ w b, y (w, b) ≠ 0 → b = a + c (v, w) := fun w b hb => by
    have := hy.2.2 v a w b h hb
    grind
  ext ⟨w, b⟩
  rw [sheet]
  split_ifs with h1
  · change y (w, b) = ∑ b', y (w, b')
    rw [Finset.sum_eq_single b]
    · intro b' _ hb'
      by_contra h2
      exact hb' ((key w b' h2).trans h1.symm)
    · exact fun h => absurd (Finset.mem_univ _) h
  · by_contra h2
    exact h1 (key w b h2)

omit hc in
lemma continuous_proj : Continuous (proj K c) := by
  refine Continuous.subtype_mk (f := fun (y : Cover K c) v => ∑ a, y.1 (v, a))
    (continuous_pi fun v => ?_) _
  exact continuous_finsetSum _ fun a _ => (continuous_apply (v, a)).comp continuous_subtype_val

/-- The points over a point `x` with `x v ≠ 0` are given by the sheet at `v`. -/
lemma isCoveringMap_proj : IsCoveringMap (proj K c) := by
  intro x
  obtain ⟨v, hv⟩ := exists_ne_zero x.2
  have hmem : ∀ (x : realization K) (a : F), x.1 v ≠ 0 → sheet c v a x.1 ∈ Cover K c := by
    intro x a hx
    obtain ⟨h1, h2, s, hs, h3⟩ := x.2
    exact sheet_mem hc hs (by by_contra h; exact hx (h3 v h)) a h1 h2 h3
  let U : Set (realization K) := {x | x.1 v ≠ 0}
  have hU : IsOpen U :=
    isOpen_ne.preimage ((continuous_apply v).comp continuous_subtype_val)
  have hopen : ∀ a : F, IsOpen {y : proj K c ⁻¹' U | y.1.1 (v, a) ≠ 0} := fun a =>
    isOpen_ne.preimage ((continuous_apply (v, a)).comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hlab : ∀ y : proj K c ⁻¹' U, ∃ a, y.1.1 (v, a) ≠ 0 := by
    rintro ⟨y, hy⟩
    by_contra h
    push Not at h
    refine hy ?_
    change ∑ a, y.1 (v, a) = 0
    exact Finset.sum_eq_zero fun a _ => h a
  choose lab hlab using hlab
  have huniq : ∀ (y : proj K c ⁻¹' U) a, y.1.1 (v, a) ≠ 0 → lab y = a := by
    intro y a ha
    obtain ⟨-, -, s, hs, h⟩ := y.1.2.2.1
    have h1 := y.1.2.2.2 v _ v a (hlab y) ha
    rw [loop hc hs (by by_contra h'; exact y.2 (h v h'))] at h1
    exact F.eq_of_add h1
  suffices h : IsEvenlyCovered (proj K c) x F from h.to_isEvenlyCovered_preimage
  refine ⟨inferInstance, U, hv, hU,
    hU.preimage continuous_proj, ⟨⟨fun y => (⟨proj K c y.1, y.2⟩, lab y),
      fun z => ⟨⟨sheet c v z.2 z.1.1.1, hmem _ _ z.1.2⟩, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, fun _ => rfl⟩
  · change (∑ a, sheet c v z.2 z.1.1.1 (v, a)) ≠ 0
    rw [congrFun (sum_sheet c v z.2 z.1.1.1) v]
    exact z.1.2
  · intro y
    exact Subtype.ext (Subtype.ext (eq_sheet y.1.2 (hlab y)).symm)
  · rintro ⟨x, a⟩
    refine Prod.ext (Subtype.ext (Subtype.ext (sum_sheet c v a x.1.1))) (huniq _ _ ?_)
    obtain ⟨h1, h2, s, hs, h3⟩ := x.1.2
    change sheet c v a x.1.1 (v, a) ≠ 0
    rw [sheet, loop hc hs (by by_contra h; exact x.2 (h3 v h)), add_zero, ite_eq_left rfl]
    exact x.2
  · refine Continuous.prodMk ((continuous_proj.comp continuous_subtype_val).subtype_mk _)
      (continuous_discrete_rng.2 fun a => ?_)
    convert hopen a using 1
    ext y
    exact ⟨fun h => by rw [← show lab y = a from h]; exact hlab y, huniq y a⟩
  · refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
    refine continuous_prod_of_discrete_right.2 fun a => ?_
    simp only [sheet]
    split_ifs
    · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)
    · exact continuous_const

end Cover

/-- A locally constant function on the vertices of a connected complex is constant. -/
lemma conn_of_connected (h : PreconnectedSpace (realization K)) (hne : (realization K).Nonempty) :
    (ofComplex K).Conn := by
  constructor
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨v, hv⟩ := exists_ne_zero hx
    exact ⟨v, singleton_mem hx hv⟩
  intro b hb u hu w hw
  replace hu : {u} ∈ K.faces := hu
  replace hw : {w} ∈ K.faces := hw
  choose f hf using fun x : realization K => exists_ne_zero x.2
  have huniq : ∀ (x : realization K) v, x.1 v ≠ 0 → b (f x) = b v := by
    intro x v hv
    obtain ⟨-, -, s, hs, h⟩ := x.2
    refine F.eq_of_add (hb (f x, v) (face_mono hs ?_ (Finset.insert_nonempty _ _)))
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    by_contra h'
    rcases hz with rfl | rfl
    exacts [hf x (h _ h'), hv (h _ h')]
  have hcont : Continuous fun x => b (f x) := by
    refine continuous_discrete_rng.2 fun a => ?_
    have : (fun x => b (f x)) ⁻¹' {a} = ⋃ v ∈ {v | b v = a}, {x : realization K | x.1 v ≠ 0} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]
      exact ⟨fun h => ⟨f x, h, hf x⟩, fun ⟨v, h1, h2⟩ => (huniq x v h2).trans h1⟩
    rw [this]
    exact isOpen_biUnion fun v _ =>
      isOpen_ne.preimage ((continuous_apply v).comp continuous_subtype_val)
  have h1 := PreconnectedSpace.constant h hcont (x := ⟨pt u, pt_mem hu⟩) (y := ⟨pt w, pt_mem hw⟩)
  rwa [huniq _ u (by change pt u u ≠ 0; rw [pt_self]; exact one_ne_zero),
    huniq _ w (by change pt w w ≠ 0; rw [pt_self]; exact one_ne_zero)] at h1

/-- **Simply connected complexes are good.** -/
theorem good_of_simplyConnected (h : SimplyConnectedSpace (realization K)) : (ofComplex K).Good := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (realization K))
  have hconn := conn_of_connected (K := K) inferInstance ⟨_, x₀.2⟩
  refine ⟨hconn, fun c hc => ?_⟩
  obtain ⟨v₀, hv₀⟩ := hconn.1
  have cov := isCoveringMap_proj hc
  let P : {v // {v} ∈ K.faces} → realization K := fun v => ⟨pt v.1, pt_mem v.2⟩
  have hvm : ∀ (v : {v // {v} ∈ K.faces}) a, sheet c v.1 a (pt v.1) ∈ Cover K c := fun v a =>
    sheet_mem hc v.2 (Finset.mem_singleton_self _) a (pt_nonneg _) (sum_pt _)
      fun w hw => pt_ne (by simpa using hw)
  -- the point in the sheet `a` over a vertex
  let E : ∀ v : {v // {v} ∈ K.faces}, F → proj K c ⁻¹' {P v} := fun v a =>
    ⟨⟨sheet c v.1 a (pt v.1), hvm v a⟩, Subtype.ext (sum_sheet c v.1 a (pt v.1))⟩
  have hEs : ∀ v (y : proj K c ⁻¹' {P v}), ∃ a, y = E v a := by
    rintro v ⟨y, hy⟩
    have hy' : (fun w => ∑ b, y.1 (w, b)) = pt v.1 := congrArg Subtype.val hy
    obtain ⟨a, ha⟩ : ∃ a, y.1 (v.1, a) ≠ 0 := by
      by_contra h
      push Not at h
      have := congrFun hy' v.1
      rw [pt_self, Finset.sum_eq_zero fun a _ => h a] at this
      exact zero_ne_one this
    refine ⟨a, Subtype.ext (Subtype.ext ?_)⟩
    have := eq_sheet y.2 ha
    rwa [hy'] at this
  have hEi : ∀ v a a', E v a = E v a' → a = a' := by
    intro v a a' h
    have h1 := congrFun (congrArg (fun z => z.1.1) h) (v.1, a)
    change sheet c v.1 a (pt v.1) (v.1, a) = sheet c v.1 a' (pt v.1) (v.1, a) at h1
    simp only [sheet, loop hc v.2 (Finset.mem_singleton_self _), add_zero, ite_true, pt_self] at h1
    by_contra h2
    rw [ite_eq_right h2] at h1
    exact one_ne_zero h1
  -- lifts of edges
  have hedge : ∀ v w : {v // {v} ∈ K.faces}, {v.1, w.1} ∈ K.faces → ∃ γ : Path (P v) (P w),
      ∀ a, cov.monodromy (.mk γ) (E v a) = E w (a + c (v.1, w.1)) := by
    intro v w hvw
    refine ⟨⟨⟨fun t => ⟨seg v.1 w.1 t, seg_mem hvw t⟩, (continuous_seg _ _).subtype_mk _⟩,
      Subtype.ext ?_, Subtype.ext ?_⟩, fun a => ?_⟩
    · ext u; simp [seg, P]
    · ext u; simp [seg, P]
    have hm : ∀ t, sheet c v.1 a (seg v.1 w.1 t) ∈ Cover K c := fun t =>
      sheet_mem hc hvw (by simp) a (seg_mem hvw t).1 (seg_mem hvw t).2.1 fun u hu => by
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        simp [seg, pt_ne hu.1, pt_ne hu.2]
    let Γ : C(I, Cover K c) := ⟨fun t => ⟨sheet c v.1 a (seg v.1 w.1 t), hm t⟩, by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      simp only [sheet]
      split_ifs
      · exact (continuous_apply _).comp (continuous_seg _ _)
      · exact continuous_const⟩
    apply Subtype.ext
    rw [cov.monodromy_eq_apply_one (Γ := Γ)]
    · apply Subtype.ext
      ext ⟨u, b⟩
      change sheet c v.1 a (seg v.1 w.1 1) (u, b) = sheet c w.1 _ (pt w.1) (u, b)
      by_cases hu : u = w.1
      · subst hu
        simp only [sheet, seg, loop hc w.2 (Finset.mem_singleton_self _), add_zero]
        simp
      · simp [sheet, seg, pt_ne hu]
    · ext t
      exact congrFun (sum_sheet c v.1 a (seg v.1 w.1 t)) _
    · apply Subtype.ext
      change sheet c v.1 a (seg v.1 w.1 0) = sheet c v.1 a (pt v.1)
      congr 1
      ext u; simp [seg]
  -- the potential
  let γ₀ : ∀ v, Path (P ⟨v₀, hv₀⟩) (P v) := fun v => PathConnectedSpace.somePath _ _
  choose b hb using fun v => hEs v (cov.monodromy (.mk (γ₀ v)) (E ⟨v₀, hv₀⟩ 0))
  refine ⟨fun v => if h : {v} ∈ K.faces then b ⟨v, h⟩ else 0, ?_⟩
  rintro ⟨v, w⟩ hvw
  have hv : {v} ∈ K.faces := (ofComplex K).hs _ hvw
  have hw : {w} ∈ K.faces := (ofComplex K).ht _ hvw
  obtain ⟨γ, hγ⟩ := hedge ⟨v, hv⟩ ⟨w, hw⟩ hvw
  have h1 : cov.monodromy (.trans (.mk (γ₀ ⟨v, hv⟩)) (.mk γ)) (E ⟨v₀, hv₀⟩ 0) =
      cov.monodromy (.mk (γ₀ ⟨w, hw⟩)) (E ⟨v₀, hv₀⟩ 0) := by
    congr 1
    exact Subsingleton.elim _ _
  rw [cov.monodromy_trans_apply, hb, hb, hγ] at h1
  have h2 := hEi _ _ _ h1
  change c (v, w) = (if h : {v} ∈ K.faces then b ⟨v, h⟩ else 0) +
    if h : {w} ∈ K.faces then b ⟨w, h⟩ else 0
  rw [dite_eq_left hv, dite_eq_left hw, ← h2]
  change c (v, w) = b _ + (b _ + c (v, w))
  grind

end TreeTreewidthGrids
