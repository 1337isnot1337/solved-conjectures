import Conjectures.MinimalSpanningForests.Animals
import Conjectures.UniquenessThresholdSpanningTrees.Graph

/-!
# Percolation with restricted bridges

A bridge `{x, x ω}` is represented by its first endpoint `x`. The graph `hb S ω p` consists of the
open `A`-edges and of the open bridges `{x, x ω}` with `x ∈ S`. For `S = ∅` its components are the
open `A`-clusters, and for `S = univ` it is `G[p]`. A vertex is good if its open `A`-cluster is
infinite. `sep S ω p x y` says that the infinite open `A`-clusters of the faces of `x` and `y` are
not joined in `hb S ω p`.
-/

open MeasureTheory Set
open WiredMinimalSpanningForestEnds (Labels law openGraph)
open MinimalSpanningForests (shift openGraph_adj openGraph_shift measurableSet_openAdj
  measurableSet_reachable measurableSet_infinite)

namespace UniquenessThresholdSpanningTrees

variable {R : ℕ}

/-- The labels of the edges of the Cayley graph. -/
abbrev Om (R : ℕ) := Labels (Gr R)

/-- The `A`-edges and the bridges that start in `S`. -/
def al (R : ℕ) (S : Set G) (x y : G) : Prop := ad R x y ∨ (y = x * wG ∧ x ∈ S) ∨ (x = y * wG ∧ y ∈ S)

lemma al_symm {S : Set G} {x y : G} (h : al R S x y) : al R S y x := by
  rcases h with h | h | h
  exacts [Or.inl (ad_symm h), Or.inr (Or.inr h), Or.inr (Or.inl h)]

lemma al_mono {S S' : Set G} (h : S ⊆ S') {x y : G} (ha : al R S x y) : al R S' x y :=
  ha.imp_right (Or.imp (And.imp_right (@h _)) (And.imp_right (@h _)))

/-- The open `A`-edges and the open bridges that start in `S`. -/
def hb (S : Set G) (ω : Om R) (p : ℝ) : SimpleGraph G where
  Adj x y := (openGraph ω p).Adj x y ∧ al R S x y
  symm := ⟨fun _ _ ⟨h, h'⟩ ↦ ⟨h.symm, al_symm h'⟩⟩
  loopless := ⟨fun _ h ↦ (openGraph ω p).irrefl h.1⟩

lemma hb_adj {S : Set G} {ω : Om R} {p : ℝ} {x y : G} : (hb S ω p).Adj x y ↔
    (openGraph ω p).Adj x y ∧ al R S x y := Iff.rfl

lemma hb_univ (ω : Om R) (p : ℝ) : hb univ ω p = openGraph ω p := by
  ext x y
  rw [hb_adj]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rcases gr_adj.1 h.1 with h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr (Or.inl ⟨h', mem_univ _⟩)
  · exact Or.inr (Or.inr ⟨h', mem_univ _⟩)

lemma hb_empty_adj {ω : Om R} {p : ℝ} {x y : G} :
    (hb ∅ ω p).Adj x y ↔ (openGraph ω p).Adj x y ∧ ad R x y := by
  rw [hb_adj, al]; simp

lemma hb_mono {S S' : Set G} (h : S ⊆ S') (ω : Om R) (p : ℝ) : hb S ω p ≤ hb S' ω p :=
  fun _ _ ⟨h1, h2⟩ ↦ ⟨h1, al_mono h h2⟩

lemma hb_mono_p (S : Set G) (ω : Om R) {p p' : ℝ} (h : p ≤ p') : hb S ω p ≤ hb S ω p' :=
  fun _ _ ⟨h1, h2⟩ ↦ ⟨WiredMinimalSpanningForestEnds.openGraph_mono ω h h1, h2⟩

lemma hb_le (S : Set G) (ω : Om R) (p : ℝ) : hb S ω p ≤ Gr R := fun _ _ h ↦ h.1.1

/-- The vertex `x` lies in an infinite open `A`-cluster. -/
def good (ω : Om R) (p : ℝ) (x : G) : Prop := {y | (hb ∅ ω p).Reachable x y}.Infinite

lemma reachable_fc {ω : Om R} {p : ℝ} {x y : G} (h : (hb ∅ ω p).Reachable x y) : fc x = fc y := by
  obtain ⟨q⟩ := h
  induction q with
  | nil => rfl
  | cons h _ ih => exact (ad_fc (hb_empty_adj.1 h).2).trans ih

lemma good_of_reachable {ω : Om R} {p : ℝ} {x y : G} (h : (hb ∅ ω p).Reachable x y)
    (hx : good ω p x) : good ω p y := by
  have : {z | (hb ∅ ω p).Reachable y z} = {z | (hb ∅ ω p).Reachable x z} :=
    Set.ext fun z ↦ ⟨fun h' ↦ h.trans h', fun h' ↦ h.symm.trans h'⟩
  rw [good, this]; exact hx

lemma good_mono {ω : Om R} {p p' : ℝ} (h : p ≤ p') {x : G} (hx : good ω p x) : good ω p' x :=
  hx.mono fun _ hy ↦ hy.mono (hb_mono_p ∅ ω h)

/-- The infinite open `A`-clusters of the faces of `x` and `y` are not joined. -/
def sep (S : Set G) (ω : Om R) (p : ℝ) (x y : G) : Prop :=
  ∀ u v, fc u = fc x → fc v = fc y → good ω p u → good ω p v → ¬ (hb S ω p).Reachable u v

lemma sep_symm {S : Set G} {ω : Om R} {p : ℝ} {x y : G} (h : sep S ω p x y) : sep S ω p y x :=
  fun u v hu hv gu gv hr ↦ h v u hv hu gv gu hr.symm

lemma sep_mono {S S' : Set G} (hS : S ⊆ S') {ω : Om R} {p : ℝ} {x y : G} (h : sep S' ω p x y) :
    sep S ω p x y := fun u v hu hv gu gv hr ↦ h u v hu hv gu gv (hr.mono (hb_mono hS ω p))

lemma sep_anti {S : Set G} {ω : Om R} {p p' : ℝ} (hp : p ≤ p') {x y : G} (h : sep S ω p' x y) :
    sep S ω p x y := fun u v hu hv gu gv hr ↦
  h u v hu hv (good_mono hp gu) (good_mono hp gv) (hr.mono (hb_mono_p S ω hp))

lemma sep_congr {S : Set G} {ω : Om R} {p : ℝ} {x y x' y' : G} (h1 : fc x = fc x')
    (h2 : fc y = fc y') : sep S ω p x y ↔ sep S ω p x' y' := by
  unfold sep; rw [h1, h2]

/-- Each face has at most one infinite open `A`-cluster. -/
def Un (ω : Om R) (p : ℝ) : Prop :=
  ∀ u v, fc u = fc v → good ω p u → good ω p v → (hb ∅ ω p).Reachable u v

/-- Each face has an infinite open `A`-cluster. -/
def Ex (ω : Om R) (p : ℝ) : Prop := ∀ x : G, ∃ u, fc u = fc x ∧ good ω p u

/-- If two faces are not separated, then all their good vertices are connected. -/
lemma reachable_of_not_sep {S : Set G} {ω : Om R} {p : ℝ} {x y : G} (hU : Un ω p)
    (h : ¬ sep S ω p x y) {u v : G} (hu : fc u = fc x) (hv : fc v = fc y) (gu : good ω p u)
    (gv : good ω p v) : (hb S ω p).Reachable u v := by
  unfold sep at h
  push Not at h
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := h
  have hm := hb_mono (empty_subset S) ω p
  exact ((hU u a (hu.trans h1.symm) gu h3).mono hm).trans
    (h5.trans ((hU b v (h2.trans hv.symm) h4 gv).mono hm))

lemma sep_trans {S : Set G} {ω : Om R} {p : ℝ} {x y z : G} (hU : Un ω p) (hE : Ex ω p)
    (h : sep S ω p x z) : sep S ω p x y ∨ sep S ω p y z := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨u, hu, gu⟩ := hE x
  obtain ⟨v, hv, gv⟩ := hE y
  obtain ⟨w, hw, gw⟩ := hE z
  exact h u w hu hw gu gw ((reachable_of_not_sep hU hcon.1 hu hv gu gv).trans
    (reachable_of_not_sep hU hcon.2 hv hw gv gw))

lemma not_sep_self {S : Set G} {ω : Om R} {p : ℝ} (hE : Ex ω p) (x : G) : ¬ sep S ω p x x :=
  fun h ↦ by
    obtain ⟨u, hu, gu⟩ := hE x
    exact h u u hu hu gu gu .rfl

/-! ## Measurability -/

lemma measurableSet_hb (S : Set G) (p : ℝ) (x y : G) :
    MeasurableSet {ω : Om R | (hb S ω p).Adj x y} := by
  by_cases h : al R S x y
  · simp only [hb_adj, h, and_true]; exact measurableSet_openAdj p x y
  · simp only [hb_adj, h, and_false]; exact .empty

lemma measurableSet_hbr (S : Set G) (p : ℝ) (x y : G) :
    MeasurableSet {ω : Om R | (hb S ω p).Reachable x y} :=
  measurableSet_reachable (measurableSet_hb S p) x y

lemma measurableSet_good (p : ℝ) (x : G) : MeasurableSet {ω : Om R | good ω p x} :=
  measurableSet_infinite fun y ↦ measurableSet_hbr ∅ p x y

lemma measurableSet_bad (p : ℝ) (x : G) : MeasurableSet {ω : Om R | ¬ good ω p x} :=
  (measurableSet_good p x).compl

lemma measurableSet_sep (S : Set G) (p : ℝ) (x y : G) :
    MeasurableSet {ω : Om R | sep S ω p x y} := by
  have : {ω : Om R | sep S ω p x y} = ⋂ u, ⋂ v, ⋂ (_ : fc u = fc x), ⋂ (_ : fc v = fc y),
      ({ω | good ω p u} ∩ {ω | good ω p v} ∩ {ω | (hb S ω p).Reachable u v})ᶜ := by
    ext ω
    simp only [mem_iInter, mem_compl_iff, mem_inter_iff, mem_ofPred, sep]
    exact ⟨fun h u v hu hv ⟨⟨h1, h2⟩, h3⟩ ↦ h u v hu hv h1 h2 h3,
      fun h u v hu hv h1 h2 h3 ↦ h u v hu hv ⟨⟨h1, h2⟩, h3⟩⟩
  rw [this]
  exact .iInter fun u ↦ .iInter fun v ↦ .iInter fun _ ↦ .iInter fun _ ↦
    (((measurableSet_good p u).inter (measurableSet_good p v)).inter
      (measurableSet_hbr S p u v)).compl

/-! ## Translations -/

/-- The translation by `g`. -/
noncomputable def tr (R : ℕ) (g : G) : Gr R ≃g Gr R := ⟨Equiv.mulLeft g, gr_adj_mul g⟩

@[simp] lemma tr_apply (g x : G) : tr R g x = g * x := rfl

lemma hb_shift (g : G) {S S' : Set G} (hS : ∀ x, x ∈ S' ↔ g * x ∈ S) (ω : Om R) (p : ℝ)
    (x y : G) : (hb S' (shift (tr R g) ω) p).Adj x y ↔ (hb S ω p).Adj (g * x) (g * y) := by
  rw [hb_adj, hb_adj, openGraph_shift, al, al, hS, hS, tr_apply, tr_apply, ad_mul, mul_assoc,
    mul_assoc, mul_right_inj, mul_right_inj]

lemma hb_shift_reachable (g : G) {S S' : Set G} (hS : ∀ x, x ∈ S' ↔ g * x ∈ S)
    (ω : Om R) (p : ℝ) (x y : G) :
    (hb S' (shift (tr R g) ω) p).Reachable x y ↔ (hb S ω p).Reachable (g * x) (g * y) := by
  let e : hb S' (shift (tr R g) ω) p ≃g hb S ω p :=
    ⟨Equiv.mulLeft g, fun {a b} ↦ (hb_shift g hS ω p a b).symm⟩
  exact (SimpleGraph.Iso.reachable_iff (φ := e)).symm

lemma good_shift (g : G) (ω : Om R) (p : ℝ) (x : G) :
    good (shift (tr R g) ω) p x ↔ good ω p (g * x) := by
  have : {y | (hb ∅ ω p).Reachable (g * x) y} =
      (g * ·) '' {y | (hb ∅ (shift (tr R g) ω) p).Reachable x y} := by
    ext y
    constructor
    · intro hy
      refine ⟨g⁻¹ * y, ?_, mul_inv_cancel_left _ _⟩
      refine (hb_shift_reachable g (S := ∅) (by simp) ω p x _).2 ?_
      rwa [mul_inv_cancel_left]
    · rintro ⟨z, hz, rfl⟩
      exact (hb_shift_reachable g (S := ∅) (by simp) ω p x _).1 hz
  rw [good, good, this, infinite_image_iff (mul_right_injective g).injOn]

lemma sep_shift (g : G) {S S' : Set G} (hS : ∀ x, x ∈ S' ↔ g * x ∈ S) (ω : Om R) (p : ℝ)
    (x y : G) : sep S' (shift (tr R g) ω) p x y ↔ sep S ω p (g * x) (g * y) := by
  constructor
  · intro h u v hu hv gu gv hr
    refine h (g⁻¹ * u) (g⁻¹ * v) ?_ ?_ ?_ ?_ ?_
    · rwa [← fc_mul_left g, mul_inv_cancel_left]
    · rwa [← fc_mul_left g, mul_inv_cancel_left]
    · rwa [good_shift, mul_inv_cancel_left]
    · rwa [good_shift, mul_inv_cancel_left]
    · rwa [hb_shift_reachable g hS, mul_inv_cancel_left, mul_inv_cancel_left]
  · intro h u v hu hv gu gv hr
    exact h (g * u) (g * v) ((fc_mul_left g).2 hu) ((fc_mul_left g).2 hv) ((good_shift _ _ _ _).1 gu)
      ((good_shift _ _ _ _).1 gv) ((hb_shift_reachable g hS _ _ _ _).1 hr)

/-! ## Locality -/

/-- The edges with both endpoints in `U`. -/
def eIn (R : ℕ) (U : Set G) : Set (Gr R).edgeSet := {e | ∀ v ∈ (e : Sym2 G), v ∈ U}

lemma openGraph_congr {ω ω' : Om R} {p : ℝ} {x y : G}
    (h : ∀ h : (Gr R).Adj x y, ω ⟨s(x, y), h⟩ = ω' ⟨s(x, y), h⟩) :
    (openGraph ω p).Adj x y ↔ (openGraph ω' p).Adj x y := by
  rw [openGraph_adj, openGraph_adj]
  exact exists_congr fun h' ↦ by rw [h h']

/-- The set `U` is not left by `A`-edges and by bridges that start in `S`. -/
def Closed (S U : Set G) : Prop :=
  (∀ x a, x ∈ U → x * gA a ∈ U) ∧ ∀ x ∈ S, x ∈ U ↔ x * wG ∈ U

lemma Closed.step {S U : Set G} (h : Closed S U) {x y : G} (ha : al R S x y) (hx : x ∈ U) :
    y ∈ U := by
  rcases ha with ⟨a, -, -, rfl⟩ | ⟨rfl, hS⟩ | ⟨rfl, hS⟩
  · exact h.1 x a hx
  · exact (h.2 x hS).1 hx
  · exact (h.2 y hS).2 hx

lemma closed_empty (x : G) : Closed ∅ {y | fc y = fc x} :=
  ⟨fun y a (hy : fc y = fc x) ↦ (fc_mul_gA y a).trans hy, fun _ h ↦ h.elim⟩

lemma Closed.fc {S U : Set G} (h : Closed S U) {x y : G} (hxy : fc x = fc y) (hx : x ∈ U) :
    y ∈ U := by
  obtain ⟨a, rfl⟩ := fc_eq.1 hxy; exact h.1 x a hx

/-- The states of the edges outside `U` have no influence on the connections in `U`. -/
lemma hb_local {S U : Set G} (hU : Closed S U) {ω ω' : Om R} {p : ℝ}
    (h : ∀ e ∈ eIn R U, ω e = ω' e) {x y : G} (hx : x ∈ U) (hr : (hb S ω p).Reachable x y) :
    y ∈ U ∧ (hb S ω' p).Reachable x y := by
  obtain ⟨q⟩ := hr
  induction q with
  | nil => exact ⟨hx, .rfl⟩
  | @cons x z y hxz _ ih =>
    have hz := hU.step hxz.2 hx
    have hadj : (hb S ω' p).Adj x z := by
      refine ⟨(openGraph_congr fun h' ↦ h _ ?_).1 hxz.1, hxz.2⟩
      intro v hv
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      exacts [hx, hz]
    exact ⟨(ih hz).1, hadj.reachable.trans (ih hz).2⟩

/-- Inside `U` only the bridges that start in `S ∩ U` are used. -/
lemma hb_restrict {S S' U : Set G} (hU : Closed S U) (hS : ∀ x ∈ S, x ∈ U → x ∈ S') {ω : Om R}
    {p : ℝ} {x y : G} (hx : x ∈ U) (hr : (hb S ω p).Reachable x y) :
    (hb S' ω p).Reachable x y := by
  obtain ⟨q⟩ := hr
  induction q with
  | nil => exact .rfl
  | @cons x z y hxz _ ih =>
    have hz := hU.step hxz.2 hx
    refine (SimpleGraph.Adj.reachable (G := hb S' ω p) ⟨hxz.1, ?_⟩).trans (ih hz)
    rcases hxz.2 with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, hS _ h' hx⟩)
    · exact Or.inr (Or.inr ⟨h, hS _ h' hz⟩)

lemma good_dependsOn (p : ℝ) (x : G) :
    DependsOn (fun ω : Om R ↦ good ω p x) (eIn R {y | fc y = fc x}) := by
  intro ω ω' h
  change good ω p x = good ω' p x
  have : {y | (hb ∅ ω p).Reachable x y} = {y | (hb ∅ ω' p).Reachable x y} :=
    Set.ext fun y ↦ ⟨fun hy ↦ (hb_local (closed_empty x) h rfl hy).2,
      fun hy ↦ (hb_local (closed_empty x) (fun e he ↦ (h e he).symm) rfl hy).2⟩
  unfold good; rw [this]

lemma eIn_mono {U U' : Set G} (h : U ⊆ U') : eIn R U ⊆ eIn R U' := fun _ he v hv ↦ h (he v hv)

lemma sep_dependsOn {S U : Set G} (hU : Closed S U) (p : ℝ) {x y : G} (hx : x ∈ U) (hy : y ∈ U) :
    DependsOn (fun ω : Om R ↦ sep S ω p x y) (eIn R U) := by
  have key : ∀ ω ω' : Om R, (∀ e ∈ eIn R U, ω e = ω' e) → sep S ω p x y → sep S ω' p x y := by
    intro ω ω' h hs u v hu hv gu gv hr
    have h' : ∀ e ∈ eIn R U, ω' e = ω e := fun e he ↦ (h e he).symm
    have hgood : ∀ w, w ∈ U → good ω' p w → good ω p w := fun w hw gw ↦ by
      have : good ω p w = good ω' p w :=
        good_dependsOn p w fun e he ↦ h e (eIn_mono (fun u hu ↦ hU.fc hu.symm hw) he)
      rwa [this]
    exact hs u v hu hv (hgood u (hU.fc hu.symm hx) gu) (hgood v (hU.fc hv.symm hy) gv)
      (hb_local hU h' (hU.fc hu.symm hx) hr).2
  exact fun ω ω' h ↦ propext ⟨key ω ω' h, key ω' ω fun e he ↦ (h e he).symm⟩

end UniquenessThresholdSpanningTrees
