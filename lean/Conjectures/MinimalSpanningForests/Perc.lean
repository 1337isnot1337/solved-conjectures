import Conjectures.MinimalSpanningForests.Animals
import Conjectures.MinimalSpanningForests.Isoperimetry

/-!
# Percolation with restricted bridges

`hg R ω p` is the graph of the open `A`-edges and of the open bridges with both endpoints in `R`.
For `R = ∅` its components are the open `A`-clusters, and for `R = univ` it is `G[p]`. A vertex is
good if its open `A`-cluster is infinite. `sep R ω p x y` says that the infinite open `A`-clusters
of the faces of `x` and `y` are not joined in `hg R ω p`.
-/

open MeasureTheory Set
open WiredMinimalSpanningForestEnds (Labels law openGraph)

namespace MinimalSpanningForests

variable {B : Type} [Group B]

instance [Finite B] : Countable (Gam B) := by
  have : Countable F2 := Quotient.countable
  have h1 : Countable (FreeMonoid ((_ : Cusp) × (F2 × B))) := by
    have : Countable Cusp := by
      have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
        inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
      have : Countable (Matrix.SpecialLinearGroup (Fin 2) ℤ) := Subtype.countable
      have : Countable Lam := Quotient.countable
      exact Quotient.countable
    exact inferInstanceAs (Countable (List ((_ : Cusp) × (F2 × B))))
  have : Countable (Nor B) := Quotient.countable
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable (Matrix.SpecialLinearGroup (Fin 2) ℤ) := Subtype.countable
  have : Countable Lam := Quotient.countable
  exact SemidirectProduct.equivProd.injective.countable

/-- The labels of the edges of the Cayley graph. -/
abbrev Om (B : Type) [Group B] := Labels (Gr B)

/-- The open `A`-edges and the open bridges with both endpoints in `R`. -/
def hg (R : Set (Gam B)) (ω : Om B) (p : ℝ) : SimpleGraph (Gam B) where
  Adj x y := (openGraph ω p).Adj x y ∧ (x⁻¹ * y ∈ SA B ∨ (y = x * brg ∧ x ∈ R ∧ y ∈ R))
  symm := ⟨fun x y ⟨h, h'⟩ ↦ ⟨h.symm, by
    rcases h' with h' | ⟨rfl, h1, h2⟩
    · left; have := SA_inv h'; rwa [mul_inv_rev, inv_inv] at this
    · right; exact ⟨(mul_brg_brg x).symm, h2, h1⟩⟩⟩
  loopless := ⟨fun _ h ↦ (openGraph ω p).irrefl h.1⟩

lemma hg_adj {R : Set (Gam B)} {ω : Om B} {p : ℝ} {x y : Gam B} : (hg R ω p).Adj x y ↔
    (openGraph ω p).Adj x y ∧ (x⁻¹ * y ∈ SA B ∨ (y = x * brg ∧ x ∈ R ∧ y ∈ R)) := Iff.rfl

lemma hg_univ (ω : Om B) (p : ℝ) : hg univ ω p = openGraph ω p := by
  ext x y
  rw [hg_adj]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rcases gr_adj.1 h.1 with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨h', mem_univ _, mem_univ _⟩

lemma hg_empty_adj {ω : Om B} {p : ℝ} {x y : Gam B} :
    (hg ∅ ω p).Adj x y ↔ (openGraph ω p).Adj x y ∧ x⁻¹ * y ∈ SA B := by
  rw [hg_adj]; simp

lemma hg_mono {R R' : Set (Gam B)} (h : R ⊆ R') (ω : Om B) (p : ℝ) : hg R ω p ≤ hg R' ω p :=
  fun _ _ ⟨h1, h2⟩ ↦ ⟨h1, h2.imp_right fun ⟨h3, h4, h5⟩ ↦ ⟨h3, h h4, h h5⟩⟩

lemma hg_mono_p (R : Set (Gam B)) (ω : Om B) {p p' : ℝ} (h : p ≤ p') : hg R ω p ≤ hg R ω p' :=
  fun _ _ ⟨h1, h2⟩ ↦ ⟨WiredMinimalSpanningForestEnds.openGraph_mono ω h h1, h2⟩

lemma hg_le (R : Set (Gam B)) (ω : Om B) (p : ℝ) : hg R ω p ≤ Gr B := fun _ _ h ↦ h.1.1

/-- The vertex `x` lies in an infinite open `A`-cluster. -/
def good (ω : Om B) (p : ℝ) (x : Gam B) : Prop := {y | (hg ∅ ω p).Reachable x y}.Infinite

lemma reachable_fc {ω : Om B} {p : ℝ} {x y : Gam B} (h : (hg ∅ ω p).Reachable x y) :
    fc x = fc y := by
  obtain ⟨q⟩ := h
  induction q with
  | nil => rfl
  | cons h _ ih => exact (fc_eq_of_SA (hg_empty_adj.1 h).2).trans ih

lemma good_of_reachable {ω : Om B} {p : ℝ} {x y : Gam B} (h : (hg ∅ ω p).Reachable x y)
    (hx : good ω p x) : good ω p y := by
  have : {z | (hg ∅ ω p).Reachable y z} = {z | (hg ∅ ω p).Reachable x z} :=
    Set.ext fun z ↦ ⟨fun h' ↦ h.trans h', fun h' ↦ h.symm.trans h'⟩
  rw [good, this]; exact hx

lemma good_mono {ω : Om B} {p p' : ℝ} (h : p ≤ p') {x : Gam B} (hx : good ω p x) :
    good ω p' x := hx.mono fun _ hy ↦ hy.mono (hg_mono_p ∅ ω h)

/-- The infinite open `A`-clusters of the faces of `x` and `y` are not joined. -/
def sep (R : Set (Gam B)) (ω : Om B) (p : ℝ) (x y : Gam B) : Prop :=
  ∀ u v, fc u = fc x → fc v = fc y → good ω p u → good ω p v → ¬ (hg R ω p).Reachable u v

lemma sep_symm {R : Set (Gam B)} {ω : Om B} {p : ℝ} {x y : Gam B} (h : sep R ω p x y) :
    sep R ω p y x := fun u v hu hv gu gv hr ↦ h v u hv hu gv gu hr.symm

lemma sep_mono {R R' : Set (Gam B)} (hR : R ⊆ R') {ω : Om B} {p : ℝ} {x y : Gam B}
    (h : sep R' ω p x y) : sep R ω p x y := fun u v hu hv gu gv hr ↦
  h u v hu hv gu gv (hr.mono (hg_mono hR ω p))

lemma sep_anti {R : Set (Gam B)} {ω : Om B} {p p' : ℝ} (hp : p ≤ p') {x y : Gam B}
    (h : sep R ω p' x y) : sep R ω p x y := fun u v hu hv gu gv hr ↦
  h u v hu hv (good_mono hp gu) (good_mono hp gv) (hr.mono (hg_mono_p R ω hp))

lemma sep_congr {R : Set (Gam B)} {ω : Om B} {p : ℝ} {x y x' y' : Gam B} (h1 : fc x = fc x')
    (h2 : fc y = fc y') : sep R ω p x y ↔ sep R ω p x' y' := by
  unfold sep; rw [h1, h2]

/-- Each face has at most one infinite open `A`-cluster. -/
def Un (ω : Om B) (p : ℝ) : Prop :=
  ∀ u v, fc u = fc v → good ω p u → good ω p v → (hg ∅ ω p).Reachable u v

/-- Each face has an infinite open `A`-cluster. -/
def Ex (ω : Om B) (p : ℝ) : Prop := ∀ x : Gam B, ∃ u, fc u = fc x ∧ good ω p u

/-- If two faces are not separated, then all their good vertices are connected. -/
lemma reachable_of_not_sep {R : Set (Gam B)} {ω : Om B} {p : ℝ} {x y : Gam B} (hU : Un ω p)
    (h : ¬ sep R ω p x y) {u v : Gam B} (hu : fc u = fc x) (hv : fc v = fc y) (gu : good ω p u)
    (gv : good ω p v) : (hg R ω p).Reachable u v := by
  unfold sep at h
  push Not at h
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := h
  have hm := hg_mono (empty_subset R) ω p
  exact ((hU u a (hu.trans h1.symm) gu h3).mono hm).trans
    (h5.trans ((hU b v (h2.trans hv.symm) h4 gv).mono hm))

lemma sep_trans {R : Set (Gam B)} {ω : Om B} {p : ℝ} {x y z : Gam B} (hU : Un ω p) (hE : Ex ω p)
    (h : sep R ω p x z) : sep R ω p x y ∨ sep R ω p y z := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨u, hu, gu⟩ := hE x
  obtain ⟨v, hv, gv⟩ := hE y
  obtain ⟨w, hw, gw⟩ := hE z
  exact h u w hu hw gu gw ((reachable_of_not_sep hU hcon.1 hu hv gu gv).trans
    (reachable_of_not_sep hU hcon.2 hv hw gv gw))

/-! ## Measurability -/

lemma measurableSet_hg (R : Set (Gam B)) (p : ℝ) (x y : Gam B) :
    MeasurableSet {ω : Om B | (hg R ω p).Adj x y} := by
  by_cases h : x⁻¹ * y ∈ SA B ∨ (y = x * brg ∧ x ∈ R ∧ y ∈ R)
  · simp only [hg_adj, h, and_true]; exact measurableSet_openAdj p x y
  · simp only [hg_adj, h, and_false]; exact .empty

section Meas

variable [Finite B]

lemma measurableSet_hgr (R : Set (Gam B)) (p : ℝ) (x y : Gam B) :
    MeasurableSet {ω : Om B | (hg R ω p).Reachable x y} :=
  measurableSet_reachable (measurableSet_hg R p) x y

lemma measurableSet_good (p : ℝ) (x : Gam B) : MeasurableSet {ω : Om B | good ω p x} :=
  measurableSet_infinite fun y ↦ measurableSet_hgr ∅ p x y

lemma measurableSet_bad (p : ℝ) (x : Gam B) : MeasurableSet {ω : Om B | ¬ good ω p x} :=
  (measurableSet_good p x).compl

lemma measurableSet_sep (R : Set (Gam B)) (p : ℝ) (x y : Gam B) :
    MeasurableSet {ω : Om B | sep R ω p x y} := by
  have : {ω : Om B | sep R ω p x y} = ⋂ u, ⋂ v, ⋂ (_ : fc u = fc x), ⋂ (_ : fc v = fc y),
      ({ω | good ω p u} ∩ {ω | good ω p v} ∩ {ω | (hg R ω p).Reachable u v})ᶜ := by
    ext ω
    simp only [mem_iInter, mem_compl_iff, mem_inter_iff, mem_ofPred, sep]
    exact ⟨fun h u v hu hv ⟨⟨h1, h2⟩, h3⟩ ↦ h u v hu hv h1 h2 h3,
      fun h u v hu hv h1 h2 h3 ↦ h u v hu hv ⟨⟨h1, h2⟩, h3⟩⟩
  rw [this]
  exact .iInter fun u ↦ .iInter fun v ↦ .iInter fun _ ↦ .iInter fun _ ↦
    (((measurableSet_good p u).inter (measurableSet_good p v)).inter
      (measurableSet_hgr R p u v)).compl

end Meas

/-! ## Translations -/

/-- The translation by `g`. -/
noncomputable def tr (g : Gam B) : Gr B ≃g Gr B := ⟨Equiv.mulLeft g, gr_adj_mul g⟩

@[simp] lemma tr_apply (g x : Gam B) : tr g x = g * x := rfl

lemma fc_mul_left (g : Gam B) {x y : Gam B} : fc (g * x) = fc (g * y) ↔ fc x = fc y := by
  rw [fc_eq, fc_eq]; congr! 1; group

lemma hg_shift (g : Gam B) {R R' : Set (Gam B)} (hR : ∀ x, x ∈ R' ↔ g * x ∈ R) (ω : Om B) (p : ℝ)
    (x y : Gam B) : (hg R' (shift (tr g) ω) p).Adj x y ↔ (hg R ω p).Adj (g * x) (g * y) := by
  rw [hg_adj, hg_adj, openGraph_shift, hR, hR, tr_apply, tr_apply, mul_assoc, mul_right_inj]
  have : (g * x)⁻¹ * (g * y) = x⁻¹ * y := by group
  rw [this]

lemma hg_shift_reachable (g : Gam B) {R R' : Set (Gam B)} (hR : ∀ x, x ∈ R' ↔ g * x ∈ R)
    (ω : Om B) (p : ℝ) (x y : Gam B) :
    (hg R' (shift (tr g) ω) p).Reachable x y ↔ (hg R ω p).Reachable (g * x) (g * y) := by
  let e : hg R' (shift (tr g) ω) p ≃g hg R ω p :=
    ⟨Equiv.mulLeft g, fun {a b} ↦ (hg_shift g hR ω p a b).symm⟩
  exact (SimpleGraph.Iso.reachable_iff (φ := e)).symm

lemma good_shift (g : Gam B) (ω : Om B) (p : ℝ) (x : Gam B) :
    good (shift (tr g) ω) p x ↔ good ω p (g * x) := by
  have : {y | (hg ∅ ω p).Reachable (g * x) y} =
      (g * ·) '' {y | (hg ∅ (shift (tr g) ω) p).Reachable x y} := by
    ext y
    constructor
    · intro hy
      refine ⟨g⁻¹ * y, ?_, mul_inv_cancel_left _ _⟩
      refine (hg_shift_reachable g (R := ∅) (by simp) ω p x _).2 ?_
      rwa [mul_inv_cancel_left]
    · rintro ⟨z, hz, rfl⟩
      exact (hg_shift_reachable g (R := ∅) (by simp) ω p x _).1 hz
  rw [good, good, this, infinite_image_iff (mul_right_injective g).injOn]

lemma sep_shift (g : Gam B) {R R' : Set (Gam B)} (hR : ∀ x, x ∈ R' ↔ g * x ∈ R) (ω : Om B) (p : ℝ)
    (x y : Gam B) : sep R' (shift (tr g) ω) p x y ↔ sep R ω p (g * x) (g * y) := by
  constructor
  · intro h u v hu hv gu gv hr
    refine h (g⁻¹ * u) (g⁻¹ * v) ?_ ?_ ?_ ?_ ?_
    · rwa [← fc_mul_left g, mul_inv_cancel_left]
    · rwa [← fc_mul_left g, mul_inv_cancel_left]
    · rwa [good_shift, mul_inv_cancel_left]
    · rwa [good_shift, mul_inv_cancel_left]
    · rwa [hg_shift_reachable g hR, mul_inv_cancel_left, mul_inv_cancel_left]
  · intro h u v hu hv gu gv hr
    exact h (g * u) (g * v) ((fc_mul_left g).2 hu) ((fc_mul_left g).2 hv) ((good_shift _ _ _ _).1 gu)
      ((good_shift _ _ _ _).1 gv) ((hg_shift_reachable g hR _ _ _ _).1 hr)

/-! ## Locality -/

/-- The edges with both endpoints in `U`. -/
def eIn (U : Set (Gam B)) : Set (Gr B).edgeSet := {e | ∀ v ∈ (e : Sym2 (Gam B)), v ∈ U}

lemma openGraph_congr {ω ω' : Om B} {p : ℝ} {x y : Gam B}
    (h : ∀ h : (Gr B).Adj x y, ω ⟨s(x, y), h⟩ = ω' ⟨s(x, y), h⟩) :
    (openGraph ω p).Adj x y ↔ (openGraph ω' p).Adj x y := by
  rw [openGraph_adj, openGraph_adj]
  exact exists_congr fun h' ↦ by rw [h h']

/-- The set `U` is not left by `A`-edges and by bridges with both endpoints in `R`. -/
def Closed (R U : Set (Gam B)) : Prop :=
  ∀ x ∈ U, ∀ y, (x⁻¹ * y ∈ SA B ∨ (y = x * brg ∧ x ∈ R ∧ y ∈ R)) → y ∈ U

lemma closed_empty (x : Gam B) : Closed ∅ {y | fc y = fc x} := by
  rintro y hy z (h | ⟨-, h, -⟩)
  · exact (fc_eq_of_SA h).symm.trans hy
  · exact h.elim

lemma hg_local {R U : Set (Gam B)} (hU : Closed R U) {ω ω' : Om B} {p : ℝ}
    (h : ∀ e ∈ eIn U, ω e = ω' e) {x y : Gam B} (hx : x ∈ U) (hr : (hg R ω p).Reachable x y) :
    y ∈ U ∧ (hg R ω' p).Reachable x y := by
  obtain ⟨q⟩ := hr
  induction q with
  | nil => exact ⟨hx, .rfl⟩
  | @cons x z y hxz _ ih =>
    have hz := hU x hx z hxz.2
    have hadj : (hg R ω' p).Adj x z := by
      refine ⟨(openGraph_congr fun h' ↦ h _ ?_).1 hxz.1, hxz.2⟩
      intro v hv
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      exacts [hx, hz]
    exact ⟨(ih hz).1, hadj.reachable.trans (ih hz).2⟩

lemma good_dependsOn (p : ℝ) (x : Gam B) :
    DependsOn (fun ω : Om B ↦ good ω p x) (eIn {y | fc y = fc x}) := by
  intro ω ω' h
  change good ω p x = good ω' p x
  have : {y | (hg ∅ ω p).Reachable x y} = {y | (hg ∅ ω' p).Reachable x y} :=
    Set.ext fun y ↦ ⟨fun hy ↦ (hg_local (closed_empty x) h rfl hy).2,
      fun hy ↦ (hg_local (closed_empty x) (fun e he ↦ (h e he).symm) rfl hy).2⟩
  unfold good; rw [this]

lemma eIn_mono {U U' : Set (Gam B)} (h : U ⊆ U') : eIn U ⊆ eIn U' := fun _ he v hv ↦ h (he v hv)

lemma sep_dependsOn {R U : Set (Gam B)} (hU : Closed R U) (p : ℝ) {x y : Gam B}
    (hx : ∀ u, fc u = fc x → u ∈ U) (hy : ∀ u, fc u = fc y → u ∈ U) :
    DependsOn (fun ω : Om B ↦ sep R ω p x y) (eIn U) := by
  have key : ∀ ω ω' : Om B, (∀ e ∈ eIn U, ω e = ω' e) → sep R ω p x y → sep R ω' p x y := by
    intro ω ω' h hs u v hu hv gu gv hr
    have h' : ∀ e ∈ eIn U, ω' e = ω e := fun e he ↦ (h e he).symm
    have hgood : ∀ w, (∀ u, fc u = fc w → u ∈ U) → good ω' p w → good ω p w := fun w hw gw ↦ by
      have : good ω p w = good ω' p w :=
        good_dependsOn p w fun e he ↦ h e (eIn_mono (fun u hu ↦ hw u hu) he)
      rwa [this]
    exact hs u v hu hv (hgood u (fun w hw ↦ hx w (hw.trans hu)) gu)
      (hgood v (fun w hw ↦ hy w (hw.trans hv)) gv) (hg_local hU h' (hx u hu) hr).2
  exact fun ω ω' h ↦ propext ⟨key ω ω' h, key ω' ω fun e he ↦ (h e he).symm⟩

end MinimalSpanningForests
