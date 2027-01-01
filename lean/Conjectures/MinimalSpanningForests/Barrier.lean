import Conjectures.MinimalSpanningForests.FaceUnique
import Conjectures.MinimalSpanningForests.Geometry
import Conjectures.MinimalSpanningForests.Weights

/-!
# Upper bound for several barriers

`II p x` is the event `I(x)` that the infinite open `A`-clusters of the two faces of the directed
bridge `x` are not joined in `G_x`, and `aa B p` is its probability. This file proves Lemma 6.
-/

open MeasureTheory Set
open scoped ENNReal
open WiredMinimalSpanningForestEnds (Labels law openGraph)

namespace MinimalSpanningForests

variable {B : Type} [Group B]

/-- The event `I(x)`. -/
def II (p : ℝ) (x : Gam B) : Set (Om B) := {ω | sep (RR x) ω p x (x * brg)}

/-- The probability `a(p)` of the events `I(x)`. -/
noncomputable def aa (B : Type) [Group B] (p : ℝ) : ℝ≥0∞ := law (Gr B) (II p (1 : Gam B))

lemma RR_shift (g x : Gam B) (v : Gam B) : v ∈ RR x ↔ g * v ∈ RR (g * x) := by
  have h1 : (g * v).left = (g * x).left ↔ v.left = x.left := by
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, mul_right_inj,
      EmbeddingLike.apply_eq_iff_eq]
  have h2 : (g * x).right⁻¹ * (g * v).right = x.right⁻¹ * v.right := by
    rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right]; group
  change (_ → _) ↔ (_ → _)
  rw [h1, h2]

lemma law_II (p : ℝ) (x : Gam B) : law (Gr B) (II p x) = aa B p := by
  rw [aa, ← law_shift (tr x) (II p 1)]
  congr 1
  ext ω
  have := sep_shift x (RR_shift x 1) ω p 1 (1 * brg)
  rw [mul_one, one_mul] at this
  exact this.symm.trans (by rw [← one_mul brg]; rfl)

/-- The bad endpoint, or the closed bridge: the state of the directed bridge number `n` at the face
number `d` of `x`. -/
def hh (p : ℝ) (x : Gam B) (d : Bool) (n : ℕ) : Set (Om B) :=
  {ω | good ω p (ou x d n) → p < (ω (bE (sb x d n)) : ℝ) ∨ ¬ good ω p (inn x d n)}

/-- The event that the path of separating bridges follows the face number `d` of `x` for `n`
steps and then turns. -/
def TT (p : ℝ) (x : Gam B) (d : Bool) (n : ℕ) : Set (Om B) :=
  (⋂ j ∈ Finset.range (n + 1), hh p x d (j + 1)) ∩ II p (tn x d (n + 1))

/-- The event that the path of separating bridges never leaves the face number `d` of `x`. -/
def TI (p : ℝ) (x : Gam B) (d : Bool) : Set (Om B) := ⋂ j, hh p x d (j + 1)

/-- The event that there is a path of separating bridges. -/
def JJ (p : ℝ) (x : Gam B) : Set (Om B) := ⋃ d, TI p x d ∪ ⋃ n, TT p x d n

/-- The bridge that separates two faces is closed or has a bad endpoint. -/
lemma mem_hh_of_sep {p : ℝ} {x : Gam B} {d : Bool} {n : ℕ} {ω : Om B}
    (h : sep (RR x) ω p (sb x d (n + 1)) (sb x d (n + 1) * brg)) : ω ∈ hh p x d (n + 1) := by
  intro hgd
  by_contra hcon
  rw [not_or, not_not, not_lt] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 : (openGraph ω p).Adj (sb x d (n + 1)) (sb x d (n + 1) * brg) :=
    ⟨gr_adj.2 (Or.inr rfl), h1⟩
  have h4 : (hg (RR x) ω p).Adj (sb x d (n + 1)) (sb x d (n + 1) * brg) := by
    refine ⟨h3, Or.inr ⟨rfl, ?_, ?_⟩⟩
    · rw [sb, mem_RR_mv]
      have := cc_pow_mul_mem d (Nat.succ_pos n) (Or.inl rfl : Cl 1)
      rwa [mul_one] at this
    · rw [sb, mul_brg_eq, mv_mv, mem_RR_mv]
      exact cc_pow_mul_mem d (Nat.succ_pos n) (Or.inr (Or.inl rfl))
  cases d
  · refine h _ _ rfl rfl ?_ ?_ h4.reachable
    · have : inn x false (n + 1) = sb x false (n + 1) := by
        rw [inn, sb]; change mv x (_ * 1) = _; rw [mul_one]
      rwa [this] at h2
    · rwa [sb, mul_brg_eq, mv_mv]
  · refine h _ _ rfl rfl ?_ ?_ h4.reachable
    · have : ou x true (n + 1) = sb x true (n + 1) := by
        rw [ou, sb]; change mv x (_ * 1) = _; rw [mul_one]
      rwa [this] at hgd
    · rw [sb, mul_brg_eq, mv_mv]; exact h2

/-- If `y` separates then one of its two children does. -/
lemma sep_children {R : Set (Gam B)} {ω : Om B} {p : ℝ} (hU : Un ω p) (hE : Ex ω p) {y : Gam B}
    (h : sep R ω p y (y * brg)) (d : Bool) :
    sep R ω p (mv y (cc d)) (mv y (cc d) * brg) ∨
      sep R ω p (mv y (cc (!d))) (mv y (cc (!d)) * brg) := by
  have f1 : fc (mv y c₁) = fc y := by
    have := fc_mv (x := y).2 (cu_outer true 1)
    rw [pow_one] at this
    change fc (mv y (c₁ * 1)) = fc (mv y 1) at this
    rwa [mul_one, mv_one] at this
  have f2 : fc (mv y c₂ * brg) = fc (y * brg) := by
    have := fc_mv (x := y).2 (cu_outer false 1)
    rw [pow_one] at this
    rwa [mul_brg_eq, mv_mv]
  have f3 : fc (mv y c₁ * brg) = fc (mv y c₂) := by
    have := fc_mv (x := y).2 (cu_third true)
    change fc (mv y (c₁ * sg)) = fc (mv y (c₂ * 1)) at this
    rwa [mul_one, ← mv_mv] at this
  have := sep_trans hU hE (y := mv y c₂) h
  rw [sep_congr f1.symm f3.symm, sep_congr (x := mv y c₂) rfl f2.symm] at this
  cases d
  · exact this.symm
  · exact this

lemma II_subset_JJ {p : ℝ} {x : Gam B} {ω : Om B} (hU : Un ω p) (hE : Ex ω p) (h : ω ∈ II p x) :
    ω ∈ JJ p x := by
  have h : sep (RR x) ω p x (x * brg) := h
  obtain ⟨d, hd⟩ : ∃ d, sep (RR x) ω p (mv x (cc d)) (mv x (cc d) * brg) := by
    rcases sep_children hU hE h true with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  refine mem_iUnion.2 ⟨d, ?_⟩
  by_cases hex : ∃ n, sep (RR x) ω p (tn x d (n + 1)) (tn x d (n + 1) * brg)
  · right
    classical
    let n := Nat.find hex
    have hn : sep (RR x) ω p (tn x d (n + 1)) (tn x d (n + 1) * brg) := Nat.find_spec hex
    have hmin : ∀ m < n, ¬ sep (RR x) ω p (tn x d (m + 1)) (tn x d (m + 1) * brg) :=
      fun m hm ↦ Nat.find_min hex hm
    have hall : ∀ j, j ≤ n → sep (RR x) ω p (sb x d (j + 1)) (sb x d (j + 1) * brg) := by
      intro j
      induction j with
      | zero => intro _; rwa [zero_add, sb, pow_one]
      | succ j ih =>
        intro hj
        have := sep_children hU hE (ih (by omega)) d
        rw [sb, mv_mv, mv_mv, ← pow_succ] at this
        exact this.resolve_right (hmin j (by omega))
    refine mem_iUnion.2 ⟨n, mem_iInter₂.2 fun j hj ↦ ?_, ?_⟩
    · exact mem_hh_of_sep (hall j (by have := Finset.mem_range.1 hj; omega))
    · refine sep_mono (RR_subset fun ν hν ↦ ?_) hn
      rw [mul_assoc]
      exact cc_pow_mul_mem d (Nat.succ_pos n) (.of_mem (cc_mul_mem _ (.of_mem hν)))
  · left
    push Not at hex
    have hall : ∀ j, sep (RR x) ω p (sb x d (j + 1)) (sb x d (j + 1) * brg) := by
      intro j
      induction j with
      | zero => rwa [zero_add, sb, pow_one]
      | succ j ih =>
        have := sep_children hU hE ih d
        rw [sb, mv_mv, mv_mv, ← pow_succ] at this
        exact this.resolve_right (hex j)
    exact mem_iInter.2 fun j ↦ mem_hh_of_sep (hall j)

/-! ## The edges that are used -/

/-- The edges with an endpoint in `U`. -/
def eT (U : Set (Gam B)) : Set (Gr B).edgeSet := {e | ∃ v ∈ (e : Sym2 (Gam B)), v ∈ U}

/-- The edges that are used for the directed bridge number `n` at the face number `d` of `x`. -/
def FF (x : Gam B) (d : Bool) (n : ℕ) : Set (Gr B).edgeSet :=
  {bE (sb x d n)} ∪ eIn {v | fc v = fc (inn x d n)}

/-- The edges that are used after the turn. -/
def FT (x : Gam B) (d : Bool) (n : ℕ) : Set (Gr B).edgeSet :=
  {bE (sb x d n)} ∪ eIn (Reg (tn x d n))

lemma exists_mem (e : (Gr B).edgeSet) : ∃ v, v ∈ (e : Sym2 (Gam B)) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with | h a b => exact ⟨a, Sym2.mem_mk_left _ _⟩

lemma bE_sb (x : Gam B) (d : Bool) (n : ℕ) :
    ((bE (sb x d n) : (Gr B).edgeSet) : Sym2 (Gam B)) = s(ou x d n, inn x d n) := sb_edge x d n

lemma FF_subset (x : Gam B) (d : Bool) {n : ℕ} (hn : 0 < n) : FF x d n ⊆ eT (Fresh x) := by
  rintro e (rfl | he)
  · exact ⟨inn x d n, by rw [bE_sb]; exact Sym2.mem_mk_right _ _, inn_mem x d hn⟩
  · obtain ⟨v, hv⟩ := exists_mem e
    exact ⟨v, hv, (Fresh_congr (he v hv)).2 (inn_mem x d hn)⟩

lemma FT_subset (x : Gam B) (d : Bool) {n : ℕ} (hn : 0 < n) : FT x d n ⊆ eT (Fresh x) := by
  rintro e (rfl | he)
  · exact ⟨inn x d n, by rw [bE_sb]; exact Sym2.mem_mk_right _ _, inn_mem x d hn⟩
  · obtain ⟨v, hv⟩ := exists_mem e
    exact ⟨v, hv, Reg_tn_subset x d hn (he v hv)⟩

lemma FF_subset_FT (x : Gam B) (d : Bool) (n : ℕ) : FF x d n ⊆ FT x d n :=
  union_subset_union_right _ (eIn_mono fun _ hv ↦ (Reg_congr hv).2 (inn_mem_Reg x d n))

/-- The edges of an outer face are not touched by fresh vertices. -/
lemma outer_disjoint {U : Set (Gam B)} {u : Gam B} (hu : u ∉ U)
    (hU : ∀ v, fc v = fc u → (v ∈ U ↔ u ∈ U)) : Disjoint (eIn {v | fc v = fc u}) (eT U) := by
  refine disjoint_left.2 fun e he ⟨v, hv, hv'⟩ ↦ ?_
  exact hu ((hU v (he v hv)).1 hv')

lemma FF_disjoint_FT (x : Gam B) (d : Bool) {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    Disjoint (FF x d m) (FT x d n) := by
  have hr : Reg (tn x d n) ⊆ Fresh x := Reg_tn_subset x d (by omega)
  refine disjoint_left.2 ?_
  rintro e (h1 | h1) (h2 | h2)
  · have : s(ou x d m, inn x d m) = s(ou x d n, inn x d n) := by
      rw [← bE_sb, ← bE_sb, ← mem_singleton_iff.1 h1, ← mem_singleton_iff.1 h2]
    rcases Sym2.eq_iff.1 this with ⟨-, h⟩ | ⟨h, -⟩
    · have := cu_inner_inj d (fc_mv.1 (congrArg fc h)); omega
    · exact ou_notMem_self x d m (h ▸ inn_mem x d (by omega))
  · refine ou_notMem_self x d m (hr (h2 _ ?_))
    rw [mem_singleton_iff.1 h1, bE_sb]; exact Sym2.mem_mk_left _ _
  · refine ou_notMem_self x d n ((Fresh_congr (h1 _ ?_)).2 (inn_mem x d hm))
    rw [mem_singleton_iff.1 h2, bE_sb]; exact Sym2.mem_mk_left _ _
  · obtain ⟨v, hv⟩ := exists_mem e
    exact inn_notMem_Reg x d hmn (h1 v hv) (h2 v hv)

lemma FF_disjoint (x : Gam B) (d : Bool) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) :
    Disjoint (FF x d m) (FF x d n) := by
  rcases lt_or_gt_of_ne hmn with h | h
  · exact (FF_disjoint_FT x d hm h).mono_right (FF_subset_FT x d n)
  · exact ((FF_disjoint_FT x d hn h).mono_right (FF_subset_FT x d m)).symm

/-- The edges of the outer face number `d`. -/
def FO (x : Gam B) (d : Bool) : Set (Gr B).edgeSet := eIn {v | fc v = fc (mv x (uu d))}

lemma FO_disjoint {x y : Gam B} {d : Bool} (h : mv x (uu d) ∉ Fresh y) :
    Disjoint (FO x d) (eT (Fresh y)) := outer_disjoint h fun _ hv ↦ Fresh_congr hv

lemma outer_notMem (x : Gam B) (d : Bool) : mv x (uu d) ∉ Fresh x := fun h ↦
  not_fr_outer d 0 (by rw [pow_zero, one_mul]; exact mem_Fresh_mv.1 h)

lemma good_ou_dependsOn (p : ℝ) (x : Gam B) (d : Bool) (n : ℕ) :
    DependsOn (· ∈ {ω : Om B | good ω p (ou x d n)}) (FO x d) := by
  have h := good_dependsOn p (ou x d n)
  rw [show fc (ou x d n) = fc (mv x (uu d)) from fc_mv.2 (cu_outer d n)] at h
  exact h

/-- The event that the bridge is closed or its inner endpoint is bad. -/
def CC (p : ℝ) (x : Gam B) (d : Bool) (n : ℕ) : Set (Om B) :=
  {ω | p < (ω (bE (sb x d n)) : ℝ) ∨ ¬ good ω p (inn x d n)}

lemma CC_dependsOn (p : ℝ) (x : Gam B) (d : Bool) (n : ℕ) :
    DependsOn (· ∈ CC p x d n) (FF x d n) := by
  intro ω ω' h
  have h1 : good ω p (inn x d n) = good ω' p (inn x d n) :=
    good_dependsOn p (inn x d n) fun e he ↦ h e (Or.inr he)
  change (_ ∨ ¬ _) = (_ ∨ ¬ _)
  rw [h1, h _ (Or.inl rfl)]

lemma II_dependsOn (p : ℝ) (z : Gam B) : DependsOn (· ∈ II p z) (eIn (Reg z)) := by
  refine sep_dependsOn (closed_Reg z) p (fun u hu ↦ ?_) fun u hu ↦ ?_
  · refine (Reg_congr hu).2 ?_
    have := mem_Reg_mv (x := z) (Or.inl rfl : Cl 1)
    rwa [mv_one] at this
  · exact (Reg_congr hu).2 (mem_Reg_mv (Or.inr (Or.inl rfl)))

lemma hh_dependsOn (p : ℝ) (x : Gam B) (d : Bool) (n : ℕ) :
    DependsOn (· ∈ hh p x d n) (FO x d ∪ FF x d n) := by
  intro ω ω' h
  have h1 : good ω p (ou x d n) = good ω' p (ou x d n) :=
    good_ou_dependsOn p x d n fun e he ↦ h e (Or.inl he)
  have h2 : (ω ∈ CC p x d n) = (ω' ∈ CC p x d n) :=
    CC_dependsOn p x d n fun e he ↦ h e (Or.inr he)
  change (_ → ω ∈ CC p x d n) = (_ → ω' ∈ CC p x d n)
  rw [h1, h2]

section Meas

variable [Finite B]

lemma measurableSet_II (p : ℝ) (x : Gam B) : MeasurableSet (II p x) := measurableSet_sep _ p _ _

lemma measurableSet_CC (p : ℝ) (x : Gam B) (d : Bool) (n : ℕ) : MeasurableSet (CC p x d n) :=
  (measurableSet_closed _).union (measurableSet_bad p _)

lemma measurableSet_hh (p : ℝ) (x : Gam B) (d : Bool) (n : ℕ) : MeasurableSet (hh p x d n) := by
  have : hh p x d n = {ω | ¬ good ω p (ou x d n)} ∪ CC p x d n := by
    ext ω; exact imp_iff_not_or
  rw [this]; exact (measurableSet_bad p _).union (measurableSet_CC p x d n)

lemma measurableSet_TT (p : ℝ) (x : Gam B) (d : Bool) (n : ℕ) : MeasurableSet (TT p x d n) :=
  (Finset.measurableSet_biInter _ fun _ _ ↦ measurableSet_hh p x d _).inter (measurableSet_II p _)

lemma measurableSet_TI (p : ℝ) (x : Gam B) (d : Bool) : MeasurableSet (TI p x d) :=
  .iInter fun _ ↦ measurableSet_hh p x d _

lemma measurableSet_JJ (p : ℝ) (x : Gam B) : MeasurableSet (JJ p x) :=
  .iUnion fun d ↦ (measurableSet_TI p x d).union (.iUnion fun n ↦ measurableSet_TT p x d n)

/-! ## The bound -/

/-- The number `r = 1 - p + ε`. -/
noncomputable def rr (M : ℕ) (p : ℝ) : ℝ≥0∞ := qq p + eps M

/-- The factor of the vertex number `n` at the outer face number `d`. -/
noncomputable def ww (p : ℝ) (x : Gam B) (d : Bool) (n : ℕ) : Om B → ℝ≥0∞ :=
  wgt (rr (Nat.card B) p) {ω | good ω p (ou x d n)}

/-- The random variable `S(x)` of Section 5. -/
noncomputable def SS (p : ℝ) (x : Gam B) (ω : Om B) : ℝ≥0∞ :=
  ∑' d, ∑' n : ℕ, ∏ j ∈ Finset.range (n + 1), ww p x d (j + 1) ω

lemma measurable_ww (p : ℝ) (x : Gam B) (d : Bool) (n : ℕ) : Measurable (ww p x d n) :=
  measurable_wgt (measurableSet_good p _)

omit [Finite B] in
lemma ww_dependsOn (p : ℝ) (x : Gam B) (d : Bool) (n : ℕ) : DependsOn (ww p x d n) (FO x d) :=
  dependsOn_wgt (good_ou_dependsOn p x d n)

lemma measurable_SS (p : ℝ) (x : Gam B) : Measurable (SS p x) :=
  Measurable.tsum fun d ↦ Measurable.tsum fun _ ↦
    Finset.measurable_prod _ fun _ _ ↦ measurable_ww p x d _

omit [Finite B] in
lemma SS_dependsOn (p : ℝ) (x : Gam B) : DependsOn (SS p x) (FO x true ∪ FO x false) := by
  intro ω ω' h
  refine tsum_congr fun d ↦ tsum_congr fun n ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  refine ww_dependsOn p x d _ fun e he ↦ h e ?_
  cases d
  · exact Or.inr he
  · exact Or.inl he

variable {p : ℝ}

omit [Finite B] in
lemma law_closed_one (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (e : (Gr B).edgeSet) :
    law (Gr B) {ω | p < (ω e : ℝ)} = qq p := by
  have := law_closed (G := Gr B) (by linarith : 0 ≤ p) h1 {e}
  simpa [qq] using this

lemma law_CC_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (x : Gam B) (d : Bool)
    (n : ℕ) : law (Gr B) (CC p x d n) ≤ rr (Nat.card B) p := by
  refine (measure_union_le _ _).trans (add_le_add (law_closed_one h0 h1 _).le ?_)
  exact law_bad_one hM h0 h1 _

/-- The last factor: the bridge before the turn and the event after the turn. -/
lemma law_CC_II_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (x : Gam B) (d : Bool)
    {n : ℕ} (hn : 0 < n) :
    law (Gr B) (CC p x d n ∩ II p (tn x d n)) ≤ rr (Nat.card B) p * aa B p := by
  have e : CC p x d n ∩ II p (tn x d n) = ({ω | p < (ω (bE (sb x d n)) : ℝ)} ∩ II p (tn x d n)) ∪
      (II p (tn x d n) ∩ {ω | ¬ good ω p (inn x d n)}) := by
    rw [inter_comm (II p _), ← union_inter_distrib_right]; rfl
  rw [e, rr, add_mul]
  refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
  · have hd : Disjoint ({bE (sb x d n)} : Set (Gr B).edgeSet) (eIn (Reg (tn x d n))) := by
      rw [disjoint_singleton_left]
      intro h
      refine ou_notMem_self x d n (Reg_tn_subset x d hn (h _ ?_))
      rw [bE_sb]; exact Sym2.mem_mk_left _ _
    have := measure_inter_of_disjoint (fun _ : (Gr B).edgeSet ↦ (volume : Measure unitInterval)) hd
      (measurableSet_closed (bE (sb x d n)) (p := p)) (measurableSet_II p (tn x d n))
      (fun ω ω' h ↦ by
        change (p < (ω _ : ℝ)) = (p < (ω' _ : ℝ))
        rw [h _ rfl]) (II_dependsOn p _)
    refine this.le.trans ?_
    change law (Gr B) _ * law (Gr B) _ ≤ _
    rw [law_II, law_closed_one h0 h1]
  · rw [← law_II p (tn x d n)]
    exact (stable_sep (RR _) (fc_brg_ne _)).law_bad_le hM h0 h1 (ae_Un hM h0 h1)
      (measurableSet_II p _) _

omit [Finite B] in
lemma dependsOn_of_disjoint {β : Type*} {f : Om B → β} {S T : Set (Gr B).edgeSet}
    (hf : DependsOn f S) (h : Disjoint S T) : DependsOn f Tᶜ :=
  dependsOn_mono hf fun _ he he' ↦ disjoint_left.1 h he he'

/-- The bound for the first `n` bridges at an outer face. -/
lemma lintegral_hh_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (x : Gam B) (d : Bool)
    (n : ℕ) {Φ : Om B → ℝ≥0∞} (hΦ : Measurable Φ)
    (hd : ∀ i ∈ Finset.range n, DependsOn Φ (FF x d (i + 1))ᶜ) :
    ∫⁻ ω, Φ ω * ∏ j ∈ Finset.range n, (hh p x d (j + 1)).indicator 1 ω ∂law (Gr B) ≤
      ∫⁻ ω, Φ ω * ∏ j ∈ Finset.range n, ww p x d (j + 1) ω ∂law (Gr B) := by
  have hO : ∀ i, Disjoint (FO x d) (FF x d (i + 1)) := fun i ↦
    (FO_disjoint (outer_notMem x d)).mono_right (FF_subset x d (Nat.succ_pos i))
  have := lintegral_prod_le (fun _ : (Gr B).edgeSet ↦ (volume : Measure unitInterval))
    (Finset.range n) (h := fun j ↦ (hh p x d (j + 1)).indicator 1) (w := fun j ↦ ww p x d (j + 1))
    (F := fun j ↦ FF x d (j + 1)) (c := 1)
    (fun j _ ↦ measurable_one.indicator (measurableSet_hh p x d _))
    (fun j _ ↦ measurable_ww p x d _) ?_ ?_ ?_ Φ hΦ hd
  · rwa [one_pow, one_mul] at this
  · intro i _ j _ hij
    refine dependsOn_indicator (dependsOn_of_disjoint (hh_dependsOn p x d _) ?_)
    exact (hO i).union_left (FF_disjoint x d (Nat.succ_pos _) (Nat.succ_pos _) (by omega))
  · exact fun i _ j _ _ ↦ dependsOn_of_disjoint (ww_dependsOn p x d _) (hO i)
  · intro i _ Ψ hΨ hΨd
    refine lintegral_ind_le _ (S := FF x d (i + 1)) (T := (FF x d (i + 1))ᶜ)
      (C := CC p x d (i + 1)) (G := univ) disjoint_compl_left hΨ hΨd (measurableSet_good p _)
      (dependsOn_of_disjoint (good_ou_dependsOn p x d _) (hO i)) (measurableSet_CC p x d _)
      (CC_dependsOn p x d _) .univ (fun _ _ _ ↦ rfl) ?_ prob_le_one ?_
    · rw [inter_univ, mul_one]; exact law_CC_le hM h0 h1 x d _
    · intro ω; rw [inter_univ]; exact le_rfl

/-- The bound for one path of separating bridges that turns. -/
lemma lintegral_TT_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (x : Gam B) (d : Bool)
    (n : ℕ) {Φ : Om B → ℝ≥0∞} (hΦ : Measurable Φ) (hd : DependsOn Φ (eT (Fresh x))ᶜ) :
    ∫⁻ ω, Φ ω * (TT p x d n).indicator 1 ω ∂law (Gr B) ≤
      aa B p * ∫⁻ ω, Φ ω * ∏ j ∈ Finset.range (n + 1), ww p x d (j + 1) ω ∂law (Gr B) := by
  have hO : ∀ i, Disjoint (FO x d) (FF x d (i + 1)) := fun i ↦
    (FO_disjoint (outer_notMem x d)).mono_right (FF_subset x d (Nat.succ_pos i))
  have hOT : Disjoint (FO x d) (FT x d (n + 1)) :=
    (FO_disjoint (outer_notMem x d)).mono_right (FT_subset x d (Nat.succ_pos n))
  let P : Om B → ℝ≥0∞ := fun ω ↦ ∏ j ∈ Finset.range n, (hh p x d (j + 1)).indicator 1 ω
  have hPm : Measurable P := Finset.measurable_prod _ fun _ _ ↦
    measurable_one.indicator (measurableSet_hh p x d _)
  have hPd : DependsOn P (FT x d (n + 1))ᶜ := dependsOn_prod fun j hj ↦
    dependsOn_indicator (dependsOn_of_disjoint (hh_dependsOn p x d _) (hOT.union_left
      (FF_disjoint_FT x d (Nat.succ_pos j) (by have := Finset.mem_range.1 hj; omega))))
  have hdT : DependsOn Φ (FT x d (n + 1))ᶜ :=
    dependsOn_mono hd (compl_subset_compl.2 (FT_subset x d (Nat.succ_pos n)))
  have step := lintegral_ind_le (fun _ : (Gr B).edgeSet ↦ (volume : Measure unitInterval))
    (f := fun ω ↦ Φ ω * P ω)
    (g := (hh p x d (n + 1) ∩ II p (tn x d (n + 1))).indicator 1) (S := FT x d (n + 1))
    (T := (FT x d (n + 1))ᶜ) (O := {ω | good ω p (ou x d (n + 1))}) (C := CC p x d (n + 1))
    (G := II p (tn x d (n + 1))) (r := rr (Nat.card B) p) (c := aa B p)
    disjoint_compl_left (hΦ.mul hPm) (dependsOn_mul hdT hPd) (measurableSet_good p _)
    (dependsOn_of_disjoint (good_ou_dependsOn p x d _) hOT) (measurableSet_CC p x d _)
    (dependsOn_mono (CC_dependsOn p x d _) (FF_subset_FT x d _)) (measurableSet_II p _)
    (dependsOn_mono (II_dependsOn p _) subset_union_right) (law_CC_II_le hM h0 h1 x d (Nat.succ_pos n))
    (law_II p _).le fun _ ↦ le_rfl
  calc ∫⁻ ω, Φ ω * (TT p x d n).indicator 1 ω ∂law (Gr B)
      = ∫⁻ ω, Φ ω * P ω * (hh p x d (n + 1) ∩ II p (tn x d (n + 1))).indicator 1 ω ∂law (Gr B) := by
        refine lintegral_congr fun ω ↦ ?_
        rw [mul_assoc]; congr 1
        rw [TT, inter_indicator_one, inter_indicator_one, Pi.mul_apply, Pi.mul_apply, ← mul_assoc,
          indicator_biInter, Finset.prod_range_succ]
    _ ≤ aa B p * ∫⁻ ω, Φ ω * P ω * ww p x d (n + 1) ω ∂law (Gr B) := step
    _ = aa B p * ∫⁻ ω, Φ ω * ww p x d (n + 1) ω * P ω ∂law (Gr B) := by
        congr 1; exact lintegral_congr fun ω ↦ mul_right_comm _ _ _
    _ ≤ aa B p * ∫⁻ ω, Φ ω * ww p x d (n + 1) ω *
          ∏ j ∈ Finset.range n, ww p x d (j + 1) ω ∂law (Gr B) := by
        refine mul_le_mul_right (lintegral_hh_le hM h0 h1 x d n (hΦ.mul (measurable_ww p x d _))
          fun i _ ↦ dependsOn_mul ?_ (dependsOn_of_disjoint (ww_dependsOn p x d _) (hO i))) _
        exact dependsOn_mono hd (compl_subset_compl.2 (FF_subset x d (Nat.succ_pos i)))
    _ = _ := by
        congr 1
        refine lintegral_congr fun ω ↦ ?_
        rw [Finset.prod_range_succ]; ring

end Meas

end MinimalSpanningForests
