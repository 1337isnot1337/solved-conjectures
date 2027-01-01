import Conjectures.UniquenessThresholdSpanningTrees.CutLaw

/-!
# Passing a face without touching its large cluster

Let `h` be a vertex. Its sheet is `h Λ`, and the vertices of its face in this sheet are `h c`, `c ∈ C`.
The edges of the sheet at this face correspond to the nodes `c ⟨η⟩` and `c ⟨η'⟩`. At the node `⟨η⟩`
(type `true`) or `⟨η'⟩` (type `false`) the element `c` belongs to the part `pt t c`.

`CrN p N h t` is the event that a path of length at most `N` in the bush of the face of `h` joins two
vertices in different parts, and the cluster of this path in the bush contains no vertex of an
infinite open `A`-cluster of the face. The main result is the state argument `St.step`: a path that
leaves the face of `h` through a bridge of `h Λ` and returns in another part of the node of type `t`
has to cross the bush of the other face of this edge.
-/

open MeasureTheory Set
open scoped ENNReal
open WiredMinimalSpanningForestEnds (Labels law openGraph)
open MinimalSpanningForests (ltr shift law_shift)

namespace UniquenessThresholdSpanningTrees

variable {R : ℕ} {p : ℝ}

/-! ## Paths of bounded length -/

/-- The vertices `x` and `y` are joined by a path with at most `n` edges. -/
def Rn (S : Set G) (ω : Om R) (p : ℝ) : ℕ → G → G → Prop
  | 0, x, y => x = y
  | n + 1, x, y => Rn S ω p n x y ∨ ∃ z, Rn S ω p n x z ∧ (hb S ω p).Adj z y

section Rn

variable {S : Set G} {ω : Om R} {n m : ℕ} {x y z : G}

lemma Rn.reachable (h : Rn S ω p n x y) : (hb S ω p).Reachable x y := by
  induction n generalizing y with
  | zero => rw [show x = y from h]
  | succ n ih =>
    rcases h with h | ⟨z, h, hz⟩
    exacts [ih h, (ih h).trans hz.reachable]

lemma Rn.refl (x : G) : ∀ n, Rn S ω p n x x
  | 0 => rfl
  | n + 1 => Or.inl (Rn.refl x n)

lemma Rn.mono (h : Rn S ω p n x y) (hm : n ≤ m) : Rn S ω p m x y := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact Or.inl ih

lemma exists_Rn (h : (hb S ω p).Reachable x y) : ∃ n, Rn S ω p n x y := by
  refine MinimalSpanningForests.reach_induction (P := fun y ↦ ∃ n, Rn S ω p n x y) ?_ h ⟨0, rfl⟩
  rintro a b hab ⟨n, hn⟩
  exact ⟨n + 1, Or.inr ⟨a, hn, hab⟩⟩

lemma Rn.local {U : Set G} (hU : Closed S U) {ω' : Om R} (h : ∀ e ∈ eIn R U, ω e = ω' e)
    (hx : x ∈ U) (hr : Rn S ω p n x y) : y ∈ U ∧ Rn S ω' p n x y := by
  induction n generalizing y with
  | zero => rw [← show x = y from hr]; exact ⟨hx, rfl⟩
  | succ n ih =>
    rcases hr with hr | ⟨z, hr, hz⟩
    · exact (ih hr).imp_right Or.inl
    · obtain ⟨h1, h2⟩ := ih hr
      obtain ⟨h3, h4⟩ := hb_local hU h h1 hz.reachable
      refine ⟨h3, Or.inr ⟨z, h2, (openGraph_congr fun h' ↦ h _ ?_).1 hz.1, hz.2⟩⟩
      intro v hv
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      exacts [h1, h3]

lemma Rn_shift (g : G) {S S' : Set G} (hS : ∀ x, x ∈ S' ↔ g * x ∈ S) (ω : Om R) :
    Rn S' (shift (tr R g) ω) p n x y ↔ Rn S ω p n (g * x) (g * y) := by
  induction n generalizing y with
  | zero => exact (mul_right_inj g).symm
  | succ n ih =>
    refine or_congr ih ⟨fun ⟨z, h1, h2⟩ ↦ ⟨g * z, ih.1 h1, (hb_shift g hS ω p _ _).1 h2⟩,
      fun ⟨z, h1, h2⟩ ↦ ⟨g⁻¹ * z, ih.2 ?_, (hb_shift g hS ω p _ _).2 ?_⟩⟩
    · rwa [mul_inv_cancel_left]
    · rwa [mul_inv_cancel_left]

lemma measurableSet_Rn (S : Set G) (p : ℝ) (n : ℕ) (x y : G) :
    MeasurableSet {ω : Om R | Rn S ω p n x y} := by
  induction n generalizing y with
  | zero => exact .const _
  | succ n ih =>
    have : {ω : Om R | Rn S ω p (n + 1) x y} = {ω | Rn S ω p n x y} ∪
        ⋃ z, {ω | Rn S ω p n x z} ∩ {ω | (hb S ω p).Adj z y} := by
      ext ω; simp only [mem_union, mem_iUnion, mem_inter_iff, mem_ofPred]; rfl
    rw [this]
    exact (ih y).union (.iUnion fun z ↦ (ih z).inter (measurableSet_hb S p z y))

end Rn

/-! ## The sheet of a vertex -/

/-- The starting points of the bridges that do not belong to the sheet of `h`. -/
def Qc (h : G) : Set G := {x | h⁻¹ * x ∉ Sh}

/-- The face in the sheet of `h` whose bush contains `x`. -/
noncomputable def la (h x : G) : Ver := lab (h⁻¹ * x)

lemma la_mul_gA (h x : G) (a : A) : la h (x * gA a) = la h x := by
  rw [la, ← mul_assoc, lab_mul_gA]; rfl

lemma la_self (h : G) (a : A) : la h (h * gA a) = ve 1 := by
  rw [la_mul_gA, la, inv_mul_cancel, ← map_one gL, lab_gL]

lemma la_gL (h : G) (z : L) : la h (h * gL z) = ve z := by rw [la, inv_mul_cancel_left, lab_gL]

lemma la_fc {h x y : G} (hxy : fc x = fc y) : la h x = la h y := by
  obtain ⟨a, rfl⟩ := fc_eq.1 hxy; rw [la_mul_gA]

lemma la_al {h x y : G} (ha : al R (Qc h) x y) : la h y = la h x := by
  have key : ∀ x ∈ Qc h, la h (x * wG) = la h x := fun x hx ↦ by
    rw [la, ← mul_assoc, wG, lab_mul_gL hx]; rfl
  rcases ha with ha | ⟨rfl, hx⟩ | ⟨rfl, hy⟩
  exacts [(la_fc (ad_fc ha)).symm, key x hx, (key y hy).symm]

lemma closed_la (h : G) (v : Ver) : Closed (Qc h) {x | la h x = v} := by
  refine ⟨fun x a (hx : la h x = v) ↦ (la_mul_gA h x a).trans hx, fun x hx ↦ ?_⟩
  have : la h (x * wG) = la h x := la_al (R := 0) (Or.inr (Or.inl ⟨rfl, hx⟩))
  change la h x = v ↔ la h (x * wG) = v
  rw [this]

/-- An edge either does not belong to the sheet of `h`, or it is a bridge of this sheet. -/
lemma al_cases (h : G) {x y : G} (ha : al R univ x y) : al R (Qc h) x y ∨
    ∃ z, ∃ s : ZMod nn, (s = 1 ∨ s = -1) ∧ x = h * gL z ∧ y = h * gL (z * om s) := by
  by_cases hx : x ∈ Qc h
  · by_cases hy : y ∈ Qc h
    · left
      rcases ha with ha | ⟨ha, -⟩ | ⟨ha, -⟩
      exacts [Or.inl ha, Or.inr (Or.inl ⟨ha, hx⟩), Or.inr (Or.inr ⟨ha, hy⟩)]
    · rcases ha with ha | ⟨ha, -⟩ | ⟨ha, -⟩
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr (Or.inl ⟨ha, hx⟩))
      · exfalso
        refine hy fun h' ↦ hx ?_
        rw [ha, ← mul_assoc]; exact mul_mem h' (gL_mem _)
  · obtain ⟨z, hz⟩ : h⁻¹ * x ∈ Sh := by by_contra h'; exact hx h'
    have hz : x = h * gL z := by rw [hz, mul_inv_cancel_left]
    rcases ha with ha | ⟨ha, -⟩ | ⟨ha, -⟩
    · exact Or.inl (Or.inl ha)
    · exact Or.inr ⟨z, 1, Or.inl rfl, hz, by rw [ha, hz, wG, mul_assoc, map_mul]⟩
    · refine Or.inr ⟨z, -1, Or.inr rfl, hz, ?_⟩
      rw [map_mul, ← mul_assoc, ← hz, ha, om_neg, map_inv, wG, mul_inv_cancel_right]

/-- The generator `ω` or `ω⁻¹` that leads to the other face of the edge of type `t`. -/
noncomputable def si (t : Bool) : ZMod nn := cond t 1 (-1)

/-- The step to the other face of the edge of type `t`. -/
noncomputable def sw (t : Bool) : G := gL (om (si t))

/-- The other face of the edge of type `t`. -/
noncomputable def vv (t : Bool) : Ver := ve (om (si t))

lemma vv_ne (t : Bool) : vv t ≠ ve 1 := ve_om_ne_one (by cases t <;> decide)

/-- The part of an element of the sheet at the edge of type `t`. -/
noncomputable def pa (t : Bool) (z : L) : Z3 := qq (om (cond t 0 1) * z)

lemma pa_om (t : Bool) (z : L) (j : ZMod nn) : pa t (z * om j) = pa t z := by
  rw [pa, ← mul_assoc, qq_mul_om]; rfl

lemma pa_jL (t : Bool) (c : C) : pa t (jL c) = pt t c := by
  cases t
  · exact qq_om_mul_jL c
  · rw [pa, Bool.cond_true, om_zero, one_mul, qq_jL]

lemma pa_vv (t : Bool) (c : C) : pa t (om (si t) * jL c) = pt (!t) c := by
  cases t
  · rw [pa, Bool.cond_false, si, Bool.cond_false, ← mul_assoc, ← om_add, add_neg_cancel, om_zero,
      one_mul, qq_jL]; rfl
  · rw [pa, Bool.cond_true, om_zero, one_mul]; exact qq_om_mul_jL c

lemma pa_congr {t : Bool} {z z' : L} (h : ve z = ve z') (h1 : ve z ≠ ve 1) (h2 : ve z ≠ vv t) :
    pa t z = pa t z' := by
  by_contra hq
  have h3 := ve_of_qq_ne (ve_mul_left.2 h) hq
  cases t
  · rcases h3 with h3 | h3
    · refine h2 (ve_mul_left (g := om 1).1 (h3.trans ?_))
      rw [si, Bool.cond_false, ← om_add, add_neg_cancel, om_zero]
    · refine h1 (ve_mul_left (g := om 1).1 (h3.trans ?_))
      rw [mul_one]
  · rw [Bool.cond_true, om_zero, one_mul] at h3
    exact h3.elim h1 h2

/-- The vertex `h c` of the other face, seen from both sides of the edge. -/
lemma sw_eq (h : G) (t : Bool) (c : C) :
    h * sw t * gA (aC c) = h * gL (om (si t) * jL c) := by
  rw [map_mul, gL_jL, sw, mul_assoc]

lemma Qc_sw (h : G) (t : Bool) : Qc (h * sw t) = Qc h := by
  ext x
  refine not_congr ?_
  rw [mul_inv_rev, mul_assoc]
  exact Subgroup.mul_mem_cancel_left _ (inv_mem (gL_mem _))

/-! ## The event -/

/-- A path of length at most `N` in the bush of the face of `h` joins two vertices in different parts
at the edge of type `t`, and it is not joined to an infinite open `A`-cluster of the face. -/
def CrN (R : ℕ) (p : ℝ) (N : ℕ) (h : G) (t : Bool) : Set (Om R) :=
  {ω | ∃ c c', pt t c ≠ pt t c' ∧ Rn (Qc h) ω p N (h * gA (aC c)) (h * gA (aC c')) ∧
    ∀ u, fc u = fc h → good ω p u → ¬ (hb (Qc h) ω p).Reachable (h * gA (aC c)) u}

lemma CrN_mono {N N' : ℕ} (hN : N ≤ N') (h : G) (t : Bool) : CrN R p N h t ⊆ CrN R p N' h t :=
  fun _ ⟨c, c', h1, h2, h3⟩ ↦ ⟨c, c', h1, h2.mono hN, h3⟩

/-- The event depends only on the edge, not on the vertex `h` on this edge. -/
lemma CrN_ltr (N : ℕ) (h : G) (t : Bool) (v : Z3) :
    CrN R p N (h * gA (aC (ltr t v))) t = CrN R p N h t := by
  have hQ : Qc (h * gA (aC (ltr t v))) = Qc h := by
    ext x
    refine not_congr ?_
    rw [mul_inv_rev, mul_assoc]
    exact Subgroup.mul_mem_cancel_left _ (inv_mem (by rw [← gL_jL]; exact gL_mem _))
  have hm : ∀ c, h * gA (aC (ltr t v)) * gA (aC c) = h * gA (aC (ltr t v * c)) := fun c ↦ by
    rw [map_mul, map_mul, mul_assoc]
  ext ω
  constructor
  · rintro ⟨c, c', h1, h2, h3⟩
    rw [hQ] at h2 h3
    simp only [hm, fc_mul_gA] at h2 h3
    exact ⟨_, _, by rw [pt_ltr_mul, pt_ltr_mul]; exact fun e ↦ h1 (mul_left_cancel e), h2, h3⟩
  · rintro ⟨c, c', h1, h2, h3⟩
    have e : ∀ c, h * gA (aC c) = h * gA (aC (ltr t v)) * gA (aC (ltr t v⁻¹ * c)) := fun c ↦ by
      rw [hm, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    rw [e] at h2 h3
    rw [e c'] at h2
    refine ⟨ltr t v⁻¹ * c, ltr t v⁻¹ * c', ?_, ?_, ?_⟩
    · rw [pt_ltr_mul, pt_ltr_mul]; exact fun e ↦ h1 (mul_left_cancel e)
    · rw [hQ]; exact h2
    · rw [hQ, fc_mul_gA]; exact h3

lemma measurableSet_CrN (N : ℕ) (h : G) (t : Bool) : MeasurableSet (CrN R p N h t) := by
  have : CrN R p N h t = ⋃ c, ⋃ c', ⋃ (_ : pt t c ≠ pt t c'),
      {ω | Rn (Qc h) ω p N (h * gA (aC c)) (h * gA (aC c'))} ∩ ⋂ u, ⋂ (_ : fc u = fc h),
        ({ω | good ω p u} ∩ {ω | (hb (Qc h) ω p).Reachable (h * gA (aC c)) u})ᶜ := by
    ext ω
    simp only [CrN, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred, not_and,
      exists_prop]
  rw [this]
  exact .iUnion fun c ↦ .iUnion fun c' ↦ .iUnion fun _ ↦ (measurableSet_Rn _ p N _ _).inter
    (.iInter fun u ↦ .iInter fun _ ↦
      ((measurableSet_good p u).inter (measurableSet_hbr _ p _ _)).compl)

lemma CrN_dependsOn (N : ℕ) (h : G) (t : Bool) :
    DependsOn (· ∈ CrN R p N h t) (eIn R {x | la h x = ve 1}) := by
  have hU := closed_la h (ve 1)
  have key : ∀ ω ω' : Om R, (∀ e ∈ eIn R {x | la h x = ve 1}, ω e = ω' e) →
      ω ∈ CrN R p N h t → ω' ∈ CrN R p N h t := by
    rintro ω ω' he ⟨c, c', h1, h2, h3⟩
    refine ⟨c, c', h1, (h2.local hU he (la_self _ _)).2, fun u hu gu hr ↦ h3 u hu ?_
      (hb_local hU (fun e h ↦ (he e h).symm) (la_self _ _) hr).2⟩
    have : good ω p u = good ω' p u := good_dependsOn p u fun e h' ↦
      he e (eIn_mono (fun v hv ↦ (la_fc (hv.trans hu)).trans (by
        have := la_self h 1; rwa [map_one, mul_one] at this)) h')
    rwa [this]
  exact fun ω ω' he ↦ propext ⟨key ω ω' he, key ω' ω fun e h' ↦ (he e h').symm⟩

lemma law_CrN (N : ℕ) (h : G) (t : Bool) :
    law (Gr R) (CrN R p N h t) = law (Gr R) (CrN R p N 1 t) := by
  rw [← law_shift (tr R h) (CrN R p N 1 t)]
  congr 1
  ext ω
  have hQ : ∀ x, x ∈ Qc 1 ↔ h * x ∈ Qc h := fun x ↦ by
    refine not_congr ?_
    rw [inv_one, one_mul, inv_mul_cancel_left]
  refine exists_congr fun c ↦ exists_congr fun c' ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · rw [Rn_shift h hQ, one_mul, one_mul]
  · constructor
    · intro h3 u hu gu hr
      rw [one_mul, hb_shift_reachable h hQ] at hr
      refine h3 _ ?_ ((good_shift _ _ _ _).1 gu) hr
      nth_rewrite 2 [← mul_one h]; exact (fc_mul_left h).2 hu
    · intro h3 u hu gu hr
      refine h3 (h⁻¹ * u) ?_ ?_ ?_
      · rw [← fc_mul_left h, mul_inv_cancel_left, mul_one]; exact hu
      · rw [good_shift, mul_inv_cancel_left]; exact gu
      · rw [one_mul, hb_shift_reachable h hQ, mul_inv_cancel_left]; exact hr

/-! ## The state argument -/

/-- The path has crossed the bush of the other face of the edge of type `t` at `h`, either without
touching its large cluster, or the cluster `K` of the path contains the large cluster. -/
def Xd (R : ℕ) (p : ℝ) (K : G → Prop) (h : G) (t : Bool) (n : ℕ) (ω : Om R) : Prop :=
  ω ∈ CrN R p n (h * sw t) (!t) ∨ ∃ x u, K x ∧ la h x = vv t ∧ fc u = fc (h * sw t) ∧
    good ω p u ∧ (hb (Qc h) ω p).Reachable x u

/-- The state of a path that started in the part `i` at the edge of type `t` and is now at `x`. -/
def St (R : ℕ) (p : ℝ) (K : G → Prop) (h : G) (t : Bool) (i : Z3) (n : ℕ) (ω : Om R) (x : G) :
    Prop := Xd R p K h t n ω ∨ (la h x ≠ vv t ∧ ∀ z, ve z = la h x → pa t z = i) ∨
  (la h x = vv t ∧ ∃ c, pt (!t) c = i ∧ Rn (Qc h) ω p n (h * sw t * gA (aC c)) x)

section St

variable {K : G → Prop} {h : G} {t : Bool} {i : Z3} {n m : ℕ} {ω : Om R} {x y : G}

lemma Xd.mono (hX : Xd R p K h t n ω) (hm : n ≤ m) : Xd R p K h t m ω :=
  hX.imp_left fun h' ↦ CrN_mono hm _ _ h'

/-- The state after a bridge of the sheet of `h`. -/
lemma St.enter {z : L} {s : ZMod nn} (hz : pa t z = i) (h1 : la h (h * gL (z * om s)) ≠ ve 1) :
    St R p K h t i n ω (h * gL (z * om s)) := by
  rw [la_gL] at h1
  right
  by_cases h2 : ve (z * om s) = vv t
  · right
    obtain ⟨c, hc⟩ := ve_eq.1 h2.symm
    refine ⟨by rw [la_gL]; exact h2, c, ?_, ?_⟩
    · rw [← pa_vv, ← hc, pa_om, hz]
    · rw [sw_eq, ← hc]; exact Rn.refl _ _
  · left
    rw [la_gL]
    exact ⟨h2, fun z' hz' ↦ by rw [← pa_congr hz'.symm h1 h2, pa_om, hz]⟩

/-- **The state argument**: one step of a path outside the face of `h`. -/
lemma St.step (hx : la h x ≠ ve 1) (hS : St R p K h t i n ω x) (hK : K x)
    (hxy : (hb univ ω p).Adj x y) :
    (la h y ≠ ve 1 ∧ St R p K h t i (n + 1) ω y) ∨
      ∃ c, y = h * gA (aC c) ∧ (Xd R p K h t (n + 1) ω ∨ pt t c = i) := by
  rcases al_cases h hxy.2 with ha | ⟨z, s, -, rfl, rfl⟩
  · have hl := la_al ha
    left
    refine ⟨by rwa [hl], ?_⟩
    rcases hS with hX | hS | ⟨h1, c, hc, hr⟩
    · exact Or.inl (hX.mono (Nat.le_succ n))
    · refine Or.inr (Or.inl ?_); rwa [hl]
    · exact Or.inr (Or.inr ⟨by rwa [hl], c, hc, Or.inr ⟨x, hr, hxy.1, ha⟩⟩)
  · have key : pa t z = i ∨ Xd R p K h t (n + 1) ω := by
      rcases hS with hX | ⟨-, h2⟩ | ⟨h1, c, hc, hr⟩
      · exact Or.inr (hX.mono (Nat.le_succ n))
      · exact Or.inl (h2 z (la_gL h z).symm)
      · obtain ⟨d, hd⟩ := ve_eq.1 (h1.symm.trans (la_gL h z))
        rw [hd, pa_vv]
        by_cases hdi : pt (!t) d = i
        · exact Or.inl hdi
        · right
          by_cases hg : ∃ u, fc u = fc (h * sw t) ∧ good ω p u ∧
              (hb (Qc h) ω p).Reachable (h * sw t * gA (aC c)) u
          · obtain ⟨u, h3, h4, h5⟩ := hg
            exact Or.inr ⟨_, u, hK, h1, h3, h4, hr.reachable.symm.trans h5⟩
          · push Not at hg
            refine Or.inl (CrN_mono (Nat.le_succ n) _ _ ⟨c, d, by rw [hc]; exact fun e ↦ hdi e.symm,
              ?_, ?_⟩)
            · rw [Qc_sw, sw_eq h t d, ← hd]; exact hr
            · rw [Qc_sw]; exact hg
    by_cases hl : la h (h * gL (z * om s)) = ve 1
    · right
      obtain ⟨c, hc⟩ := ve_eq.1 (hl.symm.trans (la_gL h _))
      refine ⟨c, by rw [hc, one_mul, gL_jL], key.symm.imp_right fun hk ↦ ?_⟩
      rw [← pa_jL, ← one_mul (jL c), ← hc, pa_om, hk]
    · left
      refine ⟨hl, ?_⟩
      rcases key with hk | hX
      exacts [St.enter hk hl, Or.inl hX]

end St

end UniquenessThresholdSpanningTrees
