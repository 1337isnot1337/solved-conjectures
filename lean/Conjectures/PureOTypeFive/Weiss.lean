import Conjectures.PureOTypeFive.Points

/-!
# Level algebras of codimension three and type at least five

Weiss constructed level algebras of codimension three with a non-unimodal Hilbert function for every
type `t ≥ 5`. This file constructs such algebras over every infinite field. Let `c = t + 30` and
`e = 3c`. The curve of degree `c` is a union of `c` lines through a point. Four functionals are sums
of evaluations at points of the curve, chosen so that their contractions contain the evaluations at
all points that are needed in the degrees `2c, …, 2c + 3`, and one functional is a sum of
evaluations at points outside the curve.
-/

namespace PureOTypeFive

open MvPolynomial Module ZanelloLevelInterval

variable {K : Type*} [Field K] {s : ℕ → K} {c : ℕ}

/-- The curve, a union of lines. -/
noncomputable def curve (s : ℕ → K) (c : ℕ) : MvPolynomial (Fin 3) K :=
  ∏ y ∈ Finset.range c, rowForm s y

theorem curve_mem : curve s c ∈ Pol (Fin 3) K c := by
  have := prod_mem_pol (Finset.range c) _ (rowForm_mem s)
  rwa [Finset.card_range] at this

theorem eval_curve (p : ℕ × ℕ) :
    eval (pnt s p) (curve s c) = ∏ y ∈ Finset.range c, (s p.2 - s y) := by
  simp only [curve, map_prod, eval_rowForm]

theorem eval_curve_eq_zero {p : ℕ × ℕ} (hp : p.2 < c) : eval (pnt s p) (curve s c) = 0 := by
  rw [eval_curve]
  exact Finset.prod_eq_zero (Finset.mem_range.2 hp) (sub_self _)

theorem eval_curve_ne_zero (hs : Function.Injective s) {p : ℕ × ℕ} (hp : c ≤ p.2) :
    eval (pnt s p) (curve s c) ≠ 0 := by
  rw [eval_curve]
  refine Finset.prod_ne_zero_iff.2 fun y hy h => ?_
  have := hs (sub_eq_zero.1 h)
  have := Finset.mem_range.1 hy
  omega

theorem curve_ne_zero (hs : Function.Injective s) : curve s c ≠ 0 := fun h =>
  eval_curve_ne_zero hs (p := (0, c)) le_rfl (by rw [h, map_zero])

/-- The functionals of degree `l` that vanish on the multiples of the curve. -/
def onCurve (s : ℕ → K) (c l : ℕ) : Submodule K (Fun (Fin 3) K) where
  carrier := {F | F ∈ Form (Fin 3) K l ∧ ∀ i, i + c = l → ∀ u ∈ Pol (Fin 3) K i,
    F (curve s c * u) = 0}
  zero_mem' := ⟨zero_mem _, fun _ _ _ _ => rfl⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun i hi u hu => by
    rw [LinearMap.add_apply, h.2 i hi u hu, h'.2 i hi u hu, add_zero]⟩
  smul_mem' a _ h := ⟨Submodule.smul_mem _ _ h.1, fun i hi u hu => by
    rw [LinearMap.smul_apply, h.2 i hi u hu, smul_zero]⟩

theorem onCurve_le (l : ℕ) : onCurve s c l ≤ Form (Fin 3) K l := fun _ h => h.1

instance (l : ℕ) : FiniteDimensional K (onCurve s c l) := finite_of_le_form (onCurve_le l)

theorem pt_mem_onCurve {l : ℕ} {p : ℕ × ℕ} (hp : p.2 < c) :
    pt l (pnt s p) ∈ onCurve s c l := by
  refine ⟨pt_mem _ _, fun i hi u hu => ?_⟩
  have h1 : curve s c * u ∈ Pol (Fin 3) K l := by
    have := IsHomogeneous.mul (curve_mem (s := s) (c := c)) hu
    rwa [add_comm c i, hi] at this
  rw [pt_apply _ h1, map_mul, eval_curve_eq_zero hp, zero_mul]

theorem con_mem_onCurve {j l e : ℕ} (hjl : j + l = e) {F : Fun (Fin 3) K}
    (hF : F ∈ onCurve s c e) {u : MvPolynomial (Fin 3) K} (hu : u ∈ Pol (Fin 3) K j) :
    con u F ∈ onCurve s c l := by
  refine ⟨con_mem hF.1 hu hjl, fun i hi v hv => ?_⟩
  rw [con_apply, mul_left_comm]
  exact hF.2 (j + i) (by omega) _ (IsHomogeneous.mul hu hv)

/-- There are at most `phi c l` independent functionals on the curve in degree `l`. -/
theorem finrank_onCurve_le (hs : Function.Injective s) {l : ℕ} (hl : c ≤ l) :
    finrank K (onCurve s c l) ≤ phi c l := by
  obtain ⟨i, hi⟩ : ∃ i, i + c = l := ⟨l - c, by omega⟩
  have h1 := finrank_add_perp (onCurve_le (s := s) (c := c) l)
  have h2 : (Pol (Fin 3) K i).map (LinearMap.mulLeft K (curve s c)) ≤ perp l (onCurve s c l) := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨?_, (Submodule.mem_dualCoannihilator _).2 fun F hF => hF.2 i hi u hu⟩
    have := IsHomogeneous.mul (curve_mem (s := s) (c := c)) hu
    rwa [add_comm c i, hi] at this
  have hfin : FiniteDimensional K (Pol (Fin 3) K l) := inferInstance
  have hfin' : FiniteDimensional K (perp l (onCurve s c l)) :=
    Submodule.finiteDimensional_of_le (inf_le_left : _ ≤ Pol (Fin 3) K l)
  have h3 := Submodule.finrank_mono h2
  rw [← (Submodule.equivMapOfInjective _ (mul_right_injective₀ (curve_ne_zero hs)) _).finrank_eq]
    at h3
  have h4 := two_mul_finrank_pol (K := K) i
  have h5 := two_mul_finrank_pol (K := K) l
  have h6 := two_mul_phi (d := c) (n := l) (by omega)
  subst hi
  nlinarith

/-! ### The functional outside the curve -/

/-- A triangle of points outside the curve. -/
def far (c : ℕ) : Finset (ℕ × ℕ) := (tri (c + 1)).image fun p => (p.1, c + p.2)

theorem mem_far {p : ℕ × ℕ} : p ∈ far c ↔ c ≤ p.2 ∧ p.1 + (p.2 - c) ≤ c := by
  obtain ⟨x, y⟩ := p
  simp only [far, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl, rfl⟩
    have := mem_tri.1 h
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨(x, y - c), mem_tri.2 (by omega), rfl, by simp only; omega⟩

theorem far_sparse : Sparse (far c) (fun y => y - c) c where
  inj p hp q hq h := by
    have := (mem_far.1 hp).1
    have := (mem_far.1 hq).1
    omega
  card_le p hp := by
    have h1 := mem_far.1 hp
    have h2 : ((far c).filter fun q => q.2 = p.2).card ≤
        (Finset.range (c + 1 - (p.2 - c))).card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun q hq => ?_) fun q hq q' hq' h => ?_
      · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hq
        have h5 := (mem_far.1 h3).2
        rw [h4] at h5
        exact Finset.mem_coe.2 (Finset.mem_range.2 (by omega))
      · exact Prod.ext h ((Finset.mem_filter.1 hq).2.trans (Finset.mem_filter.1 hq').2.symm)
    rw [Finset.card_range] at h2
    omega

theorem card_far : finrank K (Pol (Fin 3) K c) = (far c).card := by
  rw [far, Finset.card_image_of_injective _ fun p q h => Prod.ext (Prod.mk.inj h).1
    (Nat.add_left_cancel (Prod.mk.inj h).2)]
  have h1 := two_mul_card_tri (c + 1)
  have h2 := two_mul_finrank_pol (K := K) c
  have h3 : (c + 1) * (c + 1 + 1) = (c + 1) * (c + 2) := rfl
  omega

/-- The functional outside the curve. -/
noncomputable def outer (s : ℕ → K) (c e : ℕ) : Fun (Fin 3) K := ∑ p ∈ far c, pt e (pnt s p)

theorem outer_mem (e : ℕ) : outer s c e ∈ Form (Fin 3) K e := sum_mem fun _ _ => pt_mem _ _

/-- Contractions of the outer functional do not vanish on the multiples of the curve. -/
theorem outer_eq_zero (hs : Function.Injective s) {j l e : ℕ} (hjl : j + l = e) (hj : j ≤ c)
    (hl : 2 * c ≤ l) {u : MvPolynomial (Fin 3) K} (hu : u ∈ Pol (Fin 3) K j)
    (h : con u (outer s c e) ∈ onCurve s c l) : u = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, i + c = l := ⟨l - c, by omega⟩
  refine far_sparse.form_eq_zero hs card_far hj hu fun p hp => ?_
  have h1 := (far_sparse.mono (show c ≤ i by omega)).eq_zero hs
    (fun p => eval (pnt s p) u * eval (pnt s p) (curve s c)) (fun f hf => by
      have h2 := h.2 i hi f hf
      have h3 : u * (curve s c * f) ∈ Pol (Fin 3) K e := by
        have := IsHomogeneous.mul hu (IsHomogeneous.mul (curve_mem (s := s) (c := c)) hf)
        rwa [show j + (c + i) = e by omega] at this
      rw [con_apply, outer, LinearMap.sum_apply] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [pt_apply _ h3, map_mul, map_mul, mul_assoc]) p hp
  exact (mul_eq_zero.1 h1).resolve_right (eval_curve_ne_zero hs (mem_far.1 hp).1)

/-- Adding the outer functional to functionals on the curve adds a full triangle to the Hilbert
function. -/
theorem finrank_der_sup (hs : Function.Injective s) {j l e : ℕ} (hjl : j + l = e) (hj : j ≤ c)
    (hl : 2 * c ≤ l) {W : Submodule K (Fun (Fin 3) K)} (hW : W ≤ onCurve s c e) :
    finrank K (Der j (W ⊔ K ∙ outer s c e)) =
      finrank K (Der j W) + finrank K (Pol (Fin 3) K j) := by
  have h1 : Der j (K ∙ outer s c e) = (Pol (Fin 3) K j).map (con.flip (outer s c e)) := by
    apply le_antisymm
    · refine der_le.2 fun g hg F hF => ?_
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hF
      exact ⟨a • g, Submodule.smul_mem _ _ hg, by simp⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact con_mem_der hg (Submodule.mem_span_singleton_self _)
  have h2 : Der j W ≤ onCurve s c l := der_le.2 fun g hg F hF => con_mem_onCurve hjl (hW hF) hg
  have h3 : Der j W ⊓ Der j (K ∙ outer s c e) = ⊥ := by
    rw [Submodule.eq_bot_iff, h1]
    rintro _ ⟨h4, g, hg, rfl⟩
    rw [outer_eq_zero hs hjl hj hl hg (h2 h4), map_zero]
  have h4 : finrank K (Der j (K ∙ outer s c e)) = finrank K (Pol (Fin 3) K j) := by
    rw [h1, ← LinearMap.range_domRestrict]
    refine LinearMap.finrank_range_of_inj ?_
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨g, hg⟩ h5
    refine Subtype.ext (outer_eq_zero hs hjl hj hl hg ?_)
    have h6 : con g (outer s c e) = 0 := LinearMap.mem_ker.1 h5
    rw [h6]
    exact zero_mem _
  have hf1 : FiniteDimensional K (Der j W) := Submodule.finiteDimensional_of_le h2
  have hf2 : FiniteDimensional K (Der j (K ∙ outer s c e)) := finite_of_le_form
    (der_le_form ((Submodule.span_singleton_le_iff_mem _ _).2 (outer_mem e)) hjl)
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq (Der j W) (Der j (K ∙ outer s c e))
  rw [h3, finrank_bot, add_zero, h4] at h5
  rw [← h5, Der, Submodule.map₂_sup_right]
  rfl

/-! ### The four functionals on the curve -/

/-- The numbering of the lines for each of the four functionals. -/
def num (c : ℕ) (v : Fin 4) (y : ℕ) : ℕ :=
  match v with
  | 0 => y
  | 1 => c - 1 - y
  | 2 => if y + 20 < c then y else if y + 10 < c then y + 10 else y - 10
  | 3 => if y + 10 < c then c - 11 - y else y

/-- The number of points on line `y` for the functional `v`. -/
def cnt (c : ℕ) (v : Fin 4) (y : ℕ) : ℕ := c - 2 - num c v y

/-- The first point on line `y` for the functional `v`. -/
def start (c : ℕ) (v : Fin 4) (y : ℕ) : ℕ :=
  match v with
  | 0 => 0
  | 1 => cnt c 0 y
  | 2 => cnt c 0 y + cnt c 1 y
  | 3 => cnt c 0 y + cnt c 1 y + cnt c 2 y

/-- The points for the functional `v`. -/
def block (c : ℕ) (v : Fin 4) : Finset (ℕ × ℕ) :=
  (Finset.range (4 * c) ×ˢ Finset.range c).filter fun p =>
    start c v p.2 ≤ p.1 ∧ p.1 < start c v p.2 + cnt c v p.2

theorem num_inj (hc : 30 ≤ c) (v : Fin 4) {y y' : ℕ} (hy : y < c) (hy' : y' < c)
    (h : num c v y = num c v y') : y = y' := by
  fin_cases v <;> simp only [num] at h
  · exact h
  · omega
  · split_ifs at h <;> omega
  · split_ifs at h <;> omega

theorem block_sparse (hc : 30 ≤ c) (v : Fin 4) : Sparse (block c v) (num c v) (c - 3) where
  inj p hp q hq h := by
    have h1 := Finset.mem_product.1 (Finset.mem_filter.1 hp).1
    have h2 := Finset.mem_product.1 (Finset.mem_filter.1 hq).1
    exact num_inj hc v (Finset.mem_range.1 h1.2) (Finset.mem_range.1 h2.2) h
  card_le p hp := by
    have h1 := (Finset.mem_filter.1 hp).2
    have h2 : ((block c v).filter fun q => q.2 = p.2).card ≤ (Finset.range (cnt c v p.2)).card := by
      refine Finset.card_le_card_of_injOn (fun q => q.1 - start c v p.2) (fun q hq => ?_)
        fun q hq q' hq' h => ?_
      · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hq
        have h5 := (Finset.mem_filter.1 h3).2
        rw [h4] at h5
        exact Finset.mem_coe.2 (Finset.mem_range.2 (by simp only; omega))
      · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hq
        have h5 := (Finset.mem_filter.1 h3).2
        obtain ⟨h3', h4'⟩ := Finset.mem_filter.1 hq'
        have h5' := (Finset.mem_filter.1 h3').2
        rw [h4] at h5
        rw [h4'] at h5'
        simp only at h
        exact Prod.ext (by omega) (h4.trans h4'.symm)
    rw [Finset.card_range] at h2
    have h3 : cnt c v p.2 = c - 2 - num c v p.2 := rfl
    omega

/-- The points that give independent functionals on the curve in degree `l`. -/
def near (c l : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range c).sigma fun y => Finset.range (l + 1 - y)).image fun p => (p.2, p.1)

theorem mem_near {l x y : ℕ} : (x, y) ∈ near c l ↔ y < c ∧ x + y < l + 1 := by
  simp only [near, Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨p, h, rfl, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨⟨y, x⟩, ⟨h1, by simp only; omega⟩, rfl, rfl⟩

theorem card_near (l : ℕ) : (near c l).card = phi c l := by
  rw [near, Finset.card_image_of_injective, Finset.card_sigma]
  · simp [phi]
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl

theorem near_sparse (l : ℕ) : Sparse (near c l) id l where
  inj _ _ _ _ h := h
  card_le p hp := by
    have h1 := mem_near.1 (show (p.1, p.2) ∈ near c l from hp)
    have h2 : ((near c l).filter fun q => q.2 = p.2).card ≤ (Finset.range (l + 1 - p.2)).card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun q hq => ?_) fun q hq q' hq' h => ?_
      · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hq
        have h5 := (mem_near.1 (show (q.1, q.2) ∈ near c l from h3)).2
        rw [h4] at h5
        exact Finset.mem_coe.2 (Finset.mem_range.2 (by omega))
      · exact Prod.ext h ((Finset.mem_filter.1 hq).2.trans (Finset.mem_filter.1 hq').2.symm)
    rw [Finset.card_range] at h2
    simp only [id]
    omega

/-- The four sets of points cover what is needed. -/
theorem near_subset (hc : 30 ≤ c) {l : ℕ} (hl : l ≤ 2 * c + 3) {p : ℕ × ℕ} (hp : p ∈ near c l) :
    ∃ v, p ∈ block c v := by
  obtain ⟨x, y⟩ := p
  obtain ⟨h1, h2⟩ := mem_near.1 hp
  have h3 : num c 2 y + num c 3 y + 11 ≤ c + y := by
    simp only [num]
    split_ifs <;> omega
  have h4 : cnt c 0 y + cnt c 1 y = c - 2 - y + (c - 2 - (c - 1 - y)) := rfl
  have h5 : cnt c 2 y = c - 2 - num c 2 y := rfl
  have h6 : cnt c 3 y = c - 2 - num c 3 y := rfl
  have key : ∀ v, start c v y ≤ x → x < start c v y + cnt c v y → (x, y) ∈ block c v :=
    fun v h7 h8 => Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_range.2 (by simp only; omega), Finset.mem_range.2 h1⟩, h7, h8⟩
  rcases Nat.lt_or_ge x (cnt c 0 y) with g | g
  · exact ⟨0, key 0 (Nat.zero_le _) (by simpa [start] using g)⟩
  · rcases Nat.lt_or_ge x (cnt c 0 y + cnt c 1 y) with g1 | g1
    · exact ⟨1, key 1 g g1⟩
    · rcases Nat.lt_or_ge x (cnt c 0 y + cnt c 1 y + cnt c 2 y) with g2 | g2
      · exact ⟨2, key 2 g1 g2⟩
      · exact ⟨3, key 3 g2 (by simp only [start]; omega)⟩

/-- The functional `v` on the curve. -/
noncomputable def inner (s : ℕ → K) (c e : ℕ) (v : Fin 4) : Fun (Fin 3) K :=
  ∑ p ∈ block c v, pt e (pnt s p)

theorem inner_mem (e : ℕ) (v : Fin 4) : inner s c e v ∈ onCurve s c e :=
  sum_mem fun _ hp => pt_mem_onCurve
    (Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2)

/-- The evaluations at the points of a block are contractions. -/
theorem pt_mem_der (hs : Function.Injective s) (hc : 30 ≤ c) {j l e : ℕ} (hjl : j + l = e)
    (hj : c - 3 ≤ j) {W : Submodule K (Fun (Fin 3) K)} {v : Fin 4} (hv : inner s c e v ∈ W)
    {p : ℕ × ℕ} (hp : p ∈ block c v) : pt l (pnt s p) ∈ Der j W := by
  classical
  obtain ⟨g, hg, hg'⟩ := ((block_sparse hc v).mono hj).exists_form hs
    fun q => if q = p then 1 else 0
  have h1 : con g (inner s c e v) = pt l (pnt s p) := by
    subst hjl
    rw [inner, map_sum, Finset.sum_eq_single_of_mem p hp]
    · rw [con_pt _ hg, hg' p hp, ite_eq_left rfl, one_smul]
    · intro q hq hqp
      rw [con_pt _ hg, hg' q hq, ite_eq_right hqp, zero_smul]
  rw [← h1]
  exact con_mem_der hg hv

/-- The space of all contractions has the expected dimension. -/
theorem finrank_der (hs : Function.Injective s) (hc : 30 ≤ c) {j l e : ℕ} (hjl : j + l = e)
    (hj : c - 3 ≤ j) (hl : l ≤ 2 * c + 3) (hcl : c ≤ l) {W : Submodule K (Fun (Fin 3) K)}
    (hW : W ≤ onCurve s c e) (hv : ∀ v, inner s c e v ∈ W) : finrank K (Der j W) = phi c l := by
  have h1 : Der j W ≤ onCurve s c l := der_le.2 fun g hg F hF => con_mem_onCurve hjl (hW hF) hg
  have hf : FiniteDimensional K (Der j W) := Submodule.finiteDimensional_of_le h1
  refine le_antisymm ((Submodule.finrank_mono h1).trans (finrank_onCurve_le hs hcl)) ?_
  rw [← card_near]
  refine (near_sparse l).finrank_span hs _ fun p hp => ?_
  obtain ⟨v, hv'⟩ := near_subset hc hl hp
  exact pt_mem_der hs hc hjl hj (hv v) hv'

/-- A subspace can be enlarged to any larger dimension inside a given space. -/
theorem exists_between {V : Type*} [AddCommGroup V] [Module K V] {A B : Submodule K V}
    [FiniteDimensional K B] (h : A ≤ B) {n : ℕ} (h1 : finrank K A ≤ n) (h2 : n ≤ finrank K B) :
    ∃ W, A ≤ W ∧ W ≤ B ∧ finrank K W = n := by
  induction n, h1 using Nat.le_induction with
  | base => exact ⟨A, le_rfl, h, rfl⟩
  | succ n _ ih =>
    obtain ⟨W, h3, h4, h5⟩ := ih (by omega)
    obtain ⟨x, hx, hxW⟩ : ∃ x ∈ B, x ∉ W := by
      by_contra hcon
      push Not at hcon
      have := Submodule.finiteDimensional_of_le h4
      have := Submodule.finrank_mono hcon
      omega
    have := Submodule.finiteDimensional_of_le h4
    exact ⟨W ⊔ K ∙ x, h3.trans le_sup_left,
      sup_le h4 ((Submodule.span_singleton_le_iff_mem _ _).2 hx),
      by rw [finrank_sup_singleton hxW, h5]⟩

/-- **Weiss's level algebras.** Over every infinite field and for every `t ≥ 5` there is a level
algebra in three variables with `h₁ = 3` and type `t` whose Hilbert function falls and later
rises. -/
theorem exists_level [Infinite K] {t : ℕ} (ht : 5 ≤ t) :
    ∃ (I : Ideal (MvPolynomial (Fin 3) K)) (e : ℕ), IsLevelAlgebra I e ∧ hilbertFunction I 1 = 3 ∧
      hilbertFunction I e = t ∧ ∃ a, hilbertFunction I (a + 1) < hilbertFunction I a ∧
        hilbertFunction I (a + 1) < hilbertFunction I (a + 3) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : ℕ → K, Function.Injective s :=
    ⟨Infinite.natEmbedding K, (Infinite.natEmbedding K).injective⟩
  obtain ⟨c, hc⟩ : ∃ c, c = t + 30 := ⟨_, rfl⟩
  set e := 3 * c with he
  have hA : Submodule.span K (Set.range (inner s c e)) ≤ onCurve s c e := by
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact inner_mem e v
  have h4 : finrank K (Submodule.span K (Set.range (inner s c e))) ≤ t - 1 := by
    have := finrank_range_le_card (R := K) (inner s c e)
    rw [Set.finrank, Fintype.card_fin] at this
    omega
  have hB : t - 1 ≤ finrank K (onCurve s c e) := by
    have h5 := (near_sparse (c := c) e).finrank_span hs (onCurve s c e) fun p hp =>
      pt_mem_onCurve (mem_near.1 (show (p.1, p.2) ∈ near c e from hp)).1
    rw [card_near] at h5
    have h6 : phi 1 e ≤ phi c e := phi_mono (by omega) e
    have h7 : phi 1 e = e + 1 := by simp [phi]
    omega
  obtain ⟨W, hAW, hW, hWt⟩ := exists_between hA h4 hB
  have hv : ∀ v, inner s c e v ∈ W := fun v => hAW (Submodule.subset_span ⟨v, rfl⟩)
  set T := W ⊔ K ∙ outer s c e with hT
  have hTe : T ≤ Form (Fin 3) K e := sup_le (hW.trans (onCurve_le e))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (outer_mem e))
  have hTo : outer s c e ∈ T := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hT0 : T ≠ ⊥ := by
    intro h0
    rw [h0, Submodule.mem_bot] at hTo
    have := outer_eq_zero hs (zero_add e) (Nat.zero_le c) (by omega) (isHomogeneous_one _ _)
      (by rw [hTo, map_zero]; exact zero_mem _)
    exact one_ne_zero this
  have hh : ∀ j l, j + l = e → hilbertFunction (ann T) l = finrank K (Der j T) := by
    intro j l hjl
    have h5 := hilbertFunction_add (ann T) l
    have h6 := finrank_der_add_ann hTe hjl
    omega
  have hP := two_mul_finrank_pol (K := K)
  have hmid : ∀ i ≤ 3, 2 * hilbertFunction (ann T) (2 * c + i) + c * c =
      c * (2 * (2 * c + i) + 3) + (c - i + 1) * (c - i + 2) := by
    intro i hi
    have h5 : c - i + (2 * c + i) = e := by omega
    rw [hh _ _ h5, hT, finrank_der_sup hs h5 (by omega) (by omega) hW,
      finrank_der hs (by omega) h5 (by omega) (by omega) (by omega) hW hv, mul_add, hP]
    have := two_mul_phi (d := c) (n := 2 * c + i) (by omega)
    omega
  refine ⟨ann T, e, ann_isLevelAlgebra hTe hT0, ?_, ?_, 2 * c, ?_⟩
  · have h5 : (e - 1) + 1 = e := by omega
    have h6 := finrank_der_add_ann hTe h5
    have he2 : 2 * c ≤ e - 1 := by omega
    have h7 : Pol (Fin 3) K 1 ⊓ (ann T).restrictScalars K = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro g ⟨hg, hg'⟩
      exact outer_eq_zero hs (show 1 + (e - 1) = e by omega) (by omega) he2 hg
        (by rw [show con g (outer s c e) = 0 from hg' _ hTo]; exact zero_mem _)
    rw [h7, finrank_bot] at h6
    have := hP 1
    rw [hh _ _ h5]
    omega
  · rw [hh 0 e (zero_add e), hT, finrank_der_sup hs (zero_add e) (Nat.zero_le _) (by omega) hW,
      der_zero, hWt]
    have := hP 0
    omega
  · have h0 := hmid 0 (by omega)
    have h1 := hmid 1 (by omega)
    have h3 := hmid 3 (by omega)
    obtain ⟨b, rfl⟩ : ∃ b, c = b + 3 := ⟨c - 3, by omega⟩
    rw [show b + 3 - 0 = b + 3 by omega, add_zero] at h0
    rw [show b + 3 - 1 = b + 2 by omega] at h1
    rw [show b + 3 - 3 = b by omega] at h3
    constructor <;> nlinarith

end PureOTypeFive
