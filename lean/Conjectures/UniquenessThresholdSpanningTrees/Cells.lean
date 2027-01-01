import Conjectures.UniquenessThresholdSpanningTrees.Lam
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

/-!
# The complex of polygons

The vertices of the complex `X` are the elements `ve x`, `x ∈ Λ`. An element `x` stands for the edge
`x ⟨η⟩` of `X` together with the polygon `x ⟨ω⟩` at this edge. The edge joins `ve x` and `ve (x ω)`,
and its bridges are `{x η^i, x η^i ω}`. The elements beyond the edge of `1`, in the two parts that do
not belong to the polygon `⟨ω⟩`, form the set `Bs`, and `BV` is the set of the vertices of these two
parts.

The last section describes the sequence of edges at a fixed vertex that is used in the proof of
Lemma 5.
-/

open MinimalSpanningForests (FP ltr idx len idx_one idx_cons len_cons idx_ltr fp_induction fp_cases
  idx_eq_none ltr_eq_one idx_mul_ltr relabel_idx_len)

open scoped Pointwise

namespace UniquenessThresholdSpanningTrees

/-- The part of a vertex at the edge `⟨η⟩` is well defined, except for the two endpoints. -/
lemma ve_of_qq_ne {x y : L} (h : ve x = ve y) (hq : qq x ≠ qq y) : ve x = ve 1 ∨ ve x = ve (om 1) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨c, rfl⟩ := ve_eq.1 h
  apply hq
  clear hq h
  induction c using c_induction with
  | h1 => rw [map_one, mul_one]
  | h2 c t u ih =>
    rw [ih, map_mul, ← mul_assoc]
    have h1 : ve (x * jL c) = ve x := ve_mul_jL _ _
    cases t
    · rw [jL_false, ← mul_assoc, ← mul_assoc, qq_mul_om, qq_mul_et, qq_mul_om]
      intro v hv
      apply hcon.2
      rw [← h1, show x * jL c = et v * om 1 by rw [← hv, om_neg]; group, ← one_mul (et v),
        ve_mul_et_om, one_mul]
    · rw [jL_true, qq_mul_et]
      intro v hv
      apply hcon.1
      rw [← h1, hv, ← one_mul (et v), ve_mul_et]

lemma ix_of_ve {x y : L} (h : ve x = ve y) : ix x = ix y := by
  obtain ⟨c, rfl⟩ := ve_eq.1 h; simp

lemma ve_om_ne {s : ZMod nn} (h1 : s ≠ 1) : ve (om s) ≠ ve (om 1) := fun h ↦ h1 (ix_of_ve h)

lemma ve_om_ne_one {s : ZMod nn} (h1 : s ≠ 0) : ve (om s) ≠ ve 1 := fun h ↦ h1 (ix_of_ve h)

/-- The homomorphism that kills the letters with index outside `S`. -/
private noncomputable def kill (S : Set (ZMod nn)) : FP (ZMod nn) Z3 →* FP (ZMod nn) Z3 := by
  classical
  exact Monoid.CoprodI.lift fun i ↦ if i ∈ S then ltr i else 1

private lemma kill_mem {S : Set (ZMod nn)} {i : ZMod nn} (h : i ∈ S) (u : Z3) :
    kill S (ltr i u) = ltr i u := by
  classical
  refine (Monoid.CoprodI.lift_of _ _).trans ?_
  rw [ite_eq_left h]

private lemma kill_notMem {S : Set (ZMod nn)} {i : ZMod nn} (h : i ∉ S) (u : Z3) :
    kill S (ltr i u) = 1 := by
  classical
  refine (Monoid.CoprodI.lift_of _ _).trans ?_
  rw [ite_eq_right h]; rfl

/-- Two edges with the same endpoints are equal. -/
lemma eq_mul_et {x y : L} (h1 : ve x = ve y) (h2 : ve (x * om 1) = ve (y * om 1)) :
    ∃ u, y = x * et u := by
  obtain ⟨c, rfl⟩ := ve_eq.1 h1
  obtain ⟨d, hd⟩ := ve_eq.1 h2
  have h3 : jL c * om 1 = om 1 * jL d := by
    rw [mul_assoc, mul_assoc] at hd; exact mul_left_cancel hd
  have h4 : emb c = rot (Multiplicative.ofAdd 1) (emb d) := by
    have := congrArg SemidirectProduct.left h3
    rw [mul_om_left, SemidirectProduct.mul_left, om_left, one_mul] at this
    exact this
  have h5 : kill {0, -1} (emb c) = emb c := by
    clear h3 h4 hd h1 h2
    induction c using c_induction with
    | h1 => rw [map_one, map_one]
    | h2 c t u ih =>
      rw [map_mul, map_mul, ih, emb_ltr, kill_mem]
      cases t <;> simp [pos]
  have h6 : kill {0, 1} (emb c) = emb c := by
    rw [h4]
    clear h3 h4 h5 hd h1 h2
    induction d using c_induction with
    | h1 => rw [map_one emb, map_one, map_one]
    | h2 c t u ih =>
      rw [map_mul, map_mul, map_mul, ih, emb_ltr, rot_ltr, kill_mem]
      cases t
      · left; decide
      · right; decide
  have h7 : ∀ w, ∃ u, kill {0, 1} (kill {0, -1} w) = ltr 0 u := by
    intro w
    induction w using c_induction with
    | h1 => exact ⟨1, by rw [map_one, map_one, map_one]⟩
    | h2 c t u ih =>
      obtain ⟨v, hv⟩ := ih
      rw [map_mul, map_mul, hv]
      by_cases ht : t ∈ ({0, -1} : Set (ZMod nn))
      · rw [kill_mem ht]
        rcases ht with rfl | rfl
        · exact ⟨v * u, by rw [kill_mem (by simp), map_mul]⟩
        · exact ⟨v, by rw [kill_notMem (by
            rintro (h | h) <;> exact absurd h (by decide)), mul_one]⟩
      · exact ⟨v, by rw [kill_notMem ht, map_one, mul_one]⟩
  obtain ⟨u, hu⟩ := h7 (emb c)
  rw [h5, h6] at hu
  exact ⟨u, by rw [mul_right_inj]; exact lam_ext hu rfl⟩

lemma ve_flip_ne {x y : L} (h1 : ve x = ve (y * om 1)) (h2 : ve (x * om 1) = ve y) : False := by
  have a := ix_of_ve h1
  have b := ix_of_ve h2
  rw [ix_mul, ix_om] at a b
  rw [a, add_assoc] at b
  exact absurd (add_eq_left.1 b) (by decide)

lemma ve_ne_om (x : L) : ve x ≠ ve (x * om 1) := fun h ↦ by
  have := ix_of_ve h
  rw [ix_mul, ix_om] at this
  exact absurd (left_eq_add.1 this) (by decide)

/-! ## Beyond an edge -/

lemma len_et_left (v : Z3) : len (et v).left ≤ 1 := len_ltr_le _ _

/-- If an edge lies in a part that is not `1`, then the translate of its base point by a nontrivial
rotation lies in the part `1`. -/
lemma qq_om_mul {y : L} {s : ZMod nn} (hs : s ≠ 0) (hy : qq y ≠ 1) : qq (om s * y) = 1 := by
  have h1 : (om s * y).left = rot (Multiplicative.ofAdd s) y.left := by
    rw [SemidirectProduct.mul_left, om_left, one_mul]; rfl
  have h2 := (relabel_idx_len (M := Z3) (add_right_injective s) y.left).1
  rw [idx_of_pt hy] at h2
  refine pt_of_idx ?_
  rw [h1]
  change idx _ = some (s + 0) at h2
  rw [add_zero] at h2
  have h3 : idx (rot (Multiplicative.ofAdd s) y.left) = some s := h2
  rw [h3]; exact fun h ↦ hs (Option.some.inj h)

/-- The edge of `z` is not the edge of `1`, and the edge of `1` lies in the part `1` at the edge of
`z`. -/
structure Off (z : L) : Prop where
  inv : qq z⁻¹ = 1
  ne : ∀ v, z ≠ et v

lemma Off.mul_ne {z : L} (h : Off z) {μ : L} (hμ : qq μ ≠ 1) (v : Z3) : z * μ ≠ et v := by
  intro e
  have h1 : μ = z⁻¹ * et v := by rw [← e, inv_mul_cancel_left]
  rw [h1, qq_mul_et, h.inv] at hμ
  · exact hμ rfl
  · intro w hw; exact h.ne w⁻¹ (by rw [map_inv, ← hw, inv_inv])

/-- What lies beyond the edge of `z` lies in the same part at the edge of `1`. -/
lemma Off.qq_mul {z : L} (h : Off z) {μ : L} (hμ : qq μ ≠ 1) : qq (z * μ) = qq z := by
  induction μ using lam_induction with
  | h1 => exact (hμ qq_one).elim
  | h2 μ j ih => rw [qq_mul_om] at hμ; rw [← mul_assoc, qq_mul_om, ih hμ]
  | h3 μ u ih =>
    rw [← mul_assoc]
    by_cases h1 : qq μ = 1
    · have : ∃ v, μ = et v := by by_contra hcon; push Not at hcon; exact hμ (by rw [qq_mul_et hcon, h1])
      obtain ⟨v, rfl⟩ := this
      rw [qq_et] at h1
      rw [h1, map_one, mul_one, qq_mul_et h.ne]
    · rw [qq_mul_et (h.mul_ne h1), ih h1]

/-- The elements whose bridges may be used beyond the edge of `1`. -/
def Bs : Set L := {x | qq x ≠ 1 ∧ ∀ v, x ≠ et v}

lemma Off.mul_mem {z : L} (h : Off z) (hz : qq z ≠ 1) {μ : L} (hμ : μ ∈ Bs) : z * μ ∈ Bs :=
  ⟨by rw [h.qq_mul hμ.1]; exact hz, h.mul_ne hμ.1⟩

/-- The vertices of the two parts beyond the edge of `1`, with the endpoints of the edge. -/
def BV : Set Ver := {v | v = ve 1 ∨ v = ve (om 1) ∨ ∃ x, qq x ≠ 1 ∧ ve x = v}

/-- The vertices of the part `i`, without the endpoints of the edge. -/
def FV (i : Z3) : Set Ver := {v | v ≠ ve 1 ∧ v ≠ ve (om 1) ∧ ∃ x, qq x = i ∧ ve x = v}

lemma FV_disjoint {i j : Z3} (h : i ≠ j) : Disjoint (FV i) (FV j) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨h1, h2, x, hx, rfl⟩ ⟨-, -, y, hy, hxy⟩
  exact (ve_of_qq_ne hxy.symm (by rwa [hx, hy])).elim h1 h2

lemma ve_mem_BV {x : L} (h : qq x ≠ 1) : ve x ∈ BV := Or.inr (Or.inr ⟨x, h, rfl⟩)

lemma ve_notMem_BV {x : L} (h : qq x = 1) (h1 : ve x ≠ ve 1) (h2 : ve x ≠ ve (om 1)) :
    ve x ∉ BV := by
  rintro (h3 | h3 | ⟨y, hy, h3⟩)
  · exact h1 h3
  · exact h2 h3
  · exact (ve_of_qq_ne h3.symm (by rw [h]; exact hy.symm)).elim h1 h2

lemma om_notMem_BV {s : ZMod nn} (h0 : s ≠ 0) (h1 : s ≠ 1) : ve (om s) ∉ BV :=
  ve_notMem_BV (qq_om s) (ve_om_ne_one h0) (ve_om_ne h1)

lemma mem_smul_BV {z x : L} : ve x ∈ z • BV ↔ ve (z⁻¹ * x) ∈ BV := by
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_ve]

/-- The vertices beyond the edge of `z` lie in the part of `z`. -/
lemma Off.smul_subset {z : L} (h : Off z) (h1 : ve 1 ∉ z • BV) (h2 : ve (om 1) ∉ z • BV) :
    z • BV ⊆ FV (qq z) := by
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨fun e ↦ h1 (e ▸ Set.smul_mem_smul_set hv), fun e ↦ h2 (e ▸ Set.smul_mem_smul_set hv), ?_⟩
  rcases hv with rfl | rfl | ⟨x, hx, rfl⟩
  · exact ⟨z, rfl, by change ve z = z • ve 1; rw [smul_ve, mul_one]⟩
  · exact ⟨z * om 1, qq_mul_om _ _, rfl⟩
  · exact ⟨z * x, h.qq_mul hx, rfl⟩

/-! ## The edges at a fixed vertex -/

/-- The direction `+1` or `-1`. -/
def sg (d : Bool) : ZMod nn := cond d 1 (-1)

/-- The direction after `k` steps. -/
def dl (d : Bool) : ℕ → Bool
  | 0 => d
  | k + 1 => !dl d k

/-- The edge after `k` steps. -/
noncomputable def pv (u : L) (d : Bool) : ℕ → L
  | 0 => u
  | k + 1 => pv u d k * om (sg (dl d k)) * et gn

/-- The exponent of `ω` that leads from the base point to the endpoint in the fixed vertex. -/
def oe (d : Bool) : ZMod nn := cond d 1 0

/-- The exponent of `ω` that leads from the base point to the other endpoint. -/
def ie (d : Bool) : ZMod nn := cond d 0 1

/-- The fixed vertex. -/
lemma ve_outer (u : L) (d : Bool) (k : ℕ) :
    ve (pv u d k * om (oe (dl d k))) = ve (u * om (oe d)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, pv, dl]
    cases dl d k
    · change ve (pv u d k * om (-1) * et gn * om 1) = ve (pv u d k * om 0)
      rw [ve_mul_et_om, om_neg, inv_mul_cancel_right, om_zero, mul_one]
    · change ve (pv u d k * om 1 * et gn * om 0) = ve (pv u d k * om 1)
      rw [om_zero, mul_one, ve_mul_et]

lemma sg_ne_zero (d : Bool) : sg d ≠ 0 := by cases d <;> decide

lemma qq_pv_inv_mul (u : L) (d : Bool) (m k : ℕ) :
    qq ((pv u d (m + k + 1))⁻¹ * pv u d m) = gn⁻¹ := by
  induction k with
  | zero =>
    have : (pv u d (m + 0 + 1))⁻¹ * pv u d m = et gn⁻¹ * om (-sg (dl d m)) := by
      rw [add_zero, pv, map_inv, om_neg]; group
    rw [this, qq_mul_om, qq_et]
  | succ k ih =>
    have : (pv u d (m + (k + 1) + 1))⁻¹ * pv u d m = et gn⁻¹ * (om (-sg (dl d (m + k + 1))) *
        ((pv u d (m + k + 1))⁻¹ * pv u d m)) := by
      rw [show m + (k + 1) + 1 = m + k + 1 + 1 by ring, pv, map_inv, om_neg]; group
    rw [this, qq_et_mul, qq_om_mul (neg_ne_zero.2 (sg_ne_zero _)) (by rw [ih]; decide), mul_one]

/-- The two bridges of an edge that are used in the estimates. -/
def tw (c : Bool) : Z3 := cond c gn 1

section Edge

variable {i : Z3} (hi : i ≠ 1) (d : Bool)

include hi

lemma pv_inv (k : ℕ) : qq (pv (et i) d k)⁻¹ ≠ 1 := by
  induction k with
  | zero => rw [pv, ← map_inv, qq_et]; exact inv_ne_one.2 hi
  | succ k ih =>
    have : (pv (et i) d (k + 1))⁻¹ = et gn⁻¹ * (om (-sg (dl d k)) * (pv (et i) d k)⁻¹) := by
      rw [pv, map_inv, om_neg]; group
    rw [this, qq_et_mul, qq_om_mul (neg_ne_zero.2 (sg_ne_zero _)) ih]; decide

lemma pv_last (k : ℕ) : len (pv (et i) d k).left = k + 1 ∧
    idx (pv (et i) d k).left⁻¹ = some (ix (pv (et i) d k)) := by
  induction k with
  | zero =>
    refine ⟨len_ltr hi, ?_⟩
    change idx (ltr 0 i)⁻¹ = some 0
    rw [← map_inv, idx_ltr (inv_ne_one.2 hi)]
  | succ k ih =>
    have h7 : idx (pv (et i) d k * om (sg (dl d k))).left⁻¹ ≠
        some (ix (pv (et i) d k * om (sg (dl d k)))) := by
      rw [mul_om_left, ih.2, ix_mul, ix_om]
      intro e
      exact sg_ne_zero _ (left_eq_add.1 (Option.some.inj e))
    rw [pv, mul_et_left, len_mul_ltr gn_ne_one h7, mul_om_left, ih.1, mul_inv_rev, ← map_inv,
      idx_cons (inv_ne_one.2 gn_ne_one) (by rwa [mul_om_left] at h7)]
    exact ⟨rfl, by simp⟩

lemma len_pv_tw (k : ℕ) (c : Bool) : len (pv (et i) d (k + 1) * et (tw c)).left = k + 2 := by
  have h7 : idx (pv (et i) d k * om (sg (dl d k))).left⁻¹ ≠
      some (ix (pv (et i) d k * om (sg (dl d k)))) := by
    rw [mul_om_left, (pv_last hi d k).2, ix_mul, ix_om]
    intro e
    exact sg_ne_zero _ (left_eq_add.1 (Option.some.inj e))
  have h8 : gn * tw c ≠ 1 := by revert c; decide
  rw [pv, mul_assoc, ← map_mul, mul_et_left, len_mul_ltr h8 h7, mul_om_left, (pv_last hi d k).1]

lemma pv_om_ne (k : ℕ) {s : ZMod nn} (h : k ≠ 0 ∨ s ≠ 0) (v : Z3) :
    pv (et i) d k * om s ≠ et v := by
  intro e
  have h1 := (pv_last hi d k).1
  have h2 := len_et_left v
  rw [← e, mul_om_left] at h2
  have hk : k = 0 := by omega
  subst hk
  have h3 := congrArg ix e
  rw [pv, ix_mul, ix_et, ix_et, ix_om, zero_add] at h3
  exact h.elim (fun h ↦ h rfl) fun h ↦ h h3

lemma qq_pv (k : ℕ) : qq (pv (et i) d k) = i := by
  induction k with
  | zero => exact qq_et i
  | succ k ih => rw [pv, qq_mul_et (pv_om_ne hi d k (Or.inr (sg_ne_zero _))), qq_mul_om, ih]

lemma off_pv (k : ℕ) {j : ZMod nn} (hj : j ≠ 0) : Off (pv (et i) d k * om j) :=
  ⟨by rw [mul_inv_rev, ← om_neg, qq_om_mul (neg_ne_zero.2 hj) (pv_inv hi d k)],
    pv_om_ne hi d k (Or.inr hj)⟩

lemma pv_mem_Bs (k : ℕ) (v : Z3) : pv (et i) d (k + 1) * et v ∈ Bs := by
  have h : ∀ w, pv (et i) d (k + 1) ≠ et w := fun w ↦ by
    have := pv_om_ne hi d (k + 1) (s := 0) (Or.inl (Nat.succ_ne_zero k)) w
    rwa [om_zero, mul_one] at this
  refine ⟨by rw [qq_mul_et h, qq_pv hi]; exact hi, fun w e ↦ h (w * v⁻¹) ?_⟩
  rw [map_mul, ← e, map_inv, mul_inv_cancel_right]

omit hi in
/-- The fixed vertex does not lie beyond the other sides. -/
lemma outer_notMem (k : ℕ) {j : ZMod nn} (h0 : j ≠ 0) (h1 : j ≠ sg (dl d k)) :
    ve (et i * om (oe d)) ∉ (pv (et i) d k * om j) • BV := by
  rw [← ve_outer, mem_smul_BV]
  have : (pv (et i) d k * om j)⁻¹ * (pv (et i) d k * om (oe (dl d k))) =
      om (oe (dl d k) - j) := by
    rw [sub_eq_neg_add, om_add, om_neg]; group
  rw [this]
  cases h : dl d k <;> rw [h] at h1 <;> simp only [oe, sg, Bool.cond_true, Bool.cond_false] at h1 ⊢
  · refine om_notMem_BV (by rwa [zero_sub, neg_ne_zero]) fun e ↦ h1 ?_
    rw [← e]; ring
  · refine om_notMem_BV (sub_ne_zero.2 h1.symm) fun e ↦ h0 ?_
    have : j = 1 - (1 - j) := by ring
    rw [this, e, sub_self]

omit hi in
/-- The other endpoint of the edge number `m`. -/
lemma inner_ne_outer (m : ℕ) :
    ve (pv (et i) d m * om (ie (dl d m))) ≠ ve (et i * om (oe d)) := by
  rw [← ve_outer]
  cases dl d m
  · have := ve_ne_om (pv (et i) d m * om 0)
    rw [om_zero, mul_one] at this
    change ve (_ * om 1) ≠ ve (_ * om 0)
    rw [om_zero, mul_one]; exact this.symm
  · have := ve_ne_om (pv (et i) d m)
    change ve (_ * om 0) ≠ ve (_ * om 1)
    rw [om_zero, mul_one]; exact this

lemma inner_injective {m k : ℕ} (hmk : m < k) :
    ve (pv (et i) d m * om (ie (dl d m))) ≠ ve (pv (et i) d k * om (ie (dl d k))) := by
  intro h
  have h1 := (ve_outer (et i) d m).trans (ve_outer (et i) d k).symm
  have hlen : ∀ u, pv (et i) d k ≠ pv (et i) d m * et u := by
    intro u e
    have h2 := (pv_last hi d k).1
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    cases m with
    | zero =>
      have := len_et_left (i * u)
      rw [e, pv, ← map_mul] at h2
      omega
    | succ m =>
      have h7 : idx (pv (et i) d m * om (sg (dl d m))).left⁻¹ ≠
          some (ix (pv (et i) d m * om (sg (dl d m)))) := by
        rw [mul_om_left, (pv_last hi d m).2, ix_mul, ix_om]
        intro e
        exact sg_ne_zero _ (left_eq_add.1 (Option.some.inj e))
      rw [e, pv, mul_assoc, ← map_mul, mul_et_left] at h2
      have h8 := len_mul_le (pv (et i) d m * om (sg (dl d m))).left
        (ltr (ix (pv (et i) d m * om (sg (dl d m)))) (gn * u))
      have h9 := len_ltr_le (ix (pv (et i) d m * om (sg (dl d m)))) (gn * u)
      rw [mul_om_left, (pv_last hi d m).1] at h8
      rw [mul_om_left] at h2
      omega
  cases h3 : dl d m <;> cases h4 : dl d k <;> rw [h3, h4] at h h1 <;>
    simp only [ie, oe, Bool.cond_true, Bool.cond_false, om_zero, mul_one] at h h1
  · obtain ⟨u, hu⟩ := eq_mul_et h1 h; exact hlen u hu
  · exact ve_flip_ne h1 h
  · exact ve_flip_ne h h1
  · obtain ⟨u, hu⟩ := eq_mul_et h h1; exact hlen u hu

lemma inner_injective' {m k : ℕ}
    (h : ve (pv (et i) d m * om (ie (dl d m))) = ve (pv (et i) d k * om (ie (dl d k)))) : m = k := by
  rcases lt_trichotomy m k with h1 | h1 | h1
  · exact (inner_injective hi d h1 h).elim
  · exact h1
  · exact (inner_injective hi d h1 h.symm).elim

/-- The other endpoints of the earlier edges do not lie beyond the other sides. -/
lemma inner_notMem {m k : ℕ} (hmk : m < k) {j : ZMod nn} (hj : j ≠ 0) :
    ve (pv (et i) d m * om (ie (dl d m))) ∉ (pv (et i) d k * om j) • BV := by
  intro h
  have hq : qq ((pv (et i) d k)⁻¹ * (pv (et i) d m * om (ie (dl d m)))) ≠ 1 := by
    obtain ⟨n, rfl⟩ : ∃ n, k = m + n + 1 := ⟨k - m - 1, by omega⟩
    rw [← mul_assoc, qq_mul_om, qq_pv_inv_mul]; decide
  have key : ∀ μ : L, (qq (om j * μ) = 1) →
      ve (pv (et i) d m * om (ie (dl d m))) ≠ ve (pv (et i) d k * om j * μ) := by
    intro μ hμ e
    have e' : ve ((pv (et i) d k)⁻¹ * (pv (et i) d m * om (ie (dl d m)))) = ve (om j * μ) := by
      rw [← ve_mul_left (g := pv (et i) d k), mul_inv_cancel_left, e, mul_assoc]
    have h1 : ve (pv (et i) d m * om (ie (dl d m))) = ve (pv (et i) d k * om 0) ∨
        ve (pv (et i) d m * om (ie (dl d m))) = ve (pv (et i) d k * om 1) := by
      refine (ve_of_qq_ne e' (by rw [hμ]; exact hq)).imp ?_ ?_ <;> intro h2 <;>
        rw [← ve_mul_left (g := pv (et i) d k), mul_inv_cancel_left] at h2 <;>
        simpa using h2
    have h3 := inner_ne_outer (i := i) d m
    have h4 := inner_injective hi d hmk
    rw [← ve_outer (et i) d k] at h3
    cases h5 : dl d k <;> rw [h5] at h3 h4
    · exact h1.elim h3 h4
    · exact h1.elim h4 h3
  obtain ⟨v, hv, hv'⟩ := h
  rcases hv with rfl | rfl | ⟨x, hx, rfl⟩
  · exact key 1 (by rw [mul_one, qq_om]) (by rw [mul_one]; rw [← hv']; change _ • ve 1 = _; rw [smul_ve, mul_one])
  · exact key (om 1) (by rw [← om_add, qq_om]) (hv'.symm.trans (smul_ve _ _))
  · exact key x (qq_om_mul hj hx) (hv'.symm.trans (smul_ve _ _))

omit hi in
lemma endpoints (d : Bool) {P : Ver → Prop} (h1 : P (ve (et i * om (oe d))))
    (h2 : P (ve (et i * om (ie d)))) : P (ve 1) ∧ P (ve (om 1)) := by
  have a : ve (et i) = ve 1 := by have := ve_mul_et 1 i; rwa [one_mul] at this
  have b : ve (et i * om 1) = ve (om 1) := by have := ve_mul_et_om 1 i; rwa [one_mul, one_mul] at this
  cases d <;> simp only [oe, ie, Bool.cond_true, Bool.cond_false, om_zero, mul_one, a, b] at h1 h2
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h1⟩

/-- The region beyond a side that is reached after at least one step. -/
lemma region_subset (k : ℕ) {j : ZMod nn} (h0 : j ≠ 0) (h1 : j ≠ sg (dl d (k + 1))) :
    (pv (et i) d (k + 1) * om j) • BV ⊆ FV i := by
  have h := endpoints d (P := fun v ↦ v ∉ (pv (et i) d (k + 1) * om j) • BV)
    (outer_notMem d (k + 1) h0 h1) (inner_notMem hi d (Nat.succ_pos k) h0)
  have := (off_pv hi d (k + 1) h0).smul_subset h.1 h.2
  rwa [qq_mul_om, qq_pv hi] at this

/-- The region beyond a side of the first polygon that does not contain the two endpoints. -/
lemma region_subset_zero {j : ZMod nn} (h0 : j ≠ 0) (h1 : j ≠ 1) (h2 : j ≠ -1) :
    (et i * om j) • BV ⊆ FV i := by
  have h := endpoints true (P := fun v ↦ v ∉ (et i * om j) • BV)
    (outer_notMem true 0 h0 h1) (outer_notMem false 0 h0 h2)
  have := (off_pv hi true 0 h0).smul_subset h.1 h.2
  rwa [qq_mul_om, qq_pv hi] at this

lemma inner_mem_FV (m : ℕ) : ve (pv (et i) d (m + 1) * om (ie (dl d (m + 1)))) ∈ FV i := by
  have h := endpoints d (P := fun v ↦ ve (pv (et i) d (m + 1) * om (ie (dl d (m + 1)))) ≠ v)
    (inner_ne_outer d (m + 1)) (inner_injective hi d (Nat.succ_pos m)).symm
  exact ⟨h.1, h.2, _, by rw [qq_mul_om, qq_pv hi], rfl⟩

/-- The endpoints in the fixed vertex of the bridges that are used are different. -/
lemma outer_injective : Function.Injective fun q : ℕ × Bool ↦
    pv (et i) d (q.1 + 1) * et (tw q.2) * om (oe (dl d (q.1 + 1))) := by
  rintro ⟨m, c⟩ ⟨m', c'⟩ h
  have h1 := congrArg (fun x : L ↦ len x.left) h
  dsimp only at h1
  rw [mul_om_left, mul_om_left, len_pv_tw hi, len_pv_tw hi] at h1
  obtain rfl : m = m' := by omega
  have h2 := et_inj.1 (mul_left_cancel (mul_right_cancel h))
  have : ∀ c c', tw c = tw c' → c = c' := by decide
  rw [show c = c' from this _ _ h2]

end Edge

end UniquenessThresholdSpanningTrees
