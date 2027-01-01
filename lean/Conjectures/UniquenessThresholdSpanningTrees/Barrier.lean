import Conjectures.UniquenessThresholdSpanningTrees.Cells
import Conjectures.UniquenessThresholdSpanningTrees.Clusters
import Conjectures.MinimalSpanningForests.Weights

/-!
# Barriers

`Is R p z` is the event `I*(b, D)` of Section 5 of the written proof, for the edge `b` and the polygon
`D` of the sheet `Λ` that belong to `z`, and `aa R p` is its probability `a(p)`. The theorem
`Is_subset_JJ` is the deterministic part of the proof of Lemma 5.
-/

open MeasureTheory Set
open scoped ENNReal Pointwise
open WiredMinimalSpanningForestEnds (Labels law openGraph)
open MinimalSpanningForests (shift law_shift law_closed measurableSet_closed dependsOn_mono)

namespace UniquenessThresholdSpanningTrees

variable {R : ℕ}

/-- The bridges that may be used beyond the edge of `z`: all bridges of other sheets, and the bridges
of the sheet `Λ` beyond the edge. -/
def br (z : L) : Set G := {x | x ∈ Sh → z⁻¹ * ret x ∈ Bs}

lemma gL_mem_br {z x : L} : gL x ∈ br z ↔ z⁻¹ * x ∈ Bs := by
  change (_ → _) ↔ _
  rw [ret_gL]; exact ⟨fun h ↦ h (gL_mem x), fun h _ ↦ h⟩

/-- The event that the large clusters of the two faces of an edge are not joined beyond it. -/
def Is (R : ℕ) (p : ℝ) (z : L) : Set (Om R) := {ω | sep (br z) ω p (gL z) (gL (z * om 1))}

/-- The probability `a(p)`. -/
noncomputable def aa (R : ℕ) (p : ℝ) : ℝ≥0∞ := law (Gr R) (Is R p 1)

lemma mem_Sh_mul {z : L} {x : G} : gL z * x ∈ Sh ↔ x ∈ Sh := Subgroup.mul_mem_cancel_left _ (gL_mem z)

lemma br_shift (z y : L) (x : G) : x ∈ br y ↔ gL z * x ∈ br (z * y) := by
  change (_ → _) ↔ (_ → _)
  rw [mem_Sh_mul, map_mul, ret_gL, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

lemma law_Is (p : ℝ) (z : L) : law (Gr R) (Is R p z) = aa R p := by
  rw [aa, ← law_shift (tr R (gL z)) (Is R p 1)]
  congr 1
  ext ω
  have := sep_shift (gL z) (br_shift z 1) ω p (gL 1) (gL (1 * om 1))
  rw [← map_mul, ← map_mul, mul_one, one_mul] at this
  exact this.symm.trans (by change _ ↔ sep _ _ _ _ (gL (1 * om 1)); rw [one_mul])

lemma measurableSet_Is (p : ℝ) (z : L) : MeasurableSet (Is R p z) := measurableSet_sep _ p _ _

/-- The union of the bushes of the vertices beyond the edge of `z`. -/
def Reg (z : L) : Set G := {g | lab g ∈ z • BV}

lemma closed_Reg (z : L) : Closed (br z) (Reg z) := by
  refine ⟨fun x a (hx : lab x ∈ z • BV) ↦ by change lab _ ∈ z • BV; rwa [lab_mul_gA], fun x hx ↦ ?_⟩
  change lab _ ∈ z • BV ↔ lab _ ∈ z • BV
  by_cases h : x ∈ Sh
  · have h1 := hx h
    rw [← mem_Sh.1 h, wG, ← map_mul, lab_gL, lab_gL, mem_smul_BV, mem_smul_BV, ← mul_assoc]
    exact iff_of_true (ve_mem_BV h1.1) (ve_mem_BV (by rw [qq_mul_om]; exact h1.1))
  · rw [wG, lab_mul_gL h]

lemma gL_mem_Reg {z : L} : gL z ∈ Reg z := by
  change lab _ ∈ z • BV; rw [lab_gL, mem_smul_BV, inv_mul_cancel]; exact Or.inl rfl

lemma gL_om_mem_Reg {z : L} : gL (z * om 1) ∈ Reg z := by
  change lab _ ∈ z • BV; rw [lab_gL, mem_smul_BV, inv_mul_cancel_left]; exact Or.inr (Or.inl rfl)

/-- The edges between vertices of the bushes of the vertices in `U`. -/
def eL (R : ℕ) (U : Set Ver) : Set (Gr R).edgeSet := eIn R {g | lab g ∈ U}

lemma eL_disjoint {U U' : Set Ver} (h : Disjoint U U') : Disjoint (eL R U) (eL R U') :=
  disjoint_left.2 fun e he he' ↦ by
    obtain ⟨v, hv⟩ := exists_mem e
    exact disjoint_left.1 h (he v hv) (he' v hv)

lemma Is_dependsOn (p : ℝ) (z : L) : DependsOn (· ∈ Is R p z) (eL R (z • BV)) :=
  sep_dependsOn (closed_Reg z) p gL_mem_Reg gL_om_mem_Reg

lemma good_gL_dependsOn (p : ℝ) (x : L) :
    DependsOn (fun ω : Om R ↦ good ω p (gL x)) (eL R {ve x}) :=
  dependsOn_mono (good_dependsOn p (gL x)) (eIn_mono fun y (hy : fc y = _) ↦ by
    change lab y ∈ ({ve x} : Set Ver); rw [lab_fc hy, lab_gL]; exact rfl)

lemma bE_inj {x y : G} (h : bE R x = bE R y) : x = y := by
  rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    rw [h1, mul_assoc] at h2
    have h3 : wG * wG = 1 := mul_eq_left.1 h2
    rw [wG, ← map_mul, ← om_add, ← map_one gL] at h3
    have := congrArg ix (gL_injective h3)
    rw [ix_om] at this
    exact absurd this (by decide)

/-! ## One edge at the fixed vertex -/

section Path

variable (i : Z3) (d : Bool)

/-- The bridges number `m + 1` at the fixed vertex. -/
noncomputable def bp (m : ℕ) (c : Bool) : L := pv (et i) d (m + 1) * et (tw c)

/-- The endpoint of a bridge in the fixed vertex. -/
noncomputable def ou (m : ℕ) (c : Bool) : L := bp i d m c * om (oe (dl d (m + 1)))

/-- The other endpoint of a bridge. -/
noncomputable def inn (m : ℕ) (c : Bool) : L := bp i d m c * om (ie (dl d (m + 1)))

/-- The fixed vertex. -/
noncomputable def fv : Ver := ve (et i * om (oe d))

/-- The other endpoint of the edge number `m + 1`. -/
noncomputable def iv (m : ℕ) : Ver := ve (pv (et i) d (m + 1) * om (ie (dl d (m + 1))))

lemma ve_et_om (x : L) (u : Z3) (b : Bool) : ve (x * et u * om (cond b 1 0)) = ve (x * om (cond b 1 0)) := by
  cases b
  · rw [Bool.cond_false, om_zero, mul_one, mul_one, ve_mul_et]
  · rw [Bool.cond_true, ve_mul_et_om]

lemma ve_ou (m : ℕ) (c : Bool) : ve (ou i d m c) = fv i d := by
  rw [fv, ← ve_outer (et i) d (m + 1), ou, bp]; exact ve_et_om _ _ _

lemma ve_inn (m : ℕ) (c : Bool) : ve (inn i d m c) = iv i d m := by
  rw [iv, inn, bp]
  have := ve_et_om (pv (et i) d (m + 1)) (tw c) (!dl d (m + 1))
  have h : ie (dl d (m + 1)) = cond (!dl d (m + 1)) 1 0 := by cases dl d (m + 1) <;> rfl
  rw [h]; exact this

lemma bE_bp (m : ℕ) (c : Bool) :
    (bE R (gL (bp i d m c)) : Sym2 G) = s(gL (ou i d m c), gL (inn i d m c)) := by
  change s(gL (bp i d m c), gL (bp i d m c) * wG) = _
  rw [wG, ← map_mul, ou, inn]
  cases dl d (m + 1)
  · change _ = s(gL (_ * om 0), gL (_ * om 1)); rw [om_zero, mul_one]
  · change _ = s(gL (_ * om 1), gL (_ * om 0)); rw [om_zero, mul_one, Sym2.eq_swap]

/-- The two bridges are closed or have a bad endpoint in the other face. -/
def CC (R : ℕ) (p : ℝ) (m : ℕ) : Set (Om R) :=
  {ω | ∀ c, p < (ω (bE R (gL (bp i d m c))) : ℝ) ∨ ¬ good ω p (gL (inn i d m c))}

/-- The endpoints in the fixed vertex are good. -/
def Oo (R : ℕ) (p : ℝ) (m : ℕ) : Set (Om R) := {ω | ∀ c, good ω p (gL (ou i d m c))}

/-- The state of the edge number `m + 1`. -/
def hh (R : ℕ) (p : ℝ) (m : ℕ) : Set (Om R) := {ω | ω ∈ Oo i d R p m → ω ∈ CC i d R p m}

/-- The sides at which the path can leave the fixed vertex after `k + 1` steps. -/
def J1 (k : ℕ) : Finset (ZMod nn) := Finset.univ.filter fun j ↦ j ≠ 0 ∧ j ≠ sg (dl d (k + 1))

/-- The path of separating edges follows the fixed vertex for `k + 1` steps and then leaves it. -/
def TT (R : ℕ) (p : ℝ) (k : ℕ) (j : ZMod nn) : Set (Om R) :=
  (⋂ m ∈ Finset.range (k + 1), hh i d R p m) ∩ Is R p (pv (et i) d (k + 1) * om j)

/-- The path never leaves the fixed vertex. -/
def TI (R : ℕ) (p : ℝ) : Set (Om R) := ⋂ m, hh i d R p m

end Path

/-- The sides of the first polygon without an endpoint of the edge. -/
def J0 : Finset (ZMod nn) := Finset.univ.filter fun j ↦ j ≠ 0 ∧ j ≠ 1 ∧ j ≠ -1

/-- There is a path of separating edges in the part `i`. -/
def JJ (i : Z3) (R : ℕ) (p : ℝ) : Set (Om R) :=
  (⋃ j ∈ J0, Is R p (et i * om j)) ∪ ⋃ d, TI i d R p ∪ ⋃ k, ⋃ j ∈ J1 d k, TT i d R p k j

/-! ## The deterministic part -/

/-- If one side of a polygon separates, then a second one separates. -/
lemma exists_side {S : Set G} {ω : Om R} {p : ℝ} (hU : Un ω p) (hE : Ex ω p) {v : L}
    (h : sep S ω p (gL v) (gL (v * om 1))) :
    ∃ j ≠ 0, sep S ω p (gL (v * om j)) (gL (v * om j * om 1)) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ n : ℕ, n < nn → ¬ sep S ω p (gL (v * om 1)) (gL (v * om ((n + 1 : ℕ) : ZMod nn))) := by
    intro n
    induction n with
    | zero => intro _; rw [zero_add, Nat.cast_one]; exact not_sep_self hE _
    | succ n ih =>
      intro hn hs
      rcases sep_trans hU hE (y := gL (v * om ((n + 1 : ℕ) : ZMod nn))) hs with h1 | h1
      · exact ih (by omega) h1
      · refine hcon ((n + 1 : ℕ) : ZMod nn) ?_ ?_
        · rw [Ne, ZMod.natCast_eq_zero_iff]
          exact fun h ↦ absurd (Nat.le_of_dvd (Nat.succ_pos n) h) (by omega)
        · rw [mul_assoc, ← om_add]; exact_mod_cast h1
  have h1 := key (nn - 1) (by decide)
  rw [show ((nn - 1 + 1 : ℕ) : ZMod nn) = 0 by decide, om_zero, mul_one] at h1
  exact h1 (sep_symm h)

lemma sep_et {S : Set G} {ω : Om R} {p : ℝ} {v : L} {j : ZMod nn} (u : Z3) :
    sep S ω p (gL (v * om j)) (gL (v * om j * om 1)) ↔
      sep S ω p (gL (v * om j * et u)) (gL (v * om j * et u * om 1)) :=
  sep_congr (fc_gL.2 (ve_mul_et _ _).symm) (fc_gL.2 (ve_mul_et_om _ _).symm)

lemma mem_hh_of_sep {i : Z3} (hi : i ≠ 1) (d : Bool) {m : ℕ} {ω : Om R} {p : ℝ}
    (h : sep (br 1) ω p (gL (pv (et i) d (m + 1))) (gL (pv (et i) d (m + 1) * om 1))) :
    ω ∈ hh i d R p m := by
  intro hO c
  by_contra hcon
  rw [not_or, not_lt, not_not] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 : (hb (br 1) ω p).Adj (gL (bp i d m c)) (gL (bp i d m c) * wG) := by
    refine ⟨⟨w_adj R _, h1⟩, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
    rw [gL_mem_br, inv_one, one_mul]; exact pv_mem_Bs hi d m _
  have h4 : ∀ v ∈ ((bE R (gL (bp i d m c)) : (Gr R).edgeSet) : Sym2 G), good ω p v := by
    rw [bE_bp]
    intro v hv
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    exacts [hO c, h2]
  refine h _ _ ?_ ?_ (h4 _ (Sym2.mem_mk_left _ _)) (h4 _ (Sym2.mem_mk_right _ _)) h3.reachable
  · exact fc_gL.2 (ve_mul_et _ _)
  · rw [wG, ← map_mul]; exact fc_gL.2 (ve_mul_et_om _ _)

lemma Is_of_sep {z : L} (h : Off z) (hz : qq z ≠ 1) {ω : Om R} {p : ℝ}
    (hs : sep (br 1) ω p (gL z) (gL (z * om 1))) : ω ∈ Is R p z :=
  sep_mono (S' := br 1) (fun x (hx : x ∈ Sh → z⁻¹ * ret x ∈ Bs) hS ↦ by
    have := h.mul_mem hz (hx hS)
    rwa [mul_inv_cancel_left, ← one_mul (ret x), ← inv_one] at this) hs

/-- The deterministic part of Lemma 5. -/
theorem Is_subset_JJ {i : Z3} (hi : i ≠ 1) {ω : Om R} {p : ℝ} (hU : Un ω p) (hE : Ex ω p)
    (h : ω ∈ Is R p 1) : ω ∈ JJ i R p := by
  have h : sep (br 1) ω p (gL 1) (gL (1 * om 1)) := h
  have h0 : sep (br 1) ω p (gL (et i)) (gL (et i * om 1)) := by
    have := (sep_et (S := br 1) (ω := ω) (p := p) (v := 1) (j := 0) i).1 (by
      rwa [om_zero, mul_one])
    rwa [om_zero, mul_one, one_mul] at this
  obtain ⟨j, hj, hs⟩ := exists_side hU hE h0
  by_cases hj' : j ≠ 1 ∧ j ≠ -1
  · left
    refine mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, hj'⟩, ?_⟩
    exact Is_of_sep (off_pv hi true 0 hj) (by rw [qq_mul_om, qq_pv hi]; exact hi) hs
  obtain ⟨d, rfl⟩ : ∃ d, j = sg d := by
    by_cases h1 : j = 1
    · exact ⟨true, h1⟩
    · exact ⟨false, by by_contra h2; exact hj' ⟨h1, h2⟩⟩
  right
  refine mem_iUnion.2 ⟨d, ?_⟩
  have h1 : sep (br 1) ω p (gL (pv (et i) d 1)) (gL (pv (et i) d 1 * om 1)) := (sep_et gn).1 hs
  let P : ℕ → Prop := fun k ↦ ∃ j ∈ J1 d k,
    sep (br 1) ω p (gL (pv (et i) d (k + 1) * om j)) (gL (pv (et i) d (k + 1) * om j * om 1))
  have hnext : ∀ k, sep (br 1) ω p (gL (pv (et i) d (k + 1))) (gL (pv (et i) d (k + 1) * om 1)) →
      ¬ P k → sep (br 1) ω p (gL (pv (et i) d (k + 2))) (gL (pv (et i) d (k + 2) * om 1)) := by
    intro k hk hP
    obtain ⟨j, hj, hs⟩ := exists_side hU hE hk
    have hj2 : j = sg (dl d (k + 1)) := by
      by_contra h2
      exact hP ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, h2⟩, hs⟩
    rw [hj2] at hs
    exact (sep_et gn).1 hs
  by_cases hex : ∃ k, P k
  · right
    classical
    let k := Nat.find hex
    obtain ⟨j, hj, hs⟩ : P k := Nat.find_spec hex
    have hmin : ∀ m < k, ¬ P m := fun m hm ↦ Nat.find_min hex hm
    have hall : ∀ m, m ≤ k →
        sep (br 1) ω p (gL (pv (et i) d (m + 1))) (gL (pv (et i) d (m + 1) * om 1)) := by
      intro m
      induction m with
      | zero => exact fun _ ↦ h1
      | succ m ih => exact fun hm ↦ hnext m (ih (by omega)) (hmin m (by omega))
    refine mem_iUnion.2 ⟨k, mem_iUnion₂.2 ⟨j, hj, mem_iInter₂.2 fun m hm ↦ ?_, ?_⟩⟩
    · exact mem_hh_of_sep hi d (hall m (by have := Finset.mem_range.1 hm; omega))
    · exact Is_of_sep (off_pv hi d _ (Finset.mem_filter.1 hj).2.1)
        (by rw [qq_mul_om, qq_pv hi]; exact hi) hs
  · left
    push Not at hex
    refine mem_iInter.2 fun m ↦ mem_hh_of_sep hi d ?_
    induction m with
    | zero => exact h1
    | succ m ih => exact hnext m ih (hex m)

end UniquenessThresholdSpanningTrees
