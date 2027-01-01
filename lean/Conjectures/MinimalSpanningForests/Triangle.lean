import Conjectures.MinimalSpanningForests.CrossingSum
import Conjectures.MinimalSpanningForests.SeveralBarriers

/-!
# Triangles

The triangle at `x` has the corners `mv x (Tr i)` and the sides `sd3 x i`, directed away from the
triangle, for `i` in `Fin 3`. The side number `i` joins the corners `i + 1` and `i`. The deterministic
part of Lemma 9 says that the three large clusters at the corners are in different clusters of `G[p]`
if the three events `I` hold, the sides are closed and no face is passed at a corner.
-/

open MeasureTheory Set
open scoped ENNReal
open WiredMinimalSpanningForestEnds (Labels law openGraph)

namespace MinimalSpanningForests

/-- The rotations of a triangle. -/
def Tr : Fin 3 → Lam
  | 0 => 1
  | 1 => ta
  | 2 => ta * ta

lemma Tr_add_one (i : Fin 3) : Tr (i + 1) = Tr i * ta := by
  fin_cases i
  · exact (one_mul _).symm
  · rfl
  · exact ta_cube.symm

lemma Tr_inv_mul (i j : Fin 3) : (Tr i)⁻¹ * Tr j = Tr (j - i) := by
  have h : (ta)⁻¹ = ta * ta := inv_eq_of_mul_eq_one_left ta_cube
  have h3 : ta * (ta * ta) = 1 := by rw [← mul_assoc]; exact ta_cube
  fin_cases i <;> fin_cases j
  · exact inv_mul_cancel _
  · change (1 : Lam)⁻¹ * ta = ta; rw [inv_one, one_mul]
  · change (1 : Lam)⁻¹ * (ta * ta) = ta * ta; rw [inv_one, one_mul]
  · change ta⁻¹ * 1 = ta * ta; rw [mul_one, h]
  · exact inv_mul_cancel _
  · change ta⁻¹ * (ta * ta) = ta; rw [inv_mul_cancel_left]
  · change (ta * ta)⁻¹ * 1 = ta; rw [mul_one]; exact inv_eq_of_mul_eq_one_left h3
  · change (ta * ta)⁻¹ * ta = ta * ta; rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, h]
  · exact inv_mul_cancel _

lemma Tr_succ (i : Fin 3) : Tr (i + 1) = Tr i * sg * gm := by rw [Tr_add_one, ta, mul_assoc]

lemma Tr_mul_sg (i : Fin 3) : Tr i * sg = Tr (i + 1) * gm ^ (-1 : ℤ) := by
  rw [Tr_succ, zpow_neg_one, mul_inv_cancel_right]

/-- The sides seen from a different side lie on the other side. -/
lemma sg_mul_side {i j : Fin 3} (h : i ≠ j) {ν : Lam} (hν : Cl ν) :
    sg * ((Tr i * sg)⁻¹ * (Tr j * sg * ν)) ∈ Bd := by
  have e : sg * ((Tr i * sg)⁻¹ * (Tr j * sg * ν)) = Tr (j - i) * sg * ν := by
    rw [← Tr_inv_mul, mul_inv_rev, sg_inv]
    simp only [← mul_assoc]; rw [sg_mul_sg, one_mul]
  rw [e]
  have h0 : j - i ≠ 0 := fun h' ↦ h (sub_eq_zero.1 h').symm
  generalize j - i = k at h0
  fin_cases k
  · exact (h0 rfl).elim
  · change ta * sg * ν ∈ Bd; rw [ta_mul_sg]; exact c₂_mul_mem hν
  · change ta * ta * sg * ν ∈ Bd; rw [ta_sq_mul_sg]; exact c₁_mul_mem hν

lemma side_not_cl {i j : Fin 3} (h : i ≠ j) {ν : Lam} (hν : Cl ν) :
    (Tr i * sg)⁻¹ * (Tr j * sg * ν) ∉ Bd := fun h' ↦ sg_mul_notMem h' (sg_mul_side h hν)

lemma side_not_cl' {i j : Fin 3} (h : i ≠ j) {ν : Lam} (hν : Cl ν) :
    ¬ Cl ((Tr i * sg)⁻¹ * (Tr j * sg * ν)) := by
  have h' := sg_mul_side h hν
  rintro (h1 | h1 | h1)
  · rw [h1, mul_one] at h'; exact sg_notMem_Bd h'
  · rw [h1, sg_mul_sg] at h'; exact one_notMem_Bd h'
  · exact side_not_cl h hν h1

/-- The corner opposite to a side does not lie beyond this side. -/
lemma corner_opp (i : Fin 3) (k : ℤ) : ¬ Cl ((Tr i * sg)⁻¹ * (Tr (i + 2) * gm ^ k)) := by
  have h1 : i ≠ i + 1 := by revert i; decide
  have h2 : i ≠ i + 2 := by revert i; decide
  -- the vertex lies on one of the other two sides or beyond it
  rcases lt_or_ge k 0 with h | h
  · have e : Tr (i + 2) * gm ^ k = Tr (i + 1) * sg * gm ^ (k + 1) := by
      rw [show i + 2 = i + 1 + 1 by revert i; decide, Tr_succ, mul_assoc _ gm, ← zpow_one_add,
        add_comm k]
    rw [e]
    refine side_not_cl' h1 ?_
    rcases (show k + 1 ≤ 0 by omega).eq_or_lt with h | h
    · rw [h, zpow_zero]; exact cl_one
    · exact .of_mem (zpow_mem_Bd.2 h)
  · have e : Tr (i + 2) * gm ^ k = Tr (i + 2) * sg * (sg * gm ^ k) := by
      rw [mul_assoc, ← mul_assoc sg, sg_mul_sg, one_mul]
    rw [e]
    refine side_not_cl' h2 ?_
    rcases h.eq_or_lt with rfl | h
    · rw [zpow_zero, mul_one]; exact cl_sg
    · exact .of_mem (sg_zpow_mem_Bd.2 h)

/-- The vertices at the corner `i` that lie beyond the side `i`. -/
lemma head_beyond (i : Fin 3) (k : ℤ) : (Tr i * sg)⁻¹ * (Tr i * gm ^ k) ∈ Bd ↔ 0 < k := by
  rw [mul_inv_rev, sg_inv, mul_assoc, inv_mul_cancel_left]; exact sg_zpow_mem_Bd

/-- The vertices at the corner `i + 1` that lie beyond the side `i`. -/
lemma tail_beyond (i : Fin 3) (k : ℤ) : (Tr i * sg)⁻¹ * (Tr (i + 1) * gm ^ k) ∈ Bd ↔ k < -1 := by
  rw [Tr_succ, mul_assoc _ gm, inv_mul_cancel_left, ← zpow_one_add, zpow_mem_Bd]; omega

/-- A vertex at a face beyond the side `i` is beyond this side or at one of its corners. -/
lemma beyond_or_corner {i : Fin 3} {μ ν : Lam} (hν : Cl ν) (h : cu μ = cu (Tr i * sg * ν)) :
    (Tr i * sg)⁻¹ * μ ∈ Bd ∨ ∃ j, (j = i ∨ j = i + 1) ∧ ∃ k : ℤ, μ = Tr j * gm ^ k := by
  have hc : ∀ d, cu ν = cu (uu d) → ∃ j, (j = i ∨ j = i + 1) ∧ ∃ k : ℤ, μ = Tr j * gm ^ k := by
    intro d hd
    have h' : cu μ = cu (Tr i * sg * uu d) := h.trans (cu_mul_left.2 hd)
    cases d
    · refine ⟨i, Or.inl rfl, ?_⟩
      change cu μ = cu (Tr i * sg * sg) at h'
      rw [mul_assoc, sg_mul_sg, mul_one] at h'
      exact cu_eq.1 h'.symm
    · refine ⟨i + 1, Or.inr rfl, ?_⟩
      change cu μ = cu (Tr i * sg * 1) at h'
      rw [mul_one, Tr_mul_sg, cu_mul_zpow] at h'
      exact cu_eq.1 h'.symm
  rcases hν with rfl | rfl | hν
  · exact Or.inr (hc true rfl)
  · exact Or.inr (hc false rfl)
  · rcases fr_or_outer hν with hf | ⟨d, n, -, rfl⟩
    · left
      obtain ⟨k, hk⟩ := cu_eq.1 h.symm
      rw [hk, mul_assoc, inv_mul_cancel_left]; exact hf k
    · exact Or.inr (hc d (cu_outer d n))

variable {B : Type} [Group B]

/-- The side number `i` of the triangle at `x`, directed away from the triangle. -/
noncomputable def sd3 (x : Gam B) (i : Fin 3) : Gam B := mv x (Tr i * sg)

/-- The corner number `i` of the triangle at `x`. -/
noncomputable def co3 (x : Gam B) (i : Fin 3) : Gam B := mv x (Tr i)

lemma sd3_brg (x : Gam B) (i : Fin 3) : sd3 x i * brg = co3 x i := by
  rw [sd3, mul_brg_eq, mv_mv, mul_assoc, sg_mul_sg, mul_one]; rfl

lemma fc_sd3 (x : Gam B) (i : Fin 3) : fc (sd3 x i) = fc (co3 x (i + 1)) := by
  rw [sd3, co3, Tr_mul_sg, fc_mv_zpow]

@[simp] lemma sd3_left (x : Gam B) (i : Fin 3) : (sd3 x i).left = x.left := mv_left _ _

@[simp] lemma co3_left (x : Gam B) (i : Fin 3) : (co3 x i).left = x.left := mv_left _ _

lemma Ro_co3 (x : Gam B) (i : Fin 3) : Ro (co3 x i) = Ro x := by unfold Ro; rw [co3_left]

lemma mv_co3 (x : Gam B) (i : Fin 3) (μ : Lam) : mv (co3 x i) μ = mv x (Tr i * μ) := mv_mv _ _ _

lemma mem_RR_sd3 {x : Gam B} {i : Fin 3} {μ : Lam} :
    mv x μ ∈ RR (sd3 x i) ↔ (Tr i * sg)⁻¹ * μ ∈ Bd := by
  have : mv x μ = mv (sd3 x i) ((Tr i * sg)⁻¹ * μ) := by rw [sd3, mv_mv, mul_inv_cancel_left]
  rw [this, mem_RR_mv]

lemma Ro_sub_RR (x : Gam B) (i : Fin 3) : Ro x ⊆ RR (sd3 x i) := fun v hv ↦
  mem_RR_of_ne (by rw [sd3_left]; exact hv)

/-- The corner number `i`, as a set of labels. -/
lemma mem_Bu_co3 {x v : Gam B} {i : Fin 3} :
    v ∈ Bu (co3 x i) ↔ lab x.left v = cu (x.right * Tr i) := by
  rw [Bu, mem_ofPred, co3_left]; rfl

lemma fc_mv_Tr (x : Gam B) (i : Fin 3) (k : ℤ) : fc (mv x (Tr i * gm ^ k)) = fc (co3 x i) :=
  fc_mv_zpow _ _ _

lemma mem_Reg_sd3 {x v : Gam B} {i : Fin 3} :
    v ∈ Reg (sd3 x i) ↔ ∃ ν, Cl ν ∧ lab x.left v = cu (x.right * (Tr i * sg * ν)) := by
  refine exists_congr fun ν ↦ and_congr_right fun _ ↦ ?_
  rw [sd3_left]; change _ = cu (x.right * (Tr i * sg) * ν) ↔ _
  rw [mul_assoc]

lemma fin3_a : ∀ j : Fin 3, j + 2 + 1 = j := by decide

lemma fin3_b : ∀ j : Fin 3, j + 1 ≠ j := by decide

lemma fin3_c : ∀ i s : Fin 3, i + 1 = s ∨ i + 1 = s + 1 → ¬ (i = s ∨ i = s + 1) → i = s + 2 := by
  decide

/-- The configurations in which the three large clusters at the corners of the triangle at `x` are in
different clusters. -/
def T3 (p : ℝ) (x : Gam B) : Set (Om B) := {ω | ∀ i, Sig ω p (sd3 x i)}

/-- The invariant of a path that starts at the good vertex `u` of a corner: it stays beyond the side
`s`, and if it is in the bush of a corner then it has entered this bush from beyond the side `s`. -/
def St (ω : Om B) (p : ℝ) (x u : Gam B) (s : Fin 3) (v : Gam B) : Prop :=
  (hg (RR (sd3 x s)) ω p).Reachable u v ∧ v ∈ Reg (sd3 x s) ∧
    ∀ j, (j = s ∨ j = s + 1) → v ∈ Bu (co3 x j) → ∃ w, (hg (Ro x) ω p).Reachable w v ∧
      (hg (RR (sd3 x s)) ω p).Reachable u w ∧ fc w = fc (co3 x j) ∧
        (good ω p w ∨ ∃ k : ℤ, w = mv x (Tr j * gm ^ k) ∧ w ∈ RR (sd3 x s))

/-- A step through a bridge beyond the side `s`. -/
lemma St.bridge {ω : Om B} {p : ℝ} {x u : Gam B} {s : Fin 3} {μ : Lam}
    (hr : (hg (RR (sd3 x s)) ω p).Reachable u (mv x μ)) (hμ : mv x μ ∈ RR (sd3 x s))
    (ho : (openGraph ω p).Adj (mv x μ) (mv x μ * brg)) : St ω p x u s (mv x μ * brg) := by
  have h' : mv x μ * brg ∈ RR (sd3 x s) := by
    rw [mem_RR_sd3] at hμ
    rw [mul_brg_eq, mv_mv, mem_RR_sd3, ← mul_assoc]; exact mul_sg_mem_Bd hμ
  have hr' := hr.trans (SimpleGraph.Adj.reachable
    (⟨ho, Or.inr ⟨rfl, hμ, h'⟩⟩ : (hg (RR (sd3 x s)) ω p).Adj _ _))
  refine ⟨hr', ?_, fun j _ hb ↦ ⟨_, .rfl, hr', ?_, Or.inr ?_⟩⟩
  · rw [mul_brg_eq, mv_mv] at h' ⊢
    refine mem_Reg_sd3.2 ⟨_, .of_mem (mem_RR_sd3.1 h'), ?_⟩
    rw [lab_mv, mul_inv_cancel_left]
  · rw [mem_Bu_co3, mul_brg_eq, mv_mv, lab_mv, cu_mul_left] at hb
    rw [mul_brg_eq, mv_mv]; exact fc_mv.2 hb
  · rw [mem_Bu_co3, mul_brg_eq, mv_mv, lab_mv, cu_mul_left] at hb
    obtain ⟨k, hk⟩ := cu_eq.1 hb.symm
    exact ⟨k, by rw [mul_brg_eq, mv_mv, hk], h'⟩

/-- A step that does not use a bridge of the sheet of `x`. -/
lemma St.step {ω : Om B} {p : ℝ} {x u v c : Gam B} {s : Fin 3} (h : St ω p x u s v)
    (hvc : (hg (Ro x) ω p).Adj v c) : St ω p x u s c := by
  obtain ⟨h1, h2, h3⟩ := h
  have hl : ∀ w, w = x.left → lab w c = lab w v := by
    rintro _ rfl
    rcases hvc.2 with h | ⟨rfl, h, -⟩
    · exact (lab_fc _ (fc_eq_of_SA h)).symm
    · exact lab_mul_brg h
  refine ⟨h1.trans (hvc.reachable.mono (hg_mono (Ro_sub_RR x s) ω p)), ?_, fun j hj hb ↦ ?_⟩
  · rw [mem_Reg_sd3] at h2 ⊢; rwa [hl _ rfl]
  · rw [mem_Bu_co3, hl _ rfl, ← mem_Bu_co3] at hb
    obtain ⟨w, w1, w2⟩ := h3 j hj hb
    exact ⟨w, w1.trans hvc.reachable, w2⟩

/-- **The claim in the proof of Lemma 9.** -/
theorem mem_T3 {ω : Om B} {p : ℝ} {x : Gam B} (hU : Un ω p) (hI : ∀ i, ω ∈ II p (sd3 x i))
    (hc : ∀ i, p < (ω (bE (sd3 x i)) : ℝ)) (hC : ∀ i, ω ∉ Cr p (co3 x i)) : ω ∈ T3 p x := by
  have hI' : ∀ s u v, fc u = fc (co3 x (s + 1)) → fc v = fc (co3 x s) → good ω p u → good ω p v →
      ¬ (hg (RR (sd3 x s)) ω p).Reachable u v := fun s u v hu hv gu gv ↦
    hI s u v (hu.trans (fc_sd3 x s).symm) (hv.trans (by rw [sd3_brg])) gu gv
  have hI2 : ∀ s i j u v, (i = s ∨ i = s + 1) → (j = s ∨ j = s + 1) → i ≠ j → fc u = fc (co3 x i) →
      fc v = fc (co3 x j) → good ω p u → good ω p v → ¬ (hg (RR (sd3 x s)) ω p).Reachable u v := by
    rintro s i j u v (rfl | rfl) (rfl | rfl) hij hu hv gu gv hr
    · exact hij rfl
    · exact hI' _ v u hv hu gv gu hr.symm
    · exact hI' _ u v hu hv gu gv hr
    · exact hij rfl
  have hclosed : ∀ i, ¬ (openGraph ω p).Adj (sd3 x i) (sd3 x i * brg) := fun i h ↦
    (hc i).not_ge h.2
  have hclosed' : ∀ i, ¬ (openGraph ω p).Adj (co3 x i) (co3 x i * brg) := fun i h ↦ by
    refine hclosed i ?_
    rw [sd3_brg, SimpleGraph.adj_comm]
    have : co3 x i * brg = sd3 x i := by rw [← sd3_brg, mul_brg_brg]
    rwa [this] at h
  -- the invariant is kept by all steps
  have main : ∀ i u, fc u = fc (co3 x i) → good ω p u → ∀ v, (openGraph ω p).Reachable u v →
      ∃ s, (i = s ∨ i = s + 1) ∧ St ω p x u s v := by
    intro i u hu gu v hr
    refine reach_induction (P := fun v ↦ ∃ s, (i = s ∨ i = s + 1) ∧ St ω p x u s v) ?_ hr ?_
    swap
    · refine ⟨i, Or.inl rfl, .rfl, ?_, fun j _ hb ↦ ⟨u, .rfl, .rfl, ?_, Or.inl gu⟩⟩
      · refine mem_Reg_sd3.2 ⟨sg, cl_sg, ?_⟩
        rw [lab_fc _ hu, mul_assoc, sg_mul_sg, mul_one]; exact lab_mv _ _
      · rw [mem_Bu_co3, lab_fc _ hu, co3, lab_mv, cu_mul_left] at hb
        exact hu.trans (fc_mv.2 hb)
    rintro v c hvc ⟨s, his, hst⟩
    by_cases hb : c = v * brg ∧ v.left = x.left
    swap
    · refine ⟨s, his, hst.step ⟨hvc, ?_⟩⟩
      rcases gr_adj.1 hvc.1 with h | rfl
      · exact Or.inl h
      · have h : v.left ≠ x.left := fun h ↦ hb ⟨rfl, h⟩
        exact Or.inr ⟨rfl, h, by rw [Ro, mem_ofPred, brg_left]; exact h⟩
    obtain ⟨rfl, hl⟩ := hb
    obtain ⟨μ, rfl⟩ : ∃ μ, v = mv x μ := ⟨_, eq_mv hl⟩
    by_cases hμ : mv x μ ∈ RR (sd3 x s)
    · exact ⟨s, his, .bridge hst.1 hμ hvc⟩
    obtain ⟨h1, h2, h3⟩ := hst
    obtain ⟨ν, hν, hν'⟩ := mem_Reg_sd3.1 h2
    rw [lab_mv, cu_mul_left] at hν'
    obtain ⟨j, hj, k, rfl⟩ := (beyond_or_corner hν hν').resolve_left fun h ↦ hμ (mem_RR_sd3.2 h)
    have k0 : k ≠ 0 := by
      rintro rfl
      rw [zpow_zero, mul_one] at hvc
      exact hclosed' j hvc
    have k1 : k ≠ -1 := by
      rintro rfl
      have e : Tr j * gm ^ (-1 : ℤ) = Tr (j + 2) * sg := by
        rw [Tr_mul_sg, fin3_a j]
      rw [e] at hvc
      exact hclosed _ hvc
    rw [mem_RR_sd3] at hμ
    -- there is a side on the other side of the corner
    obtain ⟨t, hjt, ht⟩ : ∃ t, (j = t ∨ j = t + 1) ∧ mv x (Tr j * gm ^ k) ∈ RR (sd3 x t) := by
      rcases lt_or_gt_of_ne k0 with hk | hk
      · refine ⟨j + 2, Or.inr (fin3_a j).symm, ?_⟩
        have := (tail_beyond (j + 2) k).2 (by omega)
        rw [fin3_a j] at this
        exact mem_RR_sd3.2 this
      · exact ⟨j, Or.inl rfl, mem_RR_sd3.2 ((head_beyond j k).2 hk)⟩
    -- the bush of the corner has been entered from a good vertex or passed
    obtain ⟨g, gg, gf, gv, ug⟩ : ∃ g, good ω p g ∧ fc g = fc (co3 x j) ∧
        (hg (Ro x) ω p).Reachable g (mv x (Tr j * gm ^ k)) ∧
        (hg (RR (sd3 x s)) ω p).Reachable u g := by
      obtain ⟨w, w1, w2, w3, w4 | ⟨k', rfl, w4⟩⟩ := h3 j hj (by
        rw [mem_Bu_co3, lab_mv, ← mul_assoc, cu_mul_zpow])
      · exact ⟨w, w4, w3, w1, w2⟩
      rw [mem_RR_sd3] at w4
      have hopp : (k' < 0 ∧ 0 < k) ∨ (k < 0 ∧ 0 < k') := by
        rcases hj with rfl | rfl
        · rw [head_beyond] at w4 hμ; omega
        · rw [tail_beyond] at w4 hμ; omega
      have hJ : ∀ a b : ℤ, a < 0 → 0 < b → (hg (Ro x) ω p).Reachable (mv x (Tr j * gm ^ a))
          (mv x (Tr j * gm ^ b)) → Jn (Ro x) ω p (mv x (Tr j * gm ^ a)) := by
        intro a b ha hb hab
        by_contra hn
        refine hC j ⟨a, b, ha, hb, ?_, ?_⟩
        · rwa [Ro_co3, mv_co3, mv_co3]
        · rwa [Ro_co3, mv_co3]
      have hm := hg_mono (Ro_sub_RR x s) ω p
      rcases hopp with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · obtain ⟨g, g1, g2, g3⟩ := hJ k' k ha hb w1
        exact ⟨g, g2, g1.trans (fc_mv_Tr x j k'), g3.symm.trans w1, w2.trans (g3.mono hm)⟩
      · obtain ⟨g, g1, g2, g3⟩ := hJ k k' ha hb w1.symm
        exact ⟨g, g2, g1.trans (fc_mv_Tr x j k), g3.symm,
          w2.trans ((w1.trans g3).mono hm)⟩
    by_cases hij : i = j
    · subst hij
      have ug' := hU u g (hu.trans gf.symm) gu gg
      refine ⟨t, hjt, .bridge ?_ ht hvc⟩
      exact (ug'.mono (hg_mono (empty_subset _) ω p)).trans
        (gv.mono (hg_mono (Ro_sub_RR x t) ω p))
    · exact (hI2 s i j u g his hj hij hu gf gu gg ug).elim
  -- the end of the proof
  intro i u v hu hv gu gv hr
  rw [hg_univ] at hr
  rw [fc_sd3] at hu
  rw [sd3_brg] at hv
  obtain ⟨s, his, h1, h2, -⟩ := main (i + 1) u hu gu v hr
  by_cases hs : i = s ∨ i = s + 1
  · exact hI2 s (i + 1) i u v his hs (fin3_b i) hu hv gu gv h1
  · obtain rfl := fin3_c i s his hs
    obtain ⟨ν, hν, h⟩ := mem_Reg_sd3.1 h2
    rw [lab_fc _ hv, co3, lab_mv, cu_mul_left] at h
    obtain ⟨k, hk⟩ := cu_eq.1 h
    refine corner_opp s k ?_
    rw [← hk, inv_mul_cancel_left]; exact hν

end MinimalSpanningForests
