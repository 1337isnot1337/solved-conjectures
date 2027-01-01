import Conjectures.MinimalSpanningForests.Dangerous

/-!
# Clusters at the corners of a polygon

The combinatorial part of Step 2 in the proof of Proposition 5. Let a two-sided infinite path `π` of
the dual tree of a sheet be contained in `Σ` and let it meet a finite connected set `W` that has at
most two exits in `Σ`. Then the large clusters at the faces that `W` meets on one side of `π` are
in the same cluster of `G[p]`.
-/

open Set
open WiredMinimalSpanningForestEnds (Labels law openGraph)

namespace MinimalSpanningForests

/-! ## Paths in the dual tree -/

section Path

variable {π : ℤ → Lam}

lemma IsPathZ.step (h : IsPathZ π) (n : ℤ) : ∃ d, π (n + 1) = π n * cc d := by
  rcases h n with h | h
  exacts [⟨true, h⟩, ⟨false, h⟩]

/-- The reversed path. -/
def rev (π : ℤ → Lam) (n : ℤ) : Lam := π (-n) * sg

lemma IsPathZ.rev (h : IsPathZ π) : IsPathZ (rev π) := by
  intro n
  obtain ⟨d, hd⟩ := h.step (-(n + 1))
  rw [show -(n + 1) + 1 = -n by ring] at hd
  have e : MinimalSpanningForests.rev π (n + 1) = MinimalSpanningForests.rev π n * cc (!d) := by
    unfold MinimalSpanningForests.rev
    rw [hd, mul_assoc, mul_assoc, ← mul_assoc (cc d), cc_sg_not]
  cases d
  · exact Or.inl e
  · exact Or.inr e

lemma pathEdges_rev : pathEdges (rev π) = pathEdges π := by
  ext x
  constructor
  · rintro ⟨n, h | h⟩
    · exact ⟨-n, Or.inr h⟩
    · exact ⟨-n, Or.inl (by rw [h, rev, mul_assoc, sg_mul_sg, mul_one])⟩
  · rintro ⟨n, h | h⟩
    · exact ⟨-n, Or.inr (by rw [h, rev, mul_assoc, sg_mul_sg, mul_one, neg_neg])⟩
    · exact ⟨-n, Or.inl (by rw [h, rev, neg_neg])⟩

lemma IsPathZ.lt (h : IsPathZ π) {m n : ℤ} (hmn : m < n) : (π m)⁻¹ * π n ∈ Bd := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + k := ⟨(n - m).toNat, by omega⟩
  obtain ⟨μ, h1, -, h3, -⟩ := h.beyond m k
  rw [h1, inv_mul_cancel_left]; exact h3 (by omega)

lemma IsPathZ.injective (h : IsPathZ π) : Function.Injective π := by
  intro m n e
  rcases lt_trichotomy m n with hl | hl | hl
  · have := h.lt hl; rw [e, inv_mul_cancel] at this; exact (one_notMem_Bd this).elim
  · exact hl
  · have := h.lt hl; rw [e, inv_mul_cancel] at this; exact (one_notMem_Bd this).elim

lemma IsPathZ.third (h : IsPathZ π) {n : ℤ} {d : Bool} (hd : π (n + 1) = π n * cc d) :
    π n * cc (!d) ∉ pathEdges π := by
  cases d
  · exact h.third_notMem n hd (fun x y hx hy ↦ c₁_ne_c₂ hx hy) fun _ ↦ c₁_mul_mem
  · exact h.third_notMem n hd (fun x y hx hy e ↦ c₁_ne_c₂ hy hx e.symm) fun _ ↦ c₂_mul_mem

/-- A path that contains an edge beyond `μ` and does not pass through `μ` is beyond `μ`. -/
lemma IsPathZ.stay (h : IsPathZ π) {μ : Lam} (hμ : μ ∉ pathEdges π) {m : ℤ}
    (hm : μ⁻¹ * π m ∈ Bd) (n : ℤ) : μ⁻¹ * π n ∈ Bd := by
  have key : ∀ k, Cl (μ⁻¹ * π k) → μ⁻¹ * π k ∈ Bd := by
    rintro k (h1 | h1 | h1)
    · exact (hμ ⟨k, Or.inl (inv_mul_eq_one.1 h1)⟩).elim
    · rw [inv_mul_eq_iff_eq_mul] at h1
      exact (hμ ⟨k, Or.inr (by rw [h1, mul_assoc, sg_mul_sg, mul_one])⟩).elim
    · exact h1
  have up : ∀ k, μ⁻¹ * π k ∈ Bd → μ⁻¹ * π (k + 1) ∈ Bd := by
    intro k hk
    obtain ⟨d, hd⟩ := h.step k
    refine key _ ?_
    rw [hd, ← mul_assoc]; exact cl_child hk d
  have dn : ∀ k, μ⁻¹ * π (k + 1) ∈ Bd → μ⁻¹ * π k ∈ Bd := by
    intro k hk
    obtain ⟨d, hd⟩ := h.step k
    refine key _ ?_
    have h1 := cl_child (mul_sg_mem_Bd hk) (!d)
    have c : cc d * (sg * cc (!d)) = sg := by rw [← mul_assoc]; exact cc_sg_not d
    have e : μ⁻¹ * π (k + 1) * sg * cc (!d) = μ⁻¹ * π k * sg := by
      rw [hd]; simp only [mul_assoc, c]
    rw [e] at h1
    have h2 := h1.mul_sg
    rwa [mul_assoc (μ⁻¹ * π k), sg_mul_sg, mul_one] at h2
  induction n using Int.inductionOn' (b := m) with
  | zero => exact hm
  | succ k _ ih => exact up k ih
  | pred k _ ih => exact dn (k - 1) (by rwa [sub_add_cancel])

end Path

variable {B : Type} [Group B]

/-! ## Exits in a given direction -/

/-- The sheet of `x` contains a vertex of `W`. -/
def Meets (W : Finset (Gam B)) (x : Gam B) : Prop := ∃ y ∈ W, y.left = x.left

lemma child_exit {W : Finset (Gam B)} {y : Gam B} (hl : Meets W y) (hy : y.right ∈ RH W) {d : Bool}
    (h : y.right * cc d ∉ RH W) : mv y (cc d) ∈ Exits W := by
  refine ⟨by simpa [Meets] using hl, h, !d, ?_⟩
  rw [mv_right, mul_assoc, mul_assoc, ← mul_assoc (cc d), cc_sg_not]; exact RH_mul_sg.2 hy

/-- Beyond a bridge of `Σ` in a polygon there is an exit in `Σ`. -/
lemma exists_sig_exit {ω : Om B} {p : ℝ} (hU : Un ω p) (hE : Ex ω p) {W : Finset (Gam B)}
    {y : Gam B} (hl : Meets W y) (hy : y.right ∈ RH W) (hS : Sig ω p y) :
    ∃ z ∈ Exits W, Sig ω p z ∧ z.left = y.left ∧ y.right⁻¹ * z.right ∈ Bd := by
  obtain ⟨n, hn⟩ : ∃ n, n = {μ ∈ RH W | y.right⁻¹ * μ ∈ Bd}.ncard := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    obtain ⟨d, hd⟩ : ∃ d, Sig ω p (mv y (cc d)) := by
      rcases sig_children hU hE hS with h | h
      exacts [⟨true, h⟩, ⟨false, h⟩]
    have hdB : cc d ∈ Bd := by have := cc_mul_mem d cl_one; rwa [mul_one] at this
    by_cases hc : y.right * cc d ∈ RH W
    · obtain ⟨z, h1, h2, h3, h4⟩ := ih _ (by
        rw [hn]
        refine ncard_lt_ncard (ssubset_iff_of_subset ?_ |>.2 ⟨y.right * cc d, ⟨hc, ?_⟩, ?_⟩)
          ((RH_finite W).subset fun _ h ↦ h.1)
        · rintro μ ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          have := cc_mul_mem d (.of_mem h2)
          rwa [mv_right, mul_inv_rev, mul_assoc, mul_inv_cancel_left] at this
        · rw [inv_mul_cancel_left]; exact hdB
        · rintro ⟨-, h⟩
          rw [mv_right, inv_mul_cancel] at h; exact one_notMem_Bd h) (y := mv y (cc d))
          (by simpa [Meets] using hl) hc hd rfl
      refine ⟨z, h1, h2, h3.trans (mv_left _ _), ?_⟩
      have := cc_mul_mem d (.of_mem h4)
      rwa [mv_right, mul_inv_rev, mul_assoc, mul_inv_cancel_left] at this
    · exact ⟨_, child_exit hl hy hc, hd, mv_left _ _, by
        rw [mv_right, inv_mul_cancel_left]; exact hdB⟩

/-- A path leaves the polygon through an exit. -/
lemma IsPathZ.exists_exit {π : ℤ → Lam} (h : IsPathZ π) {W : Finset (Gam B)} {x : Gam B}
    (hl : Meets W x) {m : ℤ} (hm : x.right * π m ∈ RH W) :
    ∃ n, m < n ∧ mv x (π n) ∈ Exits W ∧ ∀ j, m ≤ j → j < n → x.right * π j ∈ RH W := by
  classical
  have hex : ∃ k : ℕ, x.right * π (m + k) ∉ RH W := by
    by_contra hcon
    push Not at hcon
    refine infinite_of_injective_forall_mem (f := fun k : ℕ ↦ x.right * π (m + k)) ?_ hcon
      (RH_finite W)
    intro a b hab
    have := h.injective (mul_left_cancel hab); omega
  have hk := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, x.right * π (m + j) ∈ RH W := fun j hj ↦
    not_not.1 (Nat.find_min hex hj)
  obtain ⟨k, hk'⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero, add_zero] at hk; exact hk hm
  rw [hk'] at hk hmin
  have e : m + ((k + 1 : ℕ) : ℤ) = m + k + 1 := by push_cast; ring
  rw [e] at hk
  refine ⟨m + k + 1, by omega, ?_, fun j h1 h2 ↦ ?_⟩
  · obtain ⟨d, hd⟩ := h.step (m + k)
    have := child_exit (y := mv x (π (m + k))) (W := W) (by simpa [Meets] using hl)
      (hmin k (by omega)) (d := d) (by rw [mv_right, mul_assoc, ← hd]; exact hk)
    rwa [mv_mv, ← hd] at this
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = m + i := ⟨(j - m).toNat, by omega⟩
    exact hmin i (by omega)

/-- The bridges of a path that are in the polygon are consecutive. -/
lemma IsPathZ.between {π : ℤ → Lam} (h : IsPathZ π) {W : Finset (Gam B)}
    (hW : ((Gr B).induce (W : Set (Gam B))).Connected) {x : Gam B} (hl : Meets W x) {m n : ℤ}
    (hm : x.right * π m ∈ RH W) (hn : x.right * π n ∈ RH W) {j : ℤ} (h1 : m ≤ j) (h2 : j ≤ n) :
    x.right * π j ∈ RH W := by
  obtain ⟨k, hk, hx, hk'⟩ := h.exists_exit hl hm
  rcases lt_or_ge j k with hj | hj
  · exact hk' j h1 hj
  · have := exit_notMem hW hx hn
    rw [mv_right, mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
    rcases (hj.trans h2).eq_or_lt with e | e
    · exact (hx.2.1 (by rw [mv_right, e]; exact hn)).elim
    · exact (this (h.lt e)).elim

/-! ## Bridges of `Σ` in the polygons -/

section Core

variable {ω : Om B} {p : ℝ} {W : Finset (Gam B)} {π : ℤ → Lam} {x : Gam B} {m : ℤ}

/-- If `W` is not dangerous, then all exits in `Σ` belong to the path. -/
lemma exit_mem_path (h : IsPathZ π) (hl : Meets W x) (hm : x.right * π m ∈ RH W)
    (hS : ∀ n, Sig ω p (mv x (π n))) (hD : ¬ Dang ω p W) {z : Gam B} (hz : z ∈ Exits W)
    (hzS : Sig ω p z) : ∃ n, z = mv x (π n) ∨ z = mv x (π n * sg) := by
  classical
  obtain ⟨n₁, h1, e1, -⟩ := h.exists_exit hl hm
  obtain ⟨n₂, h2, e2, -⟩ := h.rev.exists_exit (m := -m) hl (by
    rw [rev, neg_neg, ← mul_assoc]; exact RH_mul_sg.2 hm)
  have hS2 : Sig ω p (mv x (rev π n₂)) := by
    have := sig_mul_brg.2 (hS (-n₂)); rwa [mul_brg_eq, mv_mv] at this
  have hne : mv x (π n₁) ≠ mv x (rev π n₂) := by
    intro e
    have e := mv_inj.1 e
    have h3 := h.lt (show -n₂ < n₁ by omega)
    rw [e, rev, inv_mul_cancel_left] at h3
    exact sg_notMem_Bd h3
  by_contra hcon
  push Not at hcon
  refine hD ⟨{mv x (π n₁), mv x (rev π n₂), z}, ?_, ?_, ?_⟩
  · intro y hy
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    exacts [e1, e2, hz]
  · rw [Finset.card_insert_of_notMem, Finset.card_pair (show mv x (rev π n₂) ≠ z from (hcon (-n₂)).2.symm)]
    simpa using ⟨hne, (hcon n₁).1.symm⟩
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    exacts [hS _, hS2, hzS]

/-- If `W` is not dangerous, then all bridges of `Σ` in the polygons belong to the path. -/
lemma sig_mem_path (hU : Un ω p) (hE : Ex ω p) (h : IsPathZ π) (hl : Meets W x)
    (hm : x.right * π m ∈ RH W) (hS : ∀ n, Sig ω p (mv x (π n))) (hD : ¬ Dang ω p W) {y : Gam B}
    (hy : y.right ∈ RH W) (hyl : Meets W y) (hyS : Sig ω p y) : ∃ μ ∈ pathEdges π, y = mv x μ := by
  have key : ∀ {y}, y.right ∈ RH W → Meets W y → Sig ω p y → y.left = x.left ∧
      ∃ n, y.right⁻¹ * (x.right * π n) ∈ Bd := by
    intro y hy hyl hyS
    obtain ⟨z, h1, h2, h3, h4⟩ := exists_sig_exit hU hE hyl hy hyS
    obtain ⟨n, rfl | rfl⟩ := exit_mem_path h hl hm hS hD h1 h2
    · exact ⟨h3.symm.trans (mv_left _ _), n, h4⟩
    · refine ⟨h3.symm.trans (mv_left _ _), n, ?_⟩
      have := mul_sg_mem_Bd h4
      rwa [mv_right, ← mul_assoc x.right, ← mul_assoc, mul_assoc (y.right⁻¹ * _), sg_mul_sg,
        mul_one] at this
  obtain ⟨hl', n, hn⟩ := key hy hyl hyS
  obtain ⟨μ, rfl⟩ : ∃ μ, y = mv x μ := ⟨_, eq_mv hl'⟩
  refine ⟨μ, ?_, rfl⟩
  by_contra hμ
  obtain ⟨-, n', hn'⟩ := key (y := mv x μ * brg) (RH_mul_sg.2 hy)
    (by obtain ⟨w, h1, h2⟩ := hyl; exact ⟨w, h1, h2.trans (brg_left _).symm⟩) (sig_mul_brg.2 hyS)
  rw [mv_right, mul_inv_rev, mul_assoc, inv_mul_cancel_left] at hn
  rw [mul_brg_eq, mv_mv, mv_right, mul_inv_rev, mul_assoc, inv_mul_cancel_left, mul_inv_rev, sg_inv,
    mul_assoc] at hn'
  exact sg_mul_notMem (h.stay hμ hn n') hn'

/-! ## Clusters of the faces -/

/-- The face of `v` has the same cluster as the face of an endpoint of the bridge at `e` on the same
side of the path. -/
def Same (ω : Om B) (p : ℝ) (x : Gam B) (side : Lam → Prop) (e v : Gam B) : Prop :=
  ∃ z, (z = e ∨ z = e * brg) ∧ (sd x side z ↔ sd x side v) ∧ ¬ sep univ ω p v z

variable {side : Lam → Prop} {e : Gam B}

lemma nsep_refl (hE : Ex ω p) {u v : Gam B} (h : fc u = fc v) : ¬ sep univ ω p u v := fun hs ↦ by
  obtain ⟨g, h1, h2⟩ := hE u
  exact hs g g h1 (h1.trans h) h2 h2 .rfl

lemma Same.move (hU : Un ω p) (hE : Ex ω p) {v v' : Gam B} (h : Same ω p x side e v)
    (hs : sd x side v ↔ sd x side v') (hn : ¬ sep univ ω p v' v) : Same ω p x side e v' := by
  obtain ⟨z, h1, h2, h3⟩ := h
  exact ⟨z, h1, h2.trans hs, fun h ↦ (sep_trans hU hE h).elim hn h3⟩

lemma Same.face (hU : Un ω p) (hE : Ex ω p) {v v' : Gam B} (h : Same ω p x side e v)
    (hf : fc v = fc v') : Same ω p x side e v' :=
  h.move hU hE (by unfold sd; rw [lab_fc _ hf]) (nsep_refl hE hf.symm)

lemma fc_c₁ (x : Gam B) (μ : Lam) : fc (mv x (μ * c₁)) = fc (mv x μ) := by
  have := fc_mv_zpow x μ (-1); rwa [zpow_neg_one] at this

lemma fc_c₂ (x : Gam B) (μ : Lam) : fc (mv x (μ * c₂ * sg)) = fc (mv x (μ * sg)) := by
  have := fc_mv_zpow x (μ * sg) 1
  rw [← this]; congr 2
  simp only [c₂, mul_assoc, sg_mul_sg, mul_one, zpow_one]

lemma fc_third (x : Gam B) (μ : Lam) : fc (mv x (μ * c₁ * sg)) = fc (mv x (μ * c₂)) := by
  have key : c₂ * gm ^ (1 : ℤ) = c₁ * sg := by
    rw [zpow_one, ← ta_mul_sg, mul_assoc, ← ta]
    rw [← ta_sq_mul_sg, mul_assoc, sg_mul_sg, mul_one]
  rw [mul_assoc, ← key, ← mul_assoc]; exact fc_mv_zpow _ _ _

/-- The claim for the bridges of the path, in one direction. -/
lemma Same_path_le (hU : Un ω p) (hE : Ex ω p) (h : IsPathZ π)
    (hs : ∀ μ, side (μ * gm) ↔ side μ) (hc : ∀ μ, (side (μ * sg) ↔ side μ) ↔ μ ∉ pathEdges π)
    (hW : ((Gr B).induce (W : Set (Gam B))).Connected)
    (hl : Meets W x) (hm : x.right * π m ∈ RH W)
    (hS : ∀ n, Sig ω p (mv x (π n))) (hD : ¬ Dang ω p W)
    (h1 : Same ω p x side e (mv x (π m))) (h2 : Same ω p x side e (mv x (π m * sg))) {n : ℤ}
    (hmn : m ≤ n) (hn : x.right * π n ∈ RH W) :
    Same ω p x side e (mv x (π n)) ∧ Same ω p x side e (mv x (π n * sg)) := by
  have hthird : ∀ k d, x.right * π k ∈ RH W → π k * cc d ∉ pathEdges π →
      (Same ω p x side e (mv x (π k * cc d)) ↔ Same ω p x side e (mv x (π k * cc d * sg))) := by
    intro k d hk hd
    have hns : ¬ Sig ω p (mv x (π k * cc d)) := by
      intro hsig
      by_cases hR : x.right * (π k * cc d) ∈ RH W
      · obtain ⟨μ, hμ, e⟩ := sig_mem_path hU hE h hl hm hS hD hR (by simpa [Meets] using hl) hsig
        exact hd (mv_inj.1 e ▸ hμ)
      · have := child_exit (y := mv x (π k)) (W := W) (by simpa [Meets] using hl) hk (d := d)
          (by rwa [mv_right, mul_assoc])
        rw [mv_mv] at this
        obtain ⟨n, e | e⟩ := exit_mem_path h hl hm hS hD this hsig
        · exact hd ⟨n, Or.inl (mv_inj.1 e)⟩
        · exact hd ⟨n, Or.inr (mv_inj.1 e)⟩
    have hns' : ¬ sep univ ω p (mv x (π k * cc d)) (mv x (π k * cc d * sg)) := by
      rw [← mv_mv x _ sg]; exact hns
    have hsd : sd x side (mv x (π k * cc d)) ↔ sd x side (mv x (π k * cc d * sg)) := by
      rw [sd_mv x hs, sd_mv x hs]; exact ((hc _).2 hd).symm
    exact ⟨fun h ↦ h.move hU hE hsd fun h ↦ hns' (sep_symm h), fun h ↦ h.move hU hE hsd.symm hns'⟩
  have key : ∀ k : ℕ, m + k ≤ n → Same ω p x side e (mv x (π (m + k))) ∧
      Same ω p x side e (mv x (π (m + k) * sg)) := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.cast_zero, add_zero]; exact ⟨h1, h2⟩
    | succ k ih =>
      intro hk
      push_cast at hk ⊢
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hR := h.between hW hl hm hn (show m ≤ m + k by omega) (by omega)
      rw [← add_assoc]
      obtain ⟨d, hd⟩ := h.step (m + k)
      have h3 := hthird _ _ hR (h.third hd)
      rw [hd]
      cases d
      · have j1 := h3.1 (i1.face hU hE (fc_c₁ x _).symm)
        exact ⟨j1.face hU hE (fc_third x _), i2.face hU hE (fc_c₂ x _).symm⟩
      · have j1 := h3.2 (i2.face hU hE (fc_c₂ x _).symm)
        exact ⟨i1.face hU hE (fc_c₁ x _).symm, j1.face hU hE (fc_third x _).symm⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + k := ⟨(n - m).toNat, by omega⟩
  exact key k le_rfl

/-- All faces that `W` meets satisfy the claim. -/
theorem Same_all (hU : Un ω p) (hE : Ex ω p) (h : IsPathZ π)
    (hs : ∀ μ, side (μ * gm) ↔ side μ) (hc : ∀ μ, (side (μ * sg) ↔ side μ) ↔ μ ∉ pathEdges π)
    (hW : ((Gr B).induce (W : Set (Gam B))).Connected)
    (hS : ∀ n, Sig ω p (mv x (π n))) (hD : ¬ Dang ω p W)
    {μ : Lam} (hμ : μ ∈ pathEdges π) (hμW : mv x μ ∈ W) {v v' : Gam B} (hv : v ∈ W)
    (hvv : v' = v ∨ (Gr B).Adj v v') : Same ω p x side (mv x μ) v' := by
  have hl : Meets W x := ⟨_, hμW, mv_left _ _⟩
  have hμR : x.right * μ ∈ RH W := ⟨_, hμW, Or.inl rfl⟩
  have b1 : Same ω p x side (mv x μ) (mv x μ) := ⟨_, Or.inl rfl, .rfl, nsep_refl hE rfl⟩
  have b2 : Same ω p x side (mv x μ) (mv x (μ * sg)) :=
    ⟨mv x (μ * sg), Or.inr (by rw [mul_brg_eq, mv_mv]), .rfl, nsep_refl hE rfl⟩
  have hpath : ∀ ν ∈ pathEdges π, x.right * ν ∈ RH W → Same ω p x side (mv x μ) (mv x ν) ∧
      Same ω p x side (mv x μ) (mv x (ν * sg)) := by
    obtain ⟨m, hm⟩ := hμ
    have hmR : x.right * π m ∈ RH W := by
      rcases hm with rfl | rfl
      · exact hμR
      · rw [← mul_assoc] at hμR; exact RH_mul_sg.1 hμR
    have hm1 : Same ω p x side (mv x μ) (mv x (π m)) ∧
        Same ω p x side (mv x μ) (mv x (π m * sg)) := by
      rcases hm with rfl | rfl
      · exact ⟨b1, b2⟩
      · rw [mul_assoc, sg_mul_sg, mul_one] at b2; exact ⟨b2, b1⟩
    have main : ∀ n, x.right * π n ∈ RH W → Same ω p x side (mv x μ) (mv x (π n)) ∧
        Same ω p x side (mv x μ) (mv x (π n * sg)) := by
      intro n hn
      rcases le_total m n with hmn | hmn
      · exact Same_path_le hU hE h hs hc hW hl hmR hS hD hm1.1 hm1.2 hmn hn
      · have hr : ∀ k, rev π (-k) = π k * sg := fun k ↦ by rw [rev, neg_neg]
        have hr' : ∀ k, rev π (-k) * sg = π k := fun k ↦ by
          rw [hr, mul_assoc, sg_mul_sg, mul_one]
        have := Same_path_le (π := rev π) (m := -m) (n := -n) (e := mv x μ) hU hE h.rev hs
          (by rw [pathEdges_rev]; exact hc) hW hl
          (by rw [hr, ← mul_assoc]; exact RH_mul_sg.2 hmR) (fun n ↦ by
            have := sig_mul_brg.2 (hS (-n)); rwa [mul_brg_eq, mv_mv] at this) hD
          (by rw [hr]; exact hm1.2) (by rw [hr']; exact hm1.1) (neg_le_neg hmn)
          (by rw [hr, ← mul_assoc]; exact RH_mul_sg.2 hn)
        rw [hr', hr] at this
        exact this.symm
    rintro ν ⟨n, rfl | rfl⟩ hν
    · exact main n hν
    · rw [← mul_assoc] at hν
      have := main n (RH_mul_sg.1 hν)
      rw [mul_assoc, sg_mul_sg, mul_one]; exact this.symm
  have hstep : ∀ a ∈ W, ∀ b, (Gr B).Adj a b → Same ω p x side (mv x μ) a →
      Same ω p x side (mv x μ) b := by
    intro a ha b hab hJ
    rcases gr_adj.1 hab with h' | rfl
    · exact hJ.face hU hE (fc_eq_of_SA h')
    have haR : a.right ∈ RH W := ⟨a, ha, Or.inl rfl⟩
    have hns : (∀ ν ∈ pathEdges π, a ≠ mv x ν) → ¬ sep univ ω p (a * brg) a := fun hn hsep ↦ by
      obtain ⟨ν, h1, h2⟩ := sig_mem_path hU hE h hl (m := hμ.choose) (by
        rcases hμ.choose_spec with e | e
        · rw [← e]; exact hμR
        · rw [e, ← mul_assoc] at hμR; exact RH_mul_sg.1 hμR) hS hD haR ⟨a, ha, rfl⟩ (sep_symm hsep)
      exact hn ν h1 h2
    by_cases hal : a.left = x.left
    · obtain ⟨ν, rfl⟩ : ∃ ν, a = mv x ν := ⟨_, eq_mv hal⟩
      by_cases hν : ν ∈ pathEdges π
      · rw [mul_brg_eq, mv_mv]; exact (hpath ν hν haR).2
      · refine hJ.move hU hE ?_ (hns fun ν' h1 h2 ↦ hν (mv_inj.1 h2 ▸ h1))
        rw [mul_brg_eq, mv_mv, sd_mv x hs, sd_mv x hs]; exact ((hc ν).2 hν).symm
    · refine hJ.move hU hE (by unfold sd; rw [lab_mul_brg hal]) (hns fun ν _ h2 ↦ hal ?_)
      rw [h2, mv_left]
  have hv' := conn_induction hW (fun a ha b _ hab ↦ hstep a ha b hab) hμW hv b1
  rcases hvv with rfl | hvv
  · exact hv'
  · exact hstep v hv v' hvv hv'

end Core

end MinimalSpanningForests
