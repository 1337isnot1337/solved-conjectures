import Conjectures.NonElementaryGroupWithoutSimpleSections.TheGroup
import Conjectures.AmenableNonElementaryGroup.Elementary
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Topology.Algebra.Group.OpenMapping

/-!
# `G` is not elementary

`iota_sp_mem_GS`, `iota_ch_mem_GS` and `isClosedEmbedding_Phi` are Lemma 5: for a spine vertex `v` the homomorphisms `ι_v`,
`ι_{v[1]}`, `ι_{v[2]}` map `G` into itself, and the last two give an isomorphism of `G × G` onto a closed subgroup
of `G`.  `not_elementary_GG` is Section 6 of the written proof.
-/

namespace NonElementaryGroupWithoutSimpleSections

open Equiv X Topology Filter AmenableNonElementaryGroup

/-! ### Lemma 5 -/

/-- The elements of `G` with trivial labels. -/
def TT : Subgroup (Perm X) where
  carrier := {g | g ∈ GS ∧ ∀ y, lab g y = 1}
  one_mem' := ⟨GS.one_mem, lab_one⟩
  mul_mem' ha hb := ⟨GS.mul_mem ha.1 hb.1, fun y => by
    rw [lab_mul (GS_le_PP ha.1) (GS_le_PP hb.1), ha.2, hb.2, one_mul]⟩
  inv_mem' ha := ⟨GS.inv_mem ha.1, fun y => by rw [lab_inv (GS_le_PP ha.1), ha.2, inv_one]⟩

theorem pb_mem_TT : pb ∈ TT := ⟨pb_mem_GS, lab_tr _ _⟩
theorem pc_mem_TT : pc ∈ TT := ⟨pc_mem_GS, lab_tr _ _⟩
theorem pt_mem_TT : pt ∈ TT := ⟨pt_mem_GS, lab_tr _ _⟩

/-- The group `⟨b, c, t⟩` acts transitively on the spine vertices. -/
theorem exists_TT (x : Ix × ℤ) (y : Ix × ℤ) : ∃ g ∈ TT, g (sp x.1 x.2) = sp y.1 y.2 := by
  suffices h : ∀ x : Ix × ℤ, ∃ g ∈ TT, g (sp (0, 0) 0) = sp x.1 x.2 by
    obtain ⟨g, hg, h1⟩ := h x
    obtain ⟨g', hg', h2⟩ := h y
    exact ⟨g' * g⁻¹, TT.mul_mem hg' (TT.inv_mem hg), by rw [← h1, Perm.mul_apply, inv_app, h2]⟩
  -- a step in either direction preserves reachability
  have step : ∀ (s : Perm X), s ∈ TT → ∀ r : ℤ → X, (∀ n, s (r n) = r (n + 1)) →
      (∃ g ∈ TT, g (sp (0, 0) 0) = r 0) → ∀ n, ∃ g ∈ TT, g (sp (0, 0) 0) = r n := by
    intro s hs r hr h0 n
    induction n using Int.induction_on with
    | zero => exact h0
    | succ n ih =>
      obtain ⟨g, hg, h⟩ := ih
      exact ⟨s * g, TT.mul_mem hs hg, by rw [Perm.mul_apply, h, hr]⟩
    | pred n ih =>
      obtain ⟨g, hg, h⟩ := ih
      refine ⟨s⁻¹ * g, TT.mul_mem (TT.inv_mem hs) hg, ?_⟩
      have h1 : r (-n) = s (r (-n - 1)) := by rw [hr, sub_add_cancel]
      rw [Perm.mul_apply, h, h1, inv_app]
  rintro ⟨⟨l, q⟩, m⟩
  refine step pt pt_mem_TT (fun m => sp (l, q) m) (fun n => by simp [pt]) ?_ m
  refine step pb pb_mem_TT (fun l => sp (l, q) 0) (fun n => by simp [pb, shiftB]) ?_ l
  exact step pc pc_mem_TT (fun q => sp (0, q) 0) (fun n => by simp [pc, shiftC]) ⟨1, TT.one_mem, rfl⟩ q

theorem shiftB_conj (l : ℤ) : shiftB * shiftC l * shiftB⁻¹ = shiftC (l + 1) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Equiv.ext fun ⟨a, q⟩ => ?_
  by_cases h : a = l <;> simp [shiftB, shiftC, h]

/-- The elements `c_l = b^l c b^{-l}`. -/
theorem tr_shiftC_mem (l : ℕ) : tr (shiftC l) 0 ∈ GS := by
  induction l with
  | zero => exact pc_mem_GS
  | succ l ih =>
    have h : pb * tr (shiftC l) 0 * pb⁻¹ = tr (shiftC (l + 1 : ℕ)) 0 := by
      rw [pb, tr_inv, tr_mul, tr_mul, shiftB_conj]; simp
    rw [← h]
    exact GS.mul_mem (GS.mul_mem pb_mem_GS ih) (GS.inv_mem pb_mem_GS)

theorem lab_pf_nonneg (l : ℤ) {q q' : ℤ} (hq : 0 ≤ q) (hq' : 0 ≤ q') :
    lab pf (sp (l, q) 0) = lab pf (sp (l, q') 0) := by
  by_cases h : ∃ k : Fin 4, l = ((k : ℕ) : ℤ)
  · obtain ⟨k, rfl⟩ := h
    rw [lab_pf k hq, lab_pf k hq']
  · push Not at h
    have : ∀ q, lab pf (sp (l, q) 0) = 1 := fun q => lab_pf_other fun k q' _ h' =>
      h k (congrArg Prod.fst (sp_inj.1 h').1)
    rw [this, this]

theorem lab_pf_neg (l : ℤ) {q : ℤ} (hq : q < 0) : lab pf (sp (l, q) 0) = 1 :=
  lab_pf_other fun k q' hq' h => by
    have : q = q' := congrArg Prod.snd (sp_inj.1 h).1
    omega

/-- The displayed formula in the proof of Lemma 5: `f · c_l f⁻¹ c_l⁻¹ = ι_{(l, 0; a_0)}(s_l)`. -/
theorem pf_commutator (l : Fin 4) :
    pf * (tr (shiftC ((l : ℕ) : ℤ)) 0 * pf⁻¹ * (tr (shiftC ((l : ℕ) : ℤ)) 0)⁻¹) =
      iota (sp (((l : ℕ) : ℤ), 0) 0) (ps l) := by
  set c := tr (shiftC ((l : ℕ) : ℤ)) 0 with hc
  have hcP : c ∈ PP := tr_mem _ _
  have hci : ∀ y, lab (c * pf * c⁻¹) y = lab pf (c⁻¹ y) := fun y => by
    obtain ⟨z, rfl⟩ := c.surjective y
    rw [lab_conj hcP pf_mem, inv_app, hc, lab_tr, lab_tr]; simp
  have hP := conj_mem_PP hcP pf_mem
  have hs : ∀ i, (c * pf * c⁻¹) (sp i 0) = sp i 0 := fun i => by
    rw [Perm.mul_apply, Perm.mul_apply, hc, tr_inv, tr_sp, pf_fix (by simp), tr_sp]; simp
  suffices h : pf = iota (sp (((l : ℕ) : ℤ), 0) 0) (ps l) * (c * pf * c⁻¹) by
    rw [show c * pf⁻¹ * c⁻¹ = (c * pf * c⁻¹)⁻¹ by group, mul_inv_eq_iff_eq_mul]; exact h
  refine ext_labels pf_mem (PP.mul_mem (iota_mem _ _) hP) (fun i => ⟨0, ?_⟩) fun z => ?_
  · rw [Perm.mul_apply, hs, iota_sp _ (by simp), pf_fix (by simp)]
  rw [lab_mul (iota_mem _ _) hP, hci]
  by_cases hz : ∃ i, z = sp i 0
  · obtain ⟨⟨a, q⟩, rfl⟩ := hz
    rw [hs]
    by_cases ha : a = ((l : ℕ) : ℤ)
    · subst ha
      have h1 : c⁻¹ (sp (((l : ℕ) : ℤ), q) 0) = sp (((l : ℕ) : ℤ), q - 1) 0 := by
        refine (Equiv.symm_apply_eq c).2 ?_
        rw [hc, tr_sp]; simp [shiftC]
      rw [h1]
      rcases lt_trichotomy q 0 with hq | rfl | hq
      · rw [lab_iota_ne (fun h => by have := congrArg Prod.snd (sp_inj.1 h).1; simp only at this; omega),
          lab_pf_neg _ hq, lab_pf_neg _ (by omega), one_mul]
      · rw [lab_iota_self, lab_pf l le_rfl, lab_pf_neg _ (by omega), mul_one]
      · rw [lab_iota_ne (fun h => by have := congrArg Prod.snd (sp_inj.1 h).1; simp only at this; omega),
          lab_pf_nonneg _ hq.le (show 0 ≤ q - 1 by omega), one_mul]
    · have h1 : c⁻¹ (sp (a, q) 0) = sp (a, q) 0 := by
        refine (Equiv.symm_apply_eq c).2 ?_
        rw [hc, tr_sp]; simp [shiftC, ha]
      rw [h1, lab_iota_ne (fun h => ha (congrArg Prod.fst (sp_inj.1 h).1)), one_mul]
  · push Not at hz
    have h1 : ∀ i, c⁻¹ z ≠ sp i 0 := fun i h => hz _ (by rw [← app_inv c z, h, hc, tr_sp, add_zero])
    rw [lab_iota_ne fun h => hz (((l : ℕ) : ℤ), 0)
      ((c * pf * c⁻¹).injective (h.trans (hs _).symm))]
    rw [lab_pf_other fun l q _ => hz _, lab_pf_other fun l q _ => h1 _, one_mul]

/-- If `v` is a spine vertex, then `ι_v(G) ≤ G`. -/
theorem iota_sp_mem_GS (i : Ix) (m : ℤ) {h : Perm X} (hh : h ∈ GS) : iota (sp i m) h ∈ GS := by
  have hconj : ∀ (j : Ix) (k : ℤ) (s : Perm X), iota (sp j k) s ∈ GS → iota (sp i m) s ∈ GS := by
    intro j k s hs
    obtain ⟨g, hg, h1⟩ := exists_TT (j, k) (i, m)
    have := iota_conj_of_trivial (GS_le_PP hg.1) hg.2 (sp j k) s
    rw [h1] at this
    rw [← this]
    exact GS.mul_mem (GS.mul_mem hg.1 hs) (GS.inv_mem hg.1)
  have hs : ∀ l : Fin 4, iota (sp i m) (ps l) ∈ GS := fun l => hconj (((l : ℕ) : ℤ), 0) 0 _ (by
    rw [← pf_commutator]
    have hc := tr_shiftC_mem (l : ℕ)
    exact GS.mul_mem pf_mem_GS (GS.mul_mem (GS.mul_mem hc (GS.inv_mem pf_mem_GS)) (GS.inv_mem hc)))
  exact GS_le (H := GS.comap (iotaHom (sp i m))) (fun w hw => W_le_GS (iota_mem_W _ hw))
    (fun e => hconj ist 0 _ (by
      have := FF_eq_iota e
      rw [X.star] at this
      rw [← this]; exact FF_mem_GS e)) (hs 0) (hs 1) (hs 2) (hs 3) hh

/-- If `v` is a spine vertex and `ξ ∈ Ξ`, then `ι_{v[ξ]}(G) ≤ G`. -/
theorem iota_ch_mem_GS (i : Ix) (m : ℤ) (a : Fin 3) {h : Perm X} (hh : h ∈ GS) :
    iota (ch (sp i m) (xi a)) h ∈ GS := by
  let e : Perm (Fin 3) := swap 0 a
  have hg := iota_sp_mem_GS i m (FF_mem_GS e)
  have h1 : iota (sp i m) (FF e) (ch (sp i m) o) = ch (sp i m) (xi a) := by
    rw [iota_ch, ← xi_zero, FF_xi, swap_apply_left]
  have h2 := iota_conj (iota_mem (sp i m) (FF e)) (y := ch (sp i m) o) (fun z ⟨n, hn⟩ => by
    refine lab_iota_ne (fun hz => ?_) _
    have := congrArg ht hn
    rw [hz, ht_iter, ht_ch] at this; omega) h
  rw [h1] at h2
  rw [← h2]
  refine GS.mul_mem (GS.mul_mem hg ?_) (GS.inv_mem hg)
  rw [ch_spine]; exact iota_sp_mem_GS _ _ hh

section Phi

variable {y : X} (hy : ∀ h ∈ GS, iota y h ∈ GS)

/-- `ι_y` as a homomorphism from `G` to `G`. -/
noncomputable def iG : GG →* GG where
  toFun g := mkG (iota y (vl g)) (hy _ (vl_mem g))
  map_one' := vl_injective (by simp)
  map_mul' g h := vl_injective (by simp [iota_mul])

@[simp] theorem vl_iG (g : GG) : vl (iG hy g) = iota y (vl g) := rfl

theorem continuous_iG : Continuous (iG hy) := by
  classical
  refine continuous_of_W _ ?_
  have h1 : Continuous fun w : W => kap (wl fun z => if z = y then w else 1) := by
    refine isOpenEmbedding_kap.continuous.comp (continuous_wl.comp (continuous_pi fun z => ?_))
    by_cases hz : z = y
    · simp only [hz, ite_true]; exact continuous_id
    · simp only [hz, ite_false]; exact continuous_const
  convert h1 using 2 with w
  refine vl_injective ?_
  rw [vl_iG, vl_kap, vl_kap]
  refine W_ext (iota_mem_W _ w.2) (Subtype.property _) fun z => ?_
  rw [lab_wl]
  by_cases hz : z = y
  · rw [hz, lab_iota_self, ite_eq_left rfl]
  · rw [lab_iota_ne hz, ite_eq_right hz]; rfl

end Phi

/-- `ι_y(h)` and `ι_z(h')` commute if `z` is another child of the parent of `y`. -/
theorem iota_commute {v a b : X} (hab : a ≠ b) {h h' : Perm X} :
    Commute (iota (ch v a) h) (iota (ch v b) h') := by
  have h1 := iota_conj (iota_mem (ch v a) h) (y := ch v b) (fun z ⟨n, hn⟩ => by
    refine lab_iota_ne (fun hz => ?_) _
    rw [hz] at hn
    have h2 := congrArg ht hn
    rw [ht_iter, ht_ch, ht_ch] at h2
    obtain rfl : n = 0 := by omega
    exact hab (ch_inj.1 hn).2) h'
  rw [iota_fix_of_le h (by simp)] at h1
  exact mul_inv_eq_iff_eq_mul.1 h1

/-- The homomorphism `(h, h') ↦ ι_{v[1]}(h) ι_{v[2]}(h')` from `G × G` to `G` for `v = (i; a_m)`. -/
noncomputable def Phi (i : Ix) (m : ℤ) : GG × GG →* GG :=
  (iG fun _ => iota_ch_mem_GS i m 1).noncommCoprod (iG fun _ => iota_ch_mem_GS i m 2) fun g h =>
    vl_injective (by simpa using! (iota_commute one_ne_two).eq)

theorem vl_Phi (i : Ix) (m : ℤ) (h h' : GG) :
    vl (Phi i m (h, h')) = iota (ch (sp i m) one) (vl h) * iota (ch (sp i m) two) (vl h') := by
  simp [Phi]

theorem labG_Phi (i : Ix) (m : ℤ) (p : GG × GG) :
    (labG (Phi i m p) (ch (sp i m) one), labG (Phi i m p) (ch (sp i m) two)) = p := by
  obtain ⟨h, h'⟩ := p
  have h1 : ch (sp i m) one ≠ ch (sp i m) two := fun h => one_ne_two (ch_inj.1 h).2
  refine Prod.ext (vl_injective ?_) (vl_injective ?_)
  · rw [vl_labG, vl_Phi, lab_mul (iota_mem _ _) (iota_mem _ _), iota_fix_of_le _ (by simp), lab_iota_self,
      lab_iota_ne h1, mul_one]
  · rw [vl_labG, vl_Phi, lab_mul (iota_mem _ _) (iota_mem _ _), iota_self, lab_iota_self,
      lab_iota_ne h1.symm, one_mul]

/-- **Lemma 5**: `(h, h') ↦ ι_{v[1]}(h) ι_{v[2]}(h')` is an isomorphism of topological groups from `G × G` onto a
closed subgroup of `G`. -/
theorem isClosedEmbedding_Phi (i : Ix) (m : ℤ) : IsClosedEmbedding (Phi i m) := by
  refine Function.LeftInverse.isClosedEmbedding
    (f := fun g : GG => (labG g (ch (sp i m) one), labG g (ch (sp i m) two))) (labG_Phi i m) ?_ ?_
  · exact (continuous_labG _).prodMk (continuous_labG _)
  · have : Continuous fun p : GG × GG => iG (fun _ => iota_ch_mem_GS i m 1) p.1 *
        iG (fun _ => iota_ch_mem_GS i m 2) p.2 :=
      ((continuous_iG _).comp continuous_fst).mul ((continuous_iG _).comp continuous_snd)
    exact this

/-! ### Section 6 -/

/-- Every open normal subgroup of `G` contains `ι_v(W)` for all vertices `v = (i; a_0)`. -/
theorem iota_mem_res (i : Ix) {w : Perm X} (hw : w ∈ W) :
    mkG (iota (sp i 0) w) (iota_sp_mem_GS i 0 (W_le_GS hw)) ∈ Res GG := by
  refine mem_res.2 fun N hN hNo => ?_
  -- a finite set `E` of vertices such that `N` contains all `w ∈ W` with trivial labels on `E`
  have h1 : (kap ∘ wl) ⁻¹' (N : Set GG) ∈ 𝓝 (1 : X → W) := by
    refine (isOpenEmbedding_kap.continuous.comp continuous_wl).continuousAt.preimage_mem_nhds
      (hNo.mem_nhds ?_)
    have : wl 1 = 1 := Subtype.ext (W_ext (Subtype.property _) W.one_mem fun y => by
      rw [lab_wl]; exact (lab_one y).symm)
    simp [this, N.one_mem]
  rw [nhds_pi, mem_pi] at h1
  obtain ⟨E, hE, t, ht', hEt⟩ := h1
  obtain ⟨j, hj⟩ : ∃ j : Ix, sp j 0 ∉ E := by
    by_contra hc
    push Not at hc
    exact Set.infinite_univ (α := Ix) (((hE.preimage
      (f := fun j : Ix => sp j 0) (fun a _ b _ h => (sp_inj.1 h).1)).subset fun j _ => hc j))
  classical
  have h2 : mkG (iota (sp j 0) w) (iota_sp_mem_GS j 0 (W_le_GS hw)) ∈ N := by
    have h3 : (fun z => if z = sp j 0 then (⟨w, hw⟩ : W) else 1) ∈ (kap ∘ wl) ⁻¹' (N : Set GG) := by
      refine hEt fun z hz => ?_
      have : z ≠ sp j 0 := fun h => hj (h ▸ hz)
      simp only [this, ite_false]
      exact mem_of_mem_nhds (ht' z)
    suffices h4 : mkG (iota (sp j 0) w) (iota_sp_mem_GS j 0 (W_le_GS hw)) =
        kap (wl fun z => if z = sp j 0 then ⟨w, hw⟩ else 1) by rw [h4]; exact h3
    refine vl_injective ?_
    change iota (sp j 0) w = (wl _ : Perm X)
    refine W_ext (iota_mem_W _ hw) (wl _).2 fun z => ?_
    rw [lab_wl]
    by_cases hz : z = sp j 0
    · rw [hz, lab_iota_self, ite_eq_left rfl]
    · rw [lab_iota_ne hz, ite_eq_right hz]; rfl
  obtain ⟨g, hg, hgj⟩ := exists_TT (j, 0) (i, 0)
  convert hN.conj_mem _ h2 (mkG g hg.1) using 1
  refine vl_injective ?_
  simp only [vl_mkG, map_mul, map_inv]
  rw [iota_conj_of_trivial (GS_le_PP hg.1) hg.2, hgj]

/-- The transposition of `1` and `2` in `F_0`. -/
def eu : Perm (Fin 3) := swap 1 2

/-- (6.1): `ι_{v[2]}(h) ι_{v[1]}(h⁻¹) ∈ Res(G)` for `v = (i; a_0)`. -/
theorem Phi_mem_res (i : Ix) (h : GG) : Phi i 0 (h⁻¹, h) ∈ Res GG := by
  have hu : FF eu ∈ W := FF_mem_W_iff.2 (by decide)
  have h1 := iota_mem_res i hu
  set u := mkG (iota (sp i 0) (FF eu)) (iota_sp_mem_GS i 0 (W_le_GS hu)) with hudef
  let k : GG := iG (fun _ => iota_ch_mem_GS i 0 1) h
  have h2 : u * (k * u⁻¹ * k⁻¹) ∈ Res GG :=
    (Res GG).mul_mem h1 (res_normal.conj_mem _ ((Res GG).inv_mem h1) k)
  convert h2 using 1
  refine vl_injective ?_
  have h3 : iota (sp i 0) (FF eu) * iota (ch (sp i 0) one) (vl h) * (iota (sp i 0) (FF eu))⁻¹ =
      iota (ch (sp i 0) two) (vl h) := by
    have h5 := iota_conj (iota_mem (sp i 0) (FF eu)) (y := ch (sp i 0) one) (fun z ⟨n, hn⟩ => by
      refine lab_iota_ne (fun hz => ?_) _
      have := congrArg ht hn
      rw [hz, ht_iter, ht_ch] at this; omega) (vl h)
    rw [h5, iota_ch, ← xi_one, FF_xi]; rfl
  rw [vl_Phi, map_inv, iota_inv]
  have h4 : vl (u * (k * u⁻¹ * k⁻¹)) = iota (sp i 0) (FF eu) * iota (ch (sp i 0) one) (vl h) *
      (iota (sp i 0) (FF eu))⁻¹ * (iota (ch (sp i 0) one) (vl h))⁻¹ := by
    simp only [map_mul, map_inv, hudef, vl_mkG, k, vl_iG, mul_assoc]
    rfl
  rw [h4, h3, ← iota_inv]
  exact (iota_commute one_ne_two).eq

instance : Nontrivial GG := ⟨mkG pt pt_mem_GS, 1, fun h => by
  have h1 : pt (sp ist 0) = sp ist 0 := by rw [show pt = 1 from congrArg vl h]; rfl
  rw [pt, tr_sp] at h1
  have := (sp_inj.1 h1).2
  omega⟩

/-- **Section 6**: `G` is not elementary. -/
theorem not_elementary_GG : ¬ Elementary GG := by
  intro hE
  have hr := hE.ranked
  -- the group `Q` of all `(h, h')` with `ι_{v[1]}(h) ι_{v[2]}(h') ∈ Res(G)`
  let Q : Subgroup (GG × GG) := (Res GG).comap (Phi ist 0)
  have hQ : IsClosed (Q : Set (GG × GG)) := res_closed.preimage (isClosedEmbedding_Phi ist 0).continuous
  have : LocallyCompactSpace Q := hQ.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SigmaCompactSpace Q := hQ.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  -- `G` is a quotient of `Q`
  let q : Q →* GG := (MonoidHom.snd GG GG).comp Q.subtype
  have hq : Continuous q := continuous_snd.comp continuous_subtype_val
  have hqs : Function.Surjective q := fun h => ⟨⟨(h⁻¹, h), Phi_mem_res ist h⟩, rfl⟩
  have hqo : IsOpenQuotientMap q := ⟨hqs, hq, q.isOpenMap_of_sigmaCompact hqs hq⟩
  have : TDLC Q := (TDLCSC.of_isClosedEmbedding ((Phi ist 0).comp Q.subtype)
    ((isClosedEmbedding_Phi ist 0).comp hQ.isClosedEmbedding_subtypeVal)).toTDLC
  -- `Q` embeds in `Res(G)`
  let T : GG →* (⊤ : Subgroup GG) := Subgroup.topEquiv.symm.toMonoidHom
  have hT : Continuous T := continuous_id.subtype_mk _
  let ψ : Q →* Res (⊤ : Subgroup GG) :=
    ((T.comp (Phi ist 0)).comp Q.subtype).codRestrict _ fun x => res_map hT x.2
  have hψ : Continuous ψ :=
    ((hT.comp (isClosedEmbedding_Phi ist 0).continuous).comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective ψ := fun x y h => Subtype.ext ((isClosedEmbedding_Phi ist 0).injective
    (congrArg (fun z : Res (⊤ : Subgroup GG) => ((z : (⊤ : Subgroup GG)) : GG)) h))
  have : TDLC (⊤ : Subgroup GG) := .of_isOpen isOpen_univ
  have hR : Ranked (Res (⊤ : Subgroup GG)) := hr.res
  have h1 := xi_le_of_quotient (hR.of_injective ψ hψ hinj) q hqo
  have h2 := xi_le_of_injective hR ψ hψ hinj
  have h3 := xi_res_lt hr (O := ⊤) isOpen_univ
    (cg_GG.of_surjective T hT Subgroup.topEquiv.symm.surjective)
  exact absurd (h1.trans h2) (not_le.2 h3)

end NonElementaryGroupWithoutSimpleSections
