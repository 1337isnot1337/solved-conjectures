import Conjectures.NonElementaryGroupWithoutSimpleSections.LocalAction

/-!
# The length and the group `Y`

This file contains the length `ℓ` with (9.3), and the group `Y = ⟨W, F, f⟩`.  If `Y_(i)` is the subgroup of the
elements of `Y` that fix the component of `i` pointwise, then `Y/Y_(i)` is elementary (`elementary_YY_quotient`).
-/

namespace NonElementaryGroupWithoutSimpleSections

open Equiv X Topology Filter
open AmenableNonElementaryGroup hiding map_mul

/-! ### The length -/

/-- The counted letters `F ∪ {b^{±1}, c^{±1}, t^{±1}, f^{±1}}`. -/
def Letter (g : Perm X) : Prop :=
  (∃ e, g = FF e) ∨ g = pb ∨ g = pb⁻¹ ∨ g = pc ∨ g = pc⁻¹ ∨ g = pt ∨ g = pt⁻¹ ∨ g = pf ∨ g = pf⁻¹

/-- `Len n g`: there is a word for `g` in the elements of `W` and the counted letters that has exactly `n`
counted letters. -/
inductive Len : ℕ → Perm X → Prop
  | one : Len 0 1
  | mulW {n : ℕ} {w g : Perm X} : w ∈ W → Len n g → Len n (w * g)
  | mulL {n : ℕ} {s g : Perm X} : Letter s → Len n g → Len (n + 1) (s * g)

theorem Letter.mem_GS {s : Perm X} (h : Letter s) : s ∈ GS := by
  rcases h with ⟨e, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [FF_mem_GS e, pb_mem_GS, GS.inv_mem pb_mem_GS, pc_mem_GS, GS.inv_mem pc_mem_GS, pt_mem_GS,
    GS.inv_mem pt_mem_GS, pf_mem_GS, GS.inv_mem pf_mem_GS]

theorem Letter.inv {s : Perm X} (h : Letter s) : Letter s⁻¹ := by
  rcases h with ⟨e, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨e⁻¹, (map_inv FF e).symm⟩
  all_goals simp [Letter]

theorem Len.mem_GS {n : ℕ} {g : Perm X} (h : Len n g) : g ∈ GS := by
  induction h with
  | one => exact GS.one_mem
  | mulW hw _ ih => exact GS.mul_mem (W_le_GS hw) ih
  | mulL hs _ ih => exact GS.mul_mem hs.mem_GS ih

theorem Len.mul {m n : ℕ} {g h : Perm X} (hg : Len m g) (hh : Len n h) : Len (m + n) (g * h) := by
  induction hg with
  | one => simpa using hh
  | mulW hw _ ih => rw [mul_assoc]; exact .mulW hw ih
  | mulL hs _ ih => rw [mul_assoc, Nat.succ_add_eq_add_succ]; exact .mulL hs ih

theorem Len.inv {n : ℕ} {g : Perm X} (hg : Len n g) : Len n g⁻¹ := by
  induction hg with
  | one => simpa using Len.one
  | mulW hw _ ih =>
    rw [mul_inv_rev]
    exact ih.mul (n := 0) (by simpa using Len.mulW (W.inv_mem hw) .one)
  | mulL hs _ ih =>
    rw [mul_inv_rev]
    exact ih.mul (n := 1) (by simpa using Len.mulL hs.inv .one)

theorem exists_len {g : Perm X} (hg : g ∈ GS) : ∃ n, Len n g := by
  let H : Subgroup (Perm X) :=
    { carrier := {g | ∃ n, Len n g}
      one_mem' := ⟨0, .one⟩
      mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩
      inv_mem' := fun ⟨_, h⟩ => ⟨_, h.inv⟩ }
  have key : ∀ {s}, Letter s → s ∈ H := fun h => ⟨1, by simpa using Len.mulL h .one⟩
  exact GS_le (H := H) (fun w hw => ⟨0, by simpa using Len.mulW hw .one⟩) (fun e => key (.inl ⟨e, rfl⟩))
    (key (by simp [Letter])) (key (by simp [Letter])) (key (by simp [Letter])) (key (by simp [Letter])) hg

/-- The length `ℓ(g)`: the least number of counted letters in a word that represents `g`. -/
noncomputable def ell (g : GG) : ℕ := sInf {n | Len n (vl g)}

theorem len_ell (g : GG) : Len (ell g) (vl g) := Nat.sInf_mem (exists_len (vl_mem g))

/-- The group `⟨W, F, f⟩` as a subgroup of the group of all permutations of `X`. -/
def YS : Subgroup (Perm X) := Subgroup.closure ((W : Set (Perm X)) ∪ Set.range FF ∪ {pf})

theorem W_le_YS : W ≤ YS := fun _ h => Subgroup.subset_closure (.inl (.inl h))
theorem FF_mem_YS (e : Perm (Fin 3)) : FF e ∈ YS := Subgroup.subset_closure (.inl (.inr ⟨e, rfl⟩))
theorem pf_mem_YS : pf ∈ YS := Subgroup.subset_closure (.inr rfl)

/-- The labels of a counted letter are counted letters or trivial, and they are trivial if the letter is not in
`F ∪ {f^{±1}}`. -/
theorem Letter.labels {s : Perm X} (h : Letter s) (y : X) :
    (Letter (lab s y) ∨ lab s y = 1) ∧ (s ∈ YS ∨ lab s y = 1) := by
  have hf : ∀ y, Letter (lab pf y) ∨ lab pf y = 1 := by
    intro y
    by_cases hy : ∃ i, y = sp i 0
    · obtain ⟨i, rfl⟩ := hy
      rcases lab_pf_sp i with h | h | h | h | h <;> rw [h] <;> simp [Letter]
    · exact .inr (lab_pf_other fun l q _ h => hy ⟨_, h⟩)
  have htr : ∀ π k y, lab (tr π k)⁻¹ y = 1 := fun π k y => by rw [lab_inv (tr_mem _ _), lab_tr, inv_one]
  rcases h with ⟨e, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, .inl (FF_mem_YS e)⟩
    by_cases hy : y = X.star
    · exact .inl (.inl ⟨e, by rw [hy, lab_FF_star]⟩)
    · exact .inr (lab_FF_ne e hy)
  · exact ⟨.inr (lab_tr _ _ _), .inr (lab_tr _ _ _)⟩
  · exact ⟨.inr (htr _ _ _), .inr (htr _ _ _)⟩
  · exact ⟨.inr (lab_tr _ _ _), .inr (lab_tr _ _ _)⟩
  · exact ⟨.inr (htr _ _ _), .inr (htr _ _ _)⟩
  · exact ⟨.inr (lab_tr _ _ _), .inr (lab_tr _ _ _)⟩
  · exact ⟨.inr (htr _ _ _), .inr (htr _ _ _)⟩
  · exact ⟨hf y, .inl pf_mem_YS⟩
  · refine ⟨?_, .inl (YS.inv_mem pf_mem_YS)⟩
    rw [lab_inv pf_mem]
    exact (hf _).imp Letter.inv fun h => by rw [h, inv_one]

theorem Len.labels {n : ℕ} {g : Perm X} (hg : Len n g) (y : X) :
    ∃ m ≤ n, Len m (lab g y) ∧ (g ∈ YS ∨ m < n) := by
  induction hg with
  | one => exact ⟨0, le_rfl, by rw [lab_one]; exact .one, .inl YS.one_mem⟩
  | @mulW n w g hw hg ih =>
    obtain ⟨m, hm, h1, h2⟩ := ih
    refine ⟨m, hm, ?_, h2.imp_left (YS.mul_mem (W_le_YS hw))⟩
    rw [lab_mul (W_le_PP hw) (GS_le_PP hg.mem_GS)]
    exact .mulW (lab_mem_W hw _) h1
  | @mulL n s g hs hg ih =>
    obtain ⟨m, hm, h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := hs.labels (g y)
    have hl := lab_mul (GS_le_PP hs.mem_GS) (GS_le_PP hg.mem_GS) y
    by_cases h5 : lab s (g y) = 1
    · exact ⟨m, by omega, by rw [hl, h5, one_mul]; exact h1, .inr (by omega)⟩
    · refine ⟨m + 1, by omega, by rw [hl]; exact .mulL (h3.resolve_right h5) h1, ?_⟩
      exact h2.imp (YS.mul_mem (h4.resolve_right h5)) (by omega)

/-- The group `Y = ⟨W, F, f⟩` as a subgroup of `G`. -/
def YY : Subgroup GG := YS.comap vl

/-- (9.3), first part. -/
theorem ell_labG_le (g : GG) (y : X) : ell (labG g y) ≤ ell g := by
  obtain ⟨m, hm, h, -⟩ := (len_ell g).labels y
  exact (Nat.sInf_le h).trans hm

/-- (9.3), second part. -/
theorem ell_labG_lt {g : GG} (hg : g ∉ YY) (y : X) : ell (labG g y) < ell g := by
  obtain ⟨m, -, h, h'⟩ := (len_ell g).labels y
  exact (Nat.sInf_le h).trans_lt (h'.resolve_left hg)

/-! ### The group `Y` on one component -/

theorem WG_le_YY : WG ≤ YY := fun _ h => W_le_YS h

theorem isOpen_YY : IsOpen (YY : Set GG) := Subgroup.isOpen_mono WG_le_YY isOpen_WG

/-- Two-sided induction for the group `⟨W, F, f⟩`. -/
theorem YS_induction {p : Perm X → Prop} (hW : ∀ w ∈ W, p w) (hF : ∀ e, p (FF e)) (hf : p pf) (hf' : p pf⁻¹)
    (hm : ∀ g ∈ YS, ∀ h ∈ YS, p g → p h → p (g * h)) {g : Perm X} (hg : g ∈ YS) : p g := by
  suffices p g ∧ p g⁻¹ from this.1
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · rintro g ((hg | ⟨e, rfl⟩) | rfl)
    exacts [⟨hW g hg, hW _ (W.inv_mem hg)⟩, ⟨hF e, by rw [← map_inv]; exact hF _⟩, ⟨hf, hf'⟩]
  · exact ⟨hW 1 W.one_mem, by rw [inv_one]; exact hW 1 W.one_mem⟩
  · rintro g h hg hh ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨hm g hg h hh h1 h3, by
      rw [mul_inv_rev]; exact hm _ (YS.inv_mem hh) _ (YS.inv_mem hg) h4 h2⟩
  · rintro g - ⟨h1, h2⟩
    exact ⟨h2, by rwa [inv_inv]⟩

/-- `Y` acts trivially on `I`. -/
theorem YS_comp {g : Perm X} (hg : g ∈ YS) : ∀ x, comp (g x) = comp x := by
  refine YS_induction (p := fun g => ∀ x, comp (g x) = comp x) (fun w hw => W_comp hw) comp_FF comp_pf
    (fun x => ?_) (fun g _ h _ h1 h2 x => by rw [Perm.mul_apply, h1, h2]) hg
  rw [← comp_pf (pf⁻¹ x), app_inv]

/-- The group `Y_(i)` of all elements of `Y` that fix the component of `i` pointwise. -/
def Yi (i : Ix) : Subgroup YY where
  carrier := {g | ∀ x, comp x = i → vl g x = x}
  one_mem' x _ := by simp
  mul_mem' ha hb x hx := by simp [hb x hx, ha x hx]
  inv_mem' ha x hx := by
    rw [Subgroup.coe_inv, map_inv]; exact inv_fix (ha x hx)

instance normal_Yi (i : Ix) : (Yi i).Normal := by
  refine ⟨fun a ha h x hx => ?_⟩
  have := YS_comp (YS.inv_mem h.2) x
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, Perm.mul_apply]
  rw [ha _ (this.trans hx), app_inv]

theorem isClosed_Yi (i : Ix) : IsClosed (Yi i : Set YY) := by
  have : (Yi i : Set YY) = ⋂ (x : X) (_ : comp x = i), {g : YY | vl g x = x} := by
    ext g; simp only [Set.mem_iInter]; exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    (isClosed_discrete {x}).preimage ((continuous_evalG x).comp continuous_subtype_val)

theorem mk_eq_iff {i : Ix} {g h : YY} : (g : YY ⧸ Yi i) = h ↔ ∀ x, comp x = i → vl h x = vl g x := by
  rw [QuotientGroup.eq]
  refine forall₂_congr fun x _ => ?_
  rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, Perm.mul_apply]
  exact Equiv.symm_apply_eq (vl g)

/-- On the component of `i_*` every element of `Y` agrees with an element of `⟨W, F⟩`. -/
theorem exists_WbF {g : Perm X} (hg : g ∈ YS) : ∃ h ∈ WbF, ∀ x, comp x = ist → g x = h x := by
  have hWF : ∀ g ∈ (W : Set (Perm X)) ∪ Set.range FF, g ∈ WbF := fun g hg => by
    rw [← closure_W_F]; exact Subgroup.subset_closure hg
  have hf : ∀ x, comp x = ist → pf x = x := fun x hx => pf_ist hx
  refine YS_induction (p := fun g => ∃ h ∈ WbF, ∀ x, comp x = ist → g x = h x)
    (fun w hw => ⟨w, hWF w (.inl hw), fun _ _ => rfl⟩) (fun e => ⟨FF e, hWF _ (.inr ⟨e, rfl⟩), fun _ _ => rfl⟩)
    ⟨1, WbF.one_mem, hf⟩ ⟨1, WbF.one_mem, fun x hx => inv_fix (hf x hx)⟩ ?_ hg
  rintro g - h hh ⟨g', hg', h1⟩ ⟨h', hh', h2⟩
  refine ⟨g' * h', WbF.mul_mem hg' hh', fun x hx => ?_⟩
  rw [Perm.mul_apply, Perm.mul_apply, ← h2 x hx, h1 _ ((YS_comp hh x).trans hx)]

instance : TDLCSC YY := .of_isOpen isOpen_YY

/-- The case `i = i_*`: the group `Y/Y_(i)` is compact. -/
theorem compact_YY_quotient : CompactSpace (YY ⧸ Yi ist) := by
  let m : W × Perm (Fin 3) → YY ⧸ Yi ist := fun p =>
    ((⟨kap p.1, W_le_YS p.1.2⟩ * ⟨mkG (FF p.2) (FF_mem_GS p.2), FF_mem_YS p.2⟩ : YY) : YY ⧸ Yi ist)
  have hm : ∀ e, Continuous fun w : W => m (w, e) := fun e =>
    (isOpenQuotientMap_mk (Yi ist)).continuous.comp
      ((isOpenEmbedding_kap.continuous.subtype_mk _).mul
        (continuous_const (y := (⟨mkG (FF e) (FF_mem_GS e), FF_mem_YS e⟩ : YY))))
  have hc : IsCompact (⋃ e, Set.range fun w : W => m (w, e)) :=
    isCompact_iUnion fun e => isCompact_range (hm e)
  refine ⟨?_⟩
  convert hc using 1
  refine (Set.eq_univ_of_forall fun q => ?_).symm
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨_, ⟨w, hw, e, rfl⟩, h⟩ := exists_WbF g.2
  exact Set.mem_iUnion.2 ⟨e, ⟨w, hw.1⟩, mk_eq_iff.2 h⟩

/-- The case `i ≠ i_*`: the elements of `Y` normalise the restriction of `W` to the component of `i`. -/
theorem YS_conj {i : Ix} (hi : i ≠ ist) {g : Perm X} (hg : g ∈ YS) :
    ∀ w ∈ W, ∃ w' ∈ W, ∀ x, comp x = i → g (w x) = w' (g x) := by
  have key : ∀ g, Norm g → ∀ w ∈ W, ∃ w' ∈ W, ∀ x, comp x = i → g (w x) = w' (g x) := fun g hg w hw =>
    ⟨_, hg w hw, fun x _ => by rw [Perm.mul_apply, Perm.mul_apply, inv_app]⟩
  refine YS_induction (p := fun g => ∀ w ∈ W, ∃ w' ∈ W, ∀ x, comp x = i → g (w x) = w' (g x))
    (fun v hv => key v fun w hw => W.mul_mem (W.mul_mem hv hw) (W.inv_mem hv)) (fun e w hw => ?_)
    (key _ norm_pf) (key _ norm_pf_inv) ?_ hg
  · refine ⟨w, hw, fun x hx => ?_⟩
    rw [FF_ne_ist e (by rwa [W_comp hw, hx]), FF_ne_ist e (by rwa [hx])]
  · intro g _ h hh h1 h2 w hw
    obtain ⟨w', hw', h3⟩ := h2 w hw
    obtain ⟨w'', hw'', h4⟩ := h1 w' hw'
    refine ⟨w'', hw'', fun x hx => ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, h3 x hx, h4 _ ((YS_comp hh x).trans hx)]

/-- `Y/Y_(i)` is elementary. -/
theorem elementary_YY_quotient (i : Ix) : Elementary (YY ⧸ Yi i) := by
  have := TDLCSC.quotient (Yi i) (isClosed_Yi i)
  by_cases hi : i = ist
  · subst hi
    have := compact_YY_quotient
    exact .profinite _
  · let N : Subgroup (YY ⧸ Yi i) := (WG.subgroupOf YY).map (QuotientGroup.mk' (Yi i))
    have hN : N.Normal := by
      refine ⟨?_⟩
      rintro _ ⟨w, hw, rfl⟩ q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨w', hw', h⟩ := YS_conj hi g.2 _ hw
      refine ⟨⟨kap ⟨w', hw'⟩, W_le_YS hw'⟩, hw', ?_⟩
      change ((_ : YY) : YY ⧸ Yi i) = ((g * w * g⁻¹ : YY) : YY ⧸ Yi i)
      refine mk_eq_iff.2 fun x hx => ?_
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, Perm.mul_apply, vl_kap]
      change vl g (vl (YY.subtype w) _) = _
      rw [h _ ((YS_comp (YS.inv_mem g.2) x).trans hx), app_inv]
    have hNo : IsOpen (N : Set (YY ⧸ Yi i)) :=
      isOpen_map (isOpenQuotientMap_mk (Yi i)).isOpenMap (isOpen_WG.preimage continuous_subtype_val)
    have hNc : IsCompact (N : Set (YY ⧸ Yi i)) := by
      rw [Subgroup.coe_map]
      exact ((YY.isClosed_of_isOpen isOpen_YY).isClosedEmbedding_subtypeVal.isCompact_preimage
        isCompact_WG).image (isOpenQuotientMap_mk (Yi i)).continuous
    have : TDLCSC N := .of_isOpen hNo
    have : CompactSpace N := isCompact_iff_compactSpace.1 hNc
    exact .of_discrete_quotient hNo (.profinite _)

end NonElementaryGroupWithoutSimpleSections
