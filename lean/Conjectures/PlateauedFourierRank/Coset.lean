import Conjectures.PlateauedFourierRank.Fibres

/-!
# Restriction to cosets of `L_C` (Section 5 of the proof)
-/


open Module Finset

noncomputable section

open Classical

namespace PlateauedFourierRank

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

local notation "V" => Dual (ZMod 2) G

/-! ### Stable finsets -/

theorem coset_card (W : Submodule (ZMod 2) G) (x : G) :
    ((fs W).image (x + ·)).card = (fs W).card :=
  Finset.card_image_of_injective _ (add_right_injective x)

theorem stable_dvd (W : Submodule (ZMod 2) G) (s : Finset G) (g : G → ℤ)
    (hs : ∀ x ∈ s, ∀ t ∈ W, x + t ∈ s) (hg : ∀ x ∈ s, ∀ t ∈ W, g (x + t) = g x) :
    ((fs W).card : ℤ) ∣ ∑ x ∈ s, g x := by
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · subst h; simp
    set c := (fs W).image (x + ·)
    have hcs : c ⊆ s := by
      intro y hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
      exact hs x hx t (mem_fs.mp ht)
    have hxc : x ∈ c := Finset.mem_image.mpr ⟨0, by simp, by simp⟩
    have hsub : s \ c ⊂ s := Finset.sdiff_ssubset hcs ⟨x, hxc⟩
    have hstab : ∀ y ∈ s \ c, ∀ t ∈ W, y + t ∈ s \ c := by
      intro y hy t ht
      rw [Finset.mem_sdiff] at hy ⊢
      refine ⟨hs y hy.1 t ht, fun hyc => hy.2 ?_⟩
      obtain ⟨t', ht', he⟩ := Finset.mem_image.mp hyc
      have he' : x + t' = y + t := he
      refine Finset.mem_image.mpr ⟨t' + t, mem_fs.mpr (W.add_mem (mem_fs.mp ht') ht), ?_⟩
      show x + (t' + t) = y
      rw [← add_assoc, he', add_add_cancel_right']
    have h1 := ih (s \ c) hsub hstab (fun y hy t ht => hg y (Finset.mem_sdiff.mp hy).1 t ht)
    have h2 : ∑ y ∈ c, g y = (fs W).card * g x := by
      rw [Finset.sum_image (fun t _ t' _ h => add_left_cancel h)]
      rw [Finset.sum_congr rfl (fun t ht => hg x hx t (mem_fs.mp ht))]
      simp
    rw [← Finset.sum_sdiff hcs, h2]
    exact dvd_add h1 (dvd_mul_right _ _)

theorem stable_card {β : Type} [DecidableEq β] (W : Submodule (ZMod 2) G) (s : Finset G) (key : G → β)
    (hs : ∀ x ∈ s, ∀ t ∈ W, x + t ∈ s) (hk : ∀ x ∈ s, ∀ t ∈ W, key (x + t) = key x) :
    (s.image key).card * (fs W).card ≤ s.card := by
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · subst h; simp
    set c := (fs W).image (x + ·)
    have hcs : c ⊆ s := by
      intro y hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
      exact hs x hx t (mem_fs.mp ht)
    have hxc : x ∈ c := Finset.mem_image.mpr ⟨0, by simp, by simp⟩
    have hsub : s \ c ⊂ s := Finset.sdiff_ssubset hcs ⟨x, hxc⟩
    have hstab : ∀ y ∈ s \ c, ∀ t ∈ W, y + t ∈ s \ c := by
      intro y hy t ht
      rw [Finset.mem_sdiff] at hy ⊢
      refine ⟨hs y hy.1 t ht, fun hyc => hy.2 ?_⟩
      obtain ⟨t', ht', he⟩ := Finset.mem_image.mp hyc
      have he' : x + t' = y + t := he
      refine Finset.mem_image.mpr ⟨t' + t, mem_fs.mpr (W.add_mem (mem_fs.mp ht') ht), ?_⟩
      show x + (t' + t) = y
      rw [← add_assoc, he', add_add_cancel_right']
    have h1 := ih (s \ c) hsub hstab (fun y hy t ht => hk y (Finset.mem_sdiff.mp hy).1 t ht)
    have himg : s.image key ⊆ insert (key x) ((s \ c).image key) := by
      intro b hb
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      by_cases hyc : y ∈ c
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hyc
        rw [hk x hx t (mem_fs.mp ht)]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyc⟩, rfl⟩)
    have h2 := Finset.card_le_card himg
    have h3 := Finset.card_insert_le (key x) ((s \ c).image key)
    have h4 : s.card = c.card + (s \ c).card := by
      rw [← Finset.card_sdiff_add_card_eq_card hcs]; ring
    rw [coset_card] at h4
    calc (s.image key).card * (fs W).card ≤ (((s \ c).image key).card + 1) * (fs W).card :=
          Nat.mul_le_mul_right _ (le_trans h2 h3)
      _ = ((s \ c).image key).card * (fs W).card + (fs W).card := by ring
      _ ≤ (s \ c).card + (fs W).card := Nat.add_le_add_right h1 _
      _ = s.card := by omega

theorem two_cosets_le (W : Submodule (ZMod 2) G) (s : Finset G) (hs : ∀ x ∈ s, ∀ t ∈ W, x + t ∈ s)
    {x y : G} (hx : x ∈ s) (hy : y ∈ s) (hxy : x + y ∉ W) : 2 * (fs W).card ≤ s.card := by
  have hd : Disjoint ((fs W).image (x + ·)) ((fs W).image (y + ·)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨t', ht', he⟩ := Finset.mem_image.mp hz2
    apply hxy
    have he' : y + t' = x + t := he
    have : x + y = t + t' := by
      apply eq_of_add_eq_zero'
      have : x + y + (t + t') = (x + t) + (y + t') := by abel
      rw [this, he', add_self']
    rw [this]; exact W.add_mem (mem_fs.mp ht) (mem_fs.mp ht')
  have hsub : (fs W).image (x + ·) ∪ (fs W).image (y + ·) ⊆ s := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h <;> obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    · exact hs x hx t (mem_fs.mp ht)
    · exact hs y hy t (mem_fs.mp ht)
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, coset_card, coset_card] at this
  omega

/-! ### Component data -/

variable {a : G → ℤ} (hspan : Spans a) (hper : HasPeriods a) {C : Finset G} (hC : IsComp a C)
  {x0 : G} (hx0 : x0 ∈ C)

variable (a) in
/-- The affine set `E_C` of inputs on which the component is active. -/
def Eset (C : Finset G) (x0 : G) (φ : V) : Prop := ∀ t ∈ T a C, sgn (φ t) = lam a x0 t

include hspan hper hC hx0 in
theorem IsComp.indicator (φ : V) :
    ∑ t ∈ fs (T a C), lam a x0 t * sgn (φ t) =
      if Eset a C x0 φ then ((fs (T a C)).card : ℤ) else 0 := by
  rw [sum_char (T a C) (fun t => lam a x0 t * sgn (φ t))]
  · congr 1
    apply propext
    constructor
    · intro h t ht
      have h1 := h t ht
      rcases hC.lam_pm hx0 ht with hl | hl <;> rcases sgn_pm (φ t) with hs | hs <;>
        simp_all
    · intro h t ht
      rw [h t ht]
      rcases hC.lam_pm hx0 ht with hl | hl <;> rw [hl] <;> norm_num
  · intro s hs t ht
    simp only [map_add, sgn_add, hC.lam_mul hspan hper hx0 hs ht]; ring
  · intro t ht
    rcases hC.lam_pm hx0 ht with hl | hl <;> rcases sgn_pm (φ t) with hs | hs <;>
      simp [hl, hs]

include hspan hper hC hx0 in
theorem IsComp.term_invariant {φ : V} (hE : Eset a C x0 φ) {x : G} (hx : x ∈ C) {t : G}
    (ht : t ∈ T a C) : a (x + t) * sgn (φ (x + t)) = a x * sgn (φ x) := by
  rw [hC.lam_spec hspan hper hx0 ht hx, map_add, sgn_add, hE t ht]
  have : lam a x0 t * lam a x0 t = 1 := by
    rcases hC.lam_pm hx0 ht with hl | hl <;> rw [hl] <;> norm_num
  linear_combination (a x * sgn (φ x)) * this

include hspan hper hC hx0 in
theorem IsComp.fibre_sum {φ : V} (hE : Eset a C x0 φ) {x : G} (hx : x ∈ C) :
    ∑ x' ∈ C.filter (fun x' => Kills a C (x + x')), a x' * sgn (φ x') =
      (fs (T a C)).card * (a x * sgn (φ x)) := by
  have hset : C.filter (fun x' => Kills a C (x + x')) = (fs (T a C)).image (x + ·) := by
    ext x'
    simp only [Finset.mem_filter, Finset.mem_image, mem_fs]
    constructor
    · rintro ⟨hx', hk⟩
      exact ⟨x + x', hC.mem_T_of_fibre hspan hper hx hx' hk, add_add_cancel_left' x x'⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht.2 x hx, by rw [add_add_cancel_left']; exact ht.1⟩
  rw [hset, Finset.sum_image (fun t _ t' _ h => add_left_cancel h)]
  rw [Finset.sum_congr rfl (fun t ht => hC.term_invariant hspan hper hx0 hE hx (mem_fs.mp ht))]
  simp

theorem sum_L_sgn (C : Finset G) (g : G) :
    ∑ ψ ∈ fs (L a C), sgn (ψ g) = if Kills a C g then ((fs (L a C)).card : ℤ) else 0 := by
  have := sum_sgn_linear (L a C) (ev g)
  simp only [ev_apply] at this
  rw [this]; exact if_congr Iff.rfl rfl rfl

variable (a) in
/-- The part of the function on a coset of `L_C` coming from frequencies outside `C`. -/
def bpart (C : Finset G) (φ : V) : ℤ := ∑ x ∈ univ.filter (· ∉ C), a x * sgn (φ x)

variable (a) in
/-- The part coming from `C`, as a function of `ψ ∈ L_C`. -/
def Apart (C : Finset G) (φ ψ : V) : ℤ := ∑ x ∈ C, a x * sgn (φ x) * sgn (ψ x)

include hspan hper hC in
theorem IsComp.spec_split (φ : V) {ψ : V} (hψ : ψ ∈ L a C) :
    spec a (φ + ψ) = bpart a C φ + Apart a C φ ψ := by
  unfold spec bpart Apart
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ C), add_comm]
  congr 1
  · refine Finset.sum_congr rfl (fun x hx => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_cases hax : a x = 0
    · simp [hax]
    · rw [LinearMap.add_apply, sgn_add, hC.kills_of_not_mem hspan hper hax hx ψ hψ]; simp
  · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [LinearMap.add_apply, sgn_add]; ring

include hspan hper hC hx0 in
theorem IsComp.sum_Apart_sgn {φ : V} (hE : Eset a C x0 φ) {x1 : G} (hx1 : x1 ∈ C) :
    ∑ ψ ∈ fs (L a C), Apart a C φ ψ * sgn (ψ x1) =
      (fs (L a C)).card * ((fs (T a C)).card * (a x1 * sgn (φ x1))) := by
  unfold Apart
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ x ∈ C, ∑ ψ ∈ fs (L a C), a x * sgn (φ x) * sgn (ψ x) * sgn (ψ x1) =
      a x * sgn (φ x) * (if Kills a C (x1 + x) then ((fs (L a C)).card : ℤ) else 0) := by
    intro x _
    rw [← sum_L_sgn C (x1 + x), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ψ _ => ?_)
    rw [map_add, sgn_add]; ring
  rw [Finset.sum_congr rfl this]
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← hC.fibre_sum hspan hper hx0 hE hx1, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

include hspan hper hC hx0 in
theorem IsComp.Apart_nonconst {φ : V} (hE : Eset a C x0 φ) :
    ∃ ψ ∈ L a C, Apart a C φ ψ ≠ Apart a C φ 0 := by
  by_contra h
  push Not at h
  have h1 := hC.sum_Apart_sgn hspan hper hx0 hE hx0
  rw [Finset.sum_congr rfl (fun ψ hψ => by rw [h ψ (mem_fs.mp hψ)]), ← Finset.mul_sum,
    sum_L_sgn, ite_eq_right (hC.not_kills hspan hper hx0), mul_zero] at h1
  have hL : (0 : ℤ) < (fs (L a C)).card := by exact_mod_cast fs_card_pos _
  have hT : (0 : ℤ) < (fs (T a C)).card := by exact_mod_cast fs_card_pos _
  have := mul_ne_zero (mul_ne_zero hL.ne' hT.ne') (mul_ne_zero (hC.supp hx0).1 (sgn_ne_zero (φ x0)))
  exact this (by linear_combination -h1)

include hspan hper hC hx0 in
/-- Parseval on a coset of `L_C`. -/
theorem IsComp.coset_parseval {Q : ℕ} (hsign : IsSign Q a) {φ : V} (hE : Eset a C x0 φ) :
    (Q : ℤ) * Q = bpart a C φ * bpart a C φ + (fs (T a C)).card * ∑ x ∈ C, a x * a x := by
  have hL : (0 : ℤ) < (fs (L a C)).card := by exact_mod_cast fs_card_pos _
  have htot : ∑ ψ ∈ fs (L a C), spec a (φ + ψ) * spec a (φ + ψ) = (fs (L a C)).card * ((Q : ℤ) * Q) := by
    rw [Finset.sum_congr rfl (fun ψ _ => hsign.sq (φ + ψ))]; simp
  rw [Finset.sum_congr rfl (fun ψ hψ => by rw [hC.spec_split hspan hper φ (mem_fs.mp hψ)])] at htot
  -- expand
  have hA : ∑ ψ ∈ fs (L a C), Apart a C φ ψ = 0 := by
    unfold Apart
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [← Finset.mul_sum, sum_L_sgn, ite_eq_right (hC.not_kills hspan hper hx), mul_zero]
  have hAA : ∑ ψ ∈ fs (L a C), Apart a C φ ψ * Apart a C φ ψ =
      (fs (L a C)).card * ((fs (T a C)).card * ∑ x ∈ C, a x * a x) := by
    have : ∀ ψ, Apart a C φ ψ * Apart a C φ ψ = ∑ x1 ∈ C, Apart a C φ ψ * sgn (ψ x1) * (a x1 * sgn (φ x1)) := by
      intro ψ
      have e : Apart a C φ ψ = ∑ x1 ∈ C, a x1 * sgn (φ x1) * sgn (ψ x1) := rfl
      calc Apart a C φ ψ * Apart a C φ ψ
          = Apart a C φ ψ * ∑ x1 ∈ C, a x1 * sgn (φ x1) * sgn (ψ x1) := by rw [← e]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x1 _ => by ring)
    rw [Finset.sum_congr rfl (fun ψ _ => this ψ), Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun x1 hx1 => by rw [hC.sum_Apart_sgn hspan hper hx0 hE hx1])]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x1 _ => ?_)
    have := sgn_mul_self (φ x1)
    linear_combination ((fs (L a C)).card * (fs (T a C)).card * (a x1 * a x1) : ℤ) * this
  have expand : ∑ ψ ∈ fs (L a C), (bpart a C φ + Apart a C φ ψ) * (bpart a C φ + Apart a C φ ψ) =
      (fs (L a C)).card * (bpart a C φ * bpart a C φ) + 2 * bpart a C φ * ∑ ψ ∈ fs (L a C), Apart a C φ ψ +
        ∑ ψ ∈ fs (L a C), Apart a C φ ψ * Apart a C φ ψ := by
    have : ∀ ψ, (bpart a C φ + Apart a C φ ψ) * (bpart a C φ + Apart a C φ ψ) =
        bpart a C φ * bpart a C φ + 2 * bpart a C φ * Apart a C φ ψ + Apart a C φ ψ * Apart a C φ ψ := by
      intro ψ; ring
    rw [Finset.sum_congr rfl (fun ψ _ => this ψ), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [expand, hA, hAA] at htot
  have : (fs (L a C)).card * ((Q : ℤ) * Q - (bpart a C φ * bpart a C φ + (fs (T a C)).card * ∑ x ∈ C, a x * a x)) = 0 := by
    linear_combination -htot
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith

include hspan hper hC hx0 in
theorem IsComp.dvd_Apart {φ : V} (hE : Eset a C x0 φ) :
    ((fs (T a C)).card : ℤ) ∣ ∑ x ∈ C, a x * sgn (φ x) :=
  stable_dvd (T a C) C _ (fun x _ t ht => ht.2 x ‹_›) (fun x hx t ht => hC.term_invariant hspan hper hx0 hE hx ht)

include hspan hper hC in
theorem IsComp.two_le_card : 2 * (fs (T a C)).card ≤ C.card := by
  obtain ⟨x, hx⟩ := hC.nonempty
  obtain ⟨z, hz, hzx⟩ := hC.incoming hspan hper hx
  have hzx' : z + x ∈ C := hC.closed hz hzx.to_sum
  exact two_cosets_le (T a C) C (fun y hy t ht => ht.2 y hy) hz hx (hC.not_mem_T hspan hper hzx')

end PlateauedFourierRank
