import Mathlib.Order.SupClosed
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α]

def ground (F : Finset (Finset α)) : Finset α := F.biUnion id

def degree (F : Finset (Finset α)) (x : α) : ℕ := (F.filter fun A => x ∈ A).card

@[simp] theorem mem_ground {x : α} {F : Finset (Finset α)} :
    x ∈ ground F ↔ ∃ A ∈ F, x ∈ A := mem_biUnion

theorem ground_mono {F G : Finset (Finset α)} (h : G ⊆ F) : ground G ⊆ ground F := by
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_ground.mp hx
  exact mem_ground.mpr ⟨A, h hA, hxA⟩

theorem degree_mono {F G : Finset (Finset α)} (h : G ⊆ F) (x : α) :
    degree G x ≤ degree F x := card_le_card (filter_subset_filter _ h)

@[simp] theorem degree_pos {F : Finset (Finset α)} {x : α} :
    0 < degree F x ↔ x ∈ ground F := by
  simp [degree, card_pos, Finset.Nonempty]

end Frankl

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

theorem degree_partition (h : G ⊆ F) (x : α) : degree (F \ G) x + degree G x = degree F x := by
  unfold degree
  rw [show (F \ G).filter (fun B => x ∈ B) =
      F.filter (fun B => x ∈ B) \ G.filter (fun B => x ∈ B) by
    ext B
    simp only [mem_sdiff, mem_filter]
    tauto]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ h)

theorem mem_subset_ground (h : A ∈ F) : A ⊆ ground F :=
  fun _ hx => mem_ground.mpr ⟨A, h, hx⟩

end Frankl

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {U J S : Finset (Finset α)}

structure Layer (F U : Finset (Finset α)) : Prop where
  sub : U ⊆ F
  upper : ∀ ⦃A B⦄, A ∈ U → B ∈ F → A ⊆ B → B ∈ U

end Frankl

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {ι : Type u} {I : Finset ι} {U : ι → Finset (Finset α)}

def mass (I : Finset ι) (U : ι → Finset (Finset α)) := ∑ i ∈ I, (U i).card

def countAt (I : Finset ι) (U : ι → Finset (Finset α)) (x : α) := ∑ i ∈ I, degree (U i) x

structure Layered (F : Finset (Finset α)) (I : Finset ι) (U : ι → Finset (Finset α)) : Prop where
  closed : SupClosed (↑F : Set (Finset α))
  used : (ground F).Nonempty
  layers : ∀ i ∈ I, Layer F (U i)
  small : ∀ x, 2 * countAt I U x < mass I U

end Frankl

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

def traces (F : Finset (Finset α)) (W : Finset α) :=
  F.image fun R => R ∩ W

def lifts (U : Finset (Finset α)) (W A : Finset α) :=
  U.filter fun R => R ∩ W = A

def level (F U : Finset (Finset α)) (W : Finset α) (t : ℕ) :=
  (traces F W).filter fun A => t < (lifts U W A).card

@[simp] theorem mem_lifts : R ∈ lifts U W A ↔ R ∈ U ∧ R ∩ W = A :=
  mem_filter

theorem traces_closed (hc : SupClosed (↑F : Set (Finset α))) (W : Finset α) :
    SupClosed (↑(traces F W) : Set (Finset α)) := by
  intro A ha B hb
  obtain ⟨L, hl, rfl⟩ := mem_image.mp ha
  obtain ⟨M, hm, rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨L ∪ M, hc hl hm, union_inter_distrib_right _ _ _⟩

theorem traces_ground (F : Finset (Finset α)) (W : Finset α) :
    ground (traces F W) = ground F ∩ W := by
  ext x
  rw [mem_inter, mem_ground, mem_ground]
  constructor
  · rintro ⟨A, ha, hx⟩
    obtain ⟨R, hr, rfl⟩ := mem_image.mp ha
    exact ⟨⟨R, hr, (mem_inter.mp hx).1⟩, (mem_inter.mp hx).2⟩
  · rintro ⟨⟨R, hr, hx⟩, hw⟩
    exact ⟨R ∩ W, mem_image_of_mem (fun A => A ∩ W) hr, mem_inter.mpr ⟨hx, hw⟩⟩

theorem trace_sub (ha : A ∈ traces F W) : A ⊆ W := by
  obtain ⟨R, _, rfl⟩ := mem_image.mp ha
  exact inter_subset_right

theorem levels_filter (hu : U ⊆ F) (W : Finset α) (p : Finset α → Prop) [DecidablePred p] :
    (∑ t ∈ range F.card, ((level F U W t).filter p).card) =
      (U.filter fun R => p (R ∩ W)).card := by
  have he : Set.MapsTo (fun R : Finset α => R ∩ W) ↑(U.filter fun R => p (R ∩ W))
      ↑((traces F W).filter p) := by
    intro R hr
    obtain ⟨hru, hpr⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_image_of_mem (fun A => A ∩ W) (hu hru), hpr⟩
  rw [card_eq_sum_card_fiberwise he]
  have hv : ∀ t, ((level F U W t).filter p).card =
      ∑ A ∈ (traces F W).filter p, if t < (lifts U W A).card then 1 else 0 := by
    intro t
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext A
    simp [level, and_left_comm, and_comm]
  simp_rw [hv]
  rw [sum_comm]
  apply sum_congr rfl
  intro A ha
  have hp := (mem_filter.mp ha).2
  have hle : (lifts U W A).card ≤ F.card :=
    card_le_card ((filter_subset _ _).trans hu)
  have ht : (range F.card).filter (fun t => t < (lifts U W A).card) =
      range (lifts U W A).card := by
    ext t
    simp only [mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hle, h⟩⟩
  rw [sum_boole, Nat.cast_id, ht, card_range]
  congr 1
  ext R
  simp only [mem_lifts, mem_filter]
  exact ⟨fun h => ⟨⟨h.1, h.2.symm ▸ hp⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

variable {ι : Type u} {I : Finset ι} {V : ι → Finset (Finset α)}

def tower (F : Finset (Finset α)) (V : ι → Finset (Finset α)) (W : Finset α) (j : ι × ℕ) :=
  level F (V j.1) W j.2

theorem tower_mass (hv : ∀ i ∈ I, V i ⊆ F) (W : Finset α) :
    mass (I ×ˢ range F.card) (tower F V W) = mass I V := by
  unfold mass
  rw [sum_product]
  apply sum_congr rfl
  intro i hi
  simpa [tower] using levels_filter (hv i hi) W (fun _ => True)

theorem tower_count (hv : ∀ i ∈ I, V i ⊆ F) (hx : x ∈ W) :
    countAt (I ×ˢ range F.card) (tower F V W) x = countAt I V x := by
  unfold countAt degree
  rw [sum_product]
  apply sum_congr rfl
  intro i hi
  simpa [tower, hx] using levels_filter (hv i hi) W (fun A => x ∈ A)

end Frankl

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

def ImpliesAt (F : Finset (Finset α)) (R : Finset α) (z x : α) : Prop :=
  ∀ D ∈ F, D ⊆ R → z ∈ D → x ∈ D

def StrictArrow (F : Finset (Finset α)) (z x : α) : Prop :=
  ∃ R ∈ F, z ∈ R ∧ ImpliesAt F R z x ∧ ∃ M ∈ F, M ⊆ R ∧ x ∈ M ∧ z ∉ M

def FirstLift (U : Finset (Finset α)) (W B L R : Finset α) : Prop :=
  R ∈ lifts U W B ∧ L ⊆ R ∧ ∀ T ∈ lifts U W B, L ⊆ T → T ⊆ R → T = R

theorem Layer.firstLift (h : Layer F U) (hc : SupClosed (↑F : Set (Finset α)))
    (hb : B ∈ traces F W) (hab : A ⊆ B) (hl : L ∈ lifts U W A) :
    ∃ R, FirstLift U W B L R := by
  obtain ⟨T, ht, he⟩ := mem_image.mp hb
  obtain ⟨hlu, hlw⟩ := mem_lifts.mp hl
  have hn : ((lifts U W B).filter fun R => L ⊆ R).Nonempty := by
    refine ⟨L ∪ T, mem_filter.mpr ⟨mem_lifts.mpr
      ⟨h.upper hlu (hc (h.sub hlu) ht) subset_union_left, ?_⟩, subset_union_left⟩⟩
    rw [union_inter_distrib_right, hlw, he, union_eq_right.mpr hab]
  obtain ⟨R, hr, hm⟩ := exists_min_image _ card hn
  obtain ⟨hr, hlr⟩ := mem_filter.mp hr
  exact ⟨R, hr, hlr, fun D hd hld hdr => eq_of_subset_of_card_le hdr
    (hm _ (mem_filter.mpr ⟨hd, hld⟩))⟩

theorem lifts_mono (h : G ⊆ U) : lifts G W A ⊆ lifts U W A :=
  filter_subset_filter _ h

theorem lift_collision (h : Layer F U) (hc : SupClosed (↑F : Set (Finset α)))
    (hb : B ∈ traces F W) (hab : A ⊆ B)
    (hgu : G ⊆ U) (hd : (lifts U W B).card < (lifts G W A).card) :
    ∃ L ∈ lifts G W A, ∃ M ∈ lifts U W A, ∃ R,
      L ⊂ M ∧ M ⊆ R ∧ FirstLift U W B L R := by
  classical
  have hh : ∀ L, ∃ R, L ∈ lifts U W A → FirstLift U W B L R := by
    intro L
    by_cases hl : L ∈ lifts U W A
    · obtain ⟨R, hr⟩ := h.firstLift hc hb hab hl
      exact ⟨R, fun _ => hr⟩
    · exact ⟨∅, fun hh => (hl hh).elim⟩
  choose f hf using hh
  have hmap : Set.MapsTo f ↑(lifts G W A) ↑(lifts U W B) :=
    fun L hl => (hf L (lifts_mono hgu hl)).1
  obtain ⟨L, hl, M, hm, hne, hEq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hd hmap
  have hl' : L ∈ lifts U W A := lifts_mono hgu hl
  have hm' : M ∈ lifts U W A := lifts_mono hgu hm
  have hL := hf L hl'
  have hM := hf M hm'
  rw [← hEq] at hM
  have hU : L ∪ M ∈ lifts U W A := by
    obtain ⟨hlu, hlw⟩ := mem_lifts.mp hl'
    obtain ⟨hmu, hmw⟩ := mem_lifts.mp hm'
    exact mem_lifts.mpr ⟨h.upper hlu (hc (h.sub hlu) (h.sub hmu)) subset_union_left,
      by rw [union_inter_distrib_right, hlw, hmw, union_self]⟩
  have huu : L ∪ M ⊆ f L := union_subset hL.2.1 hM.2.1
  by_cases hml : M ⊆ L
  · exact ⟨M, hm, L, hl', f L, ⟨hml, fun hlm => hne (Subset.antisymm hlm hml)⟩, hL.2.1, hM⟩
  · exact ⟨L, hl, L ∪ M, hU, f L,
      ⟨subset_union_left, fun hh => hml (subset_union_right.trans hh)⟩, huu, hL⟩

theorem FirstLift.forces (hr : FirstLift U W B L R) (h : Layer F U)
    (hc : SupClosed (↑F : Set (Finset α))) (hl : L ∈ lifts U W A)
    (hx : x ∈ R) (hxl : x ∉ L) :
    ∃ z ∈ B \ A, ImpliesAt F R z x := by
  classical
  obtain ⟨hlu, hlw⟩ := mem_lifts.mp hl
  obtain ⟨hrb, hlr, hm⟩ := hr
  have hrw := (mem_lifts.mp hrb).2
  let V := F.filter fun T => T ⊆ R ∧ x ∉ T
  have hvl : L ∈ V := mem_filter.mpr ⟨h.sub hlu, hlr, hxl⟩
  obtain ⟨M, hmv, hmax⟩ := V.exists_max_image card ⟨L, hvl⟩
  obtain ⟨hmf, hmr, hxm⟩ := mem_filter.mp hmv
  have htop : ∀ T ∈ V, T ⊆ M := by
    intro T ht
    obtain ⟨htf, htr, hxt⟩ := mem_filter.mp ht
    have hu : M ∪ T ∈ V :=
      mem_filter.mpr ⟨hc hmf htf, union_subset hmr htr, by simp [hxm, hxt]⟩
    have he := eq_of_subset_of_card_le subset_union_left (hmax _ hu)
    exact union_eq_left.mp he.symm
  have hlm := htop L hvl
  have hneq : ¬ B ⊆ M ∩ W := by
    intro hbm
    have he : M ∩ W = B := Subset.antisymm
      (hrw ▸ inter_subset_inter hmr (Subset.refl W)) hbm
    have he' := hm M (mem_lifts.mpr ⟨h.upper hlu hmf hlm, he⟩) hlm hmr
    exact hxm (he'.symm ▸ hx)
  obtain ⟨z, hz, hzm⟩ := not_subset.mp hneq
  have hw : z ∈ W := (mem_inter.mp (show z ∈ R ∩ W by rwa [hrw])).2
  have hnm : z ∉ M := fun hzM => hzm (mem_inter.mpr ⟨hzM, hw⟩)
  have hn : z ∉ A := by
    rw [← hlw]
    exact fun hh => hnm (hlm (mem_inter.mp hh).1)
  refine ⟨z, mem_sdiff.mpr ⟨hz, hn⟩, ?_⟩
  intro D hd hdr hzd
  by_contra hxd
  exact hnm (htop D (mem_filter.mpr ⟨hd, hdr, hxd⟩) hzd)

theorem lift_drop (h : Layer F U) (hc : SupClosed (↑F : Set (Finset α)))
    (hb : B ∈ traces F W) (hab : A ⊆ B)
    (hgu : G ⊆ U) (hd : (lifts U W B).card < (lifts G W A).card) :
    ∃ L ∈ lifts G W A, ∃ M ∈ lifts U W A, ∃ R ∈ lifts U W B,
      L ⊂ M ∧ M ⊆ R ∧ FirstLift F W B L R ∧ ∀ x ∈ M \ L,
        x ∉ W ∧ ∃ z ∈ B \ A, ImpliesAt F R z x ∧ StrictArrow F z x := by
  obtain ⟨L, hl, M, hm, R, hlm, hmr, hr⟩ := lift_collision h hc hb hab hgu hd
  have hh : FirstLift F W B L R := by
    refine ⟨lifts_mono h.sub hr.1, hr.2.1, ?_⟩
    intro T ht hlt htr
    obtain ⟨htf, htw⟩ := mem_lifts.mp ht
    exact hr.2.2 T (mem_lifts.mpr ⟨h.upper (hgu (mem_lifts.mp hl).1) htf hlt, htw⟩) hlt htr
  refine ⟨L, hl, M, hm, R, hr.1, hlm, hmr, hh, ?_⟩
  intro x hx
  obtain ⟨hxm, hxl⟩ := mem_sdiff.mp hx
  have he : M ∩ W = L ∩ W := (mem_lifts.mp hm).2.trans (mem_lifts.mp hl).2.symm
  have hnx : x ∉ W := by
    intro hxw
    have hh : x ∈ M ∩ W := mem_inter.mpr ⟨hxm, hxw⟩
    rw [he] at hh
    exact hxl (mem_inter.mp hh).1
  obtain ⟨z, hz, hz'⟩ := hr.forces h hc (lifts_mono hgu hl) (hmr hxm) hxl
  obtain ⟨hzb, hza⟩ := mem_sdiff.mp hz
  have hzr : z ∈ R ∩ W := by rwa [(mem_lifts.mp hr.1).2]
  refine ⟨hnx, z, hz, hz', R, h.sub (mem_lifts.mp hr.1).1, (mem_inter.mp hzr).1, hz',
    M, h.sub (mem_lifts.mp hm).1, hmr, hxm, ?_⟩
  intro hzm
  apply hza
  rw [← (mem_lifts.mp hm).2]
  exact mem_inter.mpr ⟨hzm, (mem_inter.mp hzr).2⟩

theorem StrictArrow.lift (ha : StrictArrow (traces F W) z x)
    (hc : SupClosed (↑F : Set (Finset α))) : StrictArrow F z x := by
  obtain ⟨R, hr, hzr, hz, M, hm, hmr, hxm, hzm⟩ := ha
  have hzw := trace_sub hr hzr
  obtain ⟨T, ht, rfl⟩ := mem_image.mp hr
  obtain ⟨D, hd, rfl⟩ := mem_image.mp hm
  refine ⟨T ∪ D, hc ht hd, mem_union_left _ (mem_inter.mp hzr).1, ?_, D, hd,
    subset_union_right, (mem_inter.mp hxm).1, fun h => hzm (mem_inter.mpr ⟨h, hzw⟩)⟩
  intro Q hQ hsub hzQ
  have he : Q ∩ W ⊆ T ∩ W := by
    have hh := inter_subset_inter hsub (Subset.refl W)
    rwa [union_inter_distrib_right, union_eq_left.mpr hmr] at hh
  exact (mem_inter.mp (hz _ (mem_image_of_mem (fun A => A ∩ W) hQ) he
    (mem_inter.mpr ⟨hzQ, hzw⟩))).1

end Frankl

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

theorem traces_traces (F : Finset (Finset α)) (h : A ⊆ W) :
    traces (traces F W) A = traces F A := by
  unfold traces
  rw [image_image]
  simp only [Function.comp_def, inter_assoc, inter_eq_right.mpr h]

theorem traces_self (F : Finset (Finset α)) : traces F (ground F) = F := by
  apply Subset.antisymm
  · intro A ha
    obtain ⟨R, hr, rfl⟩ := mem_image.mp ha
    rwa [inter_eq_left.mpr (fun _ hx => mem_subset_ground hr hx)]
  · intro A ha
    exact mem_image.mpr ⟨A, ha, inter_eq_left.mpr (fun _ hx => mem_subset_ground ha hx)⟩

theorem traces_used (F : Finset (Finset α)) (hw : W ⊆ ground F) :
    ground (traces F W) = W := (traces_ground F W).trans (inter_eq_right.mpr hw)

variable {ι : Type u} {I : Finset ι} {V : ι → Finset (Finset α)}

structure TraceMinimal (F : Finset (Finset α)) (I : Finset ι) (V : ι → Finset (Finset α)) : Prop
    extends Layered F I V where
  smaller : ∀ W, W ⊂ ground F → ∀ {κ : Type u} (J : Finset κ)
    (U : κ → Finset (Finset α)), ¬ Layered (traces F W) J U

theorem Layered.minimal_trace (h : Layered F I V) :
    ∃ W ⊆ ground F, ∃ (κ : Type u) (J : Finset κ) (U : κ → Finset (Finset α)),
      TraceMinimal (traces F W) J U := by
  classical
  let L := (ground F).powerset.filter fun W => ∃ (κ : Type u) (J : Finset κ)
    (U : κ → Finset (Finset α)), Layered (traces F W) J U
  have hn : L.Nonempty :=
    ⟨ground F, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, ι, I, V, by rwa [traces_self]⟩⟩
  obtain ⟨W, hw, hm⟩ := L.exists_min_image card hn
  obtain ⟨hws, κ, J, U, hu⟩ := mem_filter.mp hw
  have hsub := mem_powerset.mp hws
  refine ⟨W, hsub, κ, J, U, hu, ?_⟩
  intro S hs η K M hk
  rw [traces_used F hsub] at hs
  rw [traces_traces F hs.1] at hk
  exact (card_lt_card hs).not_ge (hm S
    (mem_filter.mpr ⟨mem_powerset.mpr (hs.1.trans hsub), η, K, M, hk⟩))

theorem TraceMinimal.frequent (h : TraceMinimal F I V) (hne : W.Nonempty) (hw : W ⊂ ground F)
    {κ : Type u} (J : Finset κ) (U : κ → Finset (Finset α))
    (hu : ∀ j ∈ J, Layer (traces F W) (U j)) :
    ∃ y ∈ W, mass J U ≤ 2 * countAt J U y := by
  by_contra hn
  have he := traces_used F hw.1
  refine h.smaller W hw J U ⟨traces_closed h.closed W, he.symm ▸ hne, hu, ?_⟩
  intro y
  by_cases hy : y ∈ W
  · exact lt_of_not_ge fun hle => hn ⟨y, hy, hle⟩
  obtain ⟨z, hz⟩ := hne
  have h0 : countAt J U y = 0 := by
    apply sum_eq_zero
    intro j hj
    exact Nat.eq_zero_of_not_pos fun hpos => hy (he ▸ ground_mono (hu j hj).sub (degree_pos.mp hpos))
  have hz' : 2 * countAt J U z < mass J U := lt_of_not_ge fun hle => hn ⟨z, hz, hle⟩
  omega

end Frankl

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

def persistent (F U : Finset (Finset α)) (W : Finset α) (t : ℕ) :=
  (traces F W).filter fun A => ∀ B ∈ traces F W, A ⊆ B → t < (lifts U W B).card

theorem persistent_layer (F U : Finset (Finset α)) (W : Finset α) (t : ℕ) :
    Layer (traces F W) (persistent F U W t) := by
  refine ⟨filter_subset _ _, ?_⟩
  intro A B ha hb hab
  exact mem_filter.mpr ⟨hb, fun C hc hbc => (mem_filter.mp ha).2 _ hc (hab.trans hbc)⟩

theorem persistent_sub (F U : Finset (Finset α)) (W : Finset α) (t : ℕ) :
    persistent F U W t ⊆ level F U W t := by
  intro A ha
  obtain ⟨ha, hm⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha, hm _ ha Subset.rfl⟩

def dominated (F G U : Finset (Finset α)) (W : Finset α) : Prop :=
  ∀ A ∈ traces F W, ∀ B ∈ traces F W, A ⊆ B → (lifts G W A).card ≤ (lifts U W B).card

theorem dominated.sub (hd : dominated F G U W) (t : ℕ) :
    level F G W t ⊆ persistent F U W t := by
  intro A ha
  obtain ⟨ha, hh⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha, fun B hb hab => lt_of_lt_of_le hh (hd A ha B hb hab)⟩

variable {ι : Type u} {I : Finset ι} {V K : ι → Finset (Finset α)}

theorem layer_omissions (h : ∀ i ∈ I, K i ⊆ V i) (x : α) :
    mass I K + countAt I V x ≤ mass I V + countAt I K x := by
  unfold mass countAt
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hh := degree_partition (h i hi) x
  have := card_sdiff_add_card_eq_card (h i hi)
  have he : degree (V i \ K i) x ≤ (V i \ K i).card := card_filter_le _ _
  omega

theorem TraceMinimal.retained (h : TraceMinimal F I V) (hne : W.Nonempty)
    (hw : W ⊂ ground F) :
    ∃ y ∈ W, ∀ K : ι → Finset (Finset α), (∀ i ∈ I, K i ⊆ V i) →
      (∀ i ∈ I, dominated F (K i) (V i) W) →
      mass I K ≤ countAt I K y + countAt I V y := by
  let J := I ×ˢ range F.card
  let S := fun j : ι × ℕ => persistent F (V j.1) W j.2
  obtain ⟨y, hy, hv⟩ := h.frequent hne hw J S (fun _ _ => persistent_layer _ _ _ _)
  have hh : ∀ j ∈ J, S j ⊆ tower F V W j := fun _ _ => persistent_sub _ _ _ _
  have hs : countAt J S y ≤ countAt J (tower F V W) y :=
    sum_le_sum fun j hj => degree_mono (hh j hj) y
  have hu : ∀ i ∈ I, V i ⊆ F := fun i hi => (h.layers i hi).sub
  have he : countAt J (tower F V W) y = countAt I V y := tower_count hu hy
  refine ⟨y, hy, ?_⟩
  intro K hk hd
  have hks : ∀ j ∈ J, tower F K W j ⊆ S j := fun j hj =>
    (hd j.1 (mem_product.mp hj).1).sub j.2
  have hku : ∀ i ∈ I, K i ⊆ F := fun i hi => (hk i hi).trans (hu i hi)
  have hm : mass J (tower F K W) = mass I K := tower_mass hku W
  have hc : countAt J (tower F K W) y = countAt I K y := tower_count hku hy
  have := layer_omissions hks y
  omega

end Frankl

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open scoped Classical

def Overlap (F : Finset (Finset α)) (W L : Finset α) : Prop :=
  ∃ M ∈ F, ∃ R ∈ F, L ⊂ M ∧ M ⊆ R ∧ M ∩ W = L ∩ W ∧ FirstLift F W (R ∩ W) L R ∧
    ∀ x ∈ M \ L, x ∉ W ∧ ∃ z ∈ (R ∩ W) \ (L ∩ W), ImpliesAt F R z x ∧ StrictArrow F z x

noncomputable def retainedRows (F U : Finset (Finset α)) (W : Finset α) :=
  U.filter fun L => ¬ Overlap F W L

theorem Layer.retention (h : Layer F U) (hc : SupClosed (↑F : Set (Finset α)))
    (W : Finset α) : dominated F (retainedRows F U W) U W := by
  intro A _ B hb hab
  by_contra hle
  have hd : (lifts U W B).card < (lifts (retainedRows F U W) W A).card := lt_of_not_ge hle
  obtain ⟨L, hl, M, hm, R, hr, hlm, hmr, ht, hs⟩ :=
    lift_drop h hc hb hab (filter_subset _ _) hd
  obtain ⟨hl, he⟩ := mem_lifts.mp hl
  obtain ⟨hm, hm'⟩ := mem_lifts.mp hm
  obtain ⟨hr, hr'⟩ := mem_lifts.mp hr
  apply (mem_filter.mp hl).2
  exact ⟨M, h.sub hm, R, h.sub hr, hlm, hmr, hm'.trans he.symm, by rwa [hr'], by rwa [hr', he]⟩

theorem Overlap.arrow (h : Overlap F W L) :
    ∃ z ∈ W, ∃ x ∈ ground F \ W, z ∉ L ∧ x ∉ L ∧ StrictArrow F z x := by
  obtain ⟨M, hm, R, _, hlm, _, _, _, hh⟩ := h
  obtain ⟨x, hxm, hxl⟩ := exists_of_ssubset hlm
  obtain ⟨hn, z, hz, _, ha⟩ := hh x (mem_sdiff.mpr ⟨hxm, hxl⟩)
  obtain ⟨hzr, hzl⟩ := mem_sdiff.mp hz
  have hw := (mem_inter.mp hzr).2
  exact ⟨z, hw, x, mem_sdiff.mpr ⟨mem_subset_ground hm hxm, hn⟩,
    fun h => hzl (mem_inter.mpr ⟨h, hw⟩), hxl, ha⟩

variable {ι : Type u} {I : Finset ι} {V : ι → Finset (Finset α)}

noncomputable def overlapCount (F : Finset (Finset α)) (I : Finset ι)
    (V : ι → Finset (Finset α)) (W : Finset α) (y : α) :=
  ∑ i ∈ I, ((V i).filter fun L => y ∉ L ∧ Overlap F W L).card

theorem overlap_partition (F : Finset (Finset α)) (I : Finset ι)
    (V : ι → Finset (Finset α)) (W : Finset α) (y : α) :
    mass I V + countAt I (fun i => retainedRows F (V i) W) y =
      mass I (fun i => retainedRows F (V i) W) + countAt I V y + overlapCount F I V W y := by
  unfold mass countAt overlapCount
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hh := card_filter_add_card_filter_not (s := V i) (fun L => y ∈ L)
  have hk := card_filter_add_card_filter_not (s := retainedRows F (V i) W) (fun L => y ∈ L)
  have hp := card_filter_add_card_filter_not (s := (V i).filter fun L => y ∉ L)
    (Overlap F W)
  have he : (retainedRows F (V i) W).filter (fun L => y ∉ L) =
      ((V i).filter fun L => y ∉ L).filter (fun L => ¬ Overlap F W L) := by
    ext L
    simp [retainedRows, and_left_comm, and_comm]
  rw [he] at hk
  rw [← filter_filter]
  dsimp only [degree]
  omega

theorem TraceMinimal.overlaps (h : TraceMinimal F I V) (hne : W.Nonempty)
    (hw : W ⊂ ground F) :
    ∃ y ∈ W, mass I V ≤ 2 * countAt I V y + overlapCount F I V W y := by
  obtain ⟨y, hy, hv⟩ := h.retained hne hw
  have := hv (fun i => retainedRows F (V i) W) (fun _ _ => filter_subset _ _)
    (fun i hi => (h.layers i hi).retention h.closed W)
  have := overlap_partition F I V W y
  exact ⟨y, hy, by omega⟩

theorem TraceMinimal.crossing (h : TraceMinimal F I V) (hne : W.Nonempty)
    (hw : W ⊂ ground F) :
    ∃ z ∈ W, ∃ x ∈ ground F \ W, StrictArrow F z x := by
  obtain ⟨y, _, hv⟩ := h.overlaps hne hw
  have hp : 0 < overlapCount F I V W y := by have := h.small y; omega
  unfold overlapCount at hp
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  obtain ⟨L, hl⟩ := card_pos.mp (Nat.pos_of_ne_zero hi)
  obtain ⟨z, hz, x, hx, _, _, ha⟩ := (mem_filter.mp hl).2.2.arrow
  exact ⟨z, hz, x, hx, ha⟩

end Frankl

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

theorem Layer.two (h : Layer F U) (hc : SupClosed (↑F : Set (Finset α)))
    (ha : ({x, y} : Finset α) ∈ F) : U.card ≤ degree U x + degree U y := by
  let X := U.filter fun A => x ∈ A
  let Y := U.filter fun A => y ∈ A
  let D := U \ (X ∪ Y)
  let f := fun A : Finset α => A ∪ {x, y}
  have hf : Set.MapsTo f ↑D ↑(X ∩ Y) := by
    intro L hl
    have hu := (mem_sdiff.mp hl).1
    have hh : f L ∈ U := h.upper hu (hc (h.sub hu) ha) subset_union_left
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hh, by simp [f]⟩, mem_filter.mpr ⟨hh, by simp [f]⟩⟩
  have inv : ∀ L ∈ D, f L \ {x, y} = L := by
    intro L hl
    obtain ⟨hlu, hn⟩ := mem_sdiff.mp hl
    have hx : x ∉ L := fun hx => hn (mem_union_left _ (mem_filter.mpr ⟨hlu, hx⟩))
    have hy : y ∉ L := fun hy => hn (mem_union_right _ (mem_filter.mpr ⟨hlu, hy⟩))
    ext z
    by_cases hzx : z = x
    · simp [hzx, hx]
    by_cases hzy : z = y
    · simp [hzy, hy]
    simp [f, hzx, hzy]
  have hinj : Set.InjOn f ↑D := by
    intro L hl M hm he
    simpa only [inv L hl, inv M hm] using congrArg (fun T => T \ {x, y}) he
  have hd : D.card ≤ (X ∩ Y).card := card_le_card_of_injOn f hf hinj
  have he : D.card + (X ∪ Y).card = U.card :=
    card_sdiff_add_card_eq_card (union_subset (filter_subset _ _) (filter_subset _ _))
  change U.card ≤ X.card + Y.card
  have := card_union_add_card_inter X Y
  omega

variable {ι : Type u} {I : Finset ι} {V : ι → Finset (Finset α)}

theorem Layered.three (h : Layered F I V) (ha : A ∈ F) (hn : A.Nonempty) :
    3 ≤ A.card := by
  have hh : ∀ x y, ({x, y} : Finset α) ∉ F := by
    intro x y he
    have hm : mass I V ≤ countAt I V x + countAt I V y := by
      unfold mass countAt
      rw [← sum_add_distrib]
      exact sum_le_sum fun i hi => (h.layers i hi).two h.closed he
    have := h.small x
    have := h.small y
    omega
  by_contra ht
  have hpos := card_pos.mpr hn
  by_cases ho : A.card = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.mp ho
    exact hh x x (by simpa using ha)
  · obtain ⟨x, y, _, rfl⟩ := card_eq_two.mp (show A.card = 2 by omega)
    exact hh x y ha

theorem TraceMinimal.connected (h : TraceMinimal F I V) (hz : z ∈ ground F)
    (hx : x ∈ ground F) : Relation.ReflTransGen (StrictArrow F) z x := by
  classical
  let S := (ground F).filter fun a => Relation.ReflTransGen (StrictArrow F) z a
  have hs : S.Nonempty := ⟨z, mem_filter.mpr ⟨hz, .refl⟩⟩
  by_contra hn
  have hsub : S ⊂ ground F :=
    ⟨filter_subset _ _, fun hh => hn (mem_filter.mp (hh hx)).2⟩
  obtain ⟨u, hu, v, hv, ha⟩ := h.crossing hs hsub
  obtain ⟨hv, hnv⟩ := mem_sdiff.mp hv
  exact hnv (mem_filter.mpr ⟨hv, (mem_filter.mp hu).2.tail ha⟩)

theorem Layered.obstruction (h : Layered F I V) :
    ∃ W ⊆ ground F, W.Nonempty ∧
      (∀ A ∈ F, (A ∩ W).Nonempty → 3 ≤ (A ∩ W).card) ∧
      (∀ S : Finset α, S.Nonempty → S ⊂ W →
        ∃ z ∈ S, ∃ x ∈ W \ S, StrictArrow F z x) ∧
      (∀ z ∈ W, ∀ x ∈ W, Relation.ReflTransGen (StrictArrow (traces F W)) z x) := by
  obtain ⟨W, hw, κ, J, U, hu⟩ := h.minimal_trace
  have he := traces_used F hw
  refine ⟨W, hw, he ▸ hu.used, ?_, ?_, ?_⟩
  · intro A ha hn
    exact hu.three (mem_image_of_mem (fun L => L ∩ W) ha) hn
  · intro S hs hs'
    obtain ⟨z, hz, x, hx, har⟩ := hu.crossing hs (by rwa [he])
    exact ⟨z, hz, x, by rwa [he] at hx, har.lift h.closed⟩
  · intro z hz x hx
    exact hu.connected (by rwa [he]) (by rwa [he])

end Frankl

namespace Frankl

universe u

theorem weighted_trace {α : Type u} [DecidableEq α] {F : Finset (Finset α)}
    (hc : SupClosed (↑F : Set (Finset α))) (hu : (ground F).Nonempty)
    (w : Finset α → ℕ) (hm : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → w A ≤ w B)
    (hs : ∀ x, 2 * ∑ A ∈ F.filter (fun A => x ∈ A), w A < ∑ A ∈ F, w A) :
    ∃ W ⊆ ground F, W.Nonempty ∧
      (∀ A ∈ F, (A ∩ W).Nonempty → 3 ≤ (A ∩ W).card) ∧
      (∀ S : Finset α, S.Nonempty → S ⊂ W →
        ∃ z ∈ S, ∃ x ∈ W \ S, StrictArrow F z x) ∧
      (∀ z ∈ W, ∀ x ∈ W, Relation.ReflTransGen (StrictArrow (traces F W)) z x) := by
  let e : ℕ ↪ ULift.{u} ℕ := ⟨ULift.up, ULift.up_injective⟩
  let I := (range (F.sup w)).map e
  let U := fun i : ULift.{u} ℕ => F.filter fun A => i.down < w A
  have total (G : Finset (Finset α)) (hg : G ⊆ F) :
      ∑ i ∈ I, (G.filter fun A => i.down < w A).card = ∑ A ∈ G, w A := by
    simp only [I, sum_map, e, Function.Embedding.coeFn_mk, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun A ha => ?_
    have h : (range (F.sup w)).filter (fun i => i < w A) = range (w A) := by
      ext i
      simp only [mem_filter, mem_range, and_iff_right_iff_imp]
      exact fun hi => hi.trans_le (le_sup (hg ha))
    rw [← card_filter, h, card_range]
  apply Layered.obstruction (I := I) (V := U)
  refine ⟨hc, hu, fun i _ => ⟨filter_subset _ _, ?_⟩, ?_⟩
  · intro A B ha hb hab
    obtain ⟨ha, hi⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hb, hi.trans_le (hm A ha B hb hab)⟩
  · intro x
    unfold countAt degree mass U
    simp_rw [filter_comm (fun A => _ < w A) (fun A => x ∈ A)]
    rw [total _ (filter_subset _ _), total F (Subset.refl _)]
    exact hs x

end Frankl
