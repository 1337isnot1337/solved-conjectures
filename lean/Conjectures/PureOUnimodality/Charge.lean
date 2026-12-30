import Conjectures.PureOUnimodality.Links
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# The covering inequality for five variables

Inequality (1) in Section 3 of the written proof. The variables in `K` are called inner, the others
outer.
-/

namespace PureOUnimodality

open Finset

set_option linter.unusedSectionVars false

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- The number of outer variables of a monomial, with multiplicity. -/
def oc (K : Finset V) (m : Multiset V) : ℕ := (m.filter (· ∉ K)).card

/-- The charge of a quadric. -/
def gam (K : Finset V) (u : Multiset V) : ℕ :=
  if oc K u = 1 then 6 else if oc K u = 0 then (if u.toFinset.card = 1 then 2 else 0)
  else if u.toFinset.card = 1 then 5 else 3

theorem oc_map (f : V ↪ W) (K : Finset W) (K0 : Finset V) (hK : ∀ v, v ∈ K0 ↔ f v ∈ K)
    (m : Multiset V) : oc K (ren f m) = oc K0 m := by
  rw [oc, oc, ren_apply, Multiset.filter_map, Multiset.card_map]
  congr 1
  exact Multiset.filter_congr fun v _ => by simp [hK]

theorem gam_map (f : V ↪ W) (K : Finset W) (K0 : Finset V) (hK : ∀ v, v ∈ K0 ↔ f v ∈ K)
    (m : Multiset V) : gam K (ren f m) = gam K0 m := by
  rw [gam, gam, oc_map f K K0 hK]
  simp only [ren_apply, Multiset.toFinset_map, Finset.card_image_of_injective _ f.injective]

set_option maxRecDepth 100000 in
/-- What is used of Table 2 of the text. -/
theorem table_two : ∀ a b c d : Fin 4, a ≤ b → b ≤ c → c ≤ d →
    ∀ K ∈ (univ : Finset (Fin 4)).powerset,
    ∀ J ∈ ((sh {({a, b, c, d} : Multiset (Fin 4))}).filter (oc K · ≠ 0)).powerset, J ≠ ∅ →
      ∑ u ∈ lost {a, b, c, d} J, gam K u + 1 ≤ 7 * J.card := by
  decide +kernel

theorem table_two' [Fintype V] (hV : 4 ≤ Fintype.card V) (K : Finset V) (w : Multiset V)
    (hw : w.card = 4) (J : Finset (Multiset V)) (hJ : J ⊆ sh {w}) (hJK : ∀ m ∈ J, oc K m ≠ 0)
    (hne : J ≠ ∅) : ∑ u ∈ lost w J, gam K u + 1 ≤ 7 * J.card := by
  obtain ⟨f, w0, rfl⟩ := exists_ren hV w hw.le
  rw [← Finset.map_singleton, sh_map] at hJ
  obtain ⟨J0, hJ0, rfl⟩ := subset_map_ex hJ
  obtain ⟨a, b, c, d, h1, h2, h3, rfl⟩ := exists_sorted w0 (by simpa using hw)
  set K0 : Finset (Fin 4) := univ.filter fun v => f v ∈ K with hK0
  have hK : ∀ v, v ∈ K0 ↔ f v ∈ K := fun v => by simp [hK0]
  have key := table_two a b c d h1 h2 h3 K0 (mem_powerset.2 (subset_univ _)) J0
    (mem_powerset.2 fun m hm => mem_filter.2 ⟨hJ0 hm, by
      rw [← oc_map f K K0 hK]; exact hJK _ (mem_map_of_mem _ hm)⟩) (by rintro rfl; simp at hne)
  rw [lost_map, card_map, sum_map]
  simpa only [gam_map f K K0 hK] using key

section
variable (K : Finset V) (Z Q : Finset (Multiset V))

/-- The cubics with an outer variable that divide a member of `Q`. -/
def Tc : Finset (Multiset V) := (sh Q).filter (oc K · ≠ 0)

/-- Their divisors of degree two outside `Z`. -/
def Nq : Finset (Multiset V) := sh (Tc K Q) \ Z

theorem Tc_mono {Q Q' : Finset (Multiset V)} (h : Q ⊆ Q') : Tc K Q ⊆ Tc K Q' :=
  filter_subset_filter _ (sh_mono h)

end

theorem oc_cons (K : Finset V) (v : V) (m : Multiset V) :
    oc K (v ::ₘ m) = oc K m + if v ∈ K then 0 else 1 := by
  unfold oc
  by_cases h : v ∈ K <;> simp [h]

theorem oc_eq_zero {K : Finset V} {m : Multiset V} : oc K m = 0 ↔ ∀ a ∈ m, a ∈ K := by
  simp [oc, Multiset.filter_eq_nil]

/-- The first case of the induction: some cubic is private to `w`. -/
theorem charge_step [Fintype V] (hV : 4 ≤ Fintype.card V) {K : Finset V}
    {Z Q : Finset (Multiset V)} (hQ : Quartics Q)
    (hZ : ∀ m ∈ sh Q, oc K m = 0 → sh {m} ⊆ Z) {w : Multiset V} (hw : w ∈ Q)
    (hJ : Tc K Q \ Tc K (Q.erase w) ≠ ∅) :
    ∑ u ∈ Nq K Z Q, gam K u + Q.card + 7 * (Tc K (Q.erase w)).card ≤
      ∑ u ∈ Nq K Z (Q.erase w), gam K u + (Q.erase w).card + 7 * (Tc K Q).card := by
  set J := Tc K Q \ Tc K (Q.erase w) with hJd
  have hT := Tc_mono K (erase_subset w Q)
  have hJw : J ⊆ sh {w} := fun m hm => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hm
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    rw [sh_erase_union hw, mem_union] at h3
    exact (mem_sdiff.1 (h3.resolve_left fun h => h2 (mem_filter.2 ⟨h, h4⟩))).1
  have h1 := table_two' hV K w (hQ w hw) J hJw (fun m hm => (mem_filter.1 (mem_sdiff.1 hm).1).2) hJ
  have hN : Nq K Z (Q.erase w) ⊆ Nq K Z Q := sdiff_subset_sdiff (sh_mono hT) Subset.rfl
  have hU : Nq K Z Q \ Nq K Z (Q.erase w) ⊆ lost w J := fun u hu => by
    obtain ⟨h2, h3⟩ := mem_sdiff.1 hu
    obtain ⟨h4, h5⟩ := mem_sdiff.1 h2
    have h6 : u ∉ sh (Tc K (Q.erase w)) := fun h => h3 (mem_sdiff.2 ⟨h, h5⟩)
    have h7 : u ∈ sh J := by
      obtain ⟨v, hv⟩ := mem_sh.1 h4
      exact mem_sh.2 ⟨v, mem_sdiff.2 ⟨hv, fun h => h6 (mem_sh.2 ⟨v, h⟩)⟩⟩
    refine mem_filter.2 ⟨sh_mono hJw h7, fun m hm hum => ?_⟩
    have hmQ : m ∈ sh Q := sh_mono (singleton_subset_iff.2 hw) hm
    have hm0 : oc K m ≠ 0 := fun h => h5 (hZ m hmQ h hum)
    refine mem_sdiff.2 ⟨mem_filter.2 ⟨hmQ, hm0⟩, fun h => h6 ?_⟩
    exact sh_mono (singleton_subset_iff.2 h) hum
  have h2 : ∑ u ∈ Nq K Z Q \ Nq K Z (Q.erase w), gam K u ≤ ∑ u ∈ lost w J, gam K u :=
    sum_le_sum_of_subset hU
  have h3 : ∑ u ∈ Nq K Z Q \ Nq K Z (Q.erase w), gam K u + ∑ u ∈ Nq K Z (Q.erase w), gam K u =
    ∑ u ∈ Nq K Z Q, gam K u := sum_sdiff hN
  have h4 := card_sdiff_add_card_eq_card hT
  rw [← hJd] at h4
  have h5 := card_erase_add_one hw
  omega

/-- Distributing the surplus of a few elements. -/
theorem sum_le_of_transfer {ι : Type*} [DecidableEq ι] (T : Finset ι) (f : ι → ℚ) (ψ : ι → ι)
    (h : ∀ m ∈ T, f m ≤ 7 ∨ f m ≤ 23 / 3 ∧ ∃ m' ∈ T, f m' ≤ 19 / 3 ∧ ψ m' = m) :
    ∑ m ∈ T, f m ≤ 7 * T.card := by
  classical
  set B := T.filter fun m => 7 < f m with hB
  have h' : ∀ m ∈ B, f m ≤ 23 / 3 ∧ ∃ m' ∈ T, f m' ≤ 19 / 3 ∧ ψ m' = m := fun m hm => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hm
    exact (h m h1).resolve_left (not_le.2 h2)
  choose! φ hφ using fun m hm => (h' m hm).2
  have hinj : Set.InjOn φ B := fun a ha b hb hab => by
    rw [← (hφ a ha).2.2, ← (hφ b hb).2.2, hab]
  have hI : B.image φ ⊆ T := fun m hm => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hm
    exact (hφ a ha).1
  have key : ∀ m ∈ T, f m ≤ 7 + ((if m ∈ B then 2 / 3 else 0) -
      if m ∈ B.image φ then 2 / 3 else 0) := fun m hm => by
    by_cases h1 : m ∈ B.image φ
    · obtain ⟨a, ha, h2⟩ := mem_image.1 h1
      have h3 := (hφ a ha).2.1
      rw [h2] at h3
      have h4 : m ∉ B := fun h4 => by
        have := (mem_filter.1 h4).2
        linarith
      rw [ite_eq_left h1, ite_eq_right h4]
      linarith
    · rw [ite_eq_right h1]
      by_cases h4 : m ∈ B
      · rw [ite_eq_left h4]
        have := (h' m h4).1
        linarith
      · rw [ite_eq_right h4]
        have : ¬ 7 < f m := fun h5 => h4 (mem_filter.2 ⟨hm, h5⟩)
        linarith
  refine (sum_le_sum key).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_sub_distrib, ← sum_filter, ← sum_filter, filter_mem_eq_inter,
    filter_mem_eq_inter, inter_eq_right.2 (filter_subset _ _), inter_eq_right.2 hI]
  simp only [sum_const, nsmul_eq_mul, card_image_of_injOn hinj]
  ring

section load
variable [Fintype V] {K : Finset V} {Z Q : Finset (Multiset V)}

/-- The variables `v` with `v m` in `Q`. -/
def Xs (Q : Finset (Multiset V)) (m : Multiset V) : Finset V := univ.filter fun v => v ::ₘ m ∈ Q

theorem mem_Xs {m : Multiset V} {v : V} : v ∈ Xs Q m ↔ v ::ₘ m ∈ Q := by simp [Xs]

/-- The number of cubics in `Tc` divisible by `u`. -/
def dT (K : Finset V) (Q : Finset (Multiset V)) (u : Multiset V) : ℕ :=
  ((Tc K Q).filter (u ∈ sh {·})).card

/-- The number of cubics in `Tc` that divide `w`. -/
def tw (K : Finset V) (Q : Finset (Multiset V)) (w : Multiset V) : ℕ :=
  ((Tc K Q).filter (· ∈ sh {w})).card

/-- The charge that `m` receives from the quadric `m / v`. -/
def part (K : Finset V) (Z Q : Finset (Multiset V)) (m : Multiset V) (v : V) : ℚ :=
  if m.erase v ∈ Nq K Z Q then (gam K (m.erase v) : ℚ) / dT K Q (m.erase v) else 0

/-- The load of a cubic. -/
def load (K : Finset V) (Z Q : Finset (Multiset V)) (m : Multiset V) : ℚ :=
  ∑ v ∈ m.toFinset, part K Z Q m v + ∑ v ∈ Xs Q m, 1 / (tw K Q (v ::ₘ m) : ℚ)

theorem mem_sh_singleton {u m : Multiset V} : u ∈ sh {m} ↔ ∃ v ∈ m, u = m.erase v := by
  rw [mem_sh]
  constructor
  · rintro ⟨v, hv⟩
    rw [mem_singleton] at hv
    exact ⟨v, hv ▸ Multiset.mem_cons_self _ _, by rw [← hv, Multiset.erase_cons_head]⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, mem_singleton.2 (Multiset.cons_erase hv)⟩

theorem erase_injOn (m : Multiset V) : Set.InjOn (fun v => m.erase v) (m.toFinset : Set V) := by
  intro a ha b hb hab
  have hab : m.erase a = m.erase b := hab
  have h5 := Multiset.cons_erase (Multiset.mem_toFinset.1 ha)
  rw [hab] at h5
  simpa using h5.trans (Multiset.cons_erase (Multiset.mem_toFinset.1 hb)).symm

/-- A lower bound for the number of cubics with an outer variable that divide `w`. -/
theorem tw_ge {w : Multiset V} (hw : w ∈ Q) (ho : oc K w ≠ 0) :
    w.toFinset.card ≤ tw K Q w + if oc K w = 1 then 1 else 0 := by
  have h1 := card_filter_add_card_filter_not (s := w.toFinset) (fun v => oc K (w.erase v) ≠ 0)
  have h2 : (w.toFinset.filter fun v => oc K (w.erase v) ≠ 0).card ≤ tw K Q w := by
    refine card_le_card_of_injOn (fun v => w.erase v) (fun v hv => ?_)
      ((erase_injOn w).mono (coe_subset.2 (filter_subset _ _)))
    obtain ⟨h3, h4⟩ := mem_filter.1 hv
    have h3 := Multiset.mem_toFinset.1 h3
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_sh.2 ⟨v, by rwa [Multiset.cons_erase h3]⟩, h4⟩,
      mem_sh_singleton.2 ⟨v, h3, rfl⟩⟩
  have h3 : (w.toFinset.filter fun v => ¬ oc K (w.erase v) ≠ 0).card ≤
      if oc K w = 1 then 1 else 0 := by
    have key : ∀ v ∈ w.toFinset.filter (fun v => ¬ oc K (w.erase v) ≠ 0),
        v ∉ K ∧ v ∈ w ∧ oc K (w.erase v) = 0 := fun v hv => by
      obtain ⟨h3, h4⟩ := mem_filter.1 hv
      have h3 := Multiset.mem_toFinset.1 h3
      refine ⟨fun hvK => ho ?_, h3, by simpa using h4⟩
      rw [← Multiset.cons_erase h3, oc_cons, ite_eq_left hvK]
      simpa using h4
    rcases (w.toFinset.filter fun v => ¬ oc K (w.erase v) ≠ 0).eq_empty_or_nonempty with he | ⟨v, hv⟩
    · rw [he]; simp
    · obtain ⟨h4, h5, h6⟩ := key v hv
      have h7 : oc K w = 1 := by rw [← Multiset.cons_erase h5, oc_cons, h6, ite_eq_right h4]
      rw [ite_eq_left h7]
      refine card_le_one.2 fun a ha b hb => ?_
      have h8 : ∀ a ∈ w.toFinset.filter (fun v => ¬ oc K (w.erase v) ≠ 0), a = v := fun a ha => by
        obtain ⟨h9, h10, -⟩ := key a ha
        rw [← Multiset.cons_erase h5] at h10
        exact (Multiset.mem_cons.1 h10).resolve_right fun h => h9 (oc_eq_zero.1 h6 a h)
      rw [h8 a ha, h8 b hb]
  omega

/-- The total load. -/
theorem sum_load (hQ : Quartics Q) (ho : ∀ w ∈ Q, oc K w ≠ 0) :
    ∑ m ∈ Tc K Q, load K Z Q m = ∑ u ∈ Nq K Z Q, (gam K u : ℚ) + Q.card := by
  simp only [load, sum_add_distrib]
  congr 1
  · have h1 : ∀ m ∈ Tc K Q, ∑ v ∈ m.toFinset, part K Z Q m v =
        ∑ u ∈ Nq K Z Q, if u ∈ sh {m} then (gam K u : ℚ) / dT K Q u else 0 := fun m _ => by
      have h2 : sh {m} = m.toFinset.image fun v => m.erase v := by simp [sh]
      have h3 : ∑ v ∈ m.toFinset, part K Z Q m v =
          ∑ u ∈ sh {m}, if u ∈ Nq K Z Q then (gam K u : ℚ) / dT K Q u else 0 := by
        rw [h2, sum_image (erase_injOn m)]; rfl
      rw [h3, ← sum_filter, ← sum_filter, filter_mem_eq_inter, filter_mem_eq_inter, inter_comm]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun u hu => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : 0 < dT K Q u := by
      obtain ⟨v, hv⟩ := mem_sh.1 (mem_sdiff.1 hu).1
      exact card_pos.2 ⟨_, mem_filter.2 ⟨hv, mem_sh.2 ⟨v, mem_singleton_self _⟩⟩⟩
    rw [← dT]
    have : (dT K Q u : ℚ) ≠ 0 := by exact_mod_cast this.ne'
    field_simp
  · have h1 : ∀ m ∈ Tc K Q, ∑ v ∈ Xs Q m, 1 / (tw K Q (v ::ₘ m) : ℚ) =
        ∑ w ∈ Q, if m ∈ sh {w} then 1 / (tw K Q w : ℚ) else 0 := fun m _ => by
      have h2 : Q.filter (m ∈ sh {·}) = (Xs Q m).image fun v => v ::ₘ m := by
        ext w
        simp only [mem_filter, mem_image, mem_Xs, mem_sh, mem_singleton]
        constructor
        · rintro ⟨h1, v, rfl⟩; exact ⟨v, h1, rfl⟩
        · rintro ⟨v, h1, rfl⟩; exact ⟨h1, v, rfl⟩
      rw [← sum_filter, h2, sum_image fun a _ b _ h => by simpa using h]
    rw [sum_congr rfl h1, sum_comm, card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun w hw => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← tw]
    have h3 := tw_ge hw (ho w hw)
    have h4 : 0 < tw K Q w := by
      by_contra h0
      have h5 : w.toFinset.card ≤ 1 := by split_ifs at h3 <;> omega
      -- then `w` is a power of one outer variable
      obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [hQ w hw]; omega : 0 < w.card)
      have h6 : w = Multiset.replicate 4 a := by
        rw [← hQ w hw]
        exact Multiset.eq_replicate_card.2 fun b hb =>
          card_le_one.1 h5 b (Multiset.mem_toFinset.2 hb) a (Multiset.mem_toFinset.2 ha)
      have h7 : 0 < w.toFinset.card := card_pos.2 ⟨a, Multiset.mem_toFinset.2 ha⟩
      have h8 : oc K w = 1 := by
        by_contra h8
        rw [ite_eq_right h8] at h3
        omega
      have h9 : oc K (a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0) = 1 := by rw [← h8, h6]; rfl
      simp only [oc_cons] at h9
      split_ifs at h9 <;> simp [oc] at h9
    have : (tw K Q w : ℚ) ≠ 0 := by exact_mod_cast h4.ne'
    push_cast
    field_simp

variable (hZ : ∀ m ∈ sh Q, oc K m = 0 → sh {m} ⊆ Z)
include hZ

/-- If `u v` divides a member of `Q` and `u` is in `Nq`, then `u v` has an outer variable. -/
theorem cons_mem_Tc {u : Multiset V} {v v' : V} (hu : u ∈ Nq K Z Q) (h : v ::ₘ v' ::ₘ u ∈ Q) :
    v' ::ₘ u ∈ Tc K Q :=
  mem_filter.2 ⟨mem_sh.2 ⟨v, h⟩, fun h0 => (mem_sdiff.1 hu).2
    (hZ _ (mem_sh.2 ⟨v, h⟩) h0 (mem_sh.2 ⟨v', mem_singleton_self _⟩))⟩

theorem le_dT {u : Multiset V} {Y : Finset V} (h : ∀ v ∈ Y, v ::ₘ u ∈ Tc K Q) :
    Y.card ≤ dT K Q u :=
  card_le_card_of_injOn (fun v => v ::ₘ u)
    (fun v hv => mem_filter.2 ⟨h v hv, mem_sh.2 ⟨v, mem_singleton_self _⟩⟩)
    fun a _ b _ h => by simpa using h

theorem part_le {u : Multiset V} {v : V} {Y : Finset V}
    (hY : Y.Nonempty) (h : u ∈ Nq K Z Q → ∀ v ∈ Y, v ::ₘ u ∈ Tc K Q) :
    part K Z Q (v ::ₘ u) v ≤ (gam K u : ℚ) / Y.card := by
  have h0 : (0 : ℚ) < Y.card := by exact_mod_cast card_pos.2 hY
  rw [part, Multiset.erase_cons_head]
  split_ifs with hu
  · have := le_dT hZ (h hu)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h0 (by exact_mod_cast this)
  · exact div_nonneg (Nat.cast_nonneg _) h0.le

/-- Inequality (2). -/
theorem part_le_insert {u : Multiset V} {v : V} (hm : v ::ₘ u ∈ Tc K Q) :
    part K Z Q (v ::ₘ u) v ≤ (gam K u : ℚ) / (insert v (Xs Q (v ::ₘ u))).card := by
  refine part_le hZ ⟨v, mem_insert_self _ _⟩ fun hu v' hv' => ?_
  rcases mem_insert.1 hv' with rfl | hv'
  · exact hm
  · rw [mem_Xs, Multiset.cons_swap] at hv'
    exact cons_mem_Tc hZ hu hv'

omit hZ

/-- The share of a quartic, in terms of the type of `m`. -/
theorem share_le {m : Multiset V} (hm : m ∈ Tc K Q) {v : V} (hv : v ∈ Xs Q m) {k : ℕ} (hk : 0 < k)
    (h : k + (if oc K m + (if v ∈ K then 0 else 1) = 1 then 1 else 0) ≤
      m.toFinset.card + if v ∈ m then 0 else 1) :
    1 / (tw K Q (v ::ₘ m) : ℚ) ≤ 1 / k := by
  have h1 : oc K (v ::ₘ m) ≠ 0 := by
    have := (mem_filter.1 hm).2
    rw [oc_cons]
    omega
  have h2 := tw_ge (mem_Xs.1 hv) h1
  rw [oc_cons, Multiset.toFinset_cons, card_insert_eq_ite] at h2
  simp only [Multiset.mem_toFinset] at h2
  refine one_div_le_one_div_of_le (by exact_mod_cast hk) ?_
  have : k ≤ tw K Q (v ::ₘ m) := by
    by_cases hvm : v ∈ m
    · rw [ite_eq_left hvm] at h h2; omega
    · rw [ite_eq_right hvm] at h h2; omega
  exact_mod_cast this

end load

end PureOUnimodality
