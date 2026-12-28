import Conjectures.IntersectingShadowThreshold.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
# Intersecting shadow thresholds: the width lemma

A single weighted count of pairs (member, shadow set) gives both the local incidence bound and
the restricted shadow bound of Frankl and Katona, with its strict form.
-/

namespace IntersectingShadowThreshold

open Finset
open scoped FinsetFamily

lemma pre_sdiff {X S : Finset ℕ} {N M : ℕ} (hS : S ⊆ X) (hX : X \ S ⊆ range N) (hNM : N ≤ M) :
    pre X M = pre S M + #(X \ S) := by
  unfold pre
  rw [← card_union_of_disjoint]
  · congr 1
    ext a
    have h3 := @hX a
    have h4 := @hS a
    simp only [mem_union, mem_inter, mem_sdiff, mem_range] at *
    constructor
    · rintro ⟨h1, h2⟩; by_cases h : a ∈ S <;> simp [h, h1, h2]
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨h4 h1, h2⟩
      · refine ⟨h.1, ?_⟩; have := h3 h; omega
  · exact disjoint_left.2 fun a ha h => (mem_sdiff.1 h).2 (mem_inter.1 ha).1

/-- The sets obtained from members `X` by deleting `j` points inside `[N X]`. -/
def innerShadow (j : ℕ) (N : Finset ℕ → ℕ) (𝒜 : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  𝒜.biUnion fun X => (powersetCard j (X ∩ range (N X))).image (X \ ·)

lemma mem_innerShadow {j : ℕ} {N : Finset ℕ → ℕ} {𝒜 : Finset (Finset ℕ)} {S : Finset ℕ} :
    S ∈ innerShadow j N 𝒜 ↔ ∃ X ∈ 𝒜, S ⊆ X ∧ X \ S ⊆ range (N X) ∧ #(X \ S) = j := by
  simp only [innerShadow, mem_biUnion, mem_image, mem_powersetCard]
  constructor
  · rintro ⟨X, hX, J, ⟨hJ, hc⟩, rfl⟩
    have e : X \ (X \ J) = J := Finset.sdiff_sdiff_eq_self (hJ.trans inter_subset_left)
    exact ⟨X, hX, sdiff_subset, by rw [e]; exact hJ.trans inter_subset_right, by rw [e, hc]⟩
  · rintro ⟨X, hX, h1, h2, h3⟩
    exact ⟨X, hX, X \ S, ⟨subset_inter sdiff_subset h2, h3⟩, Finset.sdiff_sdiff_eq_self h1⟩

lemma innerShadow_subset (j : ℕ) (N : Finset ℕ → ℕ) (𝒜 : Finset (Finset ℕ)) :
    innerShadow j N 𝒜 ⊆ ∂^[j] 𝒜 := by
  intro S hS
  obtain ⟨X, hX, h1, -, h3⟩ := mem_innerShadow.1 hS
  exact mem_shadow_iterate_iff_exists_sdiff.2 ⟨X, hX, h1, h3⟩

/-- The weighted incidence count. -/
theorem weighted_count {j : ℕ} {N : Finset ℕ → ℕ} {𝒜 : Finset (Finset ℕ)}
    (det : ∀ X ∈ 𝒜, ∀ X' ∈ 𝒜, ∀ S, S ⊆ X → S ⊆ X' → X \ S ⊆ range (N X) →
      X' \ S ⊆ range (N X') → #(X \ S) = j → #(X' \ S) = j → N X = N X') :
    ∑ X ∈ 𝒜, ((pre X (N X)).choose j : ℝ) / ((N X - pre X (N X) + j).choose j) ≤
      #(innerShadow j N 𝒜) := by
  classical
  set P : Finset ℕ → Finset ℕ → Prop :=
    fun X S => S ⊆ X ∧ X \ S ⊆ range (N X) ∧ #(X \ S) = j with hP
  have h1 : ∀ X ∈ 𝒜, ((pre X (N X)).choose j : ℝ) / ((N X - pre X (N X) + j).choose j) =
      ∑ S ∈ innerShadow j N 𝒜 with P X S, 1 / ((N X - pre X (N X) + j).choose j : ℝ) := by
    intro X hX
    rw [sum_const, nsmul_eq_mul, mul_one_div]
    congr 2
    have : (innerShadow j N 𝒜).filter (P X) =
        (powersetCard j (X ∩ range (N X))).image (X \ ·) := by
      ext S
      simp only [mem_filter, mem_image, mem_powersetCard, hP]
      constructor
      · rintro ⟨-, h1, h2, h3⟩
        exact ⟨X \ S, ⟨subset_inter sdiff_subset h2, h3⟩, Finset.sdiff_sdiff_eq_self h1⟩
      · rintro ⟨J, ⟨hJ, hc⟩, rfl⟩
        have e : X \ (X \ J) = J := Finset.sdiff_sdiff_eq_self (hJ.trans inter_subset_left)
        have h2 : X \ J ⊆ X ∧ X \ (X \ J) ⊆ range (N X) ∧ #(X \ (X \ J)) = j :=
          ⟨sdiff_subset, by rw [e]; exact hJ.trans inter_subset_right, by rw [e, hc]⟩
        exact ⟨mem_innerShadow.2 ⟨X, hX, h2⟩, h2⟩
    rw [this, card_image_of_injOn, card_powersetCard]; · rfl
    intro J hJ J' hJ' he
    have hJ := (mem_powersetCard.1 hJ).1.trans inter_subset_left
    have hJ' := (mem_powersetCard.1 hJ').1.trans inter_subset_left
    simp only at he
    rw [← Finset.sdiff_sdiff_eq_self hJ, he, Finset.sdiff_sdiff_eq_self hJ']
  rw [sum_congr rfl h1]
  simp_rw [sum_filter]
  rw [sum_comm]
  have h2 : ∀ S ∈ innerShadow j N 𝒜,
      ∑ X ∈ 𝒜, (if P X S then 1 / ((N X - pre X (N X) + j).choose j : ℝ) else 0) ≤ 1 := by
    intro S hS
    obtain ⟨X₀, hX₀, h₀⟩ := mem_innerShadow.1 hS
    rw [← sum_filter]
    have hN : ∀ X ∈ 𝒜.filter (P · S), N X = N X₀ := by
      intro X hX
      obtain ⟨hX, h⟩ := mem_filter.1 hX
      exact det X hX X₀ hX₀ S h.1 h₀.1 h.2.1 h₀.2.1 h.2.2 h₀.2.2
    have hpre : ∀ X ∈ 𝒜.filter (P · S), pre X (N X) = pre S (N X₀) + j := by
      intro X hX
      have h := (mem_filter.1 hX).2
      rw [← hN X hX, pre_sdiff h.1 h.2.1 le_rfl, h.2.2]
    have hw : ∀ X ∈ 𝒜.filter (P · S), 1 / ((N X - pre X (N X) + j).choose j : ℝ) =
        1 / ((N X₀ - pre S (N X₀)).choose j : ℝ) := by
      intro X hX
      have := pre_le X (N X)
      rw [hpre X hX, hN X hX] at this
      rw [hpre X hX, hN X hX]
      congr 3; omega
    rw [sum_congr rfl hw, sum_const, nsmul_eq_mul, mul_one_div]
    have hcard : #(𝒜.filter (P · S)) ≤ (N X₀ - pre S (N X₀)).choose j := by
      have : #(range (N X₀) \ S) = N X₀ - pre S (N X₀) := by
        rw [card_sdiff, card_range]; rfl
      rw [← this, ← card_powersetCard]
      refine card_le_card_of_injOn (fun X => X \ S) ?_ ?_
      · intro X hX
        have h := (mem_filter.1 hX).2
        rw [mem_coe, mem_powersetCard]
        refine ⟨fun a ha => mem_sdiff.2 ⟨?_, (mem_sdiff.1 ha).2⟩, h.2.2⟩
        rw [← hN X hX]; exact h.2.1 ha
      · intro X hX Y hY he
        have hX := (mem_filter.1 hX).2.1
        have hY := (mem_filter.1 hY).2.1
        simp only at he
        rw [← sdiff_union_of_subset hX, he, sdiff_union_of_subset hY]
    exact div_le_one_of_le₀ (by exact_mod_cast hcard) (by positivity)
  calc _ ≤ ∑ S ∈ innerShadow j N 𝒜, (1 : ℝ) := sum_le_sum h2
    _ = _ := by simp

/-- Local incidence counting on `[r]`. -/
theorem local_count {j a r : ℕ} {𝒜 : Finset (Finset ℕ)} (hs : (𝒜 : Set (Finset ℕ)).Sized a)
    (hr : ∀ X ∈ 𝒜, X ⊆ range r) :
    (a.choose j : ℝ) / ((r - a + j).choose j) * #𝒜 ≤ #(∂^[j] 𝒜) := by
  have h := weighted_count (j := j) (N := fun _ => r) (𝒜 := 𝒜) (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)
  have h2 : ∀ X ∈ 𝒜, ((pre X r).choose j : ℝ) / ((r - pre X r + j).choose j) =
      (a.choose j : ℝ) / ((r - a + j).choose j) := by
    intro X hX
    rw [pre_of_subset (hr X hX), hs hX]
  rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_comm] at h
  exact h.trans (by exact_mod_cast card_le_card (innerShadow_subset _ _ _))

/-! ### The ratio `R(u, v)` -/

/-- The ratio (6), in the form `C(u + v, j) / C(v + j, j)`. -/
noncomputable def R (j u v : ℕ) : ℝ := ((u + v).choose j : ℝ) / ((v + j).choose j)

lemma R_pos {j u v : ℕ} (h : j ≤ u) : 0 < R j u v := by
  have : 0 < (u + v).choose j := Nat.choose_pos (by omega)
  have : 0 < (v + j).choose j := Nat.choose_pos (by omega)
  unfold R; positivity

lemma choose_step (n j : ℕ) (h : j ≤ n) :
    ((n + 1).choose j : ℝ) * (n + 1 - j) = n.choose j * (n + 1) := by
  have := Nat.choose_mul_succ_eq n j
  have h' : ((n + 1 - j : ℕ) : ℝ) = n + 1 - j := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [← h']; exact_mod_cast this.symm

lemma R_succ {j u v : ℕ} (h : j ≤ u) :
    R j u (v + 1) * ((u + v + 1 - j) * (v + 1 + j)) = R j u v * ((u + v + 1) * (v + 1)) := by
  have h1 := choose_step (u + v) j (by omega)
  have h2 := choose_step (v + j) j (by omega)
  have p1 : (0 : ℝ) < (v + j).choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have p2 : (0 : ℝ) < (v + 1 + j).choose j := by exact_mod_cast Nat.choose_pos (by omega)
  unfold R
  rw [show u + (v + 1) = u + v + 1 by ring]
  rw [show v + j + 1 = v + 1 + j by ring] at h2
  push_cast at h1 h2
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff p2.ne' p1.ne']
  linear_combination ((v : ℝ) + 1 + j) * ((v + j).choose j : ℝ) * h1 -
    ((u + v).choose j : ℝ) * (u + v + 1) * h2

lemma R_succ_le {j u v : ℕ} (h : j ≤ u) : R j u (v + 1) ≤ R j u v := by
  have h1 := R_succ (v := v) h
  have h' : (j : ℝ) ≤ u := by exact_mod_cast h
  have p := R_pos (v := v) h
  have hv : (0 : ℝ) ≤ v := by positivity
  have hj : (0 : ℝ) ≤ j := by positivity
  have hq : (0 : ℝ) < (u + v + 1 - j) * (v + 1 + j) := by apply mul_pos <;> linarith
  refine le_of_mul_le_mul_right ?_ hq
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ p.le
  nlinarith [mul_nonneg hj (sub_nonneg.2 h')]

lemma R_succ_lt {j u v : ℕ} (hj : 1 ≤ j) (h : j < u) : R j u (v + 1) < R j u v := by
  have h1 := R_succ (v := v) h.le
  have h' : (j : ℝ) < u := by exact_mod_cast h
  have p := R_pos (v := v) h.le
  have hv : (0 : ℝ) ≤ v := by positivity
  have hj : (0 : ℝ) < j := by exact_mod_cast hj
  have hq : (0 : ℝ) < (u + v + 1 - j) * (v + 1 + j) := by apply mul_pos <;> linarith
  refine lt_of_mul_lt_mul_right ?_ hq.le
  rw [h1]
  refine mul_lt_mul_of_pos_left ?_ p
  nlinarith [mul_pos hj (sub_pos.2 h')]

lemma R_anti {j u v v' : ℕ} (h : j ≤ u) (hv : v ≤ v') : R j u v' ≤ R j u v :=
  antitone_nat_of_succ_le (fun _ => R_succ_le h) hv

lemma R_strictAnti {j u v v' : ℕ} (hj : 1 ≤ j) (h : j < u) (hv : v < v') : R j u v' < R j u v :=
  strictAnti_nat_of_succ_lt (fun _ => R_succ_lt hj h) hv

lemma term_ge {j u h e : ℕ} (he : u + h ≤ e) :
    R j u h ≤ (e.choose j : ℝ) / ((u + 2 * h - e + j).choose j) := by
  have p2 : (0 : ℝ) < (u + 2 * h - e + j).choose j := by
    exact_mod_cast Nat.choose_pos (by omega)
  unfold R
  apply div_le_div₀ (by positivity) _ p2
  · exact_mod_cast Nat.choose_le_choose j (by omega)
  · exact_mod_cast Nat.choose_le_choose j he

lemma choose_lt_choose {j e e' : ℕ} (hj : 1 ≤ j) (hje : j ≤ e) (h : e < e') :
    e.choose j < e'.choose j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  refine lt_of_lt_of_le ?_ (Nat.choose_le_choose _ h)
  rw [Nat.choose_succ_succ]
  have : 0 < e.choose i := Nat.choose_pos (by omega)
  simp only [Nat.succ_eq_add_one] at *
  omega

lemma term_gt {j u h e : ℕ} (hj : 1 ≤ j) (hju : j ≤ u) (he : u + h < e) :
    R j u h < (e.choose j : ℝ) / ((u + 2 * h - e + j).choose j) := by
  have p2 : (0 : ℝ) < (u + 2 * h - e + j).choose j := by
    exact_mod_cast Nat.choose_pos (by omega)
  unfold R
  apply div_lt_div₀ _ _ (by positivity) p2
  · exact_mod_cast choose_lt_choose hj (by omega) he
  · exact_mod_cast Nat.choose_le_choose j (by omega)

/-! ### The width lemma -/

open Classical in
/-- The last `h ≤ v` at which `X` hits. -/
noncomputable def lastHit (u v : ℕ) (X : Finset ℕ) : ℕ :=
  Nat.findGreatest (fun h => u + h ≤ pre X (u + 2 * h)) v

lemma lastHit_le (u v : ℕ) (X : Finset ℕ) : lastHit u v X ≤ v := Nat.findGreatest_le _

lemma lastHit_spec {u v : ℕ} {X : Finset ℕ} (h : Hit u v X) :
    u + lastHit u v X ≤ pre X (u + 2 * lastHit u v X) := by
  classical
  obtain ⟨h, hv, hh⟩ := h
  exact Nat.findGreatest_spec (P := fun h => u + h ≤ pre X (u + 2 * h)) hv hh

lemma lastHit_max {u v h : ℕ} {X : Finset ℕ} (h1 : lastHit u v X < h) (h2 : h ≤ v) :
    pre X (u + 2 * h) < u + h := by
  classical
  exact not_le.1 (Nat.findGreatest_is_greatest (P := fun h => u + h ≤ pre X (u + 2 * h)) h1 h2)

lemma lastHit_det {j u v : ℕ} {X X' S : Finset ℕ} (hX' : Hit u v X')
    (h1 : S ⊆ X) (h2 : S ⊆ X') (h3 : X \ S ⊆ range (u + 2 * lastHit u v X))
    (h4 : X' \ S ⊆ range (u + 2 * lastHit u v X')) (h5 : #(X \ S) = j) (h6 : #(X' \ S) = j) :
    lastHit u v X' ≤ lastHit u v X := by
  by_contra hn
  have hlt := lastHit_max (not_le.1 hn) (lastHit_le u v X')
  have hsp := lastHit_spec hX'
  have e1 := pre_sdiff h1 h3 (by omega : _ ≤ u + 2 * lastHit u v X')
  have e2 := pre_sdiff h2 h4 le_rfl
  omega

lemma width_count {j u v : ℕ} {𝒜 : Finset (Finset ℕ)} (hit : ∀ X ∈ 𝒜, Hit u v X) :
    ∑ X ∈ 𝒜, ((pre X (u + 2 * lastHit u v X)).choose j : ℝ) /
      ((u + 2 * lastHit u v X - pre X (u + 2 * lastHit u v X) + j).choose j) ≤
      #(innerShadow j (fun X => u + 2 * lastHit u v X) 𝒜) := by
  refine weighted_count (N := fun X => u + 2 * lastHit u v X) ?_
  intro X hX X' hX' S h1 h2 h3 h4 h5 h6
  have := lastHit_det (hit X' hX') h1 h2 h3 h4 h5 h6
  have := lastHit_det (hit X hX) h2 h1 h4 h3 h6 h5
  omega

/-- **Width lemma**, display (6). No uniformity is needed for the weak inequality. -/
theorem width_le {j u v : ℕ} {𝒜 : Finset (Finset ℕ)} (hju : j ≤ u) (hit : ∀ X ∈ 𝒜, Hit u v X) :
    R j u v * #𝒜 ≤ #(∂^[j] 𝒜) := by
  refine le_trans ?_ ((width_count hit).trans
    (by exact_mod_cast card_le_card (innerShadow_subset _ _ _)))
  rw [mul_comm, ← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun X hX => ?_
  exact (R_anti hju (lastHit_le u v X)).trans (term_ge (lastHit_spec (hit X hX)))

/-- **Width lemma**, strict form: `1 ≤ j < u` and all members have more than `u + v` points. -/
theorem width_lt {j u v : ℕ} {𝒜 : Finset (Finset ℕ)} (hj : 1 ≤ j) (hju : j < u)
    (hit : ∀ X ∈ 𝒜, Hit u v X) (hne : 𝒜.Nonempty) (hrank : ∀ X ∈ 𝒜, u + v < #X) :
    R j u v * #𝒜 < #(∂^[j] 𝒜) := by
  have hc := width_count (j := j) hit
  have hterm : ∀ X ∈ 𝒜, R j u v ≤ ((pre X (u + 2 * lastHit u v X)).choose j : ℝ) /
      ((u + 2 * lastHit u v X - pre X (u + 2 * lastHit u v X) + j).choose j) := fun X hX =>
    (R_anti hju.le (lastHit_le u v X)).trans (term_ge (lastHit_spec (hit X hX)))
  have hsub : (#(innerShadow j (fun X => u + 2 * lastHit u v X) 𝒜) : ℝ) ≤ #(∂^[j] 𝒜) := by
    exact_mod_cast card_le_card (innerShadow_subset _ _ _)
  have hconst : R j u v * #𝒜 = ∑ _X ∈ 𝒜, R j u v := by rw [sum_const, nsmul_eq_mul, mul_comm]
  by_cases hs : ∃ X ∈ 𝒜, lastHit u v X < v ∨ u + lastHit u v X < pre X (u + 2 * lastHit u v X)
  · obtain ⟨X, hX, h⟩ := hs
    refine lt_of_lt_of_le ?_ (hc.trans hsub)
    rw [hconst]
    refine sum_lt_sum hterm ⟨X, hX, ?_⟩
    rcases h with h | h
    · exact (R_strictAnti hj hju h).trans_le (term_ge (lastHit_spec (hit X hX)))
    · exact (R_anti hju.le (lastHit_le u v X)).trans_lt (term_gt hj hju.le h)
  · push Not at hs
    have hv : ∀ X ∈ 𝒜, lastHit u v X = v := fun X hX =>
      le_antisymm (lastHit_le u v X) (hs X hX).1
    have hp : ∀ X ∈ 𝒜, pre X (u + 2 * v) = u + v := by
      intro X hX
      have h1 := (hs X hX).2
      have h2 := lastHit_spec (hit X hX)
      rw [hv X hX] at h1 h2
      omega
    have h1 : R j u v * #𝒜 ≤ #(innerShadow j (fun X => u + 2 * lastHit u v X) 𝒜) := by
      rw [hconst]; exact (sum_le_sum hterm).trans hc
    refine h1.trans_lt ?_
    norm_cast
    apply card_lt_card
    refine ⟨innerShadow_subset _ _ _, fun hcon => ?_⟩
    obtain ⟨X, hX⟩ := hne
    -- delete one point outside the prefix and `j - 1` inside
    have hz : ∃ z ∈ X, z ∉ range (u + 2 * v) := by
      by_contra hn
      push Not at hn
      have := pre_of_subset (X := X) (r := u + 2 * v) hn
      have h3 := hrank X hX
      rw [hp X hX] at this; omega
    obtain ⟨z, hzX, hz⟩ := hz
    obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq (s := X ∩ range (u + 2 * v)) (n := j - 1)
      (by have := hp X hX; unfold pre at this; omega)
    have hzJ : z ∉ J := fun h => hz (mem_inter.1 (hJ h)).2
    have hins : insert z J ⊆ X := insert_subset hzX (hJ.trans inter_subset_left)
    have hmem : X \ insert z J ∈ ∂^[j] 𝒜 := by
      refine mem_shadow_iterate_iff_exists_sdiff.2 ⟨X, hX, sdiff_subset, ?_⟩
      rw [Finset.sdiff_sdiff_eq_self hins, card_insert_of_notMem hzJ, hJc]; omega
    obtain ⟨X', hX', h4, h5, h6⟩ := mem_innerShadow.1 (hcon hmem)
    simp only [hv X' hX'] at h5
    have h7 := pre_sdiff h4 h5 le_rfl
    rw [hp X' hX', h6] at h7
    have h8 : pre X (u + 2 * v) = pre (X \ insert z J) (u + 2 * v) + #J := by
      unfold pre
      rw [← card_union_of_disjoint]
      · congr 1
        ext a
        have := @hJ a
        simp only [mem_union, mem_inter, mem_sdiff, mem_insert] at *
        constructor
        · rintro ⟨h1, h2⟩
          by_cases h : a ∈ J
          · exact Or.inr h
          · refine Or.inl ⟨⟨h1, ?_⟩, h2⟩
            rintro (rfl | h')
            · exact hz h2
            · exact h h'
        · rintro (⟨h1, h2⟩ | h)
          · exact ⟨h1.1, h2⟩
          · exact this h
      · exact disjoint_left.2 fun a ha h =>
          (mem_sdiff.1 (mem_inter.1 ha).1).2 (mem_insert_of_mem h)
    rw [hp X hX] at h8
    omega

/-! ### The constants of the written proof -/

/-- `C(N, e - j) / C(N, e) = C(e, j) / C(N - e + j, j)`. -/
lemma choose_ratio {N e j : ℕ} (hj : j ≤ e) (he : e ≤ N) :
    (N.choose (e - j) : ℝ) / N.choose e = (e.choose j : ℝ) / ((N - e + j).choose j) := by
  have h := Nat.choose_mul (n := N) (k := e) (s := e - j) (Nat.sub_le _ _)
  rw [Nat.choose_symm hj, show N - (e - j) = N - e + j by omega,
    show e - (e - j) = j by omega] at h
  have p1 : (0 : ℝ) < N.choose e := by exact_mod_cast Nat.choose_pos he
  have p2 : (0 : ℝ) < (N - e + j).choose j := by exact_mod_cast Nat.choose_pos (by omega)
  rw [div_eq_div_iff p1.ne' p2.ne']
  have : (N.choose e : ℝ) * e.choose j = N.choose (e - j) * (N - e + j).choose j := by
    exact_mod_cast h
  linarith

/-- The width ratio (2.7) of Frankl and Katona, the number `γ` in (1). -/
noncomputable def widthRatio (t j w : ℕ) : ℝ :=
  ((t + 2 * w).choose (t + w - j) : ℝ) / (t + 2 * w).choose (t + w)

lemma widthRatio_eq {t j : ℕ} (w : ℕ) (h : j ≤ t) : widthRatio t j w = R j t w := by
  unfold widthRatio R
  rw [choose_ratio (by omega) (by omega), show t + 2 * w - (t + w) = w by omega]

/-- Display (7): `R(t + 1, w - 1) = γ (w + j) / w`, written with `w + 1` for `w`. -/
lemma R_gap (j t w : ℕ) :
    R j (t + 1) w * (w + 1) = R j t (w + 1) * (w + 1 + j) := by
  have h2 := choose_step (w + j) j (by omega)
  have p1 : (0 : ℝ) < (w + j).choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have p2 : (0 : ℝ) < (w + 1 + j).choose j := by exact_mod_cast Nat.choose_pos (by omega)
  unfold R
  rw [show t + 1 + w = t + (w + 1) by ring]
  rw [show w + j + 1 = w + 1 + j by ring] at h2
  push_cast at h2
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff p1.ne' p2.ne']
  linear_combination ((t + (w + 1)).choose j : ℝ) * h2

/-- The ratio `ρ_r = C(r, d - j) / C(r, d)`, in the form `C(d, j) / C(r - d + j, j)`
(see `choose_ratio`). -/
noncomputable def rho (j d r : ℕ) : ℝ := (d.choose j : ℝ) / ((r - d + j).choose j)

/-- `ρ_{m-1} (d - j) = γ d`, where `m = t + 2w + 2`, `d = t + w + 1`. -/
lemma rho_low {t j : ℕ} (w : ℕ) (hj : j ≤ t) :
    rho j (t + w + 1) (t + 2 * w + 1) * (t + w + 1 - j) = R j t w * (t + w + 1) := by
  have h1 := choose_step (t + w) j (by omega)
  unfold rho R
  rw [show t + 2 * w + 1 - (t + w + 1) = w by omega]
  push_cast at h1
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, h1]

lemma rho_succ (t j w c : ℕ) :
    rho j (t + w + 1) (t + w + 1 + (c + 1)) * (c + 1 + j) =
      rho j (t + w + 1) (t + w + 1 + c) * (c + 1) := by
  have h2 := choose_step (c + j) j (by omega)
  have p1 : (0 : ℝ) < (c + j).choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have p2 : (0 : ℝ) < (c + 1 + j).choose j := by exact_mod_cast Nat.choose_pos (by omega)
  unfold rho
  rw [show t + w + 1 + (c + 1) - (t + w + 1) = c + 1 by omega,
    show t + w + 1 + c - (t + w + 1) = c by omega]
  rw [show c + j + 1 = c + 1 + j by ring] at h2
  push_cast at h2
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff p2.ne' p1.ne']
  linear_combination -((t + w + 1).choose j : ℝ) * h2

lemma rho_anti {j d r r' : ℕ} (h : r ≤ r') : rho j d r' ≤ rho j d r := by
  unfold rho
  have p2 : (0 : ℝ) < (r - d + j).choose j := by exact_mod_cast Nat.choose_pos (by omega)
  apply div_le_div_of_nonneg_left (by positivity) p2
  exact_mod_cast Nat.choose_le_choose j (by omega)

/-- **Katona's intersecting shadow theorem**: a `t`-intersecting family of `k`-sets has
`|∂^j 𝒜| ≥ (C(2k - t, k - j) / C(2k - t, k)) |𝒜|` for `j ≤ t`. This is the width `w = k - t`. -/
theorem katona_shadow {t j k : ℕ} (ht : 1 ≤ t) (hj : j ≤ t) {𝒜 : Finset (Finset ℕ)}
    (hk : (𝒜 : Set (Finset ℕ)).Sized k) (h : TInt t 𝒜) :
    widthRatio t j (k - t) * #𝒜 ≤ #(∂^[j] 𝒜) := by
  obtain ⟨𝒜', hs, hr, ht'⟩ := exists_shifted 𝒜
  rw [widthRatio_eq _ hj, ← hr.card]
  refine (width_le hj fun X hX => ?_).trans (by exact_mod_cast hr.shadow j)
  exact hit_full ht hs (ht' t h) (hr.sized k hk) hX

/-- For `j = t` the width ratio is one. -/
lemma widthRatio_self (t w : ℕ) : widthRatio t t w = 1 := by
  rw [widthRatio_eq w le_rfl, R, add_comm w t]
  exact div_self (by exact_mod_cast (Nat.choose_pos (by omega)).ne')

end IntersectingShadowThreshold
