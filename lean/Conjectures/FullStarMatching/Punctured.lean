import Conjectures.FullStarMatching.Exact

/-!
# The construction for a punctured plane

The lower bound in (10) for `s = r ^ 2 - 1`, with an exceptional noncenter whose letters are the
directions towards the missing point.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {r s q : ℕ}

/-- The points of a plane other than the last one. -/
def dropLast (N : ℕ) : Fin (N - 1) → Fin N := Fin.castLE (Nat.sub_le _ _)

theorem dropLast_injective (N : ℕ) : Function.Injective (dropLast N) := Fin.castLE_injective _

theorem sum_dropLast {N : ℕ} (hN : 0 < N) (g : Fin N → ℕ) :
    ∑ p, g p = ∑ a, g (dropLast N a) + g ⟨N - 1, by omega⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Fin.sum_univ_castSucc]; rfl

theorem dropLast_ne {N : ℕ} (hN : 0 < N) (a : Fin (N - 1)) : dropLast N a ≠ ⟨N - 1, by omega⟩ := by
  intro h
  have h1 := congrArg Fin.val h
  have h2 : (dropLast N a).val = a.val := rfl
  have := a.2
  simp only at h1; omega

/-- Lines on the punctured plane, with the directions towards the missing point. -/
structure Punctured (r : ℕ) (b : Fin (r ^ 2 - 1) → Fin (r ^ 2 - 1) → Fin (r + 1))
    (σ : Fin (r ^ 2 - 1) → Fin (r + 1)) : Prop where
  symm : ∀ a c, b a c = b c a
  lines : IsLines b
  size : ∀ a j, ldeg b a j + (if j = σ a then 1 else 0) = r - 1
  short : ∀ a c, a ≠ c → σ a = σ c → b a c = σ a
  count : ∀ j, (univ.filter fun a => σ a = j).card = r - 1
  free : ∀ j, (wordGraph b fun _ => j).CliqueFree (r + 1)

theorem PlaneExists.exists_punctured (hr : 2 ≤ r) (h : PlaneExists r) :
    ∃ b σ, Punctured r b σ := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨b, hb⟩ := hL.exists_directions hr
  have hN : 0 < r ^ 2 := by positivity
  let f := dropLast (r ^ 2)
  let o : Fin (r ^ 2) := ⟨r ^ 2 - 1, by omega⟩
  have hf : Function.Injective f := dropLast_injective _
  have ho : ∀ a, f a ≠ o := dropLast_ne hN
  refine ⟨fun a c => b (f a) (f c), fun a => b (f a) o, fun a c => hb.symm _ _,
    fun a c d h1 h2 h3 h4 => hb.lines _ _ _ (hf.ne h1) (hf.ne h2) (hf.ne h3) h4, fun a j => ?_,
    fun a c hac h => ?_, fun j => ?_, fun j => const_cliqueFree hr (by simp) hb f hf j⟩
  · rw [← hb.size (f a) j, ldeg, ldeg, card_filter, card_filter, sum_dropLast hN]
    refine congrArg₂ (· + ·) (sum_congr rfl fun c _ => ?_) ?_
    · have h1 : (f a = f c) ↔ a = c := hf.eq_iff
      by_cases h2 : a = c
      · simp [h2, f]
      · have h3 : f a ≠ f c := fun h => h2 (h1.1 h)
        by_cases h4 : b (f a) (f c) = j
        · exact (ite_eq_left ⟨h2, h4⟩).trans (ite_eq_left ⟨h3, h4⟩).symm
        · exact (ite_eq_right fun h => h4 h.2).trans (ite_eq_right fun h => h4 h.2).symm
    · by_cases h4 : b (f a) o = j
      · exact (ite_eq_left h4.symm).trans (ite_eq_left ⟨ho a, h4⟩).symm
      · exact (ite_eq_right fun h => h4 h.symm).trans (ite_eq_right fun h => h4 h.2).symm
  · have h' : b o (f a) = b o (f c) := by rw [hb.symm o, hb.symm o]; exact h
    exact (hb.lines o (f a) (f c) (ho a).symm (ho c).symm (hf.ne hac) h').symm
  · rw [← hb.size o j, ldeg, card_filter, card_filter, sum_dropLast hN]
    refine (add_zero _).symm.trans (congrArg₂ (· + ·) (sum_congr rfl fun c _ => ?_) ?_)
    · by_cases h4 : b o (f c) = j
      · exact (ite_eq_left ((hb.symm _ _).trans h4)).trans (ite_eq_left ⟨(ho c).symm, h4⟩).symm
      · exact (ite_eq_right fun h => h4 ((hb.symm _ _).trans h)).trans
          (ite_eq_right fun h => h4 h.2).symm
    · exact (ite_eq_right fun h => h.1 rfl).symm

section

variable {b : Fin (r ^ 2 - 1) → Fin (r ^ 2 - 1) → Fin (r + 1)} {σ : Fin (r ^ 2 - 1) → Fin (r + 1)}

theorem Punctured.ne_const (hr : 2 ≤ r) (hb : Punctured r b σ) (j : Fin (r + 1)) :
    (ne (wordGraph b fun _ => j) : ℝ) = planeSlope r (r ^ 2 - 1) := by
  have h := ne_wordGraph_punctured hr hb.size fun _ => j
  have h1 : oneSided b (fun _ => j) = 0 := by
    rw [oneSided, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨a, d⟩ - ⟨-, e1, e2⟩
    exact e1 (e2.trans (hb.symm d a))
  have h2 : (univ.filter fun a => j = σ a).card = r - 1 := by
    rw [← hb.count j]; congr 1; ext a; simp [eq_comm]
  rw [h1, h2, Nat.cast_sub (by omega)] at h
  push_cast at h; linarith

theorem Punctured.ne_short (hr : 2 ≤ r) (hb : Punctured r b σ) :
    (ne (wordGraph b σ) : ℝ) = planeSlope r (r ^ 2 - 1) + r * (r - 1) / 2 := by
  have h := ne_wordGraph_punctured hr hb.size σ
  have h1 : oneSided b σ = 0 := by
    rw [oneSided, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨a, d⟩ - ⟨e0, e1, e2⟩
    exact e1 ((short_iff hb.lines hb.size e0).2 e2.symm).symm
  have h2 : (univ.filter fun a => σ a = σ a).card = r ^ 2 - 1 := by simp
  rw [h1, h2, Nat.cast_sub (Nat.one_le_pow _ _ (by omega))] at h
  push_cast at h; linarith

/-- The construction with constant words. -/
theorem Punctured.constant_le (hr : 2 ≤ r) (hb : Punctured r b σ) {k h : ℕ} (hh : h < r + 1) :
    (r ^ 2 - 1 : ℕ) * (SimpleGraph.turanNumber ((r + 1) * k + h) (r + 1) : ℝ) +
        planeSlope r (r ^ 2 - 1) * ((r + 1) * k + h : ℕ) + puncturedTriples r ≤
      E (r ^ 2 - 1) (r + 1) ((r + 1) * k + h) := by
  let v : Fin ((r + 1) * k + h) → Word (r ^ 2 - 1) (r + 1) := fun x _ =>
    ⟨x.val % (r + 1), Nat.mod_lt _ (by omega)⟩
  have hfree : (lineSys b v).Free (r + 1) :=
    ⟨lineSys_linkA hb.lines v, fun x => linkB_free _ x (hb.free _)⟩
  have h1 := (lineSys b v).val_le_E' (by omega) hfree (Fintype.card_fin _) (Fintype.card_fin _)
  have h2 : ((lineSys b v).val : ℝ) ≤ E (r ^ 2 - 1) (r + 1) ((r + 1) * k + h) := by
    exact_mod_cast h1
  refine le_trans (le_of_eq ?_) h2
  rw [lineSys_val (by omega) hh, card_noncol_punctured hr hb.lines hb.size]
  have h3 : ∀ a j, ((sz (fun x => v x a) j : ℝ) - k) * (sz (fun x => v x a) j - k - 1) = 0 := by
    intro a j
    have h5 : sz (fun x => v x a) j = k + if j.val < h then 1 else 0 := by
      rw [← card_mod_eq hh k j, sz]
      congr 1
    rw [h5]; split_ifs <;> simp
  have h4 : ∀ x, (ne (wordGraph b (v x)) : ℝ) = planeSlope r (r ^ 2 - 1) :=
    fun x => hb.ne_const hr _
  simp only [h3, h4, sum_const_zero, zero_div, sub_zero, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- The link of the exceptional noncenter. -/
theorem Punctured.exceptional_free (hr : 2 ≤ r) (hb : Punctured r b σ) {m : ℕ}
    (v : Fin m → Word (r ^ 2 - 1) (r + 1)) (x₀ : Fin m) (hx₀ : v x₀ = σ)
    (hv : ∀ y, y ≠ x₀ → ∃ j, v y = fun _ => j) :
    ((lineSys b v).linkB x₀).CliqueFree (r + 1 + 1) := by
  intro K hK
  have h1 := K.card_toLeft_add_card_toRight
  rw [hK.card_eq] at h1
  have hinj : Set.InjOn σ K.toLeft := by
    intro a ha c hc h
    by_contra hac
    have h2 := hK.isClique (mem_toLeft.1 ha) (mem_toLeft.1 hc) (fun e => hac (Sum.inl_injective e))
    have h3 : (wordGraph b (v x₀)).Adj a c := h2
    rw [hx₀] at h3
    exact h3.2.1 (hb.short a c hac h).symm
  have h2 : K.toRight.card ≤ 1 := by
    rw [card_le_one]
    intro y hy z hz
    by_contra hne
    rw [mem_toRight] at hy hz
    exact hK.isClique hy hz (fun h => hne (Sum.inr_injective h))
  have h3 : K.toLeft.card ≤ r + 1 := by
    rw [← card_image_of_injOn hinj]
    simpa using card_le_univ (K.toLeft.image σ)
  have h4 : K.toLeft.image σ = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hinj, Fintype.card_fin]; omega
  obtain ⟨y, hy⟩ := card_pos.1 (show 0 < K.toRight.card by omega)
  have hadj : ∀ a ∈ K.toLeft, v x₀ a ≠ v y a := fun a ha =>
    hK.isClique (mem_toLeft.1 ha) (mem_toRight.1 hy) (by simp)
  by_cases hyx : y = x₀
  · obtain ⟨a, ha⟩ := card_pos.1 (show 0 < K.toLeft.card by omega)
    exact hadj a ha (by rw [hyx])
  · obtain ⟨j, hj⟩ := hv y hyx
    obtain ⟨a, ha, haj⟩ := mem_image.1 (show j ∈ K.toLeft.image σ by rw [h4]; exact mem_univ j)
    refine hadj a ha ?_
    rw [hx₀, hj]; exact haj

/-- The construction with one exceptional noncenter. -/
theorem Punctured.exceptional_le (hr : 2 ≤ r) (hb : Punctured r b σ) {k h : ℕ} (hh : h + 1 < r + 1) :
    (r ^ 2 - 1 : ℕ) * (SimpleGraph.turanNumber ((r + 1) * k + (h + 1)) (r + 1) : ℝ) +
        planeSlope r (r ^ 2 - 1) * ((r + 1) * k + (h + 1) : ℕ) + puncturedTriples r +
        ((r : ℝ) - 1) / 2 * (r - 2 * h) ≤
      E (r ^ 2 - 1) (r + 1) ((r + 1) * k + (h + 1)) := by
  let v : Fin ((r + 1) * k + (h + 1)) → Word (r ^ 2 - 1) (r + 1) := fun x a =>
    if x.val = (r + 1) * k + h then σ a else ⟨x.val % (r + 1), Nat.mod_lt _ (by omega)⟩
  let x₀ : Fin ((r + 1) * k + (h + 1)) := ⟨(r + 1) * k + h, by omega⟩
  have hx₀ : v x₀ = σ := by funext a; simp [v, x₀]
  have hvc : ∀ y, y ≠ x₀ → v y = fun _ => ⟨y.val % (r + 1), Nat.mod_lt _ (by omega)⟩ := by
    intro y hy
    have : y.val ≠ (r + 1) * k + h := fun e => hy (Fin.ext e)
    funext a; simp [v, this]
  have hfree : (lineSys b v).Free (r + 1) := by
    refine ⟨lineSys_linkA hb.lines v, fun x => ?_⟩
    by_cases hx : x = x₀
    · rw [hx]; exact hb.exceptional_free hr v x₀ hx₀ fun y hy => ⟨_, hvc y hy⟩
    · refine linkB_free _ x ?_
      change (wordGraph b (v x)).CliqueFree (r + 1)
      rw [hvc x hx]; exact hb.free _
  have h1 := (lineSys b v).val_le_E' (by omega) hfree (Fintype.card_fin _) (Fintype.card_fin _)
  have h2 : ((lineSys b v).val : ℝ) ≤ E (r ^ 2 - 1) (r + 1) ((r + 1) * k + (h + 1)) := by
    exact_mod_cast h1
  refine le_trans (le_of_eq ?_) h2
  rw [lineSys_val (by omega) hh, card_noncol_punctured hr hb.lines hb.size]
  -- part sizes
  have h3 : ∀ a j, sz (fun x => v x a) j =
      k + (if j.val < h then 1 else 0) + if σ a = j then 1 else 0 := by
    intro a j
    rw [← card_mod_eq (show h < r + 1 by omega) k j, sz, card_filter, card_filter]
    have e : ∀ g : Fin ((r + 1) * k + h + 1) → ℕ, ∑ x, g x =
        ∑ x : Fin ((r + 1) * k + h), g x.castSucc + g (Fin.last _) := Fin.sum_univ_castSucc
    refine (e fun x => if v x a = j then 1 else 0).trans ?_
    congr 1
    · refine sum_congr rfl fun x _ => ?_
      have hx : x.val ≠ (r + 1) * k + h := x.2.ne
      have : v x.castSucc a = ⟨x.val % (r + 1), Nat.mod_lt _ (by omega)⟩ := by
        simp only [v, Fin.val_castSucc, hx, ite_false]
      rw [this]; simp only [Fin.ext_iff]
    · have : v (Fin.last ((r + 1) * k + h)) a = σ a := by simp [v]
      rw [this]
  have h4 : ∀ a, ∑ j, ((sz (fun x => v x a) j : ℝ) - k) * (sz (fun x => v x a) j - k - 1) =
      if (σ a).val < h then 2 else 0 := by
    intro a
    rw [sum_eq_single (σ a)]
    · rw [h3]; simp only [ite_true]; split_ifs <;> push_cast <;> ring
    · intro j _ hj
      rw [h3]; simp only [Ne.symm hj, ite_false]; split_ifs <;> push_cast <;> ring
    · simp
  have h5 : (∑ a, if (σ a).val < h then (2 : ℝ) else 0) = 2 * (h * (r - 1)) := by
    have e1 : ∀ a, (if (σ a).val < h then (2 : ℝ) else 0) =
        ∑ j : Fin (r + 1), if j.val < h then (if σ a = j then 2 else 0) else 0 := by
      intro a
      rw [sum_eq_single (σ a)]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    rw [sum_congr rfl fun a _ => e1 a, sum_comm]
    have e2 : ∀ j : Fin (r + 1), (∑ a, if j.val < h then (if σ a = j then (2 : ℝ) else 0) else 0) =
        if j.val < h then 2 * ((r : ℝ) - 1) else 0 := by
      intro j
      split_ifs with hj
      · have e3 := hb.count j
        rw [← sum_filter, sum_const, e3, nsmul_eq_mul, Nat.cast_sub (by omega)]; push_cast; ring
      · simp
    rw [sum_congr rfl fun j _ => e2 j, ← sum_filter, sum_const, nsmul_eq_mul]
    have e4 : (univ.filter fun j : Fin (r + 1) => j.val < h).card = h := by
      have e5 := Fin.card_Iio (⟨h, by omega⟩ : Fin (r + 1))
      rw [show (univ.filter fun j : Fin (r + 1) => j.val < h) = Iio ⟨h, by omega⟩ by
        ext j; simp [Fin.lt_def], e5]
    rw [e4]; ring
  have h6 : ∀ x, (ne (wordGraph b (v x)) : ℝ) = planeSlope r (r ^ 2 - 1) +
      if x = x₀ then (r : ℝ) * (r - 1) / 2 else 0 := by
    intro x
    by_cases hx : x = x₀
    · rw [hx, hx₀, hb.ne_short hr]; simp
    · rw [hvc x hx, hb.ne_const hr]; simp [hx]
  simp only [h4, h5, h6, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end

/-- Formula (10) for `s = r ^ 2 - 1`. -/
theorem E_punctured (hr : 2 ≤ r) (hp : PlaneExists r) {k h : ℕ} (hh : h < r + 1)
    (hm : threshold (r ^ 2 - 1) (r + 1) < (r + 1) * k + h) :
    (E (r ^ 2 - 1) (r + 1) ((r + 1) * k + h) : ℝ) =
      (r ^ 2 - 1 : ℕ) * SimpleGraph.turanNumber ((r + 1) * k + h) (r + 1) +
        planeSlope r (r ^ 2 - 1) * ((r + 1) * k + h : ℕ) + puncturedTriples r + extra r h := by
  refine le_antisymm (E_punctured_le hr hp hh hm) ?_
  obtain ⟨b, σ, hb⟩ := hp.exists_punctured hr
  have h1 := hb.constant_le hr (k := k) hh
  rcases Nat.eq_zero_or_pos h with rfl | h0
  · rw [extra, ite_eq_right (by norm_num), add_zero]; exact h1
  · obtain ⟨t, rfl⟩ : ∃ t, h = t + 1 := ⟨h - 1, by omega⟩
    have h2 := hb.exceptional_le hr (k := k) hh
    rw [extra, ite_eq_left (by omega)]
    rcases le_total ((r : ℝ) + 2 - 2 * (t + 1 : ℕ)) 0 with h3 | h3
    · rw [max_eq_left h3, mul_zero, add_zero]; exact h1
    · rw [max_eq_right h3]
      refine le_trans (le_of_eq ?_) h2
      push_cast; ring

end FullStarMatching
