import Conjectures.Erdos132RareDistances.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# A linear family of triples

There are linearly many triples of sites such that every set `{v ∈ P : r ≤ dist q v}` with at least
three elements contains, for each of its points `p`, one of the triples through `p`.

The sites are lifted to a paraboloid.  A triple is a set cut off by a halfspace.  The halfspaces with
at most three points above are counted by averaging over all subsets of `P`, using that the supporting
triangles of a finite set can be charged to their middle vertices.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-- The affine function with the given coefficients. -/
def aff (l : ℝ × ℝ × ℝ) (v : ℂ) : ℝ := l.1 + l.2.1 * v.re + l.2.2 * v.im

theorem aff_unique {l l' : ℝ × ℝ × ℝ} {a b c : ℂ} (h : cr a b c ≠ 0) (ha : aff l a = aff l' a)
    (hb : aff l b = aff l' b) (hc : aff l c = aff l' c) : l = l' := by
  obtain ⟨x, y, z⟩ := l
  obtain ⟨x', y', z'⟩ := l'
  unfold aff at ha hb hc
  unfold cr at h
  dsimp only at ha hb hc
  have h1 : (y - y') * ((b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)) = 0 := by
    linear_combination (c.im - a.im) * (hb - ha) - (b.im - a.im) * (hc - ha)
  have h2 : (z - z') * ((b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)) = 0 := by
    linear_combination (b.re - a.re) * (hc - ha) - (c.re - a.re) * (hb - ha)
  have e1 := (mul_eq_zero.1 h1).resolve_right h
  have e2 := (mul_eq_zero.1 h2).resolve_right h
  have e1 : y = y' := by linarith
  have e2 : z = z' := by linarith
  subst e1 e2
  have : x = x' := by linarith
  rw [this]

theorem aff_line {l l' : ℝ × ℝ × ℝ} {a b e : ℂ} (hab : a ≠ b) (h : cr a b e = 0)
    (ha : aff l a = aff l' a) (hb : aff l b = aff l' b) : aff l e = aff l' e := by
  unfold aff at *
  unfold cr at h
  rw [ne_iff_sq_pos] at hab
  set p := b.re - a.re with hp
  set q := b.im - a.im with hq
  have hpos : 0 < p ^ 2 + q ^ 2 := by rw [hp, hq]; nlinarith
  have hd : (l.2.1 - l'.2.1) * p + (l.2.2 - l'.2.2) * q = 0 := by rw [hp, hq]; linear_combination hb - ha
  have : (p ^ 2 + q ^ 2) * ((l.2.1 - l'.2.1) * (e.re - a.re) + (l.2.2 - l'.2.2) * (e.im - a.im)) = 0 := by
    linear_combination (p * (e.re - a.re) + q * (e.im - a.im)) * hd +
      ((l.2.2 - l'.2.2) * p - (l.2.1 - l'.2.1) * q) * h
  have := (mul_eq_zero.1 this).resolve_left hpos.ne'
  linear_combination ha + this

/-- General position of the lifted sites. -/
def Generic (P : Finset ℂ) (W : ℂ → ℝ) : Prop :=
  (∀ l, (P.filter fun v => W v = aff l v).card ≤ 3) ∧
  ∀ l, ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → W a = aff l a → W b = aff l b →
    W c = aff l c → cr a b c ≠ 0

theorem Generic.neg {P : Finset ℂ} {W : ℂ → ℝ} (h : Generic P W) : Generic P fun v => -W v := by
  have e : ∀ (l : ℝ × ℝ × ℝ) v, aff (-l.1, -l.2.1, -l.2.2) v = -aff l v := by
    intro l v; unfold aff; ring
  have e' : ∀ (l : ℝ × ℝ × ℝ) v, -W v = aff l v ↔ W v = aff (-l.1, -l.2.1, -l.2.2) v := by
    intro l v; rw [e]; exact neg_eq_iff_eq_neg
  refine ⟨fun l => ?_, fun l => ?_⟩
  · simp only [e']; exact h.1 _
  · simp only [e']; exact h.2 _

theorem exists_generic (P : Finset ℂ) (W : ℂ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ W' : ℂ → ℝ, (∀ v ∈ P, |W' v - W v| < ε) ∧ Generic P W' := by
  induction P using Finset.induction_on with
  | empty => exact ⟨W, by simp, by simp, by simp⟩
  | insert e P he ih =>
    obtain ⟨V, hV, hg1, hg2⟩ := ih
    let v3 : ℂ × ℂ × ℂ → ℝ := fun t =>
      if h : ∃ l, V t.1 = aff l t.1 ∧ V t.2.1 = aff l t.2.1 ∧ V t.2.2 = aff l t.2.2 then aff h.choose e
      else 0
    let v2 : ℂ × ℂ → ℝ := fun t =>
      if h : ∃ l, V t.1 = aff l t.1 ∧ V t.2 = aff l t.2 then aff h.choose e else 0
    let Bad : Finset ℝ := (P ×ˢ P ×ˢ P).image v3 ∪ (P ×ˢ P).image v2
    obtain ⟨y, hy, hyB⟩ := ((Set.Ioo_infinite (show W e - ε < W e + ε by linarith)).sdiff
      Bad.finite_toSet).nonempty
    have hyB : y ∉ Bad := hyB
    have bad3 : ∀ l, ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, cr a b c ≠ 0 → V a = aff l a → V b = aff l b →
        V c = aff l c → y ≠ aff l e := by
      intro l a ha b hb c hc h h1 h2 h3 hy
      refine hyB (mem_union_left _ (mem_image.2 ⟨(a, b, c), mem_product.2 ⟨ha, mem_product.2 ⟨hb, hc⟩⟩, ?_⟩))
      have hex : ∃ l, V a = aff l a ∧ V b = aff l b ∧ V c = aff l c := ⟨l, h1, h2, h3⟩
      have hs := hex.choose_spec
      simp only [v3]
      rw [dite_eq_left hex, hy]
      rw [aff_unique h (hs.1.symm.trans h1) (hs.2.1.symm.trans h2) (hs.2.2.symm.trans h3)]
    have bad2 : ∀ l, ∀ a ∈ P, ∀ b ∈ P, a ≠ b → cr a b e = 0 → V a = aff l a → V b = aff l b →
        y ≠ aff l e := by
      intro l a ha b hb hab h h1 h2 hy
      refine hyB (mem_union_right _ (mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, ?_⟩))
      have hex : ∃ l, V a = aff l a ∧ V b = aff l b := ⟨l, h1, h2⟩
      have hs := hex.choose_spec
      simp only [v2]
      rw [dite_eq_left hex, hy]
      exact aff_line hab h (hs.1.symm.trans h1) (hs.2.symm.trans h2)
    have upd : ∀ v ∈ P, Function.update V e y v = V v := fun v hv =>
      Function.update_of_ne (by rintro rfl; exact he hv) _ _
    have upe : Function.update V e y e = y := Function.update_self _ _ _
    refine ⟨Function.update V e y, ?_, ?_, ?_⟩
    · intro v hv
      rcases mem_insert.1 hv with rfl | hv
      · rw [upe, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · rw [upd v hv]; exact hV v hv
    · intro l
      have same : (P.filter fun v => Function.update V e y v = aff l v) = P.filter fun v => V v = aff l v :=
        filter_congr fun v hv => by rw [upd v hv]
      rw [filter_insert, same, upe]
      split_ifs with h
      · by_contra hc
        rw [card_insert_of_notMem fun h => he (mem_filter.1 h).1] at hc
        obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 (by omega :
          2 < (P.filter fun v => V v = aff l v).card)
        have ha := mem_filter.1 ha; have hb := mem_filter.1 hb; have hc := mem_filter.1 hc
        exact bad3 l a ha.1 b hb.1 c hc.1 (hg2 l a ha.1 b hb.1 c hc.1 hab hac hbc ha.2 hb.2 hc.2)
          ha.2 hb.2 hc.2 h
      · exact hg1 l
    · intro l a ha b hb c hc hab hac hbc h1 h2 h3 h0
      rcases mem_insert.1 ha with rfl | ha'
      · have hb := (mem_insert.1 hb).resolve_left hab.symm
        have hc := (mem_insert.1 hc).resolve_left hac.symm
        rw [upd b hb] at h2; rw [upd c hc] at h3; rw [upe] at h1
        exact bad2 l b hb c hc hbc (by unfold cr at h0 ⊢; linarith) h2 h3 h1
      rcases mem_insert.1 hb with rfl | hb'
      · have hc := (mem_insert.1 hc).resolve_left hbc.symm
        rw [upd a ha'] at h1; rw [upd c hc] at h3; rw [upe] at h2
        exact bad2 l a ha' c hc hac (by unfold cr at h0 ⊢; linarith) h1 h3 h2
      rcases mem_insert.1 hc with rfl | hc'
      · rw [upd a ha'] at h1; rw [upd b hb'] at h2; rw [upe] at h3
        exact bad2 l a ha' b hb' hab h0 h1 h2 h3
      · rw [upd a ha'] at h1; rw [upd b hb'] at h2; rw [upd c hc'] at h3
        exact hg2 l a ha' b hb' c hc' hab hac hbc h1 h2 h3 h0

/-- A supporting triangle of the lifted set `S`. -/
def Supp (W : ℂ → ℝ) (S τ : Finset ℂ) : Prop :=
  τ ⊆ S ∧ ∃ l, (∀ v ∈ τ, W v = aff l v) ∧ (∀ v ∈ S, v ∉ τ → W v < aff l v) ∧
    ∃ a ∈ τ, ∃ b ∈ τ, ∃ c ∈ τ, cr a b c ≠ 0

private theorem sorted {τ : Finset ℂ} {X : ℂ → ℝ} (hX : Set.InjOn X (τ : Set ℂ))
    (h : ∃ a ∈ τ, ∃ b ∈ τ, ∃ c ∈ τ, cr a b c ≠ 0) :
    ∃ a ∈ τ, ∃ b ∈ τ, ∃ c ∈ τ, X a < X b ∧ X b < X c ∧ cr a b c ≠ 0 := by
  obtain ⟨a, ha, b, hb, c, hc, h⟩ := h
  have nab : a ≠ b := by rintro rfl; exact h (by unfold cr; ring)
  have nac : a ≠ c := by rintro rfl; exact h (by unfold cr; ring)
  have nbc : b ≠ c := by rintro rfl; exact h (by unfold cr; ring)
  have p1 : cr a c b ≠ 0 := fun h0 => h (by unfold cr at h0 ⊢; linarith)
  have p2 : cr b a c ≠ 0 := fun h0 => h (by unfold cr at h0 ⊢; linarith)
  have p3 : cr b c a ≠ 0 := fun h0 => h (by unfold cr at h0 ⊢; linarith)
  have p4 : cr c a b ≠ 0 := fun h0 => h (by unfold cr at h0 ⊢; linarith)
  have p5 : cr c b a ≠ 0 := fun h0 => h (by unfold cr at h0 ⊢; linarith)
  rcases lt_or_gt_of_ne (hX.ne ha hb nab) with h1 | h1 <;>
  rcases lt_or_gt_of_ne (hX.ne hb hc nbc) with h2 | h2 <;>
  rcases lt_or_gt_of_ne (hX.ne ha hc nac) with h3 | h3
  · exact ⟨a, ha, b, hb, c, hc, h1, h2, h⟩
  · exact absurd (h1.trans h2) h3.not_gt
  · exact ⟨a, ha, c, hc, b, hb, h3, h2, p1⟩
  · exact ⟨c, hc, a, ha, b, hb, h3, h1, p4⟩
  · exact ⟨b, hb, a, ha, c, hc, h1, h3, p2⟩
  · exact ⟨b, hb, c, hc, a, ha, h2, h3, p3⟩
  · exact absurd (h2.trans h1) h3.not_gt
  · exact ⟨c, hc, b, hb, a, ha, h2, h1, p5⟩

private theorem zero_slope {β γ p q p' q' A C A' C' : ℝ} (hp : 0 < p) (hq : 0 < q) (hp' : 0 < p')
    (hq' : 0 < q') (e1 : 0 ≤ -(β * p) + γ * A) (e2 : 0 ≤ β * q + γ * C)
    (e3 : -(β * p') + γ * A' ≤ 0) (e4 : β * q' + γ * C' ≤ 0)
    (hs : 0 < (p * C + q * A) * (p' * C' + q' * A')) : γ = 0 ∧ β = 0 := by
  have g1 : 0 ≤ γ * (p * C + q * A) := by
    have := add_nonneg (mul_nonneg hq.le e1) (mul_nonneg hp.le e2); linarith
  have g2 : 0 ≤ -(γ * (p' * C' + q' * A')) := by
    have := add_nonneg (mul_nonneg hq'.le (neg_nonneg.2 e3)) (mul_nonneg hp'.le (neg_nonneg.2 e4))
    linarith
  have hγ0 : γ = 0 := by
    by_contra hne
    have h1 : 0 < γ ^ 2 := by positivity
    have h2 := mul_nonneg g1 g2
    have h3 := mul_pos h1 hs
    linarith
  refine ⟨hγ0, ?_⟩
  rw [hγ0] at e1 e2
  apply le_antisymm
  · by_contra hc; push Not at hc; linarith [mul_pos hc hp]
  · by_contra hc; push Not at hc; linarith [mul_pos (neg_pos.2 hc) hq]

/-- Two supporting planes meeting at a common middle vertex on the same side agree. -/
private theorem same_plane {k : ℝ} {l l' : ℝ × ℝ × ℝ} {a m c a' c' : ℂ}
    (h1 : a.re + k * a.im < m.re + k * m.im) (h2 : m.re + k * m.im < c.re + k * c.im)
    (h1' : a'.re + k * a'.im < m.re + k * m.im) (h2' : m.re + k * m.im < c'.re + k * c'.im)
    (hm : aff l m = aff l' m) (ha : aff l a ≤ aff l' a) (hc : aff l c ≤ aff l' c)
    (ha' : aff l' a' ≤ aff l a') (hc' : aff l' c' ≤ aff l c')
    (hs : 0 < cr a m c * cr a' m c') : l = l' := by
  unfold aff at hm ha hc ha' hc'
  have key := zero_slope (β := l'.2.1 - l.2.1) (γ := l'.2.2 - l.2.2 - k * (l'.2.1 - l.2.1))
    (p := m.re + k * m.im - (a.re + k * a.im)) (q := c.re + k * c.im - (m.re + k * m.im))
    (p' := m.re + k * m.im - (a'.re + k * a'.im)) (q' := c'.re + k * c'.im - (m.re + k * m.im))
    (A := a.im - m.im) (C := c.im - m.im) (A' := a'.im - m.im) (C' := c'.im - m.im)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by unfold cr at hs; convert hs using 2 <;> ring)
  obtain ⟨hγ, hβ⟩ := key
  rw [hβ] at hγ
  have h21 : l.2.1 = l'.2.1 := by linarith
  have h22 : l.2.2 = l'.2.2 := by linarith
  refine Prod.ext ?_ (Prod.ext h21 h22)
  rw [h21, h22] at hm; linarith

/-- At most two supporting triangles per site. -/
theorem card_supp_le (W : ℂ → ℝ) (S : Finset ℂ) :
    (S.powerset.filter fun τ => Supp W S τ).card ≤ 2 * S.card := by
  -- a horizontal coordinate that separates the sites
  obtain ⟨k, hk⟩ : ∃ k : ℝ, Set.InjOn (fun v : ℂ => v.re + k * v.im) (S : Set ℂ) := by
    let B : Finset ℝ := (S ×ˢ S).image fun p => (p.1.re - p.2.re) / (p.2.im - p.1.im)
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset B
    refine ⟨k, fun v hv w hw h => ?_⟩
    dsimp only at h
    by_cases him : w.im = v.im
    · rw [him] at h; exact Complex.ext (by linarith) him.symm
    · exact absurd (mem_image.2 ⟨(v, w), mem_product.2 ⟨hv, hw⟩, by
        rw [div_eq_iff (sub_ne_zero.2 him)]; linarith⟩) hk
  have ch : ∀ τ ∈ S.powerset.filter (fun τ => Supp W S τ), ∃ a c m : ℂ, ∃ l,
      a ∈ τ ∧ c ∈ τ ∧ m ∈ τ ∧ τ ⊆ S ∧ (∀ v ∈ τ, W v = aff l v) ∧ (∀ v ∈ S, v ∉ τ → W v < aff l v) ∧
      a.re + k * a.im < m.re + k * m.im ∧ m.re + k * m.im < c.re + k * c.im ∧ cr a m c ≠ 0 := by
    intro τ hτ
    obtain ⟨h1, l, h2, h3, h4⟩ := (mem_filter.1 hτ).2
    obtain ⟨a, ha, m, hm, c, hc, i1, i2, i3⟩ := sorted (hk.mono (coe_subset.2 h1)) h4
    exact ⟨a, c, m, l, ha, hc, hm, h1, h2, h3, i1, i2, i3⟩
  choose! a c m l ha hc hm hsub ht hl h1 h2 h3 using ch
  have : (S.powerset.filter fun τ => Supp W S τ).card ≤ (S ×ˢ (univ : Finset Bool)).card := by
    refine card_le_card_of_injOn (fun τ => (m τ, decide (0 < cr (a τ) (m τ) (c τ)))) ?_ ?_
    · intro τ hτ; exact mem_product.2 ⟨hsub τ hτ (hm τ hτ), mem_univ _⟩
    · intro τ hτ σ hσ he
      obtain ⟨e1, e2⟩ := Prod.mk.inj he
      have e2 := decide_eq_decide.1 e2
      have le : ∀ τ ∈ S.powerset.filter (fun τ => Supp W S τ), ∀ v ∈ S, W v ≤ aff (l τ) v := by
        intro τ hτ v hv
        by_cases h : v ∈ τ
        · exact (ht τ hτ v h).le
        · exact (hl τ hτ v hv h).le
      have hs : 0 < cr (a τ) (m τ) (c τ) * cr (a σ) (m σ) (c σ) := by
        rcases lt_or_gt_of_ne (h3 τ hτ) with h | h
        · have : ¬ 0 < cr (a σ) (m σ) (c σ) := fun h' => absurd (e2.2 h') h.not_gt
          exact mul_pos_of_neg_of_neg h (lt_of_le_of_ne (not_lt.1 this) (h3 σ hσ))
        · exact mul_pos h (e2.1 h)
      have pl : l τ = l σ := by
        rw [← e1] at hs
        have hmσ : m τ ∈ σ := e1 ▸ hm σ hσ
        have b1 := h1 σ hσ; have b2 := h2 σ hσ
        rw [← e1] at b1 b2
        refine same_plane (h1 τ hτ) (h2 τ hτ) b1 b2 ?_ ?_ ?_ ?_ ?_ hs
        · rw [← ht τ hτ _ (hm τ hτ), ← ht σ hσ _ hmσ]
        · rw [← ht τ hτ _ (ha τ hτ)]; exact le σ hσ _ (hsub τ hτ (ha τ hτ))
        · rw [← ht τ hτ _ (hc τ hτ)]; exact le σ hσ _ (hsub τ hτ (hc τ hτ))
        · rw [← ht σ hσ _ (ha σ hσ)]; exact le τ hτ _ (hsub σ hσ (ha σ hσ))
        · rw [← ht σ hσ _ (hc σ hσ)]; exact le τ hτ _ (hsub σ hσ (hc σ hσ))
      have desc : ∀ τ ∈ S.powerset.filter (fun τ => Supp W S τ), τ = S.filter fun v => W v = aff (l τ) v := by
        intro τ hτ
        ext v
        rw [mem_filter]
        exact ⟨fun h => ⟨hsub τ hτ h, ht τ hτ v h⟩, fun h => by
          by_contra hv; exact (hl τ hτ v h.1 hv).ne h.2⟩
      rw [desc τ hτ, desc σ hσ, pl]
  rw [card_product, card_univ, Fintype.card_bool] at this
  omega

/-- An extreme separating plane of a cut. -/
theorem exists_extreme {P N : Finset ℂ} {W : ℂ → ℝ}
    (hP : ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, cr a b c ≠ 0) (l : ℝ × ℝ × ℝ)
    (h1 : ∀ v ∈ P, v ∈ N → aff l v ≤ W v) (h2 : ∀ v ∈ P, v ∉ N → W v ≤ aff l v) :
    ∃ l', (∀ v ∈ P, v ∈ N → aff l' v ≤ W v) ∧ (∀ v ∈ P, v ∉ N → W v ≤ aff l' v) ∧
      ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, cr a b c ≠ 0 ∧ W a = aff l' a ∧ W b = aff l' b ∧ W c = aff l' c := by
  induction hk : P.card - (P.filter fun v => W v = aff l v).card using Nat.strong_induction_on generalizing l with
  | _ k ih =>
  set T := P.filter fun v => W v = aff l v with hT
  by_cases hnc : ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, cr a b c ≠ 0
  · obtain ⟨a, ha, b, hb, c, hc, h⟩ := hnc
    have ha := mem_filter.1 ha; have hb := mem_filter.1 hb; have hc := mem_filter.1 hc
    exact ⟨l, h1, h2, a, ha.1, b, hb.1, c, hc.1, h, ha.2, hb.2, hc.2⟩
  push Not at hnc
  -- a line through the tight sites
  obtain ⟨a, b, hab, hline⟩ : ∃ a b : ℂ, a ≠ b ∧ ∀ v ∈ T, cr a b v = 0 := by
    by_cases h : ∃ a ∈ T, ∃ b ∈ T, a ≠ b
    · obtain ⟨a, ha, b, hb, hab⟩ := h
      exact ⟨a, b, hab, fun v hv => hnc a ha b hb v hv⟩
    · push Not at h
      rcases T.eq_empty_or_nonempty with he | ⟨a, ha⟩
      · exact ⟨0, 1, zero_ne_one, by rw [he]; simp⟩
      · refine ⟨a, a + 1, by simp, fun v hv => ?_⟩
        rw [← h a ha v hv]; unfold cr; ring
  obtain ⟨v₀, hv₀, hcr⟩ : ∃ v ∈ P, cr a b v ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨x, hx, y, hy, z, hz, h⟩ := hP
    have hx := hc x hx; have hy := hc y hy; have hz := hc z hz
    rw [ne_iff_sq_pos] at hab
    unfold cr at hx hy hz h
    refine h ?_
    have hpos : ((a.re - b.re) ^ 2 + (a.im - b.im) ^ 2) ≠ 0 := hab.ne'
    refine (mul_eq_zero.1 ?_).resolve_left hpos
    set p := b.re - a.re
    set q := b.im - a.im
    have e1 : (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 = p ^ 2 + q ^ 2 := by simp only [p, q]; ring
    rw [e1]
    linear_combination ((y.re - a.re) * p + (y.im - a.im) * q) * hz
      - ((z.re - a.re) * p + (z.im - a.im) * q) * hy
      + ((z.re - a.re) * p + (z.im - a.im) * q) * hx - ((x.re - a.re) * p + (x.im - a.im) * q) * hz
      + ((x.re - a.re) * p + (x.im - a.im) * q) * hy - ((y.re - a.re) * p + (y.im - a.im) * q) * hx
  -- move the plane about this line
  let e : ℂ → ℝ := fun v => if v ∈ N then 1 else -1
  have he2 : ∀ v, e v * e v = 1 := fun v => by simp only [e]; split_ifs <;> norm_num
  let sl : ℂ → ℝ := fun v => e v * (W v - aff l v)
  have hsl : ∀ v ∈ P, 0 ≤ sl v := by
    intro v hv; simp only [sl, e]
    split_ifs with h
    · linarith [h1 v hv h]
    · linarith [h2 v hv h]
  have hsl0 : ∀ v, sl v = 0 ↔ W v = aff l v := by
    intro v; simp only [sl, e]
    split_ifs
    · rw [one_mul, sub_eq_zero]
    · rw [neg_one_mul, neg_eq_zero, sub_eq_zero]
  set κ : ℝ := e v₀ * cr a b v₀ with hκ
  have hκ0 : κ ≠ 0 := mul_ne_zero (fun h => by have := he2 v₀; rw [h] at this; norm_num at this) hcr
  let g : ℂ → ℝ := fun v => κ * cr a b v
  let M := P.filter fun v => 0 < e v * g v
  have hM : v₀ ∈ M := by
    refine mem_filter.2 ⟨hv₀, ?_⟩
    have : e v₀ * g v₀ = κ ^ 2 := by simp only [g, hκ]; ring
    rw [this]; positivity
  obtain ⟨v₁, hv₁, hmin⟩ := exists_min_image M (fun v => sl v / (e v * g v)) ⟨v₀, hM⟩
  have hv₁' := mem_filter.1 hv₁
  set t := sl v₁ / (e v₁ * g v₁) with ht
  have ht0 : 0 ≤ t := div_nonneg (hsl _ hv₁'.1) hv₁'.2.le
  let l' : ℝ × ℝ × ℝ := (l.1 + t * κ * (-(b.re - a.re) * a.im + (b.im - a.im) * a.re),
    l.2.1 - t * κ * (b.im - a.im), l.2.2 + t * κ * (b.re - a.re))
  have hl' : ∀ v, aff l' v = aff l v + t * g v := by
    intro v; simp only [aff, l', g, cr]; ring
  have slack : ∀ v ∈ P, 0 ≤ sl v - t * (e v * g v) := by
    intro v hv
    by_cases h : 0 < e v * g v
    · have := hmin v (mem_filter.2 ⟨hv, h⟩)
      rw [le_div_iff₀ h] at this; linarith
    · nlinarith [hsl v hv, mul_nonneg ht0 (neg_nonneg.2 (not_lt.1 h))]
  have slack' : ∀ v, sl v - t * (e v * g v) = e v * (W v - aff l' v) := by
    intro v; rw [hl']; simp only [sl]; ring
  refine ih _ ?_ l' ?_ ?_ rfl
  · have hsub : insert v₁ T ⊆ P.filter fun v => W v = aff l' v := by
      intro v hv
      rcases mem_insert.1 hv with rfl | hv
      · refine mem_filter.2 ⟨hv₁'.1, ?_⟩
        have h := slack' v
        rw [ht, div_mul_cancel₀ _ hv₁'.2.ne', sub_self] at h
        have := congrArg (fun x => e v * x) h
        rw [← mul_assoc, he2, mul_zero, one_mul] at this; linarith
      · have hv' := mem_filter.1 hv
        refine mem_filter.2 ⟨hv'.1, ?_⟩
        rw [hl', hv'.2]; simp only [g]; rw [hline v hv]; ring
    have hn : v₁ ∉ T := by
      intro h
      have := hv₁'.2; simp only [g] at this; rw [hline v₁ h] at this; simp at this
    have c1 := card_le_card hsub
    rw [card_insert_of_notMem hn] at c1
    have c2 := card_le_card (filter_subset (fun v => W v = aff l' v) P)
    omega
  · intro v hv hvN
    have := slack v hv; rw [slack' v] at this; simp only [e, hvN, ite_true] at this; linarith
  · intro v hv hvN
    have := slack v hv; rw [slack' v] at this; simp only [e, hvN, ite_false] at this; linarith

/-- The three-point upper cuts of a generic lifted set. -/
theorem card_upper_cuts {P : Finset ℂ} {W : ℂ → ℝ} (hW : Generic P W)
    (hP : ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, cr a b c ≠ 0) (hn : 6 ≤ P.card) :
    ((P.powersetCard 3).filter fun N => ∃ l, (∀ v ∈ N, aff l v < W v) ∧
      ∀ v ∈ P, v ∉ N → W v < aff l v).card ≤ 1024 * P.card := by
  set C := (P.powersetCard 3).filter fun N => ∃ l, (∀ v ∈ N, aff l v < W v) ∧
      ∀ v ∈ P, v ∉ N → W v < aff l v
  have ch : ∀ N ∈ C, ∃ τ : Finset ℂ, ∃ l, τ ⊆ P ∧ τ.card = 3 ∧ (∀ v ∈ P, v ∈ τ ↔ W v = aff l v) ∧
      (∃ a ∈ τ, ∃ b ∈ τ, ∃ c ∈ τ, cr a b c ≠ 0) ∧ N ⊆ P ∧ N.card = 3 ∧
      (∀ v ∈ P, v ∉ τ → (v ∈ N ↔ aff l v < W v)) := by
    intro N hN
    obtain ⟨hN, l, h1, h2⟩ := mem_filter.1 hN
    obtain ⟨hN1, hN2⟩ := mem_powersetCard.1 hN
    obtain ⟨l', g1, g2, a, ha, b, hb, c, hc, h, ta, tb, tc⟩ := exists_extreme (N := N) (W := W) hP l
      (fun v _ hv => (h1 v hv).le) (fun v hv hvN => (h2 v hv hvN).le)
    set τ := P.filter fun v => W v = aff l' v with hτ
    have ma : a ∈ τ := mem_filter.2 ⟨ha, ta⟩
    have mb : b ∈ τ := mem_filter.2 ⟨hb, tb⟩
    have mc : c ∈ τ := mem_filter.2 ⟨hc, tc⟩
    have nab : a ≠ b := by rintro rfl; exact h (by unfold cr; ring)
    have nac : a ≠ c := by rintro rfl; exact h (by unfold cr; ring)
    have nbc : b ≠ c := by rintro rfl; exact h (by unfold cr; ring)
    have h3 : 2 < τ.card := two_lt_card_iff.2 ⟨a, b, c, ma, mb, mc, nab, nac, nbc⟩
    have h4 : τ.card ≤ 3 := hW.1 l'
    refine ⟨τ, l', filter_subset _ _, by omega, fun v hv => by rw [hτ, mem_filter]; exact and_iff_right hv,
      ⟨a, ma, b, mb, c, mc, h⟩, hN1, hN2, fun v hv hvτ => ?_⟩
    have hne : W v ≠ aff l' v := fun h => hvτ (mem_filter.2 ⟨hv, h⟩)
    constructor
    · intro hvN; exact lt_of_le_of_ne (g1 v hv hvN) hne.symm
    · intro hlt; by_contra hvN; exact absurd (g2 v hv hvN) hlt.not_ge
  choose! τ l hτP hτ3 hτ hτn hNP hN3 hab using ch
  set I := C.image τ
  have h1 : C.card ≤ 8 * I.card := by
    refine card_le_mul_card_image C 8 fun σ _ => ?_
    have : ((C.filter fun N => τ N = σ)).card ≤ σ.powerset.card := by
      refine card_le_card_of_injOn (fun N => N ∩ σ) (fun N _ => mem_powerset.2 inter_subset_right) ?_
      intro N hN N' hN' he
      obtain ⟨hN, e1⟩ := mem_filter.1 hN
      obtain ⟨hN', e2⟩ := mem_filter.1 hN'
      dsimp only at he
      have hl : l N = l N' := by
        obtain ⟨a, ha, b, hb, c, hc, h⟩ := hτn N hN
        have ee : τ N = τ N' := e1.trans e2.symm
        have key : ∀ v ∈ τ N, aff (l N) v = aff (l N') v := by
          intro v hv
          have hvP := hτP N hN hv
          rw [← (hτ N hN v hvP).1 hv, ← (hτ N' hN' v hvP).1 (ee ▸ hv)]
        exact aff_unique h (key a ha) (key b hb) (key c hc)
      have mem : ∀ v ∈ P, v ∈ N ↔ v ∈ N' := by
        intro v hv
        by_cases hσ : v ∈ σ
        · have := congrArg (fun s => v ∈ s) he
          simpa [hσ] using this
        · rw [hab N hN v hv (e1 ▸ hσ), hab N' hN' v hv (e2 ▸ hσ), hl]
      ext v
      exact ⟨fun h => (mem v (hNP N hN h)).1 h, fun h => (mem v (hNP N' hN' h)).2 h⟩
    rcases (C.filter fun N => τ N = σ).eq_empty_or_nonempty with h | ⟨N, hN⟩
    · rw [h]; simp
    · obtain ⟨hNC, hNσ⟩ := mem_filter.1 hN
      rw [card_powerset, ← hNσ, hτ3 N hNC, hNσ] at this; simpa using this
  have h2 : I.card * 2 ^ (P.card - 6) ≤ 2 ^ P.card * (2 * P.card) := by
    calc I.card * 2 ^ (P.card - 6)
        ≤ ∑ σ ∈ I, (P.powerset.filter fun S => Supp W S σ).card := by
          rw [← smul_eq_mul, ← sum_const]
          refine sum_le_sum fun σ hσ => ?_
          obtain ⟨N, hN, rfl⟩ := mem_image.1 hσ
          have hs1 : τ N ⊆ P \ (N \ τ N) := fun v hv => mem_sdiff.2
            ⟨hτP N hN hv, fun h => (mem_sdiff.1 h).2 hv⟩
          have hc := card_Icc_finset hs1
          have hc2 : P.card - 6 ≤ (P \ (N \ τ N)).card - (τ N).card := by
            rw [card_sdiff_of_subset (sdiff_subset.trans (hNP N hN)), hτ3 N hN]
            have := card_le_card (sdiff_subset (s := N) (t := τ N))
            rw [hN3 N hN] at this; omega
          refine (Nat.pow_le_pow_right (by norm_num) hc2).trans (hc.symm.le.trans (card_le_card ?_))
          intro S hS
          obtain ⟨s1, s2⟩ := mem_Icc.1 hS
          refine mem_filter.2 ⟨mem_powerset.2 (s2.trans sdiff_subset), s1, l N, ?_, ?_, hτn N hN⟩
          · intro v hv; exact (hτ N hN v (hτP N hN hv)).1 hv
          · intro v hv hvτ
            obtain ⟨a1, a2⟩ := mem_sdiff.1 (s2 hv)
            have a3 : v ∉ N := fun h => a2 (mem_sdiff.2 ⟨h, hvτ⟩)
            have a4 := mt (hab N hN v a1 hvτ).2 a3
            exact lt_of_le_of_ne (not_lt.1 a4) fun h => hvτ ((hτ N hN v a1).2 h)
      _ = ∑ S ∈ P.powerset, (I.filter fun σ => Supp W S σ).card := by
          simp only [card_filter]; rw [sum_comm]
      _ ≤ ∑ _S ∈ P.powerset, 2 * P.card := by
          refine sum_le_sum fun S hS => ?_
          refine (card_le_card fun σ hσ => ?_).trans ((card_supp_le W S).trans
            (Nat.mul_le_mul_left _ (card_le_card (mem_powerset.1 hS))))
          have := (mem_filter.1 hσ).2
          exact mem_filter.2 ⟨mem_powerset.2 this.1, this⟩
      _ = _ := by rw [sum_const, card_powerset, smul_eq_mul]
  have h3 : I.card ≤ 128 * P.card := by
    have e : 2 ^ P.card = 2 ^ (P.card - 6) * 64 := by
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add]; congr 1; omega
    rw [e] at h2
    have : 2 ^ (P.card - 6) * I.card ≤ 2 ^ (P.card - 6) * (128 * P.card) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  omega

/-- A set of sites cut off by a nonvertical halfspace of the lifted space. -/
def Cut (P : Finset ℂ) (W : ℂ → ℝ) (N : Finset ℂ) : Prop :=
  ∃ e : ℝ, ∃ l, e ≠ 0 ∧ (∀ v ∈ N, 0 < e * W v + aff l v) ∧ ∀ v ∈ P, v ∉ N → e * W v + aff l v < 0

/-- There are linearly many cuts with exactly three sites. -/
theorem card_cuts {P : Finset ℂ} {W : ℂ → ℝ} (hP : ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, cr a b c ≠ 0)
    (hn : 6 ≤ P.card) : ((P.powersetCard 3).filter (Cut P W)).card ≤ 2048 * P.card := by
  set C := (P.powersetCard 3).filter (Cut P W)
  have ch : ∀ N ∈ C, ∃ e : ℝ, ∃ l, e ≠ 0 ∧ (∀ v ∈ N, 0 < e * W v + aff l v) ∧
    ∀ v ∈ P, v ∉ N → e * W v + aff l v < 0 := fun N hN => (mem_filter.1 hN).2
  choose! e l he h1 h2 using ch
  -- one perturbation works for all the cuts
  obtain ⟨ε, hε, hsmall⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ N ∈ C, ∀ v ∈ P, |e N| * ε < |e N * W v + aff (l N) v| := by
    have hpos : ∀ p ∈ C ×ˢ P, 0 < |e p.1 * W p.2 + aff (l p.1) p.2| / |e p.1| := by
      intro p hp
      obtain ⟨hN, hv⟩ := mem_product.1 hp
      refine div_pos (abs_pos.2 ?_) (abs_pos.2 (he _ hN))
      by_cases h : p.2 ∈ p.1
      · exact (h1 _ hN _ h).ne'
      · exact (h2 _ hN _ hv h).ne
    rcases (C ×ˢ P).eq_empty_or_nonempty with h0 | hne
    · refine ⟨1, one_pos, fun N hN v hv => ?_⟩
      have : (N, v) ∈ C ×ˢ P := mem_product.2 ⟨hN, hv⟩
      rw [h0] at this; simp at this
    obtain ⟨p, hp, hmin⟩ := exists_min_image (C ×ˢ P) (fun p => |e p.1 * W p.2 + aff (l p.1) p.2| / |e p.1|) hne
    refine ⟨_, half_pos (hpos p hp), fun N hN v hv => ?_⟩
    have h3 := hmin (N, v) (mem_product.2 ⟨hN, hv⟩)
    have h4 := hpos p hp
    have h5 := abs_pos.2 (he N hN)
    rw [← lt_div_iff₀' h5]
    exact (half_lt_self h4).trans_le h3
  obtain ⟨V, hV, hg⟩ := exists_generic P W hε
  have near : ∀ N ∈ C, ∀ v ∈ P, |e N * V v - e N * W v| < |e N * W v + aff (l N) v| := by
    intro N hN v hv
    rw [← mul_sub, abs_mul]
    exact (mul_lt_mul_of_pos_left (hV v hv) (abs_pos.2 (he N hN))).trans (hsmall N hN v hv)
  have up : ∀ N ∈ C, ∀ v ∈ N, 0 < e N * V v + aff (l N) v := by
    intro N hN v hv
    have hvP := (mem_powersetCard.1 (mem_filter.1 hN).1).1 hv
    have h3 := near N hN v hvP
    rw [abs_of_pos (h1 N hN v hv), abs_lt] at h3; linarith [h3.1]
  have dn : ∀ N ∈ C, ∀ v ∈ P, v ∉ N → e N * V v + aff (l N) v < 0 := by
    intro N hN v hv hvN
    have h3 := near N hN v hv
    rw [abs_of_neg (h2 N hN v hv hvN), abs_lt] at h3; linarith [h3.2]
  have hsub : C ⊆ ((P.powersetCard 3).filter fun N => ∃ l, (∀ v ∈ N, aff l v < V v) ∧
      ∀ v ∈ P, v ∉ N → V v < aff l v) ∪ ((P.powersetCard 3).filter fun N => ∃ l,
      (∀ v ∈ N, aff l v < -V v) ∧ ∀ v ∈ P, v ∉ N → -V v < aff l v) := by
    intro N hN
    have hN3 := (mem_filter.1 hN).1
    have sc : ∀ c : ℝ, ∀ v, aff (c * (l N).1, c * (l N).2.1, c * (l N).2.2) v = c * aff (l N) v := by
      intro c v; unfold aff; ring
    rcases lt_or_gt_of_ne (he N hN) with h | h
    · refine mem_union_right _ (mem_filter.2 ⟨hN3, ((e N)⁻¹ * (l N).1, (e N)⁻¹ * (l N).2.1,
        (e N)⁻¹ * (l N).2.2), fun v hv => ?_, fun v hv hvN => ?_⟩)
      · rw [sc ((e N)⁻¹)]
        have h3 := mul_neg_of_neg_of_pos (inv_lt_zero.2 h) (up N hN v hv)
        rw [mul_add, inv_mul_cancel_left₀ h.ne] at h3; linarith
      · rw [sc ((e N)⁻¹)]
        have h3 := mul_pos_of_neg_of_neg (inv_lt_zero.2 h) (dn N hN v hv hvN)
        rw [mul_add, inv_mul_cancel_left₀ h.ne] at h3; linarith
    · refine mem_union_left _ (mem_filter.2 ⟨hN3, (-(e N)⁻¹ * (l N).1, -(e N)⁻¹ * (l N).2.1,
        -(e N)⁻¹ * (l N).2.2), fun v hv => ?_, fun v hv hvN => ?_⟩)
      · rw [sc (-(e N)⁻¹)]
        have h3 := mul_pos (inv_pos.2 h) (up N hN v hv)
        rw [mul_add, inv_mul_cancel_left₀ h.ne'] at h3; linarith
      · rw [sc (-(e N)⁻¹)]
        have h3 := mul_neg_of_pos_of_neg (inv_pos.2 h) (dn N hN v hv hvN)
        rw [mul_add, inv_mul_cancel_left₀ h.ne'] at h3; linarith
  have := (card_le_card hsub).trans (card_union_le _ _)
  have c1 := card_upper_cuts hg hP hn
  have c2 := card_upper_cuts hg.neg hP hn
  omega

/-- A quadratic with a nonzero coefficient vanishes at finitely many points. -/
private theorem finite_roots {a b c : ℝ} (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    {s : ℝ | a + b * s + c * s ^ 2 = 0}.Finite := by
  by_contra hinf
  have hinf : {s : ℝ | a + b * s + c * s ^ 2 = 0}.Infinite := hinf
  obtain ⟨x, hx⟩ := hinf.nonempty
  obtain ⟨y, hy, hyx⟩ := (hinf.sdiff (Set.finite_singleton x)).nonempty
  obtain ⟨z, hz, hzx⟩ := (hinf.sdiff (Set.toFinite {x, y})).nonempty
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff, not_or] at hx hy hz hyx hzx
  have e1 : b + c * (x + y) = 0 := by
    have : (y - x) * (b + c * (x + y)) = 0 := by linear_combination hy - hx
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hyx)
  have e2 : b + c * (x + z) = 0 := by
    have : (z - x) * (b + c * (x + z)) = 0 := by linear_combination hz - hx
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hzx.1)
  have e3 : c = 0 := by
    have : (z - y) * c = 0 := by linear_combination e2 - e1
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hzx.2)
  rw [e3] at e1 hx
  have e4 : b = 0 := by linarith
  rw [e4] at hx
  exact h ⟨by linarith, e4, e3⟩

/-- Shrinking a halfspace until just three sites remain. -/
theorem exists_cut (P N : Finset ℂ) (hN : N ⊆ P) (l : ℝ × ℝ × ℝ)
    (h1 : ∀ v ∈ N, 0 < (v.re ^ 2 + v.im ^ 2) + aff l v)
    (h2 : ∀ v ∈ P, v ∉ N → (v.re ^ 2 + v.im ^ 2) + aff l v < 0) (h3 : 3 ≤ N.card) {p : ℂ} (hp : p ∈ N) :
    ∃ T ⊆ N, T.card = 3 ∧ p ∈ T ∧ Cut P (fun v => v.re ^ 2 + v.im ^ 2) T := by
  set A : ℂ → ℝ := fun v => (v.re ^ 2 + v.im ^ 2) + aff l v with hA
  -- a small ball about `p`
  obtain ⟨κ, hκ, hκv⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ v ∈ P, v ≠ p → 2 * κ ≤ (v.re - p.re) ^ 2 + (v.im - p.im) ^ 2 := by
    rcases (P.erase p).eq_empty_or_nonempty with h0 | hne
    · refine ⟨1, one_pos, fun v hv hvp => ?_⟩
      have : v ∈ P.erase p := mem_erase.2 ⟨hvp, hv⟩
      rw [h0] at this; simp at this
    obtain ⟨w, hw, hmin⟩ := exists_min_image (P.erase p) (fun v => (v.re - p.re) ^ 2 + (v.im - p.im) ^ 2) hne
    have hw' := ne_iff_sq_pos.1 (mem_erase.1 hw).1
    exact ⟨_, half_pos hw', fun v hv hvp => by have := hmin v (mem_erase.2 ⟨hvp, hv⟩); linarith⟩
  let B : ℝ → ℂ → ℝ := fun s v => (v.re - p.re) ^ 2 + (v.im - p.im) ^ 2 - κ
    + s * (v.re - p.re) + s ^ 2 * (v.im - p.im)
  -- a generic small parameter
  obtain ⟨s, hsB, hsne⟩ : ∃ s : ℝ, (∀ v ∈ P, v ≠ p → 0 < B s v) ∧
      ∀ u ∈ N, ∀ v ∈ N, u ≠ p → v ≠ p → u ≠ v → A u * B s v ≠ A v * B s u := by
    let bad : Set ℝ := ⋃ q ∈ (N ×ˢ N).filter (fun q => q.1 ≠ p ∧ q.2 ≠ p ∧ q.1 ≠ q.2),
      {s : ℝ | (A q.1 * ((q.2.re - p.re) ^ 2 + (q.2.im - p.im) ^ 2 - κ)
        - A q.2 * ((q.1.re - p.re) ^ 2 + (q.1.im - p.im) ^ 2 - κ))
        + (A q.1 * (q.2.re - p.re) - A q.2 * (q.1.re - p.re)) * s
        + (A q.1 * (q.2.im - p.im) - A q.2 * (q.1.im - p.im)) * s ^ 2 = 0}
    have hbad : bad.Finite := by
      refine Set.Finite.biUnion (finite_toSet _) fun q hq => finite_roots ?_
      obtain ⟨hq, hq1, hq2, hq3⟩ := mem_filter.1 hq
      have a1 := h1 _ (mem_product.1 hq).1; have a2 := h1 _ (mem_product.1 hq).2
      rintro ⟨g1, g2, g3⟩
      set x := q.1.re - p.re with hx; set y := q.1.im - p.im with hy
      set x' := q.2.re - p.re with hx'; set y' := q.2.im - p.im with hy'
      change 0 < A q.1 at a1; change 0 < A q.2 at a2
      have k1 := hκv _ (hN (mem_product.1 hq).1) hq1
      rw [← hx, ← hy] at k1
      have e1 : (A q.1 - A q.2) * (A q.2 * (x ^ 2 + y ^ 2) + κ * A q.1) = 0 := by
        have q1 : A q.1 * x' = A q.2 * x := by linarith
        have q2 : A q.1 * y' = A q.2 * y := by linarith
        linear_combination (-A q.1) * g1 + (A q.1 * x' + A q.2 * x) * q1 + (A q.1 * y' + A q.2 * y) * q2
      have pos : 0 < A q.2 * (x ^ 2 + y ^ 2) + κ * A q.1 := by
        have := mul_pos a2 (by linarith : 0 < x ^ 2 + y ^ 2); have := mul_pos hκ a1; linarith
      have e2 := (mul_eq_zero.1 e1).resolve_right pos.ne'
      have e3 : A q.1 = A q.2 := by linarith
      rw [e3] at g2 g3
      have e4 : x' = x := by
        have : A q.2 * (x' - x) = 0 := by linear_combination g2
        have := (mul_eq_zero.1 this).resolve_left a2.ne'; linarith
      have e5 : y' = y := by
        have : A q.2 * (y' - y) = 0 := by linear_combination g3
        have := (mul_eq_zero.1 this).resolve_left a2.ne'; linarith
      exact hq3 (Complex.ext (by linarith) (by linarith))
    obtain ⟨δ, hδ, hδ1, hδv⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ v ∈ P,
        δ * (|v.re - p.re| + |v.im - p.im|) < κ := by
      set R := ∑ v ∈ P, (|v.re - p.re| + |v.im - p.im|)
      have hR : 0 ≤ R := sum_nonneg fun v _ => by positivity
      refine ⟨min 1 (κ / (R + 1)), by positivity, min_le_left _ _, fun v hv => ?_⟩
      have h4 : |v.re - p.re| + |v.im - p.im| ≤ R :=
        single_le_sum (f := fun v : ℂ => |v.re - p.re| + |v.im - p.im|) (fun v _ => by positivity) hv
      calc _ ≤ κ / (R + 1) * R := mul_le_mul (min_le_right _ _) h4 (by positivity) (by positivity)
        _ < κ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    obtain ⟨s, hs, hsb⟩ := ((Set.Ioo_infinite hδ).sdiff hbad).nonempty
    refine ⟨s, fun v hv hvp => ?_, fun u hu v hv hup hvp huv he => hsb ?_⟩
    · have k1 := hκv v hv hvp
      have k2 := hδv v hv
      have k3 : |s * (v.re - p.re) + s ^ 2 * (v.im - p.im)| ≤ δ * (|v.re - p.re| + |v.im - p.im|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, mul_add, abs_of_pos hs.1, abs_of_pos (pow_pos hs.1 2)]
        have : s ^ 2 ≤ δ := by nlinarith [hs.1, hs.2]
        gcongr
        exact hs.2.le
      have := (abs_le.1 k3).1
      simp only [B]; linarith
    · refine Set.mem_biUnion (x := (u, v)) (mem_filter.2 ⟨mem_product.2 ⟨hu, hv⟩, hup, hvp, huv⟩) ?_
      simp only [B] at he
      simp only [Set.mem_ofPred_eq]; linear_combination he
  -- leaving times
  let t : ℂ → ℝ := fun v => A v / (A v + B s v)
  have hpA := h1 p hp
  have tinj : ∀ u ∈ N.erase p, ∀ v ∈ N.erase p, u ≠ v → t u ≠ t v := by
    intro u hu v hv huv h
    obtain ⟨hup, huN⟩ := mem_erase.1 hu; obtain ⟨hvp, hvN⟩ := mem_erase.1 hv
    have a1 : 0 < A u := h1 _ huN; have a2 : 0 < A v := h1 _ hvN
    have b1 := hsB u (hN huN) hup; have b2 := hsB v (hN hvN) hvp
    simp only [t] at h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    exact hsne u huN v hvN hup hvp huv (by linarith)
  have hc1 : 2 ≤ (N.erase p).card := by rw [card_erase_of_mem hp]; omega
  obtain ⟨v₁, hv₁, hm₁⟩ := exists_max_image (N.erase p) t (card_pos.1 (by omega))
  obtain ⟨v₂, hv₂, hm₂⟩ := exists_max_image ((N.erase p).erase v₁) t (card_pos.1 (by
    rw [card_erase_of_mem hv₁]; omega))
  obtain ⟨hv₂₁, hv₂N⟩ := mem_erase.1 hv₂
  have tv : ∀ v ∈ N.erase p, 0 < t v ∧ t v < 1 := by
    intro v hv
    obtain ⟨hvp, hvN⟩ := mem_erase.1 hv
    have a1 : 0 < A v := h1 _ hvN; have b1 := hsB v (hN hvN) hvp
    refine ⟨by simp only [t]; positivity, ?_⟩
    simp only [t]; rw [div_lt_one (by positivity)]; linarith
  -- the previous leaving time
  obtain ⟨t₀, ht₀, ht₀0, hrest⟩ : ∃ t₀, t₀ < t v₂ ∧ 0 ≤ t₀ ∧
      ∀ v ∈ ((N.erase p).erase v₁).erase v₂, t v ≤ t₀ := by
    rcases (((N.erase p).erase v₁).erase v₂).eq_empty_or_nonempty with h0 | hne
    · exact ⟨0, (tv _ hv₂N).1, le_rfl, by rw [h0]; simp⟩
    · obtain ⟨w, hw, hmax⟩ := exists_max_image _ t hne
      obtain ⟨hw2, hw1⟩ := mem_erase.1 hw
      have hwN := (mem_erase.1 hw1).2
      exact ⟨t w, lt_of_le_of_ne (hm₂ w hw1) (tinj w hwN v₂ hv₂N hw2), (tv w hwN).1.le, hmax⟩
  obtain ⟨r, hr, hr2⟩ := ((Set.Ioo_infinite ht₀).sdiff (Set.finite_singleton (1 / 2 : ℝ))).nonempty
  have hr2 : r ≠ 1 / 2 := hr2
  have hr1 : r < 1 := hr.2.trans (tv _ hv₂N).2
  have hr0 : 0 < r := ht₀0.trans_lt hr.1
  let F : ℂ → ℝ := fun v => (1 - r) * A v - r * B s v
  have keep : ∀ v ∈ N.erase p, r < t v → 0 < F v := by
    intro v hv h
    obtain ⟨hvp, hvN⟩ := mem_erase.1 hv
    have a1 : 0 < A v := h1 _ hvN; have b1 := hsB v (hN hvN) hvp
    simp only [t] at h
    rw [lt_div_iff₀ (by positivity)] at h; simp only [F]; linarith
  have drop : ∀ v ∈ N.erase p, t v < r → F v < 0 := by
    intro v hv h
    obtain ⟨hvp, hvN⟩ := mem_erase.1 hv
    have a1 : 0 < A v := h1 _ hvN; have b1 := hsB v (hN hvN) hvp
    simp only [t] at h
    rw [div_lt_iff₀ (by positivity)] at h; simp only [F]; linarith
  have hv₁p := (mem_erase.1 hv₁).1; have hv₂p := (mem_erase.1 hv₂N).1
  obtain ⟨L, form⟩ : ∃ L, ∀ v : ℂ, (1 - 2 * r) * (v.re ^ 2 + v.im ^ 2) + aff L v = F v := by
    refine ⟨((1 - r) * l.1 - r * (p.re ^ 2 + p.im ^ 2 - κ - s * p.re - s ^ 2 * p.im),
       (1 - r) * l.2.1 - r * (s - 2 * p.re), (1 - r) * l.2.2 - r * (s ^ 2 - 2 * p.im)), fun v => ?_⟩
    simp only [F, hA, B, aff]; ring
  refine ⟨{p, v₁, v₂}, ?_, ?_, by simp, 1 - 2 * r, L, fun h => hr2 (by linarith), fun v hv => ?_,
    fun v hv hvT => ?_⟩
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hp
    · exact (mem_erase.1 hv₁).2
    · exact (mem_erase.1 hv₂N).2
  · rw [card_eq_three]; exact ⟨p, v₁, v₂, hv₁p.symm, hv₂p.symm, hv₂₁.symm, rfl⟩
  · rw [form]
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · have : B s v = -κ := by simp only [B]; ring
      simp only [F]; rw [this]
      have := mul_pos (sub_pos.2 hr1) hpA; have := mul_pos hr0 hκ; linarith
    · exact keep _ hv₁ (hr.2.trans_le (hm₁ _ hv₂N))
    · exact keep _ hv₂N hr.2
  · rw [form]
    simp only [mem_insert, mem_singleton, not_or] at hvT
    by_cases hvN : v ∈ N
    · have m1 : v ∈ N.erase p := mem_erase.2 ⟨hvT.1, hvN⟩
      exact drop v m1 ((hrest v (mem_erase.2 ⟨hvT.2.2, mem_erase.2 ⟨hvT.2.1, m1⟩⟩)).trans_lt hr.1)
    · have a1 : A v < 0 := h2 v hv hvN
      have b1 := hsB v hv hvT.1
      have := mul_pos (sub_pos.2 hr1) (neg_pos.2 a1); have := mul_pos hr0 b1
      simp only [F]; linarith

/-- The linear family of triples. -/
theorem exists_triples (P : Finset ℂ) (hP : ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, cr a b c ≠ 0) (hn : 6 ≤ P.card) :
    ∃ 𝒯 : Finset (Finset ℂ), 𝒯.card ≤ 2048 * P.card ∧ (∀ T ∈ 𝒯, T.card = 3) ∧
      ∀ q : ℂ, ∀ r : ℝ, 0 < r → 3 ≤ (P.filter fun v => r ≤ dist q v).card →
        ∀ p ∈ P, r ≤ dist q p → ∃ T ∈ 𝒯, p ∈ T ∧ ∀ v ∈ T, v ∈ P ∧ r ≤ dist q v := by
  refine ⟨_, card_cuts (W := fun v => v.re ^ 2 + v.im ^ 2) hP hn,
    fun T hT => (mem_powersetCard.1 (mem_filter.1 hT).1).2, fun q r hr h3 p hp hpq => ?_⟩
  set N := P.filter fun v => r ≤ dist q v with hNdef
  -- a radius strictly below all the far sites and above the near ones
  obtain ⟨r', hr', hr0, hr'v⟩ : ∃ r' < r, 0 ≤ r' ∧ ∀ v ∈ P, dist q v < r → dist q v < r' := by
    rcases (P.filter fun v => dist q v < r).eq_empty_or_nonempty with h0 | hne
    · refine ⟨0, hr, le_rfl, fun v hv h => ?_⟩
      have : v ∈ P.filter fun v => dist q v < r := mem_filter.2 ⟨hv, h⟩
      rw [h0] at this; simp at this
    · obtain ⟨w, hw, hmax⟩ := exists_max_image _ (fun v => dist q v) hne
      have hw := (mem_filter.1 hw).2
      refine ⟨(dist q w + r) / 2, by linarith, by have := dist_nonneg (x := q) (y := w); linarith,
        fun v hv h => ?_⟩
      have := hmax v (mem_filter.2 ⟨hv, h⟩); linarith
  have val : ∀ v : ℂ, (v.re ^ 2 + v.im ^ 2) + aff (q.re ^ 2 + q.im ^ 2 - r' ^ 2, -2 * q.re, -2 * q.im) v
      = dist q v ^ 2 - r' ^ 2 := by
    intro v; rw [dist_sq]; unfold aff; ring
  obtain ⟨T, hT, hT3, hpT, hcut⟩ := exists_cut P N (filter_subset _ _)
    (q.re ^ 2 + q.im ^ 2 - r' ^ 2, -2 * q.re, -2 * q.im) (fun v hv => by
      rw [val]
      have h := (mem_filter.1 hv).2
      have := pow_lt_pow_left₀ (hr'.trans_le h) hr0 two_ne_zero
      linarith) (fun v hv hvN => by
      rw [val]
      have h : dist q v < r := by by_contra hc; exact hvN (mem_filter.2 ⟨hv, not_lt.1 hc⟩)
      have := pow_lt_pow_left₀ (hr'v v hv h) dist_nonneg two_ne_zero
      linarith) h3 (mem_filter.2 ⟨hp, hpq⟩)
  exact ⟨T, mem_filter.2 ⟨mem_powersetCard.2 ⟨hT.trans (filter_subset _ _), hT3⟩, hcut⟩, hpT,
    fun v hv => mem_filter.1 (hT hv)⟩

end

end Erdos132RareDistances
