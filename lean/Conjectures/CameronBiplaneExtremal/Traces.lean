import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Embedding.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Traces: covering every `r`-class by parabolas and vertical pairs

For a prime `l > lam`, the parabolas `y = i x² + b x + a` with `1 ≤ i ≤ lam` and `lam` copies of
every two-element subset of a vertical line cover every pair of points of `𝔽_l²` exactly `lam`
times, and two of these sets share at most two points. The preimages under injections of the
`r`-classes into `𝔽_l²` are the traces of the written proof.
-/

namespace CameronBiplaneExtremal

open Finset

/-- A polynomial of degree at most two with three different roots is zero. -/
lemma quadratic_three_roots {K : Type*} [Field K] {a b c x y z : K} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hx : a * x ^ 2 + b * x + c = 0) (hy : a * y ^ 2 + b * y + c = 0)
    (hz : a * z ^ 2 + b * z + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 : a * (x + y) + b = 0 := mul_left_cancel₀ (sub_ne_zero.2 hxy) (by
    linear_combination hx - hy)
  have h2 : a * (x + z) + b = 0 := mul_left_cancel₀ (sub_ne_zero.2 hxz) (by
    linear_combination hx - hz)
  have ha : a = 0 := mul_left_cancel₀ (sub_ne_zero.2 hyz) (by linear_combination h1 - h2)
  subst ha
  have hb : b = 0 := by simpa using h1
  subst hb
  exact ⟨rfl, rfl, by simpa using hx⟩

section Shapes

variable {l lam : ℕ} [Fact l.Prime]

/-- The index set of the parabolas and of the `lam` copies of vertical pairs. -/
abbrev ShapeIndex (lam l : ℕ) : Type :=
  (Fin lam × ZMod l × ZMod l) ⊕ (Fin lam × Finset (ZMod l × ZMod l))

open Classical in
/-- Parabolas and vertical pairs in the plane over `ZMod l`. -/
noncomputable def shape : ShapeIndex lam l → Finset (ZMod l × ZMod l)
  | Sum.inl (i, b, a) => univ.filter fun p => p.2 = ((i : ℕ) + 1 : ZMod l) * p.1 ^ 2 + b * p.1 + a
  | Sum.inr (_, s) => if s.card = 2 ∧ ∀ p ∈ s, ∀ p' ∈ s, p.1 = p'.1 then s else ∅

lemma mem_parabola {i : Fin lam} {a b : ZMod l} {p : ZMod l × ZMod l} :
    p ∈ shape (Sum.inl (i, b, a)) ↔ p.2 = ((i : ℕ) + 1 : ZMod l) * p.1 ^ 2 + b * p.1 + a := by
  simp [shape]

lemma mem_vertical {i : Fin lam} {s : Finset (ZMod l × ZMod l)} {p : ZMod l × ZMod l} :
    p ∈ shape (Sum.inr (i, s)) ↔ p ∈ s ∧ s.card = 2 ∧ ∀ p ∈ s, ∀ p' ∈ s, p.1 = p'.1 := by
  classical
  simp only [shape]
  split_ifs with h
  · exact ⟨fun hp => ⟨hp, h⟩, fun hp => hp.1⟩
  · simp only [notMem_empty, false_iff]; tauto

lemma fin_cast_injective (hl : lam < l) {i j : Fin lam}
    (h : ((i : ℕ) + 1 : ZMod l) = (j : ℕ) + 1) : i = j := by
  have h1 : ((i : ℕ) : ZMod l) = (j : ℕ) := add_right_cancel h
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [Nat.mod_eq_of_lt (i.2.trans hl), Nat.mod_eq_of_lt (j.2.trans hl)] at h1
  exact Fin.ext h1

lemma shape_inter (hl : lam < l) {k k' : ShapeIndex lam l} (h : k ≠ k') :
    (shape k ∩ shape k').card ≤ 2 := by
  classical
  have hv : ∀ i s, (shape (Sum.inr (i, s) : ShapeIndex lam l)).card ≤ 2 := by
    intro i s
    simp only [shape]
    split_ifs with h
    · exact h.1.le
    · simp
  rcases k with ⟨i, b, a⟩ | ⟨i, s⟩
  · rcases k' with ⟨i', b', a'⟩ | ⟨i', s'⟩
    · by_contra! h3
      obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := two_lt_card.1 h3
      simp only [mem_inter, mem_parabola] at hp hq hr
      have hne : ∀ p q : ZMod l × ZMod l, p ≠ q →
          p.2 = ((i : ℕ) + 1 : ZMod l) * p.1 ^ 2 + b * p.1 + a →
          q.2 = ((i : ℕ) + 1 : ZMod l) * q.1 ^ 2 + b * q.1 + a → p.1 ≠ q.1 :=
        fun p q h h1 h2 h3 => h (Prod.ext h3 (by rw [h1, h2, h3]))
      obtain ⟨h1, h2, h3⟩ := quadratic_three_roots
        (a := ((i : ℕ) + 1 : ZMod l) - ((i' : ℕ) + 1)) (b := b - b') (c := a - a')
        (hne p q hpq hp.1 hq.1) (hne p r hpr hp.1 hr.1) (hne q r hqr hq.1 hr.1)
        (by linear_combination hp.2 - hp.1) (by linear_combination hq.2 - hq.1)
        (by linear_combination hr.2 - hr.1)
      refine h ?_
      rw [fin_cast_injective hl (sub_eq_zero.1 h1), sub_eq_zero.1 h2, sub_eq_zero.1 h3]
    · exact (card_le_card inter_subset_right).trans (hv _ _)
  · exact (card_le_card inter_subset_left).trans (hv _ _)

lemma shape_cover {p q : ZMod l × ZMod l} (h : p ≠ q) :
    (univ.filter fun k : ShapeIndex lam l => p ∈ shape k ∧ q ∈ shape k).card = lam := by
  classical
  by_cases hx : p.1 = q.1
  · have e : (univ : Finset (Fin lam)).card = lam := by simp
    refine Eq.trans (Eq.symm ?_) e
    refine card_bij (fun i _ => Sum.inr (i, {p, q})) ?_ ?_ ?_
    · intro i _
      simp only [mem_filter, mem_univ, true_and, mem_vertical]
      have h2 : ({p, q} : Finset (ZMod l × ZMod l)).card = 2 := card_pair h
      have h3 : ∀ u ∈ ({p, q} : Finset (ZMod l × ZMod l)),
          ∀ v ∈ ({p, q} : Finset _), u.1 = v.1 := by
        simp [hx]
      exact ⟨⟨by simp, h2, h3⟩, by simp, h2, h3⟩
    · intro i _ j _ h
      simpa using h
    · rintro (⟨i, b, a⟩ | ⟨i, s⟩) hk
      · simp only [mem_filter, mem_univ, true_and, mem_parabola] at hk
        exact absurd (Prod.ext hx (by rw [hk.1, hk.2, hx])) h
      · simp only [mem_filter, mem_univ, true_and, mem_vertical] at hk
        refine ⟨i, mem_univ _, ?_⟩
        have : {p, q} = s := eq_of_subset_of_card_le
          (by intro u hu; simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl; exacts [hk.1.1, hk.2.1])
          (by rw [card_pair h, hk.1.2.1])
        rw [this]
  · have hd : p.1 - q.1 ≠ 0 := sub_ne_zero.2 hx
    let b : Fin lam → ZMod l := fun i =>
      ((p.2 - q.2) - ((i : ℕ) + 1) * (p.1 ^ 2 - q.1 ^ 2)) / (p.1 - q.1)
    have e : (univ : Finset (Fin lam)).card = lam := by simp
    refine Eq.trans (Eq.symm ?_) e
    refine card_bij
      (fun i _ => Sum.inl (i, b i, p.2 - ((i : ℕ) + 1) * p.1 ^ 2 - b i * p.1)) ?_ ?_ ?_
    · intro i _
      simp only [mem_filter, mem_univ, true_and, mem_parabola]
      have hb : b i * (p.1 - q.1) = (p.2 - q.2) - ((i : ℕ) + 1) * (p.1 ^ 2 - q.1 ^ 2) :=
        div_mul_cancel₀ _ hd
      exact ⟨by ring, by linear_combination hb⟩
    · intro i _ j _ h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact h.1
    · rintro (⟨i, b', a'⟩ | ⟨i, s⟩) hk
      · simp only [mem_filter, mem_univ, true_and, mem_parabola] at hk
        refine ⟨i, mem_univ _, ?_⟩
        have hb : b i = b' := by
          rw [div_eq_iff hd]
          linear_combination hk.1 - hk.2
        rw [hb, hk.1]
        congr 3
        ring
      · simp only [mem_filter, mem_univ, true_and, mem_vertical] at hk
        exact absurd (hk.1.2.2 p hk.1.1 q hk.2.1) hx

lemma shape_degree (p : ZMod l × ZMod l) :
    (univ.filter fun k : ShapeIndex lam l => p ∈ shape k).card ≤ 2 * lam * l := by
  classical
  let f : (Fin lam × ZMod l) ⊕ (Fin lam × ZMod l) → ShapeIndex lam l
    | Sum.inl (i, b) => Sum.inl (i, b, p.2 - ((i : ℕ) + 1) * p.1 ^ 2 - b * p.1)
    | Sum.inr (i, y) => Sum.inr (i, {p, (p.1, y)})
  have hsub : (univ.filter fun k : ShapeIndex lam l => p ∈ shape k) ⊆ univ.image f := by
    rintro (⟨i, b, a⟩ | ⟨i, s⟩) hk
    · simp only [mem_filter, mem_univ, true_and, mem_parabola] at hk
      refine mem_image.2 ⟨Sum.inl (i, b), mem_univ _, ?_⟩
      simp only [f]
      congr 3
      rw [hk]; ring
    · simp only [mem_filter, mem_univ, true_and, mem_vertical] at hk
      obtain ⟨hp, h2, h3⟩ := hk
      obtain ⟨q, hq⟩ : ∃ q, q ∈ s.erase p := by
        rw [← Finset.Nonempty, ← card_pos, card_erase_of_mem hp, h2]; norm_num
      have hqs := mem_of_mem_erase hq
      have hqe : (p.1, q.2) = q := Prod.ext (h3 p hp q hqs) rfl
      refine mem_image.2 ⟨Sum.inr (i, q.2), mem_univ _, ?_⟩
      simp only [f, hqe]
      have : {p, q} = s := eq_of_subset_of_card_le
        (by intro u hu; simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl; exacts [hp, hqs])
        (by rw [card_pair (ne_of_mem_erase hq).symm, h2])
      rw [this]
  refine (card_le_card hsub).trans (card_image_le.trans_eq ?_)
  simp [ZMod.card]
  ring

end Shapes

/-- **The traces.** If every class of `ρ` on `X` has at most `l²` points, `l` a prime larger than
`lam`, then there is a finite family of traces: subsets of classes with at least two points, two of
which share at most two points, such that every pair in a class lies in exactly `lam` traces and
every point lies in at most `2 lam l` traces. -/
theorem exists_traces {α R : Type} [DecidableEq α] [DecidableEq R] (X : Finset α) (ρ : α → R)
    {l lam : ℕ} (hp : l.Prime) (hl : lam < l) (hX : ∀ r, (X.filter fun x => ρ x = r).card ≤ l ^ 2) :
    ∃ (T : Type) (_ : Fintype T) (tr : T → Finset α), (∀ t, tr t ⊆ X) ∧
      (∀ t, ∀ x ∈ tr t, ∀ x' ∈ tr t, ρ x = ρ x') ∧ (∀ t, 2 ≤ (tr t).card) ∧
      (∀ t t', t ≠ t' → (tr t ∩ tr t').card ≤ 2) ∧
      (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → ρ x = ρ x' →
        (univ.filter fun t => x ∈ tr t ∧ x' ∈ tr t).card = lam) ∧
      ∀ x ∈ X, (univ.filter fun t => x ∈ tr t).card ≤ 2 * lam * l := by
  classical
  have : Fact l.Prime := ⟨hp⟩
  have hemb : ∀ r, ∃ g : α → ZMod l × ZMod l, Set.InjOn g (X.filter fun x => ρ x = r) := by
    intro r
    have hc : Fintype.card (X.filter fun x => ρ x = r) ≤ Fintype.card (ZMod l × ZMod l) := by
      rw [Fintype.card_coe, Fintype.card_prod, ZMod.card, ← sq]; exact hX r
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
    refine ⟨fun x => if h : x ∈ X.filter fun x => ρ x = r then g ⟨x, h⟩ else 0, ?_⟩
    intro x hx y hy h
    rw [mem_coe] at hx hy
    simp only [hx, hy, dite_true] at h
    simpa using g.injective h
  choose g hg using hemb
  let tr₀ : (X.image ρ) × ShapeIndex lam l → Finset α := fun t =>
    X.filter fun x => ρ x = t.1 ∧ g t.1 x ∈ shape t.2
  have mem₀ : ∀ t x, x ∈ tr₀ t ↔ x ∈ X ∧ ρ x = t.1 ∧ g t.1 x ∈ shape t.2 := by simp [tr₀]
  have hcount : ∀ (P : (X.image ρ) × ShapeIndex lam l → Prop) [DecidablePred P],
      (univ.filter fun t : {t // 2 ≤ (tr₀ t).card} => P t).card
        = (univ.filter fun t => 2 ≤ (tr₀ t).card ∧ P t).card := by
    intro P _
    refine card_bij (fun t _ => t.1) ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      exact ⟨t.2, ht⟩
    · intro t _ t' _ h; exact Subtype.ext h
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      exact ⟨⟨t, ht.1⟩, by simpa using ht.2, rfl⟩
  refine ⟨{t // 2 ≤ (tr₀ t).card}, inferInstance, fun t => tr₀ t, fun t => filter_subset _ _, ?_,
    fun t => t.2, ?_, ?_, ?_⟩
  · intro t x hx x' hx'
    rw [((mem₀ _ _).1 hx).2.1, ((mem₀ _ _).1 hx').2.1]
  · rintro ⟨⟨r, k⟩, ht⟩ ⟨⟨r', k'⟩, ht'⟩ hne
    simp only
    by_cases hr : r = r'
    · subst hr
      have hk : k ≠ k' := fun h => hne (by simp [h])
      refine le_trans ?_ (shape_inter hl hk)
      refine card_le_card_of_injOn (g r) ?_ ?_
      · intro x hx
        rw [mem_coe, mem_inter, mem₀, mem₀] at hx
        exact mem_inter.2 ⟨hx.1.2.2, hx.2.2.2⟩
      · refine (hg r).mono ?_
        intro x hx
        rw [mem_coe, mem_inter, mem₀] at hx
        exact mem_filter.2 ⟨hx.1.1, hx.1.2.1⟩
    · rw [card_eq_zero.2]
      · norm_num
      · rw [eq_empty_iff_forall_notMem]
        intro x hx
        rw [mem_inter, mem₀, mem₀] at hx
        exact hr (Subtype.ext (hx.1.2.1.symm.trans hx.2.2.1))
  · intro x hx x' hx' hne hr
    beta_reduce
    rw [hcount fun t => x ∈ tr₀ t ∧ x' ∈ tr₀ t]
    have h1 : g (ρ x) x ≠ g (ρ x) x' := fun h => hne
      (hg (ρ x) (mem_filter.2 ⟨hx, rfl⟩) (mem_filter.2 ⟨hx', hr.symm⟩) h)
    refine Eq.trans (Eq.symm ?_) (shape_cover (lam := lam) h1)
    refine card_bij (fun k _ => (⟨ρ x, mem_image_of_mem ρ hx⟩, k)) ?_ ?_ ?_
    · intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      have m1 : x ∈ tr₀ (⟨ρ x, mem_image_of_mem ρ hx⟩, k) := (mem₀ _ _).2 ⟨hx, rfl, hk.1⟩
      have m2 : x' ∈ tr₀ (⟨ρ x, mem_image_of_mem ρ hx⟩, k) := (mem₀ _ _).2 ⟨hx', hr.symm, hk.2⟩
      exact ⟨one_lt_card.2 ⟨x, m1, x', m2, hne⟩, m1, m2⟩
    · intro k _ k' _ h
      simpa using h
    · rintro ⟨⟨r, hr'⟩, k⟩ hk
      simp only [mem_filter, mem_univ, true_and, mem₀] at hk
      obtain ⟨_, ⟨_, h1, h2⟩, _, _, h3⟩ := hk
      subst h1
      exact ⟨k, by simp [h2, h3], rfl⟩
  · intro x hx
    rw [hcount fun t => x ∈ tr₀ t]
    refine le_trans ?_ (shape_degree (lam := lam) (g (ρ x) x))
    refine card_le_card_of_injOn (fun t => t.2) ?_ ?_
    · rintro ⟨⟨r, hr'⟩, k⟩ hk
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, mem₀] at hk ⊢
      obtain ⟨_, _, h1, h2⟩ := hk
      subst h1
      exact h2
    · rintro ⟨⟨r, hr'⟩, k⟩ hk ⟨⟨r₁, hr₁⟩, k₁⟩ hk₁ h
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, mem₀] at hk hk₁
      simp only at h
      have e : r = r₁ := hk.2.2.1.symm.trans hk₁.2.2.1
      subst e
      rw [h]

end CameronBiplaneExtremal
