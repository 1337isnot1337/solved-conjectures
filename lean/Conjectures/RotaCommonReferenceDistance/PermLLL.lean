import Conjectures.PropertyBProb
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fintype
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The local lemma for canonical events of a random bijection

A canonical event prescribes some values of a uniformly random bijection `σ : ι ≃ κ`.  Following
Lu and Székely, an event is negatively correlated with the joint avoidance of any events that share
no prescribed argument and no prescribed value with it (`ncard_inter_avoid_mul_le`).  Together with
the asymmetric local lemma `PropertyB.lll` this gives `exists_bijection_avoiding`.
-/

open Finset

namespace RotaCommonReferenceDistance

/-- A permutation that moves `f b` to `g b` for `b ∈ T` and fixes everything else. -/
lemma exists_perm_moving {β κ : Type*} [DecidableEq β] [DecidableEq κ] (f g : β → κ)
    (T : Finset β) :
    Set.InjOn f T → Set.InjOn g T →
      ∃ π : Equiv.Perm κ, (∀ b ∈ T, π (f b) = g b) ∧
        ∀ y, (∀ b ∈ T, f b ≠ y) → (∀ b ∈ T, g b ≠ y) → π y = y := by
  induction T using Finset.induction_on with
  | empty => intro _ _; exact ⟨1, by simp, by simp⟩
  | insert d T hd ih =>
    intro hf hg
    obtain ⟨π, h1, h2⟩ := ih (hf.mono (by simp)) (hg.mono (by simp))
    refine ⟨Equiv.swap (π (f d)) (g d) * π, ?_, ?_⟩
    · intro b hb
      rcases mem_insert.1 hb with rfl | hb'
      · simp
      · have hbd : b ≠ d := fun h => hd (h ▸ hb')
        rw [Equiv.Perm.mul_apply, h1 b hb']
        apply Equiv.swap_apply_of_ne_of_ne
        · rw [← h1 b hb']
          exact fun h => hbd (hf (by simp [hb']) (by simp) (π.injective h))
        · exact fun h => hbd (hg (by simp [hb']) (by simp) h)
    · intro y hy1 hy2
      have hy := h2 y (fun b hb => hy1 b (mem_insert_of_mem hb))
        (fun b hb => hy2 b (mem_insert_of_mem hb))
      rw [Equiv.Perm.mul_apply, hy]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h
        exact hy1 d (mem_insert_self _ _) (π.injective (h.symm.trans hy.symm))
      · exact (hy2 d (mem_insert_self _ _)).symm

section Count

variable {ι κ Z ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [DecidableEq Z]

/-- The bijections with the values prescribed by `T`; values are read through `v`. -/
def canon (v : κ → Z) (T : Finset (ι × Z)) : Set (ι ≃ κ) := {σ | ∀ p ∈ T, v (σ p.1) = p.2}

omit [DecidableEq Z] in
/-- Negative dependence of canonical events (Lu and Székely). -/
theorem ncard_inter_avoid_mul_le {v : κ → Z} (hv : Function.Injective v) (T : Finset (ι × Z))
    (S : Finset ω) (ev : ω → Finset (ι × Z))
    (hdis : ∀ e ∈ S, ∀ p ∈ ev e, ∀ q ∈ T, p.1 ≠ q.1 ∧ p.2 ≠ q.2) :
    (canon v T ∩ PropertyB.avoid (fun e => canon v (ev e)) S).ncard * Fintype.card (ι ≃ κ) ≤
      (canon v T).ncard * (PropertyB.avoid (fun e => canon v (ev e)) S).ncard := by
  classical
  rcases (canon v T).eq_empty_or_nonempty with h0 | ⟨σ₀, hσ₀⟩
  · simp [h0]
  let D := {i // i ∈ T.image Prod.fst}
  have hP : ∀ g : D → κ, ∃ π : Equiv.Perm κ, Function.Injective g →
      (∀ b : D, π (σ₀ b) = g b) ∧ ∀ y, (∀ b : D, σ₀ b ≠ y) → (∀ b : D, g b ≠ y) → π y = y := by
    intro g
    by_cases hg : Function.Injective g
    · obtain ⟨π, h1, h2⟩ := exists_perm_moving (fun b : D => σ₀ b) g univ
        (fun a _ b _ h => Subtype.ext (σ₀.injective h)) hg.injOn
      exact ⟨π, fun _ => ⟨fun b => h1 b (mem_univ b),
        fun y a b => h2 y (fun c _ => a c) (fun c _ => b c)⟩⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose Θ hΘ using hP
  let r : (ι ≃ κ) → D → κ := fun τ b => τ b
  have hr : ∀ τ : ι ≃ κ, Function.Injective (r τ) := fun τ a b h => Subtype.ext (τ.injective h)
  have agree : ∀ σ ∈ canon v T, ∀ b : D, σ b = σ₀ b := by
    rintro σ hσ ⟨i, hi⟩
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hi
    exact hv ((hσ q hq).trans (hσ₀ q hq).symm)
  rw [show Fintype.card (ι ≃ κ) = (Set.univ : Set (ι ≃ κ)).ncard by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card], ← Set.ncard_prod, ← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn
    (fun p => (p.2.trans (Θ (r p.2)).symm, p.1.trans (Θ (r p.2)))) ?_ ?_ (Set.toFinite _)
  · rintro ⟨σ, τ⟩ ⟨⟨hσ, hav⟩, -⟩
    obtain ⟨h1, h2⟩ := hΘ (r τ) (hr τ)
    refine ⟨?_, ?_⟩
    · intro q hq
      have h3 := h1 ⟨q.1, mem_image_of_mem _ hq⟩
      have h4 : (Θ (r τ)).symm (τ q.1) = σ₀ q.1 := by
        rw [Equiv.symm_apply_eq]; exact h3.symm
      simpa [h4] using hσ₀ q hq
    · intro e he hmem
      refine hav e he fun p hp => ?_
      have h3 : v (Θ (r τ) (σ p.1)) = p.2 := hmem p hp
      have h5 : ∀ b : D, σ₀ b ≠ Θ (r τ) (σ p.1) := by
        rintro ⟨i, hi⟩ h
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hi
        apply (hdis e he p hp q hq).2
        rw [← h3, ← h, hσ₀ q hq]
      have h6 : ∀ b : D, r τ b ≠ Θ (r τ) (σ p.1) := by
        rintro ⟨i, hi⟩ h
        rw [← h1 ⟨i, hi⟩] at h
        have h7 := (Θ (r τ)).injective h
        rw [← agree σ hσ ⟨i, hi⟩] at h7
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hi
        exact (hdis e he p hp q hq).1 (σ.injective h7).symm
      have h8 := (Θ (r τ)).injective (h2 _ h5 h6)
      rw [← h8]; exact h3
  · rintro ⟨σ, τ⟩ ⟨⟨hσ, -⟩, -⟩ ⟨σ', τ'⟩ ⟨⟨hσ', -⟩, -⟩ h
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 h
    dsimp only at ha hb
    have key : ∀ σ ∈ canon v T, ∀ τ : ι ≃ κ, r (σ.trans (Θ (r τ))) = r τ := by
      intro σ hσ τ
      funext b
      have := (hΘ (r τ) (hr τ)).1 b
      rw [← agree σ hσ b] at this
      exact this
    have hrr : r τ = r τ' := by rw [← key σ hσ τ, ← key σ' hσ' τ', hb]
    rw [hrr] at ha hb
    refine Prod.ext ?_ ?_
    · ext i
      exact (Θ (r τ')).injective (DFunLike.congr_fun hb i)
    · ext i
      exact (Θ (r τ')).symm.injective (DFunLike.congr_fun ha i)

lemma pow_mul_factorial_le (l k : ℕ) :
    ((l + k : ℕ) : ℝ) ^ k * (l.factorial : ℝ) ≤ Real.exp 1 ^ k * ((l + k).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ((l + k + 1 : ℕ) : ℝ) ^ k ≤ Real.exp 1 * ((l + k : ℕ) : ℝ) ^ k := by
      rcases Nat.eq_zero_or_pos (l + k) with h0 | h0
      · obtain rfl : k = 0 := by omega
        simp
      · have hM : (0 : ℝ) < ((l + k : ℕ) : ℝ) := by exact_mod_cast h0
        have h2 : ((l + k + 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((l + k : ℕ) : ℝ)) * ((l + k : ℕ) : ℝ) := by
          have := Real.add_one_le_exp (1 / ((l + k : ℕ) : ℝ))
          have h3 := mul_le_mul_of_nonneg_right this hM.le
          have h4 : (1 / ((l + k : ℕ) : ℝ) + 1) * ((l + k : ℕ) : ℝ) = ((l + k + 1 : ℕ) : ℝ) := by
            push_cast at hM ⊢
            field_simp
            ring
          linarith
        calc ((l + k + 1 : ℕ) : ℝ) ^ k
            ≤ (Real.exp (1 / ((l + k : ℕ) : ℝ)) * ((l + k : ℕ) : ℝ)) ^ k := by gcongr
          _ = Real.exp (k * (1 / ((l + k : ℕ) : ℝ))) * ((l + k : ℕ) : ℝ) ^ k := by
              rw [mul_pow, ← Real.exp_nat_mul]
          _ ≤ Real.exp 1 * ((l + k : ℕ) : ℝ) ^ k := by
              gcongr
              rw [mul_one_div, div_le_one hM]
              push_cast
              linarith [Nat.cast_nonneg (α := ℝ) l]
    have h5 : ((l + (k + 1)).factorial : ℝ) = ((l + k + 1 : ℕ) : ℝ) * ((l + k).factorial : ℝ) := by
      rw [← add_assoc, Nat.factorial_succ]; push_cast; ring
    rw [h5, ← add_assoc, pow_succ]
    calc ((l + k + 1 : ℕ) : ℝ) ^ k * ((l + k + 1 : ℕ) : ℝ) * (l.factorial : ℝ)
        ≤ (Real.exp 1 * ((l + k : ℕ) : ℝ) ^ k) * ((l + k + 1 : ℕ) : ℝ) * (l.factorial : ℝ) := by
          gcongr
      _ = Real.exp 1 * ((l + k + 1 : ℕ) : ℝ) * (((l + k : ℕ) : ℝ) ^ k * (l.factorial : ℝ)) := by
          ring
      _ ≤ Real.exp 1 * ((l + k + 1 : ℕ) : ℝ) *
            (Real.exp 1 ^ k * ((l + k).factorial : ℝ)) := by gcongr
      _ = _ := by ring

omit [DecidableEq Z] in
/-- A canonical event with `k` prescribed values has probability at most `(e / N) ^ k`. -/
theorem ncard_canon_mul_le {v : κ → Z} (hv : Function.Injective v) (T : Finset (ι × Z))
    (hcard : Fintype.card ι = Fintype.card κ) :
    ((canon v T).ncard : ℝ) * (Fintype.card ι : ℝ) ^ T.card ≤
      Real.exp 1 ^ T.card * (Fintype.card (ι ≃ κ) : ℝ) := by
  classical
  rcases (canon v T).eq_empty_or_nonempty with h0 | ⟨σ₀, hσ₀⟩
  · rw [h0, Set.ncard_empty]
    push_cast
    rw [zero_mul]
    positivity
  have hD : (T.image Prod.fst).card = T.card := by
    apply card_image_of_injOn
    intro p hp q hq hpq
    refine Prod.ext hpq ?_
    rw [← hσ₀ p hp, ← hσ₀ q hq, hpq]
  have hle : (T.image Prod.fst).card ≤ Fintype.card ι := card_le_univ _
  have hc : (canon v T).ncard ≤ (Fintype.card ι - T.card).factorial := by
    have e1 : Fintype.card {a // a ∉ T.image Prod.fst} = Fintype.card ι - T.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hD]
    rw [← e1, ← Fintype.card_perm,
      Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm (fun a => a ∉ T.image Prod.fst)),
      ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    refine Nat.card_le_card_of_injective (fun σ => ⟨σ.1.trans σ₀.symm, ?_⟩) ?_
    · intro a ha
      obtain ⟨q, hq, rfl⟩ := mem_image.1 (not_not.1 ha)
      rw [Equiv.trans_apply, Equiv.symm_apply_eq]
      exact hv ((σ.2 q hq).trans (hσ₀ q hq).symm)
    · intro σ τ h
      refine Subtype.ext (Equiv.ext fun i => ?_)
      exact σ₀.symm.injective (DFunLike.congr_fun (congrArg Subtype.val h) i)
  have h1 := pow_mul_factorial_le (Fintype.card ι - T.card) T.card
  rw [Nat.sub_add_cancel (hD ▸ hle)] at h1
  rw [Fintype.card_equiv (Fintype.equivOfCardEq hcard)]
  calc ((canon v T).ncard : ℝ) * (Fintype.card ι : ℝ) ^ T.card
      ≤ ((Fintype.card ι - T.card).factorial : ℝ) * (Fintype.card ι : ℝ) ^ T.card := by
        gcongr
    _ ≤ _ := by rw [mul_comm]; exact h1

lemma exp_neg_two_mul_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-(2 * x)) ≤ 1 - x := by
  have h2 := Real.add_one_le_exp (2 * x)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  refine le_trans ?_ h2
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

lemma exp_five_quarters_le : Real.exp (5 / 4) ≤ 4 := by
  have h1 : Real.exp (5 / 4) ^ 4 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 5 ≤ (4 : ℝ) ^ 4 := by
    calc Real.exp 1 ^ 5 ≤ (2.7182818286 : ℝ) ^ 5 := by
          gcongr; exact Real.exp_one_lt_d9.le
      _ ≤ 4 ^ 4 := by norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) (h1.trans_le h2)

/-- **Local lemma for a random bijection.**  Give an event with `k` prescribed values the weight
`(4 / N) ^ k`.  If the events that prescribe any fixed argument have total weight at most `1 / 16`,
and the same holds for any fixed value, then some bijection avoids every event. -/
theorem exists_bijection_avoiding [DecidableEq ω] {v : κ → Z} (hv : Function.Injective v)
    (hcard : Fintype.card ι = Fintype.card κ) (E : Finset ω) (ev : ω → Finset (ι × Z))
    (hne : ∀ e ∈ E, (ev e).Nonempty)
    (hrow : ∀ i, ∑ e ∈ E with i ∈ (ev e).image Prod.fst,
      (4 / (Fintype.card ι : ℝ)) ^ (ev e).card ≤ 1 / 16)
    (hcol : ∀ z, ∑ e ∈ E with z ∈ (ev e).image Prod.snd,
      (4 / (Fintype.card ι : ℝ)) ^ (ev e).card ≤ 1 / 16) :
    ∃ σ : ι ≃ κ, ∀ e ∈ E, ∃ p ∈ ev e, v (σ p.1) ≠ p.2 := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card ι : ℝ) := ⟨_, rfl⟩
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℝ, Ω = (Fintype.card (ι ≃ κ) : ℝ) := ⟨_, rfl⟩
  rw [← hN] at hrow hcol
  have hΩ0 : 0 < Ω := by
    rw [hΩ]
    exact_mod_cast Fintype.card_pos_iff.2 ⟨Fintype.equivOfCardEq hcard⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  let x : ω → ℝ := fun e => (4 / N) ^ (ev e).card
  have x0 : ∀ e, 0 ≤ x e := fun e => by positivity
  have x1 : ∀ e ∈ E, x e ≤ 1 / 16 := by
    intro e he
    obtain ⟨p, hp⟩ := hne e he
    refine le_trans ?_ (hrow p.1)
    exact single_le_sum (f := x) (fun e _ => x0 e) (mem_filter.2 ⟨he, mem_image_of_mem _ hp⟩)
  let Γ : ω → Finset ω := fun e =>
    E.filter fun e' => ∃ p ∈ ev e', ∃ q ∈ ev e, p.1 = q.1 ∨ p.2 = q.2
  have hΓ : ∀ e, ∑ e' ∈ Γ e, x e' ≤ (ev e).card / 8 := by
    intro e
    have h1 : ∀ e' ∈ Γ e, x e' ≤ ∑ q ∈ ev e,
        ((if q.1 ∈ (ev e').image Prod.fst then x e' else 0) +
          (if q.2 ∈ (ev e').image Prod.snd then x e' else 0)) := by
      intro e' he'
      obtain ⟨-, p, hp, q, hq, hpq⟩ := mem_filter.1 he'
      refine le_trans ?_ (single_le_sum (fun q _ => ?_) hq)
      · rcases hpq with h | h
        · rw [ite_eq_left (h ▸ mem_image_of_mem _ hp)]
          have : 0 ≤ (if q.2 ∈ (ev e').image Prod.snd then x e' else 0) := by
            split_ifs <;> simp [x0]
          linarith
        · rw [ite_eq_left (c := q.2 ∈ _) (h ▸ mem_image_of_mem _ hp)]
          have : 0 ≤ (if q.1 ∈ (ev e').image Prod.fst then x e' else 0) := by
            split_ifs <;> simp [x0]
          linarith
      · have := x0 e'
        split_ifs <;> simp [x0]
    refine (sum_le_sum h1).trans ?_
    rw [sum_comm]
    have h2 : ∀ q ∈ ev e, ∑ e' ∈ Γ e, ((if q.1 ∈ (ev e').image Prod.fst then x e' else 0) +
          (if q.2 ∈ (ev e').image Prod.snd then x e' else 0)) ≤ 1 / 8 := by
      intro q _
      rw [sum_add_distrib, ← sum_filter, ← sum_filter]
      have h3 := (sum_le_sum_of_subset_of_nonneg (f := x)
        (filter_subset_filter (fun e' => q.1 ∈ (ev e').image Prod.fst) (filter_subset _ E : Γ e ⊆ E))
        (fun i _ _ => x0 i)).trans (hrow q.1)
      have h4 := (sum_le_sum_of_subset_of_nonneg (f := x)
        (filter_subset_filter (fun e' => q.2 ∈ (ev e').image Prod.snd) (filter_subset _ E : Γ e ⊆ E))
        (fun i _ _ => x0 i)).trans (hcol q.2)
      linarith
    refine (sum_le_sum h2).trans ?_
    rw [sum_const, nsmul_eq_mul]
    linarith
  have main := PropertyB.lll (Ω := ι ≃ κ) (fun A => (A.ncard : ℝ) / Ω) (fun A => by positivity)
    (by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, ← hΩ]
      exact div_self hΩ0.ne')
    (by
      intro A B
      rw [← add_div, ← Nat.cast_add, Set.ncard_inter_add_ncard_sdiff_eq_ncard A B (Set.toFinite _)])
    E (fun e => canon v (ev e)) Γ x (fun e _ => x0 e) (fun e he => by linarith [x1 e he])
    (by
      intro e he S hS _ hdis
      obtain ⟨k, hk⟩ : ∃ k, k = (ev e).card := ⟨_, rfl⟩
      have hneg := ncard_inter_avoid_mul_le hv (ev e) S ev (by
        intro e' he' p hp q hq
        rw [← not_or]
        intro h
        exact disjoint_left.1 hdis he' (mem_filter.2 ⟨hS he', p, hp, q, hq, h⟩))
      have hcnt := ncard_canon_mul_le hv (ev e) hcard
      have hneg' : ((canon v (ev e) ∩
          PropertyB.avoid (fun e => canon v (ev e)) S).ncard : ℝ) * Ω ≤
          (canon v (ev e)).ncard * (PropertyB.avoid (fun e => canon v (ev e)) S).ncard := by
        rw [hΩ]; exact_mod_cast hneg
      rw [← hN, ← hΩ, ← hk] at hcnt
      obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ((canon v (ev e)).ncard : ℝ) := ⟨_, rfl⟩
      obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((PropertyB.avoid (fun e => canon v (ev e)) S).ncard : ℝ) :=
        ⟨_, rfl⟩
      rw [← hb] at hcnt hneg'
      rw [← ha] at hneg' ⊢
      have ha0 : 0 ≤ a := by rw [ha]; positivity
      have hNpos : 0 < N := by
        obtain ⟨p, _⟩ := hne e he
        rw [hN]; exact_mod_cast Fintype.card_pos_iff.2 ⟨p.1⟩
      have hprod : Real.exp (-(k / 4)) ≤ ∏ j ∈ E ∩ Γ e, (1 - x j) := by
        rw [inter_eq_right.2 (filter_subset _ _)]
        calc Real.exp (-(k / 4)) ≤ Real.exp (∑ j ∈ Γ e, -(2 * x j)) := by
              rw [sum_neg_distrib, ← mul_sum]
              have := hΓ e
              rw [← hk] at this
              gcongr
              linarith
          _ = ∏ j ∈ Γ e, Real.exp (-(2 * x j)) := Real.exp_sum _ _
          _ ≤ _ := by
              refine prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j hj => ?_
              have := x1 j (mem_filter.1 hj).1
              exact exp_neg_two_mul_le (x0 j) (by linarith)
      have hnum : Real.exp 1 ^ k ≤ 4 ^ k * Real.exp (-(k / 4)) := by
        have h1 : Real.exp 1 ^ k * Real.exp (k / 4) = Real.exp (5 / 4) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
        have h2 : Real.exp (5 / 4) ^ k ≤ 4 ^ k := by
          gcongr; exact exp_five_quarters_le
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), h1]
        exact h2
      have hbx : b ≤ x e * (∏ j ∈ E ∩ Γ e, (1 - x j)) * Ω := by
        have h1 : x e = 4 ^ k / N ^ k := by simp only [x, ← hk, div_pow]
        have h2 : b ≤ Real.exp 1 ^ k * Ω / N ^ k := by
          rwa [le_div_iff₀ (by positivity)]
        refine h2.trans ?_
        rw [h1]
        calc Real.exp 1 ^ k * Ω / N ^ k ≤ 4 ^ k * Real.exp (-(k / 4)) * Ω / N ^ k := by gcongr
          _ = 4 ^ k / N ^ k * Real.exp (-(k / 4)) * Ω := by ring
          _ ≤ _ := by gcongr
      rw [← mul_div_assoc]
      gcongr
      refine le_of_mul_le_mul_right (hneg'.trans ?_) hΩ0
      calc b * a ≤ (x e * (∏ j ∈ E ∩ Γ e, (1 - x j)) * Ω) * a := by gcongr
        _ = _ := by ring)
  have hpos : 0 < (PropertyB.avoid (fun e => canon v (ev e)) E).ncard := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0] at main
    simp at main
  obtain ⟨σ, hσ⟩ := (Set.ncard_pos (Set.toFinite _)).1 hpos
  refine ⟨σ, fun e he => ?_⟩
  have := hσ e he
  simp only [canon, Set.mem_ofPred_eq, not_forall] at this
  obtain ⟨p, hp, h⟩ := this
  exact ⟨p, hp, h⟩

end Count

end RotaCommonReferenceDistance
