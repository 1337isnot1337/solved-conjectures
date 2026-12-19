import Conjectures.Erdos1188CoveringSystems.Construction
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Two combinatorial steps of the construction

* `exists_good_rows` (Section 4): for any finite family of row sets each of
  size at least `b + σ`, some assignment of binary rows of length `b` makes
  the joint linear map injective on all but a `2^{-σ}` fraction of the family.
  This is the averaging (first moment) argument over all assignments.
* `grouping` (Section 5): a finite set whose fibres under a key map have at
  most `K` elements can be split into groups of exactly `M` elements with
  pairwise disjoint key sets, losing at most `M` plus `K` per group.
-/

set_option linter.unusedSimpArgs false

namespace Erdos1188CoveringSystems

open Finset

/-! ### Kernels of linear functionals over `𝔽₂` -/

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem dot_add_single {b : ℕ} (u v : Fin b → ZMod 2) (i : Fin b) :
    dot (u + Pi.single i 1) v = dot u v + v i := by
  unfold dot
  simp only [Pi.add_apply, add_mul, sum_add_distrib]
  congr 1
  simp [Pi.single_apply]

theorem card_ker_mul_two {b : ℕ} {v : Fin b → ZMod 2} (hv : v ≠ 0) :
    (univ.filter fun u : Fin b → ZMod 2 => dot u v = 0).card * 2 = 2 ^ b := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  have hvi : v i = 1 := (zmod2_cases (v i)).resolve_left hi
  set K := univ.filter fun u : Fin b → ZMod 2 => dot u v = 0
  set K' := univ.filter fun u : Fin b → ZMod 2 => ¬ dot u v = 0
  have hinv : ∀ u : Fin b → ZMod 2, u + Pi.single i 1 + Pi.single i 1 = u := by
    intro u
    rw [add_assoc]
    have : (Pi.single i (1 : ZMod 2) : Fin b → ZMod 2) + Pi.single i 1 = 0 := by
      rw [← Pi.single_add]; simp [show (1 : ZMod 2) + 1 = 0 from rfl]
    rw [this, add_zero]
  have hcard : K.card = K'.card := by
    apply card_nbij' (fun u => u + Pi.single i 1) (fun u => u + Pi.single i 1)
    · intro u hu
      have hu' : dot u v = 0 := by simpa [K] using hu
      simp only [K', coe_filter, mem_univ, true_and]
      show ¬ dot (u + Pi.single i 1) v = 0
      rw [dot_add_single, hu', hvi]; decide
    · intro u hu
      have hu' : ¬ dot u v = 0 := by simpa [K'] using hu
      simp only [K, coe_filter, mem_univ, true_and]
      show dot (u + Pi.single i 1) v = 0
      rw [dot_add_single, hvi]
      rcases zmod2_cases (dot u v) with h | h
      · exact absurd h hu'
      · rw [h]; rfl
    · intro u _; exact hinv u
    · intro u _; exact hinv u
  have htot : K.card + K'.card = 2 ^ b := by
    rw [card_filter_add_card_filter_not]
    simp [Fintype.card_fun, ZMod.card]
  omega

/-! ### Averaging over binary rows -/

theorem exists_good_rows {β : Type*} [DecidableEq β] (S : Finset β) (b : ℕ) (E : Finset ℕ)
    (rows : ℕ → Finset β) (hrows : ∀ n ∈ E, rows n ⊆ S) (σ0 : ℕ)
    (hcnt : ∀ n ∈ E, b + σ0 ≤ (rows n).card) :
    ∃ ρ : β → Fin b → ZMod 2,
      (E.filter (fun n => ∃ v : Fin b → ZMod 2, v ≠ 0 ∧ ∀ r ∈ rows n, dot (ρ r) v = 0)).card *
        2 ^ σ0 ≤ E.card := by
  classical
  let Ω := S → (Fin b → ZMod 2)
  let toρ : Ω → β → Fin b → ZMod 2 := fun f r => if h : r ∈ S then f ⟨r, h⟩ else 0
  let bad : Ω → ℕ → Prop := fun f n =>
    ∃ v : Fin b → ZMod 2, v ≠ 0 ∧ ∀ r ∈ rows n, dot (toρ f r) v = 0
  have hΩ : Fintype.card Ω = (2 ^ b) ^ S.card := by
    simp [Ω, Fintype.card_fun, ZMod.card]
  -- the number of assignments killing a fixed nonzero vector
  have hgood : ∀ n ∈ E, ∀ v : Fin b → ZMod 2, v ≠ 0 →
      (univ.filter fun f : Ω => ∀ r ∈ rows n, dot (toρ f r) v = 0).card * 2 ^ (rows n).card =
        Fintype.card Ω := by
    intro n hn v hv
    set R := rows n
    set Kv := univ.filter fun u : Fin b → ZMod 2 => dot u v = 0
    let t : S → Finset (Fin b → ZMod 2) := fun s => if s.1 ∈ R then Kv else univ
    have hset : (univ.filter fun f : Ω => ∀ r ∈ R, dot (toρ f r) v = 0) = Fintype.piFinset t := by
      ext f
      simp only [mem_filter, mem_univ, true_and]
      rw [Fintype.mem_piFinset]
      simp only [t]
      constructor
      · intro h s
        split_ifs with hs
        · have := h s.1 hs
          simp only [toρ, difPos s.2] at this
          simpa [Kv] using this
        · exact mem_univ _
      · intro h r hr
        have hrS : r ∈ S := hrows n hn hr
        have := h ⟨r, hrS⟩
        rw [ifPos hr] at this
        simp only [toρ, difPos hrS]
        simpa [Kv] using this
    rw [hset, Fintype.card_piFinset]
    have hprod : ∏ s, (t s).card =
        (∏ s ∈ univ.filter (fun s : S => s.1 ∈ R), Kv.card) *
          ∏ s ∈ univ.filter (fun s : S => ¬ s.1 ∈ R), 2 ^ b := by
      rw [← prod_ite]
      apply prod_congr rfl
      intro s _
      simp only [t]
      split_ifs <;> simp [Fintype.card_fun, ZMod.card]
    have hc1 : (univ.filter (fun s : S => s.1 ∈ R)).card = R.card := by
      have : univ.filter (fun s : S => s.1 ∈ R) = R.subtype (· ∈ S) := by
        ext s; simp
      rw [this, card_subtype]
      congr 1
      ext r
      simp only [mem_filter, and_iff_left_iff_imp]
      exact fun hr => hrows n hn hr
    have hc2 : (univ.filter (fun s : S => s.1 ∈ R)).card +
        (univ.filter (fun s : S => ¬ s.1 ∈ R)).card = S.card := by
      rw [card_filter_add_card_filter_not, card_univ, Fintype.card_coe]
    rw [hprod, prod_const, prod_const, hΩ, hc1]
    have hK := card_ker_mul_two hv
    rw [← hc2, hc1, pow_add]
    calc Kv.card ^ R.card * (2 ^ b) ^ (univ.filter (fun s : S => ¬ s.1 ∈ R)).card * 2 ^ R.card
        = (Kv.card * 2) ^ R.card * (2 ^ b) ^ (univ.filter (fun s : S => ¬ s.1 ∈ R)).card := by
          rw [mul_pow]; ring
      _ = _ := by rw [hK]
  -- per member bound
  have hper : ∀ n ∈ E, (univ.filter fun f : Ω => bad f n).card * 2 ^ σ0 ≤ Fintype.card Ω := by
    intro n hn
    have hsub : (univ.filter fun f : Ω => bad f n) ⊆
        (univ.erase (0 : Fin b → ZMod 2)).biUnion
          (fun v => univ.filter fun f : Ω => ∀ r ∈ rows n, dot (toρ f r) v = 0) := by
      intro f hf
      simp only [mem_filter, mem_univ, true_and, bad] at hf
      obtain ⟨v, hv, hf⟩ := hf
      simp only [mem_biUnion, mem_erase, mem_univ, and_true, mem_filter, true_and]
      exact ⟨v, hv, hf⟩
    have h1 := card_le_card hsub
    have h2 := card_biUnion_le (s := univ.erase (0 : Fin b → ZMod 2))
      (t := fun v => univ.filter fun f : Ω => ∀ r ∈ rows n, dot (toρ f r) v = 0)
    have h3 : (∑ v ∈ univ.erase (0 : Fin b → ZMod 2),
        (univ.filter fun f : Ω => ∀ r ∈ rows n, dot (toρ f r) v = 0).card) * 2 ^ (rows n).card ≤
        2 ^ b * Fintype.card Ω := by
      rw [sum_mul]
      calc ∑ v ∈ univ.erase (0 : Fin b → ZMod 2),
            (univ.filter fun f : Ω => ∀ r ∈ rows n, dot (toρ f r) v = 0).card * 2 ^ (rows n).card
          = ∑ v ∈ univ.erase (0 : Fin b → ZMod 2), Fintype.card Ω := by
            apply sum_congr rfl
            intro v hv
            exact hgood n hn v (mem_erase.1 hv).1
        _ = (univ.erase (0 : Fin b → ZMod 2)).card * Fintype.card Ω := by rw [sum_const, smul_eq_mul]
        _ ≤ 2 ^ b * Fintype.card Ω := by
            apply Nat.mul_le_mul_right
            calc (univ.erase (0 : Fin b → ZMod 2)).card ≤ (univ : Finset (Fin b → ZMod 2)).card :=
                  card_le_card (erase_subset _ _)
              _ = 2 ^ b := by simp [Fintype.card_fun, ZMod.card]
    have h4 : (univ.filter fun f : Ω => bad f n).card * 2 ^ (rows n).card ≤ 2 ^ b * Fintype.card Ω :=
      le_trans (Nat.mul_le_mul_right _ (h1.trans h2)) h3
    have h5 : 2 ^ b * 2 ^ σ0 ≤ 2 ^ (rows n).card := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (hcnt n hn)
    have h6 : (univ.filter fun f : Ω => bad f n).card * 2 ^ σ0 * 2 ^ b ≤
        Fintype.card Ω * 2 ^ b := by
      calc (univ.filter fun f : Ω => bad f n).card * 2 ^ σ0 * 2 ^ b
          = (univ.filter fun f : Ω => bad f n).card * (2 ^ b * 2 ^ σ0) := by ring
        _ ≤ (univ.filter fun f : Ω => bad f n).card * 2 ^ (rows n).card := Nat.mul_le_mul_left _ h5
        _ ≤ 2 ^ b * Fintype.card Ω := h4
        _ = Fintype.card Ω * 2 ^ b := by ring
    exact Nat.le_of_mul_le_mul_right h6 (by positivity)
  -- double counting
  have hsum : ∑ f : Ω, (E.filter fun n => bad f n).card * 2 ^ σ0 ≤
      ∑ _f : Ω, E.card := by
    rw [← sum_mul, sum_const, card_univ, smul_eq_mul]
    have : ∑ f : Ω, (E.filter fun n => bad f n).card =
        ∑ n ∈ E, (univ.filter fun f : Ω => bad f n).card := by
      simp only [card_filter]
      exact sum_comm
    rw [this, sum_mul]
    calc ∑ n ∈ E, (univ.filter fun f : Ω => bad f n).card * 2 ^ σ0
        ≤ ∑ _n ∈ E, Fintype.card Ω := sum_le_sum hper
      _ = Fintype.card Ω * E.card := by rw [sum_const, smul_eq_mul, mul_comm]
  obtain ⟨f, -, hf⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨toρ f, hf⟩

/-! ### Grouping by keys -/

theorem exists_key_block (E : Finset ℕ) (key : ℕ → ℕ) (M K : ℕ) (hM : 0 < M)
    (hK : ∀ p, (E.filter (fun n => key n = p)).card ≤ K) :
    ∀ T : Finset ℕ, M ≤ (E.filter (fun n => key n ∈ T)).card →
      ∃ T' ⊆ T, M ≤ (E.filter (fun n => key n ∈ T')).card ∧
        (E.filter (fun n => key n ∈ T')).card ≤ M + K := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty => intro h; simp at h; omega
  | insert a T ha ih =>
    intro h
    by_cases hT : M ≤ (E.filter (fun n => key n ∈ T)).card
    · obtain ⟨T', hT', h1, h2⟩ := ih hT
      exact ⟨T', hT'.trans (subset_insert _ _), h1, h2⟩
    · refine ⟨insert a T, subset_refl _, h, ?_⟩
      have : E.filter (fun n => key n ∈ insert a T) =
          E.filter (fun n => key n = a) ∪ E.filter (fun n => key n ∈ T) := by
        ext n; simp only [mem_filter, mem_insert, mem_union]; tauto
      rw [this]
      have := card_union_le (E.filter (fun n => key n = a)) (E.filter (fun n => key n ∈ T))
      have := hK a
      omega

theorem grouping (M K : ℕ) (hM : 0 < M) (key : ℕ → ℕ) :
    ∀ E : Finset ℕ, (∀ p, (E.filter (fun n => key n = p)).card ≤ K) →
      ∃ (G : ℕ) (grp : Fin G → Finset ℕ), (∀ g, grp g ⊆ E ∧ (grp g).card = M) ∧
        (∀ g g' n n', n ∈ grp g → n' ∈ grp g' → key n = key n' → g = g') ∧
        E.card ≤ G * (M + K) + M := by
  classical
  intro E
  induction h : E.card using Nat.strong_induction_on generalizing E with
  | _ N ih =>
    intro hK
    by_cases hsmall : E.card < M
    · exact ⟨0, Fin.elim0, fun g => g.elim0, fun g => g.elim0, by omega⟩
    · push Not at hsmall
      have hall : E.filter (fun n => key n ∈ E.image key) = E := by
        ext n; simp only [mem_filter, mem_image, and_iff_left_iff_imp]; exact fun hn => ⟨n, hn, rfl⟩
      obtain ⟨T', -, h1, h2⟩ := exists_key_block E key M K hM hK (E.image key) (by rw [hall]; exact hsmall)
      set Sel := E.filter (fun n => key n ∈ T')
      obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq h1
      set E' := E.filter (fun n => key n ∉ T')
      have hsplit : Sel.card + E'.card = E.card := card_filter_add_card_filter_not _
      have hlt : E'.card < N := by omega
      obtain ⟨G', grp', hg1, hg2, hg3⟩ := ih E'.card hlt E' rfl (fun p =>
        (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hK p))
      refine ⟨G' + 1, Fin.cons A grp', ?_, ?_, ?_⟩
      · intro g
        refine Fin.cases ?_ (fun g => ?_) g
        · simp only [Fin.cons_zero]
          exact ⟨hA.trans (filter_subset _ _), hAc⟩
        · simp only [Fin.cons_succ]
          exact ⟨(hg1 g).1.trans (filter_subset _ _), (hg1 g).2⟩
      · intro g g' n n' hn hn' hkey
        have hA' : ∀ m ∈ A, key m ∈ T' := fun m hm => (mem_filter.1 (hA hm)).2
        have hE' : ∀ g, ∀ m ∈ grp' g, key m ∉ T' := fun g m hm => (mem_filter.1 ((hg1 g).1 hm)).2
        induction g using Fin.cases with
        | zero =>
          induction g' using Fin.cases with
          | zero => rfl
          | succ g' =>
            simp only [Fin.cons_zero, Fin.cons_succ] at hn hn'
            exact absurd (hkey ▸ hA' n hn) (hE' g' n' hn')
        | succ g =>
          induction g' using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero, Fin.cons_succ] at hn hn'
            exact absurd (hkey.symm ▸ hA' n' hn') (hE' g n hn)
          | succ g' =>
            simp only [Fin.cons_succ] at hn hn'
            rw [hg2 g g' n n' hn hn' hkey]
      · rw [← h]
        have : (G' + 1) * (M + K) + M = (M + K) + (G' * (M + K) + M) := by ring
        omega

end Erdos1188CoveringSystems
