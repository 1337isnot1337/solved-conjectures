import Conjectures.FredericksonYepremyanOddAffine.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Complete multipartite copies with independent vertices

Lemma 4.1 of `results/frederickson-yepremyan-odd-affine/PROOF.md`: the count (`lemma_4_1_count`)
and the linearly independent copy (`lemma_4_1_independent`).
-/

namespace FredericksonYepremyanOddAffine

open Finset
open scoped Classical

/-- The constants of Lemma 4.1: `c_{1,m}(β) = β ^ m` and
`c_{l,m}(β) = β ^ m / 2 * c_{l-1,m}(β ^ m / 2)` for `l ≥ 2` (the value at `l = 0` is unused). -/
noncomputable def cConst : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, m, β => β ^ m
  | l + 2, m, β => β ^ m / 2 * cConst (l + 1) m (β ^ m / 2)

theorem cConst_pos : ∀ (l m : ℕ) {β : ℝ}, 0 < β → 0 < cConst l m β
  | 0, _, _, _ => one_pos
  | 1, m, _, h => pow_pos h m
  | l + 2, m, β, h => by
    have h1 : 0 < β ^ m / 2 := by positivity
    exact mul_pos h1 (cConst_pos (l + 1) m h1)

section count

variable {V : Type*}

/-- The tuples `(u_{i,j})` in `(B ^ m) ^ l` all of whose transversals lie in `E`. -/
noncomputable def copies {l : ℕ} (m : ℕ) (B : Finset V) (E : Finset (Fin l → V)) :
    Finset (Fin l → Fin m → V) :=
  (Fintype.piFinset fun _ => Fintype.piFinset fun _ => B).filter fun u =>
    ∀ idx : Fin l → Fin m, (fun i => u i (idx i)) ∈ E

theorem mem_copies {l m : ℕ} {B : Finset V} {E : Finset (Fin l → V)} {u : Fin l → Fin m → V} :
    u ∈ copies m B E ↔ (∀ i j, u i j ∈ B) ∧ ∀ idx : Fin l → Fin m, (fun i => u i (idx i)) ∈ E := by
  simp [copies, Fintype.mem_piFinset]

theorem card_fun_const (m : ℕ) (B : Finset V) :
    (Fintype.piFinset fun _ : Fin m => B).card = B.card ^ m := by
  simp

/-- **Lemma 4.1, counting part.** -/
theorem lemma_4_1_count {m : ℕ} (hm : 1 ≤ m) (B : Finset V) : ∀ {l : ℕ}, 1 ≤ l →
    ∀ {β : ℝ}, 0 < β → β ≤ 1 → ∀ E : Finset (Fin l → V), (∀ x ∈ E, ∀ i, x i ∈ B) →
      β * (B.card : ℝ) ^ l ≤ E.card →
      cConst l m β * (B.card : ℝ) ^ (l * m) ≤ (copies m B E).card := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base =>
    intro β hβ _ E hE hc
    have hinj : Function.Injective fun x : Fin 1 → V => x 0 := fun x y h => by
      funext i; rw [Subsingleton.elim i 0]; exact h
    have hsub : (Fintype.piFinset fun _ : Fin 1 => Fintype.piFinset fun _ : Fin m =>
        E.image fun x => x 0) ⊆ copies m B E := by
      intro u hu
      simp only [Fintype.mem_piFinset] at hu
      refine mem_copies.2 ⟨fun i j => ?_, fun idx => ?_⟩
      · obtain ⟨x, hx, h⟩ := mem_image.1 (hu i j)
        rw [← h]; exact hE x hx 0
      · obtain ⟨x, hx, h⟩ := mem_image.1 (hu 0 (idx 0))
        convert hx
        rename_i i
        rw [Subsingleton.elim i 0]
        exact h.symm
    have h1 := card_le_card hsub
    rw [card_fun_const, card_fun_const, pow_one, card_image_of_injective _ hinj] at h1
    have h2 : ((E.card : ℝ)) ^ m ≤ (copies m B E).card := by exact_mod_cast h1
    refine le_trans ?_ h2
    simp only [cConst, one_mul, pow_one] at hc ⊢
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hc m
  | succ n hn ih =>
    intro β hβ hβ1 E hE hc
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    set b : ℝ := (B.card : ℝ) with hb
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · have : b = 0 := by rw [hb, hBe]; simp
      rw [this, zero_pow (by positivity), mul_zero]
      positivity
    have hbpos : 0 < b := by rw [hb]; exact_mod_cast hBne.card_pos
    let Bn := Fintype.piFinset fun _ : Fin (n + 1) => B
    let Bm := Fintype.piFinset fun _ : Fin m => B
    let d : (Fin (n + 1) → V) → ℕ := fun y => (B.filter fun a => (Fin.cons a y : Fin (n + 2) → V) ∈ E).card
    let Eb : (Fin m → V) → Finset (Fin (n + 1) → V) := fun a =>
      Bn.filter fun y => ∀ j, (Fin.cons (a j) y : Fin (n + 2) → V) ∈ E
    have hBn : (Bn.card : ℝ) = b ^ (n + 1) := by
      rw [hb]; exact_mod_cast card_fun_const (n + 1) B
    have hBm : (Bm.card : ℝ) = b ^ m := by rw [hb]; exact_mod_cast card_fun_const m B
    have hd : E.card = ∑ y ∈ Bn, d y := by
      rw [card_eq_sum_card_fiberwise (f := fun x : Fin (n + 2) → V => Fin.tail x) (t := Bn)]
      · refine sum_congr rfl fun y _ => ?_
        refine card_bij' (fun x _ => x 0) (fun a _ => Fin.cons a y) ?_ ?_ ?_ ?_
        · intro x hx
          obtain ⟨h1, rfl⟩ := mem_filter.1 hx
          exact mem_filter.2 ⟨hE x h1 0, by rwa [Fin.cons_self_tail]⟩
        · intro a ha
          exact mem_filter.2 ⟨(mem_filter.1 ha).2, Fin.tail_cons _ _⟩
        · intro x hx
          obtain ⟨h1, rfl⟩ := mem_filter.1 hx
          exact Fin.cons_self_tail x
        · intro a _; rfl
      · intro x hx
        exact mem_coe.2 (Fintype.mem_piFinset.2 fun i => hE x hx i.succ)
    have hdouble : ∑ a ∈ Bm, (Eb a).card = ∑ y ∈ Bn, d y ^ m := by
      simp only [Eb, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← card_filter, ← card_fun_const m]
      congr 1
      ext a
      simp only [Bm, mem_filter, Fintype.mem_piFinset]
      exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩
    have hjensen : β ^ m * b ^ (n + 1 + m) ≤ ∑ a ∈ Bm, ((Eb a).card : ℝ) := by
      have h1 := pow_sum_div_card_le_sum_pow (s := Bn) (f := fun y => (d y : ℝ))
        (fun _ _ => by positivity) (m - 1)
      rw [Nat.sub_add_cancel hm, hBn] at h1
      have h2 : ∑ y ∈ Bn, (d y : ℝ) = E.card := by rw [hd]; push_cast; rfl
      have h3 : ∑ a ∈ Bm, ((Eb a).card : ℝ) = ∑ y ∈ Bn, (d y : ℝ) ^ m := by exact_mod_cast hdouble
      rw [h3]
      refine le_trans ?_ h1
      rw [h2, le_div_iff₀ (by positivity)]
      calc β ^ m * b ^ (n + 1 + m) * (b ^ (n + 1)) ^ (m - 1) = (β * b ^ (n + 1 + 1)) ^ m := by
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            rw [Nat.add_sub_cancel]
            ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hc m
    set β' := β ^ m / 2 with hβ'
    have hβ'0 : 0 < β' := by positivity
    have hβ'1 : β' ≤ 1 := by
      have := pow_le_one₀ (n := m) hβ.le hβ1
      linarith
    let G := Bm.filter fun a => β' * b ^ (n + 1) ≤ (Eb a).card
    have hEbc : ∀ a, ((Eb a).card : ℝ) ≤ b ^ (n + 1) := fun a => by
      rw [← hBn]; exact_mod_cast card_filter_le _ _
    have hG : β' * b ^ m ≤ G.card := by
      have h1 : ∑ a ∈ Bm, ((Eb a).card : ℝ) ≤ G.card * b ^ (n + 1) + b ^ m * (β' * b ^ (n + 1)) := by
        rw [← sum_filter_add_sum_filter_not Bm fun a => β' * b ^ (n + 1) ≤ (Eb a).card]
        refine add_le_add ?_ ?_
        · rw [← nsmul_eq_mul]
          exact sum_le_card_nsmul _ _ _ fun a _ => hEbc a
        · refine (sum_le_card_nsmul _ _ (β' * b ^ (n + 1)) fun a ha =>
            (not_le.1 (mem_filter.1 ha).2).le).trans ?_
          rw [nsmul_eq_mul, ← hBm]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_filter_le _ _)) (by positivity)
      have h2 : 0 < b ^ (n + 1) := by positivity
      refine le_of_mul_le_mul_right ?_ h2
      have h3 : β ^ m = 2 * β' := by rw [hβ']; ring
      rw [h3, pow_add] at hjensen
      linarith
    have hcop : ∀ a ∈ Bm, (copies m B (Eb a)).card ≤ ((copies m B E).filter fun u => u 0 = a).card := by
      intro a ha
      refine card_le_card_of_injOn (fun u' => Fin.cons a u') ?_ ?_
      · intro u' hu'
        obtain ⟨h1, h2⟩ := mem_copies.1 hu'
        refine mem_coe.2 (mem_filter.2 ⟨mem_copies.2 ⟨fun i => ?_, fun idx => ?_⟩, rfl⟩)
        · refine Fin.cases ?_ (fun i => ?_) i
          · exact Fintype.mem_piFinset.1 ha
          · exact h1 i
        · have h3 := (mem_filter.1 (h2 fun i => idx i.succ)).2 (idx 0)
          convert h3 using 1
          funext i
          refine Fin.cases ?_ (fun i => ?_) i <;> rfl
      · intro u' _ v' _ h
        exact (Fin.cons_right_injective (α := fun _ => Fin m → V) a) h
    have hfinal : ∑ a ∈ G, ((copies m B (Eb a)).card : ℝ) ≤ (copies m B E).card := by
      have h1 := card_eq_sum_card_fiberwise (s := copies m B E) (t := Bm) (f := fun u => u 0)
        fun u hu => mem_coe.2 (Fintype.mem_piFinset.2 ((mem_copies.1 hu).1 0))
      have h2 : ∑ a ∈ G, (copies m B (Eb a)).card ≤ (copies m B E).card := by
        rw [h1]
        exact (sum_le_sum_of_subset (filter_subset _ _)).trans (sum_le_sum hcop)
      exact_mod_cast h2
    refine le_trans ?_ hfinal
    have hterm : ∀ a ∈ G, cConst (n + 1) m β' * b ^ ((n + 1) * m) ≤ (copies m B (Eb a)).card :=
      fun a ha => ih hβ'0 hβ'1 (Eb a)
        (fun x hx i => Fintype.mem_piFinset.1 (mem_filter.1 hx).1 i) (mem_filter.1 ha).2
    refine le_trans ?_ (card_nsmul_le_sum _ _ _ hterm)
    rw [nsmul_eq_mul]
    have hcp := cConst_pos (n + 1) m hβ'0
    calc cConst (n + 1 + 1) m β * b ^ ((n + 1 + 1) * m)
        = (β' * b ^ m) * (cConst (n + 1) m β' * b ^ ((n + 1) * m)) := by
          simp only [cConst]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hG (by positivity)

end count

section independent

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- There are at most `(q ^ |κ| - 1) |B| ^ (|κ| - 1)` dependent families in `B ^ κ`. -/
theorem card_dependent_le [Fintype F] {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Finset V) :
    ((Fintype.piFinset fun _ : κ => B).filter fun v => ¬ LinearIndependent F v).card ≤
      (Fintype.card F ^ Fintype.card κ - 1) * B.card ^ (Fintype.card κ - 1) := by
  let bad : (κ → F) → Finset (κ → V) := fun α =>
    (Fintype.piFinset fun _ => B).filter fun v => ∑ t, α t • v t = 0
  have hsub : ((Fintype.piFinset fun _ : κ => B).filter fun v => ¬ LinearIndependent F v) ⊆
      ((univ : Finset (κ → F)).erase 0).biUnion bad := by
    intro v hv
    obtain ⟨h1, h2⟩ := mem_filter.1 hv
    rw [Fintype.not_linearIndependent_iff] at h2
    obtain ⟨g, hg, i, hi⟩ := h2
    exact mem_biUnion.2 ⟨g, mem_erase.2 ⟨fun h => hi (by rw [h]; rfl), mem_univ _⟩,
      mem_filter.2 ⟨h1, hg⟩⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ (B.card ^ (Fintype.card κ - 1))
    fun α hα => ?_).trans_eq ?_)
  · obtain ⟨t₀, ht₀⟩ : ∃ t, α t ≠ 0 := by
      by_contra h
      push Not at h
      exact ne_of_mem_erase hα (funext h)
    have hc : (Fintype.piFinset fun _ : {t // t ≠ t₀} => B).card = B.card ^ (Fintype.card κ - 1) := by
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq]
    rw [← hc]
    refine card_le_card_of_injOn (fun v (t : {t // t ≠ t₀}) => v t) ?_ ?_
    · intro v hv
      exact mem_coe.2 (Fintype.mem_piFinset.2 fun t => Fintype.mem_piFinset.1 (mem_filter.1 hv).1 t)
    · intro v hv w hw hvw
      have hoff : ∀ t, t ≠ t₀ → v t = w t := fun t ht => congrFun hvw ⟨t, ht⟩
      have h1 := (mem_filter.1 hv).2
      have h2 := (mem_filter.1 hw).2
      rw [← add_sum_erase _ _ (mem_univ t₀)] at h1 h2
      have h3 : ∑ t ∈ univ.erase t₀, α t • v t = ∑ t ∈ univ.erase t₀, α t • w t :=
        sum_congr rfl fun t ht => by rw [hoff t (ne_of_mem_erase ht)]
      rw [h3, ← h2, add_left_inj] at h1
      funext t
      by_cases ht : t = t₀
      · rw [ht]; exact smul_right_injective V ht₀ h1
      · exact hoff t ht
  · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun]

/-- **Lemma 4.1, independent copy.** If moreover `|B| > q ^ (l m) / c_{l,m}(β)`, some copy has all
`l m` vectors linearly independent. -/
theorem lemma_4_1_independent [Fintype F] {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) (B : Finset V)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (E : Finset (Fin l → V)) (hE : ∀ x ∈ E, ∀ i, x i ∈ B)
    (hc : β * (B.card : ℝ) ^ l ≤ E.card)
    (hB : (Fintype.card F : ℝ) ^ (l * m) / cConst l m β < B.card) :
    ∃ u ∈ copies m B E, LinearIndependent F fun p : Fin l × Fin m => u p.1 p.2 := by
  by_contra hcon
  push Not at hcon
  have h1 := lemma_4_1_count hm B hl hβ hβ1 E hE hc
  have hcp := cConst_pos l m hβ
  have h2 : (copies m B E).card ≤
      (Fintype.card F ^ Fintype.card (Fin l × Fin m) - 1) *
        B.card ^ (Fintype.card (Fin l × Fin m) - 1) := by
    refine le_trans ?_ (card_dependent_le (F := F) (κ := Fin l × Fin m) B)
    refine card_le_card_of_injOn (fun u p => u p.1 p.2) ?_ ?_
    · intro u hu
      exact mem_coe.2 (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun p => (mem_copies.1 hu).1 _ _,
        hcon u hu⟩)
    · intro u _ v _ h
      funext i j
      exact congrFun h (i, j)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h2
  have hb : (0 : ℝ) < B.card := lt_of_le_of_lt (by positivity) hB
  have h3 : ((copies m B E).card : ℝ) ≤
      (Fintype.card F : ℝ) ^ (l * m) * (B.card : ℝ) ^ (l * m - 1) := by
    refine (Nat.cast_le.2 h2).trans ?_
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Nat.sub_le _ _
  rw [div_lt_iff₀ hcp] at hB
  have hlm : l * m = (l * m - 1) + 1 := by
    have := Nat.mul_pos hl hm
    omega
  have h4 : (Fintype.card F : ℝ) ^ (l * m) * (B.card : ℝ) ^ (l * m - 1) <
      cConst l m β * (B.card : ℝ) ^ (l * m) := by
    conv_rhs => rw [hlm, pow_succ]
    have := mul_lt_mul_of_pos_right hB (pow_pos hb (l * m - 1))
    linarith
  linarith

end independent

end FredericksonYepremyanOddAffine
