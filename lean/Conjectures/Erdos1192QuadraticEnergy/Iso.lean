import Conjectures.Erdos1192QuadraticEnergy.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Counting tuples spanning totally isotropic subspaces

For a nondegenerate symmetric bilinear form on a `2n`-dimensional space over a finite field of
odd characteristic, we bound the number of `d`-tuples of vectors with all pairwise products
zero.
-/

namespace Erdos1192QuadraticEnergy

open Finset Module

section Iso

variable {F : Type*} [Field F] [Fintype F]
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V]
variable (β : LinearMap.BilinForm F V)

omit [FiniteDimensional F V] in
lemma card_filter_mem (S : Submodule F V) [DecidablePred (· ∈ S)] :
    #(univ.filter (· ∈ S)) = Fintype.card F ^ finrank F S := by
  rw [← Fintype.card_subtype]
  exact Module.card_eq_pow_finrank

omit [Fintype F] [Fintype V] in
lemma finrank_le_of_iso (hnd : β.Nondegenerate) {n : ℕ} (hV : finrank F V = 2 * n)
    (S : Submodule F V) (hS : ∀ s ∈ S, ∀ t ∈ S, β s t = 0) : finrank F S ≤ n := by
  have hle : S ≤ β.orthogonal S := fun t ht =>
    (LinearMap.BilinForm.mem_orthogonal_iff).2 fun s hs => hS s hs t ht
  have h1 := Submodule.finrank_mono hle
  rw [LinearMap.BilinForm.finrank_orthogonal hnd, hV] at h1
  omega

omit [Fintype F] in
lemma card_sq_roots_le [Fintype F] [DecidableEq F] (a b : F) (ha : a ≠ 0) :
    #(univ.filter fun t : F => t * t * a + b = 0) ≤ 2 := by
  by_cases hne : (univ.filter fun t : F => t * t * a + b = 0).Nonempty
  · obtain ⟨t0, ht0⟩ := hne
    simp only [mem_filter, mem_univ, true_and] at ht0
    have hsub : (univ.filter fun t : F => t * t * a + b = 0) ⊆ {t0, -t0} := by
      intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      simp only [mem_insert, mem_singleton]
      have : (t - t0) * (t + t0) * a = 0 := by linear_combination ht - ht0
      rcases mul_eq_zero.1 this with h | h
      · rcases mul_eq_zero.1 h with h | h
        · left; linear_combination h
        · right; linear_combination h
      · exact absurd h ha
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
  · rw [not_nonempty_iff_eq_empty.1 hne]
    simp

omit [FiniteDimensional F V] [Fintype F] [Fintype V] in
lemma bil_expand (x y : V) (c : F) : β (x + c • y) (x + c • y) =
    β x x + c * β x y + c * β y x + c * c * β y y := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

open scoped Classical in
/-- **Zeros of the quadratic form on an orthogonal complement.** If `S` has dimension `a < n`,
at most `2 q^(2n-a-1)` isotropic vectors are orthogonal to `S`. -/
lemma card_iso_orth_le (hsymm : ∀ x y, β x y = β y x) (hnd : β.Nondegenerate)
    (h2 : (2 : F) ≠ 0) {n : ℕ} (hV : finrank F V = 2 * n) (S : Submodule F V)
    (ha : finrank F S < n) :
    #(univ.filter fun v => v ∈ β.orthogonal S ∧ β v v = 0) ≤
      2 * Fintype.card F ^ (2 * n - finrank F S - 1) := by
  classical
  set O := β.orthogonal S with hOdef
  have hO : finrank F O = 2 * n - finrank F S := by
    rw [hOdef, LinearMap.BilinForm.finrank_orthogonal hnd, hV]
  obtain ⟨u, huO, hu⟩ : ∃ u ∈ O, β u u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hiso : ∀ s ∈ O, ∀ t ∈ O, β s t = 0 := by
      intro s hs t ht
      have h := hcon (s + t) (O.add_mem hs ht)
      simp only [map_add, LinearMap.add_apply, hcon s hs, hcon t ht, hsymm t s] at h
      have : (2 : F) * β s t = 0 := by linear_combination h
      exact (mul_eq_zero.1 this).resolve_left h2
    have := finrank_le_of_iso β hnd hV O hiso
    omega
  let c : V → F := fun v => β v u / β u u
  let π : V → V := fun v => v - c v • u
  have hπu : ∀ v, β (π v) u = 0 := by
    intro v
    simp only [π, c, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hπO : ∀ v ∈ O, π v ∈ O := fun v hv => O.sub_mem hv (O.smul_mem _ huO)
  set R := univ.filter fun w => w ∈ O ∧ β w u = 0 with hRdef
  have hR : #R * Fintype.card F = Fintype.card F ^ (2 * n - finrank F S) := by
    rw [← hO, ← card_filter_mem O, ← card_univ, ← card_product]
    symm
    refine card_nbij' (fun v => (π v, c v)) (fun wt => wt.1 + wt.2 • u) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
      simp only [coe_product, coe_filter, coe_univ, Set.mem_prod, Set.mem_ofPred_eq, mem_univ,
        true_and, Set.mem_univ, and_true, hRdef]
      exact ⟨hπO v hv, hπu v⟩
    · rintro ⟨w, t⟩ hwt
      simp only [coe_product, coe_filter, coe_univ, Set.mem_prod, Set.mem_ofPred_eq, mem_univ,
        true_and, Set.mem_univ, and_true, hRdef] at hwt
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact O.add_mem hwt.1 (O.smul_mem _ huO)
    · intro v _
      simp [π]
    · rintro ⟨w, t⟩ hwt
      simp only [coe_product, coe_filter, coe_univ, Set.mem_prod, Set.mem_ofPred_eq, mem_univ,
        true_and, Set.mem_univ, and_true, hRdef] at hwt
      have hct : c (w + t • u) = t := by
        simp only [c, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hwt.2]
        field_simp
        ring
      simp only [π, hct, Prod.mk.injEq, and_true]
      simp
  have hRcard : #R = Fintype.card F ^ (2 * n - finrank F S - 1) := by
    have hq : 0 < Fintype.card F := Fintype.card_pos
    have he : 2 * n - finrank F S = (2 * n - finrank F S - 1) + 1 := by omega
    rw [he, pow_succ] at hR
    exact Nat.eq_of_mul_eq_mul_right hq hR
  set Z := univ.filter fun v => v ∈ O ∧ β v v = 0
  have hfib : ∀ w ∈ Z.image π, #{v ∈ Z | π v = w} ≤ 2 := by
    intro w _
    refine (card_le_card_of_injOn c (t := univ.filter fun t : F => t * t * β u u + β w w = 0)
      ?_ ?_).trans (card_sq_roots_le _ _ hu)
    · intro v hv
      simp only [Z, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
      obtain ⟨⟨_, hvv⟩, hvw⟩ := hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      have hwu : β w u = 0 := hvw ▸ hπu v
      have hv' : v = w + c v • u := by rw [← hvw]; simp [π]
      have := bil_expand β w u (c v)
      rw [← hv', hvv, hwu, hsymm u w, hwu] at this
      linear_combination -this
    · intro v hv v' hv' hcv
      simp only [Z, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv hv'
      have e1 : v = π v + c v • u := by simp [π]
      have e2 : v' = π v' + c v' • u := by simp [π]
      rw [e1, e2, hv.2, hv'.2, hcv]
  have hsub : Z.image π ⊆ R := by
    intro w hw
    simp only [Z, mem_image, mem_filter, mem_univ, true_and] at hw
    obtain ⟨v, ⟨hvO, _⟩, rfl⟩ := hw
    simp only [hRdef, mem_filter, mem_univ, true_and]
    exact ⟨hπO v hvO, hπu v⟩
  calc #Z ≤ 2 * #(Z.image π) := card_le_mul_card_image Z 2 hfib
    _ ≤ 2 * #R := Nat.mul_le_mul_left _ (card_le_card hsub)
    _ = _ := by rw [hRcard]

end Iso

section Tuples

variable {F : Type*} [Field F] [Fintype F]
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V]
variable (β : LinearMap.BilinForm F V)

open scoped Classical in
/-- `d`-tuples with all pairwise products zero whose span has dimension `j`. -/
noncomputable def Wset (d j : ℕ) : Finset (Fin d → V) :=
  univ.filter fun w => (∀ a b, β (w a) (w b) = 0) ∧
    finrank F (Submodule.span F (Set.range w)) = j

/-- `Texp j = j(3j+1)/2`. -/
def Texp : ℕ → ℕ
  | 0 => 0
  | j + 1 => Texp j + 3 * j + 2

omit [Fintype F] [FiniteDimensional F V] [Fintype V] in
lemma iso_span {d : ℕ} {w : Fin d → V} (hw : ∀ a b, β (w a) (w b) = 0) :
    ∀ s ∈ Submodule.span F (Set.range w), ∀ t ∈ Submodule.span F (Set.range w), β s t = 0 := by
  have h1 : ∀ a, ∀ t ∈ Submodule.span F (Set.range w), β (w a) t = 0 := by
    intro a t ht
    have : Submodule.span F (Set.range w) ≤ LinearMap.ker (β (w a)) := by
      rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      exact hw a b
    exact this ht
  intro s hs t ht
  have : Submodule.span F (Set.range w) ≤ LinearMap.ker (β.flip t) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    exact h1 a t ht
  simpa using this hs

omit [Fintype F] [FiniteDimensional F V] [Fintype V] in
lemma mem_orth_span {d : ℕ} {w : Fin d → V} {v : V} (hv : ∀ a, β (w a) v = 0) :
    v ∈ β.orthogonal (Submodule.span F (Set.range w)) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro s hs
  have : Submodule.span F (Set.range w) ≤ LinearMap.ker (β.flip v) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    exact hv a
  simpa using this hs

omit [Fintype F] [Fintype V] in
lemma finrank_span_insert {s : Set V} {v : V} (hv : v ∉ Submodule.span F s) :
    finrank F (Submodule.span F (insert v s)) = finrank F (Submodule.span F s) + 1 := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ Submodule.zero_mem _)
  rw [Submodule.span_insert]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ v) (Submodule.span F s)
  have hdisj : Disjoint (Submodule.span F s) (F ∙ v) :=
    (Submodule.disjoint_span_singleton' hv0).2 hv
  rw [inf_comm, disjoint_iff.1 hdisj, finrank_bot, add_zero, finrank_span_singleton hv0] at h
  omega

omit [Fintype F] [FiniteDimensional F V] in
lemma Wset_eq_empty_of_gt {d j : ℕ} (hj : d < j) : Wset β d j = ∅ := by
  classical
  rw [eq_empty_iff_forall_notMem]
  intro w hw
  simp only [Wset, mem_filter, mem_univ, true_and] at hw
  have : finrank F (Submodule.span F (Set.range w)) ≤ Fintype.card (Fin d) :=
    finrank_range_le_card w
  rw [Fintype.card_fin] at this
  omega

omit [Fintype F] in
lemma Wset_eq_empty_of_gt' (hnd : β.Nondegenerate) {n : ℕ} (hV : finrank F V = 2 * n)
    {d j : ℕ} (hj : n < j) : Wset β d j = ∅ := by
  classical
  rw [eq_empty_iff_forall_notMem]
  intro w hw
  simp only [Wset, mem_filter, mem_univ, true_and] at hw
  have := finrank_le_of_iso β hnd hV _ (iso_span β hw.1)
  omega

omit [Fintype F] in
lemma card_Wset_zero_le (d : ℕ) : #(Wset β d 0) ≤ 1 := by
  classical
  refine card_le_one.2 fun w hw w' hw' => ?_
  simp only [Wset, mem_filter, mem_univ, true_and, Submodule.finrank_eq_zero] at hw hw'
  funext a
  have h1 : w a ∈ Submodule.span F (Set.range w) := Submodule.subset_span ⟨a, rfl⟩
  have h2 : w' a ∈ Submodule.span F (Set.range w') := Submodule.subset_span ⟨a, rfl⟩
  rw [hw.2, Submodule.mem_bot] at h1
  rw [hw'.2, Submodule.mem_bot] at h2
  rw [h1, h2]

/-- One-step recursion for `Wset`. -/
lemma card_Wset_succ_le (hsymm : ∀ x y, β x y = β y x) (hnd : β.Nondegenerate)
    (h2 : (2 : F) ≠ 0) {n : ℕ} (hV : finrank F V = 2 * n) (d j : ℕ) (hj : j + 1 ≤ n) :
    #(Wset β (d + 1) (j + 1)) ≤ #(Wset β d (j + 1)) * Fintype.card F ^ (j + 1) +
      #(Wset β d j) * (2 * Fintype.card F ^ (2 * n - j - 1)) := by
  classical
  let A := (Wset β d (j + 1)).sigma fun w' =>
    univ.filter fun v => v ∈ Submodule.span F (Set.range w')
  let B := (Wset β d j).sigma fun w' =>
    univ.filter fun v => v ∈ β.orthogonal (Submodule.span F (Set.range w')) ∧ β v v = 0
  have hA : #A = #(Wset β d (j + 1)) * Fintype.card F ^ (j + 1) := by
    simp only [A, card_sigma]
    rw [sum_const_nat (m := Fintype.card F ^ (j + 1))]
    intro w' hw'
    rw [card_filter_mem]
    simp only [Wset, mem_filter, mem_univ, true_and] at hw'
    rw [hw'.2]
  have hB : #B ≤ #(Wset β d j) * (2 * Fintype.card F ^ (2 * n - j - 1)) := by
    simp only [B, card_sigma]
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun w' hw' => ?_
    simp only [Wset, mem_filter, mem_univ, true_and] at hw'
    have := card_iso_orth_le β hsymm hnd h2 hV (Submodule.span F (Set.range w')) (by omega)
    rw [hw'.2] at this
    convert this
  calc #(Wset β (d + 1) (j + 1)) ≤ #(A ∪ B) := by
        refine card_le_card_of_injOn
          (fun w => (⟨Fin.init w, w (Fin.last d)⟩ : Σ _ : Fin d → V, V)) ?_ ?_
        · intro w hw
          simp only [Wset, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw
          obtain ⟨hpair, hrank⟩ := hw
          have hrange : Set.range w = insert (w (Fin.last d)) (Set.range (Fin.init w)) := by
            conv_lhs => rw [← Fin.snoc_init_self w]
            rw [Fin.range_snoc]
          have hpair' : ∀ a b, β (Fin.init w a) (Fin.init w b) = 0 := fun a b => hpair _ _
          simp only [coe_union, Set.mem_union, mem_coe, A, B, mem_sigma, Wset, mem_filter,
            mem_univ, true_and]
          by_cases hv : w (Fin.last d) ∈ Submodule.span F (Set.range (Fin.init w))
          · left
            rw [hrange, Submodule.span_insert_eq_span hv] at hrank
            exact ⟨⟨hpair', hrank⟩, hv⟩
          · right
            rw [hrange, finrank_span_insert hv] at hrank
            refine ⟨⟨hpair', by omega⟩, mem_orth_span β fun a => hpair _ _, hpair _ _⟩
        · intro w _ w' _ h
          simp only [Sigma.mk.injEq, heq_eq_eq] at h
          rw [← Fin.snoc_init_self w, ← Fin.snoc_init_self w', h.1, h.2]
    _ ≤ #A + #B := card_union_le _ _
    _ ≤ _ := by rw [hA]; exact Nat.add_le_add_left hB _

lemma Texp_mono_step {j k d n : ℕ} (hjk : j ≤ k) (hkd : k ≤ d) (hkn : k ≤ n) :
    Texp k + (d + 2 * n) * j ≤ Texp j + (d + 2 * n) * k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_refl _
  | succ k hjk ih =>
    have := ih (by omega) (by omega)
    simp only [Texp]
    nlinarith

lemma card_Wset_le (hsymm : ∀ x y, β x y = β y x) (hnd : β.Nondegenerate)
    (h2 : (2 : F) ≠ 0) {n : ℕ} (hV : finrank F V = 2 * n) : ∀ d j, j ≤ n →
    #(Wset β d j) * Fintype.card F ^ Texp j ≤
      d.choose j * 2 ^ j * Fintype.card F ^ (d * j + 2 * n * j) := by
  intro d
  induction d with
  | zero =>
    intro j hj
    rcases j with _ | j
    · simpa [Texp] using card_Wset_zero_le β 0
    · rw [Wset_eq_empty_of_gt β (by omega)]; simp
  | succ d ih =>
    intro j hj
    rcases j with _ | j
    · simpa [Texp] using card_Wset_zero_le β (d + 1)
    · set X := Fintype.card F with hX
      have hX0 : 0 < X := Fintype.card_pos
      have hrec := card_Wset_succ_le β hsymm hnd h2 hV d j hj
      have t1 := ih (j + 1) hj
      have t2 : #(Wset β d j) * (2 * X ^ (2 * n - j - 1)) * X ^ Texp (j + 1) ≤
          d.choose j * 2 ^ (j + 1) * X ^ ((d + 1) * (j + 1) + 2 * n * (j + 1)) := by
        by_cases hjd : j ≤ d
        · have := ih j (by omega)
          obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + j + 1 := ⟨2 * n - j - 1, by omega⟩
          have hm' : 2 * n - j - 1 = m := by omega
          rw [hm']
          calc #(Wset β d j) * (2 * X ^ m) * X ^ Texp (j + 1) =
                (#(Wset β d j) * X ^ Texp j) * (2 * X ^ (m + 3 * j + 2)) := by
                  simp only [Texp]; ring
            _ ≤ (d.choose j * 2 ^ j * X ^ (d * j + 2 * n * j)) * (2 * X ^ (m + 3 * j + 2)) :=
                Nat.mul_le_mul_right _ this
            _ = d.choose j * 2 ^ (j + 1) * X ^ (d * j + 2 * n * j + (m + 3 * j + 2)) := by ring
            _ ≤ _ := by
                apply Nat.mul_le_mul_left
                apply Nat.pow_le_pow_right hX0
                nlinarith
        · rw [Wset_eq_empty_of_gt β (by omega)]; simp
      calc #(Wset β (d + 1) (j + 1)) * X ^ Texp (j + 1) ≤
            (#(Wset β d (j + 1)) * X ^ (j + 1) +
              #(Wset β d j) * (2 * X ^ (2 * n - j - 1))) * X ^ Texp (j + 1) :=
            Nat.mul_le_mul_right _ hrec
        _ = (#(Wset β d (j + 1)) * X ^ Texp (j + 1)) * X ^ (j + 1) +
              #(Wset β d j) * (2 * X ^ (2 * n - j - 1)) * X ^ Texp (j + 1) := by ring
        _ ≤ (d.choose (j + 1) * 2 ^ (j + 1) * X ^ (d * (j + 1) + 2 * n * (j + 1))) *
              X ^ (j + 1) +
              d.choose j * 2 ^ (j + 1) * X ^ ((d + 1) * (j + 1) + 2 * n * (j + 1)) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ t1) t2
        _ = (d.choose j + d.choose (j + 1)) * 2 ^ (j + 1) *
              X ^ ((d + 1) * (j + 1) + 2 * n * (j + 1)) := by
            rw [show (d + 1) * (j + 1) + 2 * n * (j + 1) =
              d * (j + 1) + 2 * n * (j + 1) + (j + 1) by ring, pow_add]
            ring
        _ = _ := by rw [Nat.choose_succ_succ]

open scoped Classical in
/-- **Isotropic tuple count.** The number of `d`-tuples of vectors with all pairwise products
zero is at most `(d+1) 4^d q^(dk + 2nk - k(3k+1)/2)`, `k = min(d,n)`. -/
theorem card_iso_tuples_le (hsymm : ∀ x y, β x y = β y x) (hnd : β.Nondegenerate)
    (h2 : (2 : F) ≠ 0) {n : ℕ} (hV : finrank F V = 2 * n) (d : ℕ) :
    #(univ.filter fun w : Fin d → V => ∀ a b, β (w a) (w b) = 0) *
        Fintype.card F ^ Texp (min d n) ≤
      (d + 1) * 4 ^ d * Fintype.card F ^ (d * min d n + 2 * n * min d n) := by
  set k := min d n with hk
  set X := Fintype.card F with hX
  have hX0 : 0 < X := Fintype.card_pos
  have hsub : (univ.filter fun w : Fin d → V => ∀ a b, β (w a) (w b) = 0) ⊆
      (range (d + 1)).biUnion fun j => Wset β d j := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    simp only [mem_biUnion, mem_range, Wset, mem_filter, mem_univ, true_and]
    refine ⟨finrank F (Submodule.span F (Set.range w)), ?_, hw, rfl⟩
    have : finrank F (Submodule.span F (Set.range w)) ≤ Fintype.card (Fin d) :=
      finrank_range_le_card w
    rw [Fintype.card_fin] at this
    omega
  have hterm : ∀ j ∈ range (d + 1), #(Wset β d j) * X ^ Texp k ≤
      4 ^ d * X ^ (d * k + 2 * n * k) := by
    intro j hj
    rw [mem_range] at hj
    by_cases hjn : j ≤ n
    · have hjk : j ≤ k := le_min (by omega) hjn
      have h1 := card_Wset_le β hsymm hnd h2 hV d j hjn
      have h3 := Texp_mono_step hjk (min_le_left d n) (min_le_right d n)
      have hpos : 0 < X ^ ((d + 2 * n) * j) := pow_pos hX0 _
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc #(Wset β d j) * X ^ Texp k * X ^ ((d + 2 * n) * j) =
            #(Wset β d j) * X ^ (Texp k + (d + 2 * n) * j) := by rw [pow_add]; ring
        _ ≤ #(Wset β d j) * X ^ (Texp j + (d + 2 * n) * k) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX0 h3)
        _ = (#(Wset β d j) * X ^ Texp j) * X ^ ((d + 2 * n) * k) := by rw [pow_add]; ring
        _ ≤ (d.choose j * 2 ^ j * X ^ (d * j + 2 * n * j)) * X ^ ((d + 2 * n) * k) :=
            Nat.mul_le_mul_right _ h1
        _ = (d.choose j * 2 ^ j) * X ^ (d * k + 2 * n * k) * X ^ ((d + 2 * n) * j) := by
            rw [mul_assoc _ (X ^ _) (X ^ _), mul_assoc _ (X ^ _) (X ^ _), ← pow_add, ← pow_add]
            congr 2
            ring
        _ ≤ 4 ^ d * X ^ (d * k + 2 * n * k) * X ^ ((d + 2 * n) * j) := by
            apply Nat.mul_le_mul_right
            apply Nat.mul_le_mul_right
            calc d.choose j * 2 ^ j ≤ 2 ^ d * 2 ^ d :=
                  Nat.mul_le_mul (Nat.choose_le_two_pow d j) (Nat.pow_le_pow_right (by norm_num)
                    (by omega))
              _ = 4 ^ d := by rw [← mul_pow]; norm_num
    · rw [Wset_eq_empty_of_gt' β hnd hV (by omega)]
      simp
  calc #(univ.filter fun w : Fin d → V => ∀ a b, β (w a) (w b) = 0) * X ^ Texp k ≤
        (∑ j ∈ range (d + 1), #(Wset β d j)) * X ^ Texp k :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ j ∈ range (d + 1), #(Wset β d j) * X ^ Texp k := by rw [sum_mul]
    _ ≤ ∑ j ∈ range (d + 1), 4 ^ d * X ^ (d * k + 2 * n * k) := sum_le_sum hterm
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]; ring

end Tuples

end Erdos1192QuadraticEnergy
