import Conjectures.ErdosPurdyIsoscelesTriangles.Weights
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.EquivFin

/-!
# Recovering the orthogonal planes

If almost every spherical index has nonneighbour weight close to `a / p`, then almost all the
spherical weight is divided equally among `p` pairwise orthogonal planes.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*}

lemma sum_finrank_le_aux (P : ι → Submodule ℝ E) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i ⟂ P j) :
    ∑ i ∈ s, Module.finrank ℝ (P i) = Module.finrank ℝ (s.sup P : Submodule ℝ E) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sup_empty, finrank_bot]
  | insert a s ha ih =>
    rw [sum_insert ha, sup_insert, ih fun i hi j hj =>
      h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)]
    have hort : P a ⟂ s.sup P := by
      have : s.sup P ≤ (P a)ᗮ := Finset.sup_le fun i hi =>
        (h i (mem_insert_of_mem hi) a (mem_insert_self _ _) (by rintro rfl; exact ha hi))
      exact (Submodule.isOrtho_iff_le.2 this).symm
    have := Submodule.finrank_sup_add_finrank_inf_eq (P a) (s.sup P)
    rw [hort.disjoint.eq_bot, finrank_bot] at this
    omega

lemma sum_finrank_le (P : ι → Submodule ℝ E) (s : Finset ι) (D : Submodule ℝ E)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i ⟂ P j) (hD : ∀ i ∈ s, P i ≤ D) :
    ∑ i ∈ s, Module.finrank ℝ (P i) ≤ Module.finrank ℝ D := by
  rw [sum_finrank_le_aux P s h]
  exact Submodule.finrank_mono (Finset.sup_le hD)

/-- `p` pairwise orthogonal planes. -/
structure IsFrame {p : ℕ} (P : Fin p → Submodule ℝ E) : Prop where
  two : ∀ l, Module.finrank ℝ (P l) = 2
  ortho : ∀ l m, l ≠ m → P l ⟂ P m

lemma IsFrame.le_of_ortho {p : ℕ} {P : Fin p → Submodule ℝ E} (hP : IsFrame P)
    {D U : Submodule ℝ E} (hD : ∀ l, P l ≤ D) (hfin : Module.finrank ℝ D ≤ 2 * p)
    (hU : U ≤ D) (l : Fin p) (h : ∀ m, m ≠ l → U ⟂ P m) : U ≤ P l := by
  have h1 := sum_finrank_le (Function.update P l (P l ⊔ U)) univ D (by
    intro i _ j _ hij
    by_cases hi : i = l
    · subst hi
      rw [Function.update_self, Function.update_of_ne hij.symm, Submodule.isOrtho_sup_left]
      exact ⟨hP.ortho _ _ hij, h j hij.symm⟩
    · by_cases hj : j = l
      · subst hj
        rw [Function.update_self, Function.update_of_ne hij, Submodule.isOrtho_sup_right]
        exact ⟨hP.ortho _ _ hij, (h i hij).symm⟩
      · rw [Function.update_of_ne hi, Function.update_of_ne hj]
        exact hP.ortho _ _ hij) (by
    intro i _
    by_cases hi : i = l
    · subst hi
      rw [Function.update_self]
      exact sup_le (hD _) hU
    · rw [Function.update_of_ne hi]; exact hD i)
  rw [← add_sum_erase _ _ (mem_univ l), Function.update_self] at h1
  have h2 : ∑ i ∈ univ.erase l, Module.finrank ℝ (Function.update P l (P l ⊔ U) i) =
      (p - 1) * 2 := by
    rw [sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (ne_of_mem_erase hi), hP.two i], sum_const, card_erase_of_mem
      (mem_univ l), card_univ, Fintype.card_fin, smul_eq_mul]
  have hp : 0 < p := l.pos
  have h3 : P l = P l ⊔ U :=
    Submodule.eq_of_le_of_finrank_le le_sup_left (by rw [hP.two l]; omega)
  rw [h3]; exact le_sup_right

lemma IsFrame.eq_bot_of_ortho {p : ℕ} (hp : 0 < p) {P : Fin p → Submodule ℝ E} (hP : IsFrame P)
    {D U : Submodule ℝ E} (hD : ∀ l, P l ≤ D) (hfin : Module.finrank ℝ D ≤ 2 * p)
    (hU : U ≤ D) (h : ∀ m, U ⟂ P m) : U = ⊥ := by
  have h1 := hP.le_of_ortho hD hfin hU ⟨0, hp⟩ fun m _ => h m
  have h2 := (h ⟨0, hp⟩).disjoint
  exact disjoint_self.1 (h2.mono_right h1)

/-- Pairwise orthogonal directions of dimension at least two in a space of dimension `≤ 2p`. -/
lemma card_clique_le {U : ι → Submodule ℝ E} {D : Submodule ℝ E} {p : ℕ}
    (hfin : Module.finrank ℝ D ≤ 2 * p + 1) {K : Finset ι}
    (h2 : ∀ i ∈ K, 2 ≤ Module.finrank ℝ (U i)) (hD : ∀ i ∈ K, U i ≤ D)
    (hcl : IsCl (fun i j => U i ⟂ U j) K) : #K ≤ p := by
  have h1 := sum_finrank_le U K D hcl hD
  have : #K * 2 ≤ ∑ i ∈ K, Module.finrank ℝ (U i) := by
    rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum h2
  omega

lemma sum_biUnion_le_sum_sum [DecidableEq ι] {κ : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (s : Finset κ)
    (t : κ → Finset ι) : ∑ i ∈ s.biUnion t, w i ≤ ∑ k ∈ s, ∑ i ∈ t k, w i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := w)
    have : 0 ≤ ∑ i ∈ t a ∩ s.biUnion t, w i := sum_nonneg fun _ _ => hw _
    linarith

theorem exists_planes [DecidableEq ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {p : ℕ} (hp : 0 < p)
    {U : ι → Submodule ℝ E} {D : Submodule ℝ E} (hfin : Module.finrank ℝ D ≤ 2 * p)
    {A G : Finset ι} (hGA : G ⊆ A) (h2 : ∀ i ∈ A, 2 ≤ Module.finrank ℝ (U i)) {κ : ℝ}
    (hκ : 0 ≤ κ) (hGD : ∀ i ∈ G, U i ≤ D)
    (hGq : ∀ i ∈ G, nonw w (fun i j => U i ⟂ U j) A i ≤ (∑ i ∈ A, w i) / p + κ)
    (hAG : ∑ i ∈ A \ G, w i ≤ κ) (hsmall : (p + 1) * κ < (∑ i ∈ A, w i) / p) :
    ∃ P : Fin p → Submodule ℝ E, IsFrame P ∧ (∀ l, P l ≤ D) ∧
      ∀ l, (∑ i ∈ A, w i) / p - 4 * p * κ ≤ ∑ i ∈ A with U i = P l, w i := by
  set adj : ι → ι → Prop := fun i j => U i ⟂ U j with hadj
  set a := ∑ i ∈ A, w i with ha
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hne : ∀ i ∈ A, U i ≠ ⊥ := fun i hi h => by
    have := h2 i hi
    rw [h, finrank_bot] at this; omega
  have hsplit : ∑ i ∈ A \ G, w i + ∑ i ∈ G, w i = a := sum_sdiff hGA
  have hap : (p : ℝ) * (a / p) = a := by field_simp
  -- a largest clique
  obtain ⟨K, hK, hmax⟩ := exists_max_image {K ∈ G.powerset | IsCl adj K} card
    ⟨∅, mem_filter.2 ⟨by simp, by simp [IsCl]⟩⟩
  rw [mem_filter, mem_powerset] at hK
  obtain ⟨hKG, hcl⟩ := hK
  have hKp : #K ≤ p := card_clique_le (D := D) (by omega) (fun i hi => h2 i (hGA (hKG hi)))
    (fun i hi => hGD i (hKG hi)) hcl
  have hKeq : #K = p := by
    by_contra hKne
    have hlt : #K + 1 ≤ p := by omega
    have hcover : ∀ i ∈ G, ∃ k ∈ K, ¬ adj k i := by
      intro i hi
      by_contra hall
      push Not at hall
      have hiK : i ∉ K := fun h =>
        hne i (hGA hi) (Submodule.isOrtho_self.1 (hall i h))
      have := hmax (insert i K) (by
        rw [mem_filter, mem_powerset]
        refine ⟨insert_subset hi hKG, ?_⟩
        intro x hx y hy hxy
        rcases mem_insert.1 hx with hx' | hx' <;> rcases mem_insert.1 hy with hy' | hy'
        · exact absurd (hx'.trans hy'.symm) hxy
        · rw [hx']; exact (hall y hy').symm
        · rw [hy']; exact hall x hx'
        · exact hcl x hx' y hy' hxy)
      rw [card_insert_of_notMem hiK] at this
      omega
    have h3 : ∑ i ∈ G, w i ≤ ∑ k ∈ K, nonw w adj A k := by
      calc ∑ i ∈ G, w i ≤ ∑ i ∈ K.biUnion fun k => {j ∈ A | ¬ adj k j}, w i := by
            refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => hw _
            obtain ⟨k, hk, hki⟩ := hcover i hi
            exact mem_biUnion.2 ⟨k, hk, mem_filter.2 ⟨hGA hi, hki⟩⟩
        _ ≤ _ := sum_biUnion_le_sum_sum hw K fun k => {j ∈ A | ¬ adj k j}
    have h4 : ∑ k ∈ K, nonw w adj A k ≤ #K * (a / p + κ) := by
      rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun k hk => hGq k (hKG hk)
    have h5 : (#K : ℝ) + 1 ≤ p := by exact_mod_cast hlt
    have h6 : 0 ≤ a / p + κ := by
      have : 0 ≤ a := sum_nonneg fun i _ => hw i
      positivity
    nlinarith
  let e : Fin p ≃ K := (finCongr hKeq.symm).trans K.equivFin.symm
  have heA : ∀ l, (e l : ι) ∈ A := fun l => hGA (hKG (e l).2)
  have hort : ∀ l m, l ≠ m → U (e l) ⟂ U (e m) := fun l m hlm =>
    hcl _ (e l).2 _ (e m).2 fun h => hlm (e.injective (Subtype.ext h))
  have hle : ∀ l, U (e l) ≤ D := fun l => hGD _ (hKG (e l).2)
  have h2' : ∀ l, Module.finrank ℝ (U (e l)) = 2 := by
    intro l
    have h1 := sum_finrank_le (fun l => U (e l)) univ D (fun i _ j _ => hort i j)
      (fun i _ => hle i)
    rw [← add_sum_erase _ _ (mem_univ l)] at h1
    have h3 : (p - 1) * 2 ≤ ∑ i ∈ univ.erase l, Module.finrank ℝ (U (e i)) := by
      have : #(univ.erase l) = p - 1 := by
        rw [card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin]
      rw [← this, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun i _ => h2 _ (heA i)
    have := h2 _ (heA l)
    omega
  have hF : IsFrame (fun l => U (e l)) := ⟨h2', hort⟩
  refine ⟨fun l => U (e l), hF, hle, ?_⟩
  -- failures
  set C : Finset ι := {i ∈ A | ∃ l, U i = U (e l)} with hC
  have hfail : ∀ i ∈ G, (1 + if i ∈ C then 0 else 1 : ℝ) ≤
      ∑ l : Fin p, if ¬ adj (e l) i then 1 else 0 := by
    intro i hi
    rw [show (∑ l : Fin p, if ¬ adj (e l) i then (1 : ℝ) else 0) =
      #({l | ¬ adj (e l) i} : Finset (Fin p)) by rw [Finset.card_filter]; push_cast; rfl]
    have hUi := hne i (hGA hi)
    have h1 : ({l | ¬ adj (e l) i} : Finset (Fin p)).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hemp
      exact hUi (hF.eq_bot_of_ortho hp hle hfin (hGD i hi) fun m =>
        (not_not.1 (hemp (mem_univ m))).symm)
    split_ifs with hiC
    · have : 1 ≤ #({l | ¬ adj (e l) i} : Finset (Fin p)) := h1.card_pos
      rw [add_zero]; exact_mod_cast this
    · have : 2 ≤ #({l | ¬ adj (e l) i} : Finset (Fin p)) := by
        by_contra hlt
        have h3 : #({l | ¬ adj (e l) i} : Finset (Fin p)) = 1 := by
          have := h1.card_pos; omega
        obtain ⟨l, hl⟩ := card_eq_one.1 h3
        apply hiC
        have h4 : U i ≤ U (e l) := hF.le_of_ortho hle hfin (hGD i hi) l fun m hm => by
          by_contra hno
          have : m ∈ ({l | ¬ adj (e l) i} : Finset (Fin p)) :=
            mem_filter.2 ⟨mem_univ _, fun h => hno h.symm⟩
          rw [hl, mem_singleton] at this
          exact hm this
        exact mem_filter.2 ⟨hGA hi, l, Submodule.eq_of_le_of_finrank_le h4
          (by rw [h2' l]; exact h2 i (hGA hi))⟩
      have h5 : (2 : ℝ) ≤ #({l | ¬ adj (e l) i} : Finset (Fin p)) := by exact_mod_cast this
      linarith
  have hsum : ∑ l : Fin p, nonw w adj A (e l) =
      ∑ i ∈ A, w i * ∑ l : Fin p, if ¬ adj (e l) i then 1 else 0 := by
    simp_rw [nonw, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by split_ifs <;> simp
  have h7 : ∑ l : Fin p, nonw w adj A (e l) ≤ p * (a / p + κ) := by
    calc _ ≤ ∑ _l : Fin p, (a / p + κ) := sum_le_sum fun l _ => hGq _ (hKG (e l).2)
      _ = _ := by simp [mul_add]
  have h8 : ∑ i ∈ G, w i + ∑ i ∈ G \ C, w i ≤ ∑ l : Fin p, nonw w adj A (e l) := by
    rw [hsum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hGA fun i _ _ =>
      mul_nonneg (hw i) (sum_nonneg fun _ _ => by split_ifs <;> norm_num))
    have : ∑ i ∈ G \ C, w i = ∑ i ∈ G, w i * (if i ∈ C then 0 else 1) := by
      rw [← filter_notMem_eq_sdiff, sum_filter]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [this, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have := mul_le_mul_of_nonneg_left (hfail i hi) (hw i)
    linarith
  -- class weights
  have hup : ∀ l, ∑ i ∈ A with U i = U (e l), w i ≤ a / p + κ := by
    intro l
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hw _) (hGq _ (hKG (e l).2))
    intro i hi
    rw [mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    change ¬ U (e l) ⟂ U i
    rw [hi.2, Submodule.isOrtho_self]
    exact hne _ (heA l)
  have hCsum : ∑ i ∈ C, w i ≤ ∑ l : Fin p, ∑ i ∈ A with U i = U (e l), w i := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hw _)
      (sum_biUnion_le_sum_sum hw univ fun l => {i ∈ A | U i = U (e l)})
    intro i hi
    obtain ⟨hiA, l, hl⟩ := mem_filter.1 hi
    exact mem_biUnion.2 ⟨l, mem_univ _, mem_filter.2 ⟨hiA, hl⟩⟩
  have hGC : ∑ i ∈ G, w i ≤ ∑ i ∈ C, w i + ∑ i ∈ G \ C, w i := by
    have h1 := sum_inter_add_sum_sdiff G C w
    have h2 : ∑ i ∈ G ∩ C, w i ≤ ∑ i ∈ C, w i :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => hw _
    linarith
  intro l
  rw [← add_sum_erase _ _ (mem_univ l)] at hCsum
  have h9 : ∑ m ∈ univ.erase l, ∑ i ∈ A with U i = U (e m), w i ≤ (p - 1) * (a / p + κ) := by
    calc _ ≤ ∑ _m ∈ univ.erase l, (a / p + κ) := sum_le_sum fun m _ => hup m
      _ = _ := by
        rw [sum_const, card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub hp, Nat.cast_one]
  nlinarith

end ErdosPurdyIsoscelesTriangles
