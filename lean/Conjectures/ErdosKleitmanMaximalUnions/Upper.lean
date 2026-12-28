import Conjectures.ErdosKleitmanMaximalUnions.Basic

/-!
# Maximal unions of intersecting families: the upper bounds

The query argument of Lemma 3, the count of increasing families, Lemma 2 and the upper bound
`log₂ M_2(n) ≤ (1/2+o(1)) W_n` of Section 3.
-/

set_option linter.unusedSectionVars false

namespace ErdosKleitmanMaximalUnions

open Finset Filter
open scoped Topology

/-! ## Section 2: a short description of a monotone family -/

section Query

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Points whose value is not yet known: `O` are known ones, `Z` known zeros. -/
def undec (O Z : Finset (Finset α)) : Finset (Finset α) := univ.filter fun X => X ∉ O ∧ X ∉ Z

/-- Strict supersets of `X` inside `T`. -/
def above (T : Finset (Finset α)) (X : Finset α) : Finset (Finset α) := T.filter (X ⊂ ·)

def upSet (X : Finset α) : Finset (Finset α) := univ.filter (X ⊆ ·)
def downSet (X : Finset α) : Finset (Finset α) := univ.filter (· ⊆ X)

def Heavy (D : ℕ) (O Z : Finset (Finset α)) (X : Finset α) : Prop :=
  X ∈ undec O Z ∧ D ≤ (above (undec O Z) X).card

lemma card_undec_up {D : ℕ} {O Z : Finset (Finset α)} {X : Finset α} (h : Heavy D O Z X) :
    (undec (O ∪ upSet X) Z).card + D < (undec O Z).card := by
  have hsub : undec (O ∪ upSet X) Z ⊆ undec O Z \ insert X (above (undec O Z) X) := by
    intro Y hY
    simp only [undec, upSet, mem_filter, mem_univ, true_and, mem_union, not_or] at hY
    refine mem_sdiff.2 ⟨by simp [undec, hY.1.1, hY.2], fun hmem => ?_⟩
    rcases mem_insert.1 hmem with rfl | hab
    · exact hY.1.2 (Finset.Subset.refl _)
    · rw [above, mem_filter] at hab
      exact hY.1.2 hab.2.subset
  have hin : insert X (above (undec O Z) X) ⊆ undec O Z :=
    insert_subset h.1 (filter_subset _ _)
  have hX : X ∉ above (undec O Z) X := by simp [above]
  have h1 := card_le_card hsub
  rw [card_sdiff_of_subset hin, card_insert_of_notMem hX] at h1
  have h2 := card_le_card hin
  rw [card_insert_of_notMem hX] at h2
  have := h.2
  omega

lemma card_undec_down {D : ℕ} {O Z : Finset (Finset α)} {X : Finset α} (h : Heavy D O Z X) :
    (undec O (Z ∪ downSet X)).card < (undec O Z).card := by
  refine card_lt_card ⟨fun Y hY => ?_, fun hsub => ?_⟩
  · simp only [undec, mem_filter, mem_univ, true_and, mem_union, not_or] at hY ⊢
    exact ⟨hY.1, hY.2.1⟩
  · have := hsub h.1
    simp [undec, downSet] at this

open Classical in
/-- The query procedure: query a heavy point as long as there is one. The result is the final
pair of known sets together with the set of queried points answered one. -/
noncomputable def run (D : ℕ) (ans O Z : Finset (Finset α)) :
    Finset (Finset α) × Finset (Finset α) × Finset (Finset α) :=
  if h : ∃ X, Heavy D O Z X then
    if h.choose ∈ ans then
      let r := run D ans (O ∪ upSet h.choose) Z
      (r.1, r.2.1, insert h.choose r.2.2)
    else run D ans O (Z ∪ downSet h.choose)
  else (O, Z, ∅)
termination_by (undec O Z).card
decreasing_by
  · have := card_undec_up h.choose_spec
    omega
  · exact card_undec_down h.choose_spec

structure RunSpec (D : ℕ) (F O Z : Finset (Finset α))
    (r : Finset (Finset α) × Finset (Finset α) × Finset (Finset α)) : Prop where
  upper : IsUpperSet (r.1 : Set (Finset α))
  growO : O ⊆ r.1
  growZ : Z ⊆ r.2.1
  lower : IsLowerSet (r.2.1 : Set (Finset α))
  sub : r.1 ⊆ F
  disj : Disjoint r.2.1 F
  light : ∀ X, ¬ Heavy D r.1 r.2.1 X
  rec_sub : r.2.2 ⊆ undec O Z
  rec_card : r.2.2.card * D ≤ (undec O Z).card
  replay : ∀ S : Finset (Finset α), (∀ X ∈ undec O Z, (X ∈ S ↔ X ∈ r.2.2)) →
    run D S O Z = r

lemma run_spec (D : ℕ) (F : Finset (Finset α)) (hF : IsUpperSet (F : Set (Finset α)))
    (O Z : Finset (Finset α)) (hO : IsUpperSet (O : Set (Finset α)))
    (hZ : IsLowerSet (Z : Set (Finset α))) (hOF : O ⊆ F) (hZF : Disjoint Z F) :
    RunSpec D F O Z (run D F O Z) := by
  classical
  induction hm : (undec O Z).card using Nat.strong_induction_on generalizing O Z with
  | _ m ih =>
  subst hm
  by_cases h : ∃ X, Heavy D O Z X
  · have hX := h.choose_spec
    by_cases hXF : h.choose ∈ F
    · have hcard := card_undec_up hX
      have hO' : IsUpperSet ((O ∪ upSet h.choose : Finset _) : Set (Finset α)) := by
        rw [coe_union]
        refine hO.union fun a b hab ha => ?_
        simp only [upSet, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
        exact ha.trans hab
      have hOF' : O ∪ upSet h.choose ⊆ F := by
        refine union_subset hOF fun Y hY => ?_
        simp only [upSet, mem_filter, mem_univ, true_and] at hY
        exact hF hY hXF
      have IH := ih _ (by omega) _ Z hO' hZ hOF' hZF rfl
      have hrun : run D F O Z = ((run D F (O ∪ upSet h.choose) Z).1,
          (run D F (O ∪ upSet h.choose) Z).2.1,
          insert h.choose (run D F (O ∪ upSet h.choose) Z).2.2) := by
        rw [run, dite_eq_left h, ite_eq_left hXF]
      have hund : undec (O ∪ upSet h.choose) Z ⊆ undec O Z := by
        intro Y hY
        simp only [undec, mem_filter, mem_univ, true_and, mem_union, not_or] at hY ⊢
        exact ⟨hY.1.1, hY.2⟩
      have hnotin : h.choose ∉ undec (O ∪ upSet h.choose) Z := by simp [undec, upSet]
      rw [hrun]
      refine ⟨IH.upper, subset_union_left.trans IH.growO, IH.growZ, IH.lower, IH.sub, IH.disj,
        IH.light, insert_subset hX.1 (IH.rec_sub.trans hund), ?_, fun S hS => ?_⟩
      · dsimp only
        rw [card_insert_of_notMem fun hmem => hnotin (IH.rec_sub hmem), add_mul, one_mul]
        have := IH.rec_card
        omega
      · have hXS : h.choose ∈ S := (hS _ hX.1).2 (mem_insert_self _ _)
        have := IH.replay S fun Y hY => by
          rw [hS Y (hund hY)]
          dsimp only
          rw [mem_insert]
          exact ⟨fun h' => h'.resolve_left (fun e => hnotin (e ▸ hY)), Or.inr⟩
        rw [run, dite_eq_left h, ite_eq_left hXS, this]
    · have hcard := card_undec_down hX
      have hZ' : IsLowerSet ((Z ∪ downSet h.choose : Finset _) : Set (Finset α)) := by
        rw [coe_union]
        refine hZ.union fun a b hab ha => ?_
        simp only [downSet, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
        exact hab.trans ha
      have hZF' : Disjoint (Z ∪ downSet h.choose) F := by
        rw [disjoint_union_left]
        refine ⟨hZF, disjoint_left.2 fun Y hY hYF => hXF ?_⟩
        simp only [downSet, mem_filter, mem_univ, true_and] at hY
        exact hF hY hYF
      have IH := ih _ hcard O _ hO hZ' hOF hZF' rfl
      have hrun : run D F O Z = run D F O (Z ∪ downSet h.choose) := by
        rw [run, dite_eq_left h, ite_eq_right hXF]
      have hund : undec O (Z ∪ downSet h.choose) ⊆ undec O Z := by
        intro Y hY
        simp only [undec, mem_filter, mem_univ, true_and, mem_union, not_or] at hY ⊢
        exact ⟨hY.1, hY.2.1⟩
      have hnotin : h.choose ∉ undec O (Z ∪ downSet h.choose) := by simp [undec, downSet]
      rw [hrun]
      refine ⟨IH.upper, IH.growO, subset_union_left.trans IH.growZ, IH.lower, IH.sub, IH.disj,
        IH.light, IH.rec_sub.trans hund,
        IH.rec_card.trans hcard.le, fun S hS => ?_⟩
      have hXS : h.choose ∉ S := fun hmem =>
        hnotin (IH.rec_sub ((hS _ hX.1).1 hmem))
      rw [run, dite_eq_left h, ite_eq_right hXS]
      exact IH.replay S fun Y hY => hS Y (hund hY)
  · have hrun : ∀ S, run D S O Z = (O, Z, ∅) := fun S => by rw [run, dite_eq_right h]
    rw [hrun]
    exact ⟨hO, Finset.Subset.refl _, Finset.Subset.refl _, hZ, hOF, hZF, fun X hX => h ⟨X, hX⟩,
      empty_subset _, by simp,
      fun S _ => hrun S⟩

/-- Few subsets have few elements. -/
lemma card_small_subsets_le {β : Type*} [DecidableEq β] (A : Finset β) (m : ℕ) {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) :
    ((A.powerset.filter fun S => S.card ≤ m).card : ℝ) * x ^ m ≤ (1 + x) ^ A.card := by
  have h : (1 + x) ^ A.card = ∑ S ∈ A.powerset, x ^ S.card := by
    rw [add_comm, ← sum_pow_mul_eq_add_pow]
    simp
  rw [h, ← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum fun S hS => ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => by positivity)
  exact pow_le_pow_of_le_one hx.le hx1 (mem_filter.1 hS).2

/-- Few points of the cube lie far from the middle levels. -/
lemma card_far_le (n : ℕ) (hn : 2 ≤ n) :
    ((univ.filter fun X : Finset (Fin n) =>
        n * Real.log n < ((X.card : ℝ) - n / 2) ^ 2).card : ℝ) ≤ 2 * 2 ^ n / (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  set s := √(n * Real.log n) with hs
  have hs2 : s ^ 2 = n * Real.log n := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set l := 2 * s / n with hl
  have hl0 : 0 ≤ l := by positivity
  have hmgf : ∀ μ : ℝ, ∑ X : Finset (Fin n), Real.exp (μ * (2 * X.card - n))
      ≤ 2 ^ n * Real.exp (n * μ ^ 2 / 2) := by
    intro μ
    have h1 : ∑ X : Finset (Fin n), Real.exp (μ * (2 * X.card - n))
        = (Real.exp μ + Real.exp (-μ)) ^ n := by
      have := sum_pow_mul_eq_add_pow (Real.exp μ) (Real.exp (-μ)) (univ : Finset (Fin n))
      rw [powerset_univ, card_univ, Fintype.card_fin] at this
      rw [← this]
      refine sum_congr rfl fun X _ => ?_
      have hX : X.card ≤ n := by simpa using card_le_univ X
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hX]
      congr 1
      ring
    have h2 : Real.exp μ + Real.exp (-μ) = 2 * Real.cosh μ := by rw [Real.cosh_eq]; ring
    rw [h1, h2, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq μ) n) ?_
    rw [← Real.exp_nat_mul]
    exact le_of_eq (by ring_nf)
  set B := univ.filter fun X : Finset (Fin n) =>
    n * Real.log n < ((X.card : ℝ) - n / 2) ^ 2 with hB
  have h3 : (B.card : ℝ) * Real.exp (l * (2 * s))
      ≤ ∑ X : Finset (Fin n), (Real.exp (l * (2 * X.card - n))
        + Real.exp ((-l) * (2 * X.card - n))) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum fun X hX => ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun X _ _ => by positivity)
    have hX' := (mem_filter.1 hX).2
    rw [← hs2] at hX'
    have habs : s ≤ |(X.card : ℝ) - n / 2| := by
      have := sq_lt_sq.1 hX'
      rw [abs_of_nonneg hs0] at this
      exact this.le
    rcases le_abs.1 habs with h | h
    · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _)
      exact mul_le_mul_of_nonneg_left (by linarith) hl0
    · refine le_add_of_nonneg_of_le (Real.exp_nonneg _) (Real.exp_le_exp.2 ?_)
      have := mul_le_mul_of_nonneg_left (show 2 * s ≤ -(2 * (X.card : ℝ) - n) by linarith) hl0
      linarith
  rw [sum_add_distrib] at h3
  have h4 := le_trans h3 (add_le_add (hmgf l) (hmgf (-l)))
  rw [neg_sq] at h4
  have h5 : Real.exp (n * l ^ 2 / 2) = Real.exp (l * (2 * s)) / (n : ℝ) ^ 2 := by
    have : n * l ^ 2 / 2 = l * (2 * s) - 2 * Real.log n := by
      rw [hl]
      field_simp
      linear_combination (-1 : ℝ) * hs2
    rw [this, Real.exp_sub, show (2 : ℝ) * Real.log n = (2 : ℕ) * Real.log n by norm_num,
      Real.exp_nat_mul, Real.exp_log hn0]
  rw [h5] at h4
  refine le_of_mul_le_mul_right (le_trans h4 (le_of_eq ?_)) (Real.exp_pos (l * (2 * s)))
  ring

end Query

/-! ### Random maximal chains -/

section Chains

variable {n : ℕ}

def pre (n r : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < r

/-- The maximal chain given by `σ` passes through `X`. -/
def Visit (σ : Equiv.Perm (Fin n)) (X : Finset (Fin n)) : Prop :=
  (pre n X.card).map σ.toEmbedding = X

instance (σ : Equiv.Perm (Fin n)) (X : Finset (Fin n)) : Decidable (Visit σ X) :=
  inferInstanceAs (Decidable (_ = _))

lemma card_pre (r : ℕ) (hr : r ≤ n) : (pre n r).card = r := by
  have : (pre n r).map Fin.valEmbedding = range r := by
    ext x
    simp only [pre, Finset.mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply,
      mem_range]
    exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun h => ⟨⟨x, h.trans_le hr⟩, h, rfl⟩⟩
  rw [← card_map Fin.valEmbedding, this, card_range]

lemma pre_mono {r s : ℕ} (h : r ≤ s) : pre n r ⊆ pre n s := by
  intro i hi
  simp only [pre, mem_filter, mem_univ, true_and] at hi ⊢
  omega

lemma exists_perm_map {X Y X' Y' : Finset (Fin n)} (h : X ⊆ Y) (h' : X' ⊆ Y')
    (hX : X.card = X'.card) (hY : Y.card = Y'.card) :
    ∃ π : Equiv.Perm (Fin n), X.map π.toEmbedding = X' ∧ Y.map π.toEmbedding = Y' := by
  let f : Finset (Fin n) → Finset (Fin n) → Fin n → Fin 3 := fun A B x =>
    if x ∈ A then 0 else if x ∈ B then 1 else 2
  have hf : ∀ A B : Finset (Fin n), A ⊆ B → ∀ x,
      (f A B x = 0 ↔ x ∈ A) ∧ (f A B x = 2 ↔ x ∉ B) ∧ (f A B x = 1 ↔ x ∈ B \ A) := by
    intro A B hAB x
    by_cases hA : x ∈ A
    · simp [f, hA, hAB hA]
    · by_cases hB : x ∈ B <;> simp [f, hA, hB]
  have hcard : ∀ c : Fin 3,
      Fintype.card {x // f X Y x = c} = Fintype.card {x // f X' Y' x = c} := by
    intro c
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have key : ∀ A B : Finset (Fin n), A ⊆ B →
        (univ.filter fun x => f A B x = c).card
          = if c = 0 then A.card else if c = 1 then B.card - A.card else n - B.card := by
      intro A B hAB
      obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · rw [ite_eq_left rfl]
        congr 1
        ext x
        simp [(hf A B hAB x).1]
      · rw [ite_eq_right (by decide), ite_eq_left rfl, ← card_sdiff_of_subset hAB]
        congr 1
        ext x
        simp [(hf A B hAB x).2.2]
      · rw [ite_eq_right (by decide), ite_eq_right (by decide),
          show n - B.card = Bᶜ.card by rw [card_compl, Fintype.card_fin]]
        congr 1
        ext x
        simp [(hf A B hAB x).2.1]
    rw [key X Y h, key X' Y' h', hX, hY]
  let π : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hcard c)
  have hπ : ∀ x, f X' Y' (π x) = f X Y x := fun x => Equiv.ofFiberEquiv_map _ x
  have hπ' : ∀ y, f X Y (π.symm y) = f X' Y' y := fun y => by
    rw [← hπ, Equiv.apply_symm_apply]
  refine ⟨π, ?_, ?_⟩
  · ext y
    rw [mem_map_equiv, ← (hf X Y h _).1, hπ', (hf X' Y' h' _).1]
  · ext y
    have h1 := (hf X Y h (π.symm y)).2.1
    rw [hπ', (hf X' Y' h' y).2.1] at h1
    rw [mem_map_equiv]
    exact (not_iff_not.1 h1).symm

def cnt2 (X Y : Finset (Fin n)) : ℕ :=
  (univ.filter fun σ : Equiv.Perm (Fin n) => Visit σ X ∧ Visit σ Y).card

def cnt (X : Finset (Fin n)) : ℕ := (univ.filter fun σ : Equiv.Perm (Fin n) => Visit σ X).card

lemma cnt2_self (X : Finset (Fin n)) : cnt2 X X = cnt X := by
  simp only [cnt2, cnt, and_self]

lemma cnt2_eq {X Y X' Y' : Finset (Fin n)} (h : X ⊆ Y) (h' : X' ⊆ Y') (hX : X.card = X'.card)
    (hY : Y.card = Y'.card) : cnt2 X Y = cnt2 X' Y' := by
  obtain ⟨π, h1, h2⟩ := exists_perm_map h h' hX hY
  have key : ∀ (σ : Equiv.Perm (Fin n)) (A A' : Finset (Fin n)), A.map π.toEmbedding = A' →
      A.card = A'.card → (Visit (σ.trans π) A' ↔ Visit σ A) := by
    intro σ A A' hA hc
    have : (pre n A'.card).map (σ.trans π).toEmbedding
        = ((pre n A.card).map σ.toEmbedding).map π.toEmbedding := by
      rw [Finset.map_map, hc]
      rfl
    rw [Visit, this, ← hA, Finset.map_inj]
    rfl
  refine card_bij' (fun σ _ => σ.trans π) (fun σ _ => σ.trans π.symm) (fun σ hσ => ?_)
    (fun σ hσ => ?_) (fun σ _ => Equiv.ext fun x => by simp) (fun σ _ => Equiv.ext fun x => by simp)
  · rw [mem_filter] at hσ ⊢
    exact ⟨mem_univ _, (key σ X X' h1 hX).2 hσ.2.1, (key σ Y Y' h2 hY).2 hσ.2.2⟩
  · rw [mem_filter] at hσ ⊢
    have e : (σ.trans π.symm).trans π = σ := Equiv.ext fun x => by simp
    refine ⟨mem_univ _, (key _ X X' h1 hX).1 ?_, (key _ Y Y' h2 hY).1 ?_⟩
    · rw [e]; exact hσ.2.1
    · rw [e]; exact hσ.2.2

lemma cnt_mul_choose (X : Finset (Fin n)) : cnt X * n.choose X.card = n.factorial := by
  have hr : X.card ≤ n := by simpa using card_le_univ X
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm (Fin n))))
    (t := univ.powersetCard X.card) (f := fun σ => (pre n X.card).map σ.toEmbedding)
    (fun σ _ => mem_powersetCard.2 ⟨subset_univ _, by rw [card_map, card_pre _ hr]⟩)
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h
  have : ∀ Y ∈ (univ : Finset (Fin n)).powersetCard X.card,
      (univ.filter fun σ : Equiv.Perm (Fin n) => (pre n X.card).map σ.toEmbedding = Y).card
        = cnt X := by
    intro Y hY
    have hc := (mem_powersetCard.1 hY).2
    rw [← cnt2_self X, cnt2_eq (Finset.Subset.refl X) (Finset.Subset.refl Y) hc.symm hc.symm,
      cnt2_self, cnt]
    refine congrArg card (filter_congr fun σ _ => ?_)
    rw [Visit, hc]
  rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  rw [h, mul_comm]

lemma le_choose_of_lt {m k : ℕ} (hk : 0 < k) (hkm : k < m) : m ≤ m.choose k := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.choose_succ_succ']
    rcases Nat.eq_or_lt_of_le (show k + 1 ≤ m by omega) with h | h
    · rw [h, Nat.choose_self]
      have : m.choose k = m := by rw [← h, Nat.choose_succ_self_right]
      omega
    · have h1 := ih (k := k + 1) (by omega) h
      have h2 : 0 < m.choose k := Nat.choose_pos (by omega)
      omega

lemma cnt2_mul_le {X Y : Finset (Fin n)} (h : X ⊂ Y) (hY : Y.card < n) :
    cnt2 X Y * (n - X.card) ≤ cnt X := by
  have hlt := card_lt_card h
  set A := Xᶜ.powersetCard (Y.card - X.card) with hA
  have hmem : ∀ Z ∈ A, Disjoint X Z ∧ (X ∪ Z).card = Y.card := by
    intro Z hZ
    rw [hA, mem_powersetCard] at hZ
    have hd : Disjoint X Z := le_compl_iff_disjoint_left.1 hZ.1
    exact ⟨hd, by rw [card_union_of_disjoint hd, hZ.2]; omega⟩
  have h1 : ∑ Z ∈ A, cnt2 X (X ∪ Z) ≤ cnt X := by
    unfold cnt2 cnt
    rw [← card_biUnion]
    · refine card_le_card fun σ hσ => ?_
      obtain ⟨Z, _, hσ⟩ := mem_biUnion.1 hσ
      rw [mem_filter] at hσ ⊢
      exact ⟨mem_univ _, hσ.2.1⟩
    · intro Z hZ Z' hZ' hne
      refine disjoint_left.2 fun σ h1 h2 => hne ?_
      rw [mem_filter] at h1 h2
      have e1 := h1.2.2
      have e2 := h2.2.2
      rw [Visit, (hmem Z hZ).2] at e1
      rw [Visit, (hmem Z' hZ').2, e1] at e2
      rw [← union_sdiff_cancel_left (hmem Z hZ).1, e2,
        union_sdiff_cancel_left (hmem Z' hZ').1]
  have h2 : ∀ Z ∈ A, cnt2 X (X ∪ Z) = cnt2 X Y := fun Z hZ =>
    cnt2_eq subset_union_left h.subset rfl (hmem Z hZ).2
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, hA, card_powersetCard, card_compl,
    Fintype.card_fin, mul_comm] at h1
  exact (Nat.mul_le_mul_left _ (le_choose_of_lt (by omega) (by omega))).trans h1

/-- A family in which every member has at most `D` strict supersets, all low enough, is barely
larger than the middle level. -/
lemma chain_bound (T : Finset (Finset (Fin n))) (D : ℕ)
    (hlow : ∀ X ∈ T, 3 * X.card ≤ 2 * n) (hn : 0 < n) (hD : ∀ X ∈ T, (above T X).card ≤ D) :
    ((n : ℝ) - 3 * D) * T.card ≤ n * W n := by
  set Zs : Equiv.Perm (Fin n) → ℕ := fun σ => (T.filter fun X => Visit σ X).card with hZs
  set Ps : Equiv.Perm (Fin n) → ℕ := fun σ =>
    ∑ X ∈ T, ((above T X).filter fun Y => Visit σ X ∧ Visit σ Y).card with hPs
  have hZP : ∀ σ, Zs σ ≤ 1 + Ps σ := by
    intro σ
    rcases (T.filter fun X => Visit σ X).eq_empty_or_nonempty with h | h
    · simp [hZs, h]
    obtain ⟨X0, hX0, hmin⟩ := exists_min_image _ card h
    have h1 : (T.filter fun X => Visit σ X).erase X0
        ⊆ (above T X0).filter fun Y => Visit σ X0 ∧ Visit σ Y := by
      intro Y hY
      obtain ⟨hne, hY⟩ := mem_erase.1 hY
      have hsub : X0 ⊆ Y := by
        rw [← (mem_filter.1 hX0).2, ← (mem_filter.1 hY).2]
        exact map_subset_map.2 (pre_mono (hmin Y hY))
      refine mem_filter.2 ⟨mem_filter.2 ⟨(mem_filter.1 hY).1,
        lt_of_le_of_ne hsub (Ne.symm hne)⟩, (mem_filter.1 hX0).2, (mem_filter.1 hY).2⟩
    have h2 := card_le_card h1
    rw [card_erase_of_mem hX0] at h2
    have h3 : ((above T X0).filter fun Y => Visit σ X0 ∧ Visit σ Y).card ≤ Ps σ :=
      single_le_sum (f := fun X => ((above T X).filter fun Y => Visit σ X ∧ Visit σ Y).card)
        (fun _ _ => Nat.zero_le _) (mem_filter.1 hX0).1
    change (T.filter fun X => Visit σ X).card ≤ 1 + Ps σ
    omega
  have hsumZ : ∑ σ, Zs σ = ∑ X ∈ T, cnt X := by
    simp only [hZs, cnt, card_filter]
    exact sum_comm
  have hsumP : ∑ σ, Ps σ = ∑ X ∈ T, ∑ Y ∈ above T X, cnt2 X Y := by
    simp only [hPs, cnt2]
    rw [sum_comm]
    refine sum_congr rfl fun X _ => ?_
    simp only [card_filter]
    exact sum_comm
  have hP : n * ∑ σ, Ps σ ≤ 3 * D * ∑ σ, Zs σ := by
    rw [hsumP, hsumZ, mul_sum, mul_sum]
    refine sum_le_sum fun X hX => ?_
    rw [mul_sum]
    have h1 : ∀ Y ∈ above T X, n * cnt2 X Y ≤ 3 * cnt X := by
      intro Y hY
      rw [above, mem_filter] at hY
      have hY3 := hlow Y hY.1
      have h2 := cnt2_mul_le hY.2 (by omega)
      have hX3 := hlow X hX
      calc n * cnt2 X Y ≤ 3 * (n - X.card) * cnt2 X Y := Nat.mul_le_mul_right _ (by omega)
        _ = 3 * (cnt2 X Y * (n - X.card)) := by ring
        _ ≤ 3 * cnt X := Nat.mul_le_mul_left _ h2
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, smul_eq_mul]
    calc (above T X).card * (3 * cnt X) ≤ D * (3 * cnt X) := Nat.mul_le_mul_right _ (hD X hX)
      _ = 3 * D * cnt X := by ring
  have hZ : ∑ σ, Zs σ ≤ n.factorial + ∑ σ, Ps σ := by
    refine (sum_le_sum fun σ _ => hZP σ).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have hT : T.card * n.factorial ≤ W n * ∑ σ, Zs σ := by
    rw [hsumZ, mul_sum, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun X _ => ?_
    rw [← cnt_mul_choose X, mul_comm (W n)]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_middle _ _)
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hP' : (n : ℝ) * ∑ σ, (Ps σ : ℝ) ≤ 3 * D * ∑ σ, (Zs σ : ℝ) := by exact_mod_cast hP
  have hZ' : ∑ σ, (Zs σ : ℝ) ≤ n.factorial + ∑ σ, (Ps σ : ℝ) := by exact_mod_cast hZ
  have hT' : (T.card : ℝ) * n.factorial ≤ W n * ∑ σ, (Zs σ : ℝ) := by exact_mod_cast hT
  set z := ∑ σ, (Zs σ : ℝ) with hz
  have h1 : ((n : ℝ) - 3 * D) * z ≤ n * n.factorial := by
    have := mul_le_mul_of_nonneg_left hZ' (Nat.cast_nonneg (α := ℝ) n)
    linarith [mul_add (n : ℝ) n.factorial (∑ σ, (Ps σ : ℝ)), sub_mul (n : ℝ) (3 * D) z]
  by_cases h3 : (n : ℝ) - 3 * D ≤ 0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h3 (Nat.cast_nonneg _)) (by positivity)
  · refine le_of_mul_le_mul_right ?_ hf
    calc ((n : ℝ) - 3 * D) * T.card * n.factorial
        = ((n : ℝ) - 3 * D) * (T.card * n.factorial) := by ring
      _ ≤ ((n : ℝ) - 3 * D) * (W n * z) :=
          mul_le_mul_of_nonneg_left hT' (le_of_lt (not_le.1 h3))
      _ = W n * (((n : ℝ) - 3 * D) * z) := by ring
      _ ≤ W n * (n * n.factorial) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = n * W n * n.factorial := by ring

end Chains

/-! ### The container lemma -/

/-- The degree bound `D = ⌈n^{3/4}⌉`. -/
noncomputable def Dn (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (3 / 4 : ℝ)⌉₊

noncomputable def gn (n : ℕ) : ℝ := (Real.log n + 2) / (n : ℝ) ^ (1 / 4 : ℝ)

lemma gn_tendsto : Tendsto gn atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => 2 / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds (tendsto_rpow_atTop (by norm_num))
  have h3 := (h1.add h2).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [add_zero] at h3
  refine h3.congr fun n => ?_
  simp only [gn, Function.comp_apply, add_div]

lemma Dn_facts (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ Dn n ∧ (Dn n : ℝ) / n ≤ gn n ∧ (Dn n : ℝ) * (Real.log (Dn n) + 1) / n ≤ 2 * gn n ∧
      √(n : ℝ) * (Real.log (Dn n) + 1) / Dn n ≤ gn n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set q := (n : ℝ) ^ (1 / 4 : ℝ) with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow hn1 (by norm_num)
  have hq0 : 0 < q := by linarith
  have h4 : q ^ 4 = n := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have h3 : (n : ℝ) ^ (3 / 4 : ℝ) = q ^ 3 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have h2 : √(n : ℝ) = q ^ 2 := by
    rw [← h4, show q ^ 4 = (q ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hq3 : 1 ≤ q ^ 3 := one_le_pow₀ hq1
  have hDl : q ^ 3 ≤ Dn n := by rw [Dn, h3]; exact Nat.le_ceil _
  have hDu : (Dn n : ℝ) ≤ 2 * q ^ 3 := by
    have := Nat.ceil_lt_add_one (a := (n : ℝ) ^ (3 / 4 : ℝ)) (by positivity)
    rw [Dn, h3] at *
    linarith
  have hD1 : (1 : ℝ) ≤ Dn n := hq3.trans hDl
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogD0 : 0 ≤ Real.log (Dn n) := Real.log_nonneg hD1
  have hlogD : Real.log (Dn n) + 1 ≤ Real.log n + 2 := by
    have h5 : (Dn n : ℝ) ≤ 2 * n := by
      have : q ^ 3 ≤ q ^ 4 := pow_le_pow_right₀ hq1 (by norm_num)
      linarith
    have h6 := Real.log_le_log (by linarith) h5
    rw [Real.log_mul (by norm_num) hn0.ne'] at h6
    have h7 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hg : gn n = (Real.log n + 2) / q := rfl
  refine ⟨by exact_mod_cast hD1, ?_, ?_, ?_⟩
  · rw [hg, div_le_div_iff₀ hn0 hq0, ← h4]
    have h8 : (Dn n : ℝ) * q ≤ 2 * q ^ 3 * q := mul_le_mul_of_nonneg_right hDu hq0.le
    have h9 : 2 * q ^ 4 ≤ (Real.log n + 2) * q ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [h4] at h9 ⊢
    nlinarith
  · rw [hg, ← mul_div_assoc, div_le_div_iff₀ hn0 hq0]
    have h8 : (Dn n : ℝ) * (Real.log (Dn n) + 1) ≤ 2 * q ^ 3 * (Real.log n + 2) :=
      mul_le_mul hDu hlogD (by linarith) (by positivity)
    have h9 := mul_le_mul_of_nonneg_right h8 hq0.le
    have h10 : 2 * q ^ 3 * (Real.log n + 2) * q = 2 * (Real.log n + 2) * n := by rw [← h4]; ring
    linarith
  · rw [hg, h2, div_le_div_iff₀ (by linarith) hq0]
    have h8 : q ^ 2 * (Real.log (Dn n) + 1) * q ≤ q ^ 2 * (Real.log n + 2) * q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogD (by positivity)) hq0.le
    have h9 : (Real.log n + 2) * q ^ 3 ≤ (Real.log n + 2) * Dn n :=
      mul_le_mul_of_nonneg_left hDl (by linarith)
    have h10 : q ^ 2 * (Real.log n + 2) * q = (Real.log n + 2) * q ^ 3 := by ring
    linarith

/-- **Lemma 3** (for every increasing family, not only the self-dual ones): `o(W_n)` bits fix a
pair of known sets of values leaving `(1+o(1))W_n` undecided points, each with fewer than
`D = ⌈n^{3/4}⌉` undecided strict supersets. -/
theorem container (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∃ C : Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n))),
      Real.logb 2 C.card ≤ ε * W n ∧
      ∀ F : Finset (Finset (Fin n)), IsUpperSet (F : Set (Finset (Fin n))) →
        ∃ c ∈ C, IsUpperSet (c.1 : Set (Finset (Fin n))) ∧
          IsLowerSet (c.2 : Set (Finset (Fin n))) ∧ c.1 ⊆ F ∧ Disjoint c.2 F ∧
          ((undec c.1 c.2).card : ℝ) ≤ (1 + ε) * W n ∧
          ∀ X ∈ undec c.1 c.2, (above (undec c.1 c.2) X).card < Dn n := by
  set δ := min ε 1 / 12 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 12 := by
    rw [hδ]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hδε : 12 * δ ≤ ε := by
    have := min_le_left ε 1
    rw [hδ]; linarith
  have hlog : ∀ᶠ n : ℕ in atTop, 36 * Real.log n ≤ n := by
    have := (Real.isLittleO_log_id_atTop.bound (c := 1 / 36) (by norm_num))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually this, eventually_ge_atTop 1] with n h hn
    rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hn)), id,
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
    linarith
  filter_upwards [gn_tendsto.eventually (eventually_le_nhds hδ0), hlog, eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 / δ)] with n hg hln hn2 hnδ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hD1, hD2, -, hD4⟩ := Dn_facts n (by omega)
  set D := Dn n with hD
  set N := Fintype.card (Finset (Fin n)) with hN
  have hN2 : N = 2 ^ n := by rw [hN, Fintype.card_finset, Fintype.card_fin]
  set out := univ.filter fun X : Finset (Fin n) =>
    n * Real.log n < ((X.card : ℝ) - n / 2) ^ 2 with hout
  set O0 : Finset (Finset (Fin n)) → Finset (Finset (Fin n)) :=
    fun P => univ.filter fun Y => ∃ X ∈ P, X ⊆ Y with hO0
  set Z0 : Finset (Finset (Fin n)) → Finset (Finset (Fin n)) :=
    fun P => univ.filter fun Y => ∃ X ∈ out \ P, Y ⊆ X with hZ0
  set small := (univ : Finset (Finset (Fin n))).powerset.filter fun R => R.card ≤ N / D
    with hsmall
  set C := (out.powerset ×ˢ small).image fun p =>
    ((run D p.2 (O0 p.1) (Z0 p.1)).1, (run D p.2 (O0 p.1) (Z0 p.1)).2.1) with hC
  have hmain : ∀ F : Finset (Finset (Fin n)), IsUpperSet (F : Set (Finset (Fin n))) →
      ∃ c ∈ C, IsUpperSet (c.1 : Set (Finset (Fin n))) ∧
        IsLowerSet (c.2 : Set (Finset (Fin n))) ∧ c.1 ⊆ F ∧ Disjoint c.2 F ∧
        ((undec c.1 c.2).card : ℝ) ≤ (1 + ε) * W n ∧
        ∀ X ∈ undec c.1 c.2, (above (undec c.1 c.2) X).card < D := by
    intro F hF
    set P := out ∩ F with hP
    have hO : IsUpperSet (O0 P : Set (Finset (Fin n))) := by
      intro a b hab ha
      simp only [hO0, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
      obtain ⟨X, hX, h⟩ := ha
      exact ⟨X, hX, h.trans hab⟩
    have hZ : IsLowerSet (Z0 P : Set (Finset (Fin n))) := by
      intro a b hab ha
      simp only [hZ0, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
      obtain ⟨X, hX, h⟩ := ha
      exact ⟨X, hX, le_trans hab h⟩
    have hOF : O0 P ⊆ F := by
      intro Y hY
      simp only [hO0, mem_filter, mem_univ, true_and] at hY
      obtain ⟨X, hX, h⟩ := hY
      exact hF h (mem_inter.1 hX).2
    have hZF : Disjoint (Z0 P) F := by
      refine disjoint_left.2 fun Y hY hYF => ?_
      simp only [hZ0, mem_filter, mem_univ, true_and] at hY
      obtain ⟨X, hX, h⟩ := hY
      exact (mem_sdiff.1 hX).2 (mem_inter.2 ⟨(mem_sdiff.1 hX).1, hF h hYF⟩)
    have spec := run_spec D F hF (O0 P) (Z0 P) hO hZ hOF hZF
    set r := run D F (O0 P) (Z0 P) with hr
    have hrep : run D r.2.2 (O0 P) (Z0 P) = r := spec.replay _ fun X _ => Iff.rfl
    have hrec : r.2.2 ∈ small := by
      refine mem_filter.2 ⟨mem_powerset.2 (subset_univ _), ?_⟩
      rw [Nat.le_div_iff_mul_le (by omega)]
      exact spec.rec_card.trans (card_le_univ _)
    have hlight : ∀ X ∈ undec r.1 r.2.1, (above (undec r.1 r.2.1) X).card < D := by
      intro X hX
      by_contra h
      exact spec.light X ⟨hX, not_lt.1 h⟩
    refine ⟨(r.1, r.2.1), mem_image.2 ⟨(P, r.2.2), mem_product.2
      ⟨mem_powerset.2 inter_subset_left, hrec⟩, by dsimp only; rw [hrep]⟩,
      spec.upper, spec.lower, spec.sub, spec.disj, ?_, hlight⟩
    have hlow : ∀ X ∈ undec r.1 r.2.1, 3 * X.card ≤ 2 * n := by
      intro X hX
      simp only [undec, mem_filter, mem_univ, true_and] at hX
      have hXout : X ∉ out := by
        intro hmem
        by_cases hXF : X ∈ F
        · refine hX.1 (spec.growO ?_)
          simp only [hO0, mem_filter, mem_univ, true_and]
          exact ⟨X, mem_inter.2 ⟨hmem, hXF⟩, Finset.Subset.refl _⟩
        · refine hX.2 (spec.growZ ?_)
          simp only [hZ0, mem_filter, mem_univ, true_and]
          exact ⟨X, mem_sdiff.2 ⟨hmem, fun h => hXF (mem_inter.1 h).2⟩, Finset.Subset.refl _⟩
      simp only [hout, mem_filter, mem_univ, true_and, not_lt] at hXout
      have h1 : ((X.card : ℝ) - n / 2) ^ 2 ≤ (n / 6) ^ 2 := by
        refine hXout.trans ?_
        have := mul_le_mul_of_nonneg_left hln hn0.le
        nlinarith
      have h2 := (sq_le_sq.1 h1)
      rw [abs_of_nonneg (show (0 : ℝ) ≤ n / 6 by positivity)] at h2
      have h3 := (abs_le.1 h2).2
      have h4 : (3 : ℝ) * X.card ≤ 2 * n := by linarith
      exact_mod_cast h4
    have hc := chain_bound (undec r.1 r.2.1) D hlow (by omega) fun X hX => (hlight X hX).le
    have h3D : (3 : ℝ) * D ≤ 3 * δ * n := by
      have := (div_le_iff₀ hn0).1 (hD2.trans hg)
      linarith
    set t := ((undec r.1 r.2.1).card : ℝ) with ht
    have ht0 : 0 ≤ t := Nat.cast_nonneg _
    have h5 : (1 - 3 * δ) * t ≤ W n := by
      have h6 : ((n : ℝ) - 3 * δ * n) * t ≤ n * W n :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith) ht0) hc
      refine le_of_mul_le_mul_left ?_ hn0
      linarith [show ((n : ℝ) - 3 * δ * n) * t = n * ((1 - 3 * δ) * t) by ring]
    have h7 : t ≤ (1 + 6 * δ) * W n := by
      have h8 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 1 + 6 * δ by linarith)
      have h9 : 0 ≤ (3 * δ * (1 - 6 * δ)) * t :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) ht0
      linarith [show (1 + 6 * δ) * ((1 - 3 * δ) * t) = t + (3 * δ * (1 - 6 * δ)) * t by ring]
    exact h7.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  refine ⟨C, ?_, hmain⟩
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD1
  have hW0 : (0 : ℝ) ≤ W n := Nat.cast_nonneg _
  have hCne : C.Nonempty := by
    obtain ⟨c, hc, -⟩ := hmain ∅ (by rw [coe_empty]; exact isUpperSet_empty)
    exact ⟨c, hc⟩
  have hsm : (small.card : ℝ) * (1 / (D : ℝ)) ^ (N / D) ≤ (1 + 1 / (D : ℝ)) ^ N := by
    have := card_small_subsets_le (univ : Finset (Finset (Fin n))) (N / D) (x := 1 / (D : ℝ))
      (by positivity) ((div_le_one hD0).2 (by exact_mod_cast hD1))
    rwa [card_univ] at this
  have hsmne : (0 : ℝ) < small.card := by
    exact_mod_cast card_pos.2 ⟨∅, mem_filter.2 ⟨mem_powerset.2 (empty_subset _), by simp⟩⟩
  have h1 : (C.card : ℝ) ≤ 2 ^ out.card * small.card := by
    have := card_image_le (s := out.powerset ×ˢ small) (f := fun p =>
      ((run D p.2 (O0 p.1) (Z0 p.1)).1, (run D p.2 (O0 p.1) (Z0 p.1)).2.1))
    rw [card_product, card_powerset] at this
    exact_mod_cast this
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h2 : Real.log small.card ≤ (N : ℝ) / D * (Real.log D + 1) := by
    have h3 := Real.log_le_log (by positivity) hsm
    rw [Real.log_mul hsmne.ne' (by positivity), Real.log_pow, Real.log_pow, one_div,
      Real.log_inv] at h3
    have h4 : Real.log (1 + (D : ℝ)⁻¹) ≤ (D : ℝ)⁻¹ := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (D : ℝ)⁻¹ by positivity)
      linarith
    have h5 : ((N / D : ℕ) : ℝ) ≤ (N : ℝ) / D := Nat.cast_div_le
    have h6 := mul_le_mul_of_nonneg_right h5 (Real.log_nonneg (show (1 : ℝ) ≤ D by
      exact_mod_cast hD1))
    have h7 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) N)
    rw [div_eq_mul_inv] at h6 ⊢
    linarith [show (N : ℝ) * (D : ℝ)⁻¹ * (Real.log D + 1)
      = (N : ℝ) * (D : ℝ)⁻¹ * Real.log D + N * (D : ℝ)⁻¹ by ring]
  have h8 : Real.logb 2 C.card ≤ out.card + 2 * ((N : ℝ) / D * (Real.log D + 1)) := by
    have h9 := Real.log_le_log (by exact_mod_cast card_pos.2 hCne) h1
    rw [Real.log_mul (by positivity) hsmne.ne', Real.log_pow] at h9
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have h10 : 0 ≤ (N : ℝ) / D * (Real.log D + 1) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ D by exact_mod_cast hD1)
      positivity
    have h11 := mul_le_mul_of_nonneg_left hlog2 h10
    linarith
  have h2W := two_pow_le_W (n := n) (by omega)
  have h12 : (N : ℝ) / D * (Real.log D + 1) ≤ 2 * δ * W n := by
    have hl : 0 ≤ Real.log D + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ D by exact_mod_cast hD1)
      linarith
    have h13 : (N : ℝ) ≤ 2 * √n * W n := by rw [hN2]; push_cast; exact h2W
    calc (N : ℝ) / D * (Real.log D + 1) ≤ 2 * √n * W n / D * (Real.log D + 1) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h13 hD0.le) hl
      _ = 2 * W n * (√n * (Real.log D + 1) / D) := by ring
      _ ≤ 2 * W n * δ := mul_le_mul_of_nonneg_left (hD4.trans hg) (by positivity)
      _ = 2 * δ * W n := by ring
  have h14 : (out.card : ℝ) ≤ δ * W n := by
    have h15 := card_far_le n hn2
    rw [← hout] at h15
    have h16 : √(n : ℝ) ≤ n := by
      rw [Real.sqrt_le_left hn0.le]
      nlinarith
    have h17 : (2 : ℝ) ^ n ≤ 2 * n * W n :=
      h2W.trans (mul_le_mul_of_nonneg_right (by linarith) hW0)
    refine h15.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h18 : 4 ≤ δ * n := by
      rw [div_le_iff₀ hδ0] at hnδ
      linarith
    have h19 := mul_le_mul_of_nonneg_right h18 (show (0 : ℝ) ≤ n * W n by positivity)
    linarith [show δ * n * (n * W n) = δ * W n * (n : ℝ) ^ 2 by ring]
  have h20 := mul_le_mul_of_nonneg_right (show 5 * δ ≤ ε by linarith) hW0
  linarith

/-! ### The number of increasing families -/

/-- The lattice `𝒟` of increasing families of subsets of `[n]`. -/
noncomputable def Dset (n : ℕ) : Finset (Finset (Finset (Fin n))) := by
  classical exact univ.filter fun U => IsUpperSet (U : Set (Finset (Fin n)))

lemma mem_Dset {n : ℕ} {U : Finset (Finset (Fin n))} :
    U ∈ Dset n ↔ IsUpperSet (U : Set (Finset (Fin n))) := by
  classical
  simp [Dset]

lemma Dset_nonempty (n : ℕ) : (Dset n).Nonempty :=
  ⟨∅, mem_Dset.2 (by rw [coe_empty]; exact isUpperSet_empty)⟩

lemma two_pow_W_le_Dset (n : ℕ) : 2 ^ W n ≤ (Dset n).card := by
  set L := (univ : Finset (Fin n)).powersetCard (n / 2) with hL
  set H := univ.filter fun X : Finset (Fin n) => n / 2 < X.card with hH
  have hLc : L.card = W n := by rw [hL, card_powersetCard, card_univ, Fintype.card_fin, W]
  rw [← hLc, ← card_powerset]
  refine card_le_card_of_injOn (fun A => A ∪ H) (fun A hA => ?_) (fun A hA B hB h => ?_)
  · rw [mem_coe, mem_powerset] at hA
    refine mem_coe.2 (mem_Dset.2 fun a b hab ha => ?_)
    rw [mem_coe, mem_union] at ha ⊢
    rcases eq_or_lt_of_le hab with h | h
    · rwa [← h]
    · right
      have h1 : n / 2 ≤ a.card := by
        rcases ha with ha | ha
        · exact (mem_powersetCard.1 (hA ha)).2.ge
        · exact (mem_filter.1 ha).2.le
      exact mem_filter.2 ⟨mem_univ _, h1.trans_lt (card_lt_card h)⟩
  · rw [mem_coe, mem_powerset] at hA hB
    have key : ∀ A : Finset (Finset (Fin n)), A ⊆ L → (A ∪ H) ∩ L = A := by
      intro A hA
      rw [union_inter_distrib_right, inter_eq_left.2 hA, union_eq_left]
      intro X hX
      rw [mem_inter, hH, mem_filter] at hX
      have := (mem_powersetCard.1 hX.2).2
      omega
    dsimp only at h
    rw [← key A hA, ← key B hB, h]

/-- `log₂ |𝒟| = (1+o(1)) W_n`. -/
theorem tendsto_logb_Dset :
    Tendsto (fun n : ℕ => Real.logb 2 (Dset n).card / W n) atTop (𝓝 1) := by
  have hlow : ∀ n : ℕ, (W n : ℝ) ≤ Real.logb 2 (Dset n).card := by
    intro n
    rw [Real.le_logb_iff_rpow_le (by norm_num)
      (by exact_mod_cast card_pos.2 (Dset_nonempty n)), Real.rpow_natCast]
    exact_mod_cast two_pow_W_le_Dset n
  have hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      Real.logb 2 (Dset n).card ≤ (1 + ε) * W n := by
    intro ε hε
    filter_upwards [container (ε / 2) (by positivity)] with n ⟨C, hC, hmain⟩
    have hsub : Dset n ⊆ C.biUnion fun c =>
        if ((undec c.1 c.2).card : ℝ) ≤ (1 + ε / 2) * W n then
          (undec c.1 c.2).powerset.image (c.1 ∪ ·) else ∅ := by
      intro F hF
      obtain ⟨c, hc, -, -, h1, h2, h3, -⟩ := hmain F (mem_Dset.1 hF)
      refine mem_biUnion.2 ⟨c, hc, ?_⟩
      rw [ite_eq_left h3]
      refine mem_image.2 ⟨F ∩ undec c.1 c.2, mem_powerset.2 inter_subset_right,
        Finset.Subset.antisymm (union_subset h1 inter_subset_left) fun X hX => ?_⟩
      by_cases h : X ∈ c.1
      · exact mem_union_left _ h
      · refine mem_union_right _ (mem_inter.2 ⟨hX, mem_filter.2 ⟨mem_univ _, h, fun h' => ?_⟩⟩)
        exact disjoint_left.1 h2 h' hX
    have hcard : ((Dset n).card : ℝ) ≤ C.card * (2 : ℝ) ^ ((1 + ε / 2) * W n) := by
      have h1 := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans card_biUnion_le)
      rw [Nat.cast_sum] at h1
      refine h1.trans ?_
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun c _ => ?_
      split_ifs with h
      · refine le_trans (Nat.cast_le.2 card_image_le) ?_
        rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h
      · rw [card_empty, Nat.cast_zero]
        positivity
    have hD0 : (0 : ℝ) < (Dset n).card := by exact_mod_cast card_pos.2 (Dset_nonempty n)
    have hC0 : (0 : ℝ) < C.card := by
      refine Nat.cast_pos.2 (card_pos.2 ?_)
      obtain ⟨c, hc, -⟩ := hmain ∅ (by rw [coe_empty]; exact isUpperSet_empty)
      exact ⟨c, hc⟩
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hD0 hcard
    rw [Real.logb_mul hC0.ne' (by positivity),
      Real.logb_rpow (by norm_num) (by norm_num)] at this
    linarith [show (1 + ε) * (W n : ℝ) = ε / 2 * W n + (1 + ε / 2) * W n by ring]
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ?_, fun a ha => ?_⟩
  · have hW : (0 : ℝ) < W n := by exact_mod_cast W_pos n
    exact ha.trans_le ((one_le_div hW).2 (hlow n))
  · filter_upwards [hup ((a - 1) / 2) (by linarith)] with n hn
    have hW : (0 : ℝ) < W n := by exact_mod_cast W_pos n
    rw [div_lt_iff₀ hW]
    refine hn.trans_lt (mul_lt_mul_of_pos_right ?_ hW)
    linarith

/-! ## Section 2, Lemma 2: private members -/

section Private

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma isKUnion_two {U : Finset (Finset α)} :
    IsKUnion 2 U ↔ ∃ F G, F ≠ G ∧ IsMaxInt F ∧ IsMaxInt G ∧ U = F ∪ G := by
  constructor
  · rintro ⟨S, hS, hm, rfl⟩
    obtain ⟨F, G, hne, rfl⟩ := card_eq_two.1 hS
    refine ⟨F, G, hne, hm F (mem_insert_self _ _),
      hm G (mem_insert_of_mem (mem_singleton_self _)), ?_⟩
    rw [sup_insert, sup_singleton]
    rfl
  · rintro ⟨F, G, hne, hF, hG, rfl⟩
    refine ⟨{F, G}, card_pair hne, fun H hH => ?_, ?_⟩
    · rcases mem_insert.1 hH with rfl | h
      · exact hF
      · rw [mem_singleton.1 h]; exact hG
    · rw [sup_insert, sup_singleton]
      rfl

lemma private_minimal (h2 : 2 ≤ Fintype.card α) {F G : Finset (Finset α)}
    (hF : IsDual F) (hG : IsDual G) (hmax : IsMaxKUnion 2 (F ∪ G)) {X : Finset α}
    (hX : X ∈ F) (hmin : ∀ Z, Z ⊂ X → Z ∉ F) : X ∉ G := by
  intro hXG
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have hXu : X ≠ univ := by
    rintro rfl
    obtain ⟨x⟩ := this
    have h1 : ({x} : Finset α) ∉ F := by
      refine hmin _ (ssubset_univ_iff.2 fun h => ?_)
      have := congrArg card h
      rw [card_singleton, card_univ] at this
      omega
    have h3 : ({x} : Finset α)ᶜ ⊂ univ := ssubset_univ_iff.2 fun h => by
      have : x ∈ ({x} : Finset α)ᶜ := h ▸ mem_univ x
      simp at this
    exact hmin _ h3 ((hF.2 _).2 h1)
  have hXc : Xᶜ ∉ F := fun h => (hF.2 X).1 h hX
  set F' := insert Xᶜ (F.erase X) with hF'
  have hmem : ∀ Y, Y ∈ F' ↔ Y = Xᶜ ∨ (Y ≠ X ∧ Y ∈ F) := by
    intro Y
    rw [hF', mem_insert, mem_erase]
  have hcX : Xᶜ ≠ X := fun h => hXc (h.symm ▸ hX)
  have hF'd : IsDual F' := by
    constructor
    · intro a b hab ha
      rw [mem_coe, hmem] at ha ⊢
      rcases ha with rfl | ⟨haX, ha⟩
      · rcases eq_or_lt_of_le hab with h | h
        · exact Or.inl h.symm
        · right
          have hbX : bᶜ ⊂ X := by
            have := compl_lt_compl_iff_lt.2 h
            rwa [compl_compl] at this
          refine ⟨fun hb => ?_, ?_⟩
          · subst hb
            have : (univ : Finset α) ⊆ b := by
              intro x _
              by_contra hx
              exact hx (hbX.subset (mem_compl.2 hx))
            exact hXu (univ_subset_iff.1 this)
          · by_contra hb
            exact hmin _ hbX ((hF.2 b).2 hb)
      · right
        refine ⟨fun hb => ?_, hF.1 hab ha⟩
        exact hmin a (lt_of_le_of_ne (hb ▸ hab) haX) ha
    · intro Y
      rw [hmem, hmem, compl_inj_iff]
      by_cases h1 : Y = X
      · subst h1
        simp [hcX.symm]
      · by_cases h3 : Y = Xᶜ
        · subst h3
          simp [hcX]
        · have h4 : Yᶜ ≠ X := fun h => h3 (by rw [← h, compl_compl])
          have h5 : Xᶜ ≠ Y := fun h => h3 h.symm
          simp [h1, h3, h4, hF.2 Y]
  have hne' : F' ≠ G := by
    intro h
    have : X ∈ F' := h ▸ hXG
    rcases (hmem X).1 this with h | h
    · exact hcX h.symm
    · exact h.1 rfl
  have hsub : F ∪ G ⊆ F' ∪ G := by
    intro Y hY
    rcases mem_union.1 hY with h | h
    · by_cases hYX : Y = X
      · exact mem_union_right _ (hYX ▸ hXG)
      · exact mem_union_left _ ((hmem Y).2 (Or.inr ⟨hYX, h⟩))
    · exact mem_union_right _ h
  have := hmax.2 _ (isKUnion_two.2
    ⟨F', G, hne', (isMaxInt_iff_isDual _).2 hF'd, (isMaxInt_iff_isDual _).2 hG, rfl⟩) hsub
  have h3 : Xᶜ ∈ F ∪ G := this ▸ mem_union_left _ ((hmem _).2 (Or.inl rfl))
  rcases mem_union.1 h3 with h | h
  · exact hXc h
  · exact (hG.2 X).1 h hXG

/-- **Lemma 2**, first part: each of the two families is generated by its private members. -/
theorem generated_by_private (h2 : 2 ≤ Fintype.card α) {F G : Finset (Finset α)}
    (hF : IsDual F) (hG : IsDual G) (hmax : IsMaxKUnion 2 (F ∪ G)) {Y : Finset α} (hY : Y ∈ F) :
    ∃ X, X ⊆ Y ∧ X ∈ F ∧ X ∉ G := by
  obtain ⟨X, hX, hmin⟩ := exists_min_image (F.filter (· ⊆ Y)) card
    ⟨Y, mem_filter.2 ⟨hY, Finset.Subset.refl _⟩⟩
  rw [mem_filter] at hX
  refine ⟨X, hX.2, hX.1, private_minimal h2 hF hG hmax hX.1 fun Z hZ hZF => ?_⟩
  exact absurd (hmin Z (mem_filter.2 ⟨hZF, hZ.subset.trans hX.2⟩)) (not_le.2 (card_lt_card hZ))

/-- **Lemma 2**, second part: a point is blue exactly when it is comparable with no red point. -/
theorem blue_iff (h2 : 2 ≤ Fintype.card α) {F G : Finset (Finset α)}
    (hF : IsDual F) (hG : IsDual G) (hmax : IsMaxKUnion 2 (F ∪ G)) (Y : Finset α) :
    (Y ∈ G ∧ Y ∉ F) ↔ ∀ X, X ∈ F → X ∉ G → ¬ (X ⊆ Y ∨ Y ⊆ X) := by
  constructor
  · rintro ⟨hYG, hYF⟩ X hXF hXG (h | h)
    · exact hYF (hF.1 h hXF)
    · exact hXG (hG.1 h hYG)
  · intro h
    have hmax' : IsMaxKUnion 2 (G ∪ F) := union_comm F G ▸ hmax
    have hYF : Y ∉ F := by
      intro hYF
      obtain ⟨X, hXY, hXF, hXG⟩ := generated_by_private h2 hF hG hmax hYF
      exact h X hXF hXG (Or.inl hXY)
    refine ⟨?_, hYF⟩
    by_contra hYG
    obtain ⟨X, hXY, hXG, hXF⟩ :=
      generated_by_private h2 hG hF hmax' ((hG.2 Y).2 hYG)
    refine h Xᶜ ((hF.2 X).2 hXF) (fun h' => (hG.2 X).1 h' hXG) (Or.inr ?_)
    have := compl_le_compl hXY
    rwa [compl_compl] at this

end Private

/-! ## Section 3: the upper bound for two colours -/

section Upper

variable {n : ℕ}

/-- The undecided points of a self-dual family, given known ones `O`. -/
def Tset (O : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  univ.filter fun X => X ∉ O ∧ Xᶜ ∉ O

lemma mem_Tset {O : Finset (Finset (Fin n))} {X : Finset (Fin n)} :
    X ∈ Tset O ↔ X ∉ O ∧ Xᶜ ∉ O := by simp [Tset]

lemma dual_codes (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∃ C : Finset (Finset (Finset (Fin n))), Real.logb 2 C.card ≤ ε * W n ∧
      ∀ F : Finset (Finset (Fin n)), IsDual F → ∃ O ∈ C,
        IsUpperSet (O : Set (Finset (Fin n))) ∧ O ⊆ F ∧ ((Tset O).card : ℝ) ≤ (1 + ε) * W n ∧
        ∀ X ∈ Tset O, (above (Tset O) X).card < Dn n := by
  filter_upwards [container ε hε] with n ⟨C, hC, hmain⟩
  set sym : Finset (Finset (Fin n)) × Finset (Finset (Fin n)) → Finset (Finset (Fin n)) :=
    fun c => c.1 ∪ c.2.image compl with hsym
  have hCne : C.Nonempty := by
    obtain ⟨c, hc, -⟩ := hmain ∅ (by rw [coe_empty]; exact isUpperSet_empty)
    exact ⟨c, hc⟩
  refine ⟨C.image sym, le_trans ?_ hC, fun F hF => ?_⟩
  · exact Real.logb_le_logb_of_le (by norm_num)
      (by exact_mod_cast card_pos.2 (hCne.image sym)) (by exact_mod_cast card_image_le)
  obtain ⟨c, hc, h1, h2, h3, h4, h5, h6⟩ := hmain F hF.1
  have hT : Tset (sym c) ⊆ undec c.1 c.2 := by
    intro X hX
    rw [mem_Tset] at hX
    refine mem_filter.2 ⟨mem_univ _, fun h => hX.1 (mem_union_left _ h), fun h => hX.2 ?_⟩
    exact mem_union_right _ (mem_image_of_mem _ h)
  refine ⟨sym c, mem_image_of_mem _ hc, ?_, ?_, ?_, fun X hX => ?_⟩
  · rw [hsym]
    dsimp only
    rw [coe_union]
    refine h1.union fun a b hab ha => ?_
    rw [mem_coe, mem_image] at ha ⊢
    obtain ⟨z, hz, rfl⟩ := ha
    refine ⟨bᶜ, h2 (a := z) (b := bᶜ) ?_ hz, compl_compl b⟩
    have := compl_le_compl hab
    rwa [compl_compl] at this
  · refine union_subset h3 fun X hX => ?_
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hX
    exact (hF.2 z).2 (disjoint_left.1 h4 hz)
  · exact le_trans (by exact_mod_cast card_le_card hT) h5
  · refine lt_of_le_of_lt (card_le_card fun Y hY => ?_) (h6 X (hT hX))
    rw [above, mem_filter] at hY ⊢
    exact ⟨hT hY.1, hY.2⟩

/-- Strict comparable pairs of undecided points. -/
def pairsT (O : Finset (Finset (Fin n))) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (Tset O ×ˢ Tset O).filter fun p => p.1 ⊂ p.2

/-- The pairs separated by the coordinate `c`. -/
def sep (Of Og : Finset (Finset (Fin n))) (c : Fin n) :
    Finset (Finset (Fin n) × Finset (Fin n)) :=
  (pairsT Of ∪ pairsT Og).filter fun p => c ∈ p.2 ∧ c ∉ p.1

def endsE (Of Og : Finset (Finset (Fin n))) (c : Fin n) : Finset (Finset (Fin n)) :=
  (sep Of Og c).image Prod.fst ∪ (sep Of Og c).image Prod.snd

/-- Reserved positions for red bits on the side `b` of the coordinate `c`. -/
def res (Of Og : Finset (Finset (Fin n))) (c : Fin n) (b : Bool) : Finset (Finset (Fin n)) :=
  univ.filter fun X => decide (c ∈ X) = b ∧ (X ∈ Tset Of ∨ X ∈ Tset Og) ∧ Xᶜ ∉ Of ∧ X ∉ Og

lemma two_mul_card_res (Of Og : Finset (Finset (Fin n))) (c : Fin n) :
    2 * ((res Of Og c true).card + (res Of Og c false).card)
      ≤ (Tset Of).card + (Tset Og).card := by
  set R := univ.filter fun X : Finset (Fin n) =>
    (X ∈ Tset Of ∨ X ∈ Tset Og) ∧ Xᶜ ∉ Of ∧ X ∉ Og with hR
  have h1 : (res Of Og c true).card + (res Of Og c false).card = R.card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext X
      simp only [res, hR, mem_union, mem_filter, mem_univ, true_and]
      by_cases h : c ∈ X <;> simp [h]
    · refine disjoint_left.2 fun X h h' => ?_
      rw [res, mem_filter] at h h'
      exact Bool.false_ne_true (h'.2.1.symm.trans h.2.1)
  set A := (Tset Of \ Tset Og).filter fun X => X ∉ Og with hA
  set B := (Tset Og \ Tset Of).filter fun X => Xᶜ ∉ Of with hB
  have h2 : R ⊆ (Tset Of ∩ Tset Og) ∪ A ∪ B := by
    intro X hX
    rw [hR, mem_filter] at hX
    obtain ⟨-, hT, h3, h4⟩ := hX
    simp only [mem_union, mem_inter, hA, hB, mem_filter, Finset.mem_sdiff]
    by_cases ha : X ∈ Tset Of <;> by_cases hb : X ∈ Tset Og
    · exact Or.inl (Or.inl ⟨ha, hb⟩)
    · exact Or.inl (Or.inr ⟨⟨ha, hb⟩, h4⟩)
    · exact Or.inr ⟨⟨hb, ha⟩, h3⟩
    · exact (hT.elim ha hb).elim
  have hcompl : ∀ O (X : Finset (Fin n)), Xᶜ ∈ Tset O ↔ X ∈ Tset O := by
    intro O X
    rw [mem_Tset, mem_Tset, compl_compl, and_comm]
  have half : ∀ (S U : Finset (Finset (Fin n))), S ⊆ U → (∀ X ∈ S, Xᶜ ∈ U) →
      (∀ X ∈ S, Xᶜ ∉ S) → 2 * S.card ≤ U.card := by
    intro S U h1 h2 h3
    have h4 : Disjoint S (S.image compl) := by
      refine disjoint_left.2 fun X hX hX' => ?_
      obtain ⟨Y, hY, rfl⟩ := mem_image.1 hX'
      exact h3 Y hY hX
    have h5 := card_le_card (union_subset h1 (image_subset_iff.2 h2))
    rw [card_union_of_disjoint h4, card_image_of_injective _ compl_injective] at h5
    omega
  have hA2 : 2 * A.card ≤ (Tset Of \ Tset Og).card := by
    refine half _ _ (filter_subset _ _) (fun X hX => ?_) fun X hX hX' => ?_
    · simp only [hA, mem_filter, Finset.mem_sdiff] at hX ⊢
      exact ⟨(hcompl _ _).2 hX.1.1, fun h => hX.1.2 ((hcompl _ _).1 h)⟩
    · simp only [hA, mem_filter, Finset.mem_sdiff] at hX hX'
      exact hX.1.2 (mem_Tset.2 ⟨hX.2, hX'.2⟩)
  have hB2 : 2 * B.card ≤ (Tset Og \ Tset Of).card := by
    refine half _ _ (filter_subset _ _) (fun X hX => ?_) fun X hX hX' => ?_
    · simp only [hB, mem_filter, Finset.mem_sdiff] at hX ⊢
      exact ⟨(hcompl _ _).2 hX.1.1, fun h => hX.1.2 ((hcompl _ _).1 h)⟩
    · simp only [hB, mem_filter, Finset.mem_sdiff, compl_compl] at hX hX'
      exact hX.1.2 (mem_Tset.2 ⟨hX'.2, hX.2⟩)
  have h3 : R.card ≤ (Tset Of ∩ Tset Og).card + A.card + B.card :=
    (card_le_card h2).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have h4 := card_inter_add_card_sdiff (Tset Of) (Tset Og)
  have h5 := card_inter_add_card_sdiff (Tset Og) (Tset Of)
  rw [inter_comm (Tset Og)] at h5
  omega

lemma card_sdiff_le_log {O : Finset (Finset (Fin n))}
    (hO : IsUpperSet (O : Set (Finset (Fin n)))) {D : ℕ}
    (hD : ∀ X ∈ Tset O, (above (Tset O) X).card < D) {p : Finset (Fin n) × Finset (Fin n)}
    (hp : p ∈ pairsT O) : (p.2 \ p.1).card ≤ Nat.log 2 D := by
  obtain ⟨X, Y⟩ := p
  rw [pairsT, mem_filter, mem_product] at hp
  obtain ⟨⟨hX, hY⟩, hXY⟩ := hp
  have hsub : (Finset.Icc X Y).erase X ⊆ above (Tset O) X := by
    intro Z hZ
    rw [mem_erase, Finset.mem_Icc] at hZ
    obtain ⟨hne, h1, h2⟩ := hZ
    refine mem_filter.2 ⟨mem_Tset.2 ⟨fun h => (mem_Tset.1 hY).1 (hO h2 h), fun h => ?_⟩,
      lt_of_le_of_ne h1 (Ne.symm hne)⟩
    exact (mem_Tset.1 hX).2 (hO (compl_le_compl h1) h)
  have h1 := card_le_card hsub
  rw [card_erase_of_mem (Finset.mem_Icc.2 ⟨Finset.Subset.refl _, hXY.subset⟩),
    card_Icc_finset hXY.subset] at h1
  have h2 := hD X hX
  have h3 : 0 < D := by omega
  have h4 := card_le_card (show X ⊆ Y from hXY.subset)
  refine Nat.le_log_of_pow_le (by norm_num) ?_
  rw [card_sdiff_of_subset hXY.subset]
  omega

lemma exists_good_coordinate (hn : 0 < n) {Of Og : Finset (Finset (Fin n))}
    (hf : IsUpperSet (Of : Set (Finset (Fin n)))) (hg : IsUpperSet (Og : Set (Finset (Fin n))))
    {D : ℕ} (hfD : ∀ X ∈ Tset Of, (above (Tset Of) X).card < D)
    (hgD : ∀ X ∈ Tset Og, (above (Tset Og) X).card < D) :
    ∃ c : Fin n, n * (sep Of Og c).card
      ≤ ((Tset Of).card + (Tset Og).card) * D * Nat.log 2 D := by
  have hpairs : ∀ O : Finset (Finset (Fin n)), (∀ X ∈ Tset O, (above (Tset O) X).card < D) →
      (pairsT O).card ≤ (Tset O).card * D := by
    intro O hO
    have : pairsT O ⊆ (Tset O).biUnion fun X => (above (Tset O) X).image (Prod.mk X) := by
      intro p hp
      rw [pairsT, mem_filter, mem_product] at hp
      exact mem_biUnion.2 ⟨p.1, hp.1.1, mem_image.2 ⟨p.2, mem_filter.2 ⟨hp.1.2, hp.2⟩, rfl⟩⟩
    refine (card_le_card this).trans (card_biUnion_le.trans ?_)
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun X hX => card_image_le.trans (hO X hX).le
  have hsum : ∑ c : Fin n, (sep Of Og c).card
      ≤ ((Tset Of).card + (Tset Og).card) * D * Nat.log 2 D := by
    have h1 : ∑ c : Fin n, (sep Of Og c).card
        = ∑ p ∈ pairsT Of ∪ pairsT Og, (p.2 \ p.1).card := by
      simp only [sep, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [← card_filter]
      congr 1
      ext c
      simp
    rw [h1]
    refine (sum_le_card_nsmul _ _ (Nat.log 2 D) fun p hp => ?_).trans ?_
    · rcases mem_union.1 hp with h | h
      · exact card_sdiff_le_log hf hfD h
      · exact card_sdiff_le_log hg hgD h
    rw [smul_eq_mul, add_mul]
    exact Nat.mul_le_mul_right _ ((card_union_le _ _).trans
      (Nat.add_le_add (hpairs _ hfD) (hpairs _ hgD)))
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨c, -, hc⟩ := exists_min_image (univ : Finset (Fin n)) (fun c => (sep Of Og c).card)
    univ_nonempty
  refine ⟨c, le_trans ?_ hsum⟩
  have := card_nsmul_le_sum univ (fun c => (sep Of Og c).card) _ hc
  simpa using this

/-- Decoding: two maximal two-unions with the same record have the same red and blue points on
the recorded side. -/
lemma blue_agree {F G F' G' Of Og : Finset (Finset (Fin n))} (h2 : 2 ≤ n)
    (hF : IsDual F) (hG : IsDual G) (hF' : IsDual F') (hG' : IsDual G')
    (hm : IsMaxKUnion 2 (F ∪ G)) (hm' : IsMaxKUnion 2 (F' ∪ G'))
    (hOfu : IsUpperSet (Of : Set (Finset (Fin n))))
    (hOgu : IsUpperSet (Og : Set (Finset (Fin n))))
    (hOf' : Of ⊆ F') (hOg' : Og ⊆ G') (hOf : Of ⊆ F) (hOg : Og ⊆ G) (c : Fin n) (b : Bool)
    (hE : ∀ X ∈ endsE Of Og c, ((X ∈ F ∧ X ∉ G) ↔ (X ∈ F' ∧ X ∉ G')))
    (hred : ∀ X : Finset (Fin n), decide (c ∈ X) = b → ((X ∈ F ∧ X ∉ G) ↔ (X ∈ F' ∧ X ∉ G')))
    (Y : Finset (Fin n)) (hY : decide (c ∈ Y) = b) (hb : Y ∈ G ∧ Y ∉ F) :
    Y ∈ G' ∧ Y ∉ F' := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using h2
  rw [blue_iff hcard hF' hG' hm']
  have hbl := (blue_iff hcard hF hG hm Y).1 hb
  intro X hXF hXG hcomp
  have hYOf : Y ∉ Of := fun h => hb.2 (hOf h)
  have hYOg : Yᶜ ∉ Og := fun h => (hG.2 Y).1 (hOg h) hb.1
  by_cases hXY : X = Y
  · subst hXY
    exact hb.2 ((hred X hY).2 ⟨hXF, hXG⟩).1
  have hdec : ∀ Z W : Finset (Fin n), Z ⊆ W → ¬ (c ∈ W ∧ c ∉ Z) →
      decide (c ∈ Z) = decide (c ∈ W) := by
    intro Z W h h'
    exact decide_eq_decide.2 ⟨fun hz => h hz, fun hw => not_not.1 fun hz => h' ⟨hw, hz⟩⟩
  have key : X ∈ F ∧ X ∉ G := by
    rcases hcomp with h | h
    · have hYc : Yᶜ ∉ Of := fun h' => (hF'.2 Y).1 (hOf' h') (hF'.1 h hXF)
      have hXc : Xᶜ ∉ Of := fun h' => (hF'.2 X).1 (hOf' h') hXF
      have hXn : X ∉ Of := fun h' => hYOf (hOfu h h')
      have hp : (X, Y) ∈ pairsT Of := by
        rw [pairsT, mem_filter, mem_product]
        exact ⟨⟨mem_Tset.2 ⟨hXn, hXc⟩, mem_Tset.2 ⟨hYOf, hYc⟩⟩, lt_of_le_of_ne h hXY⟩
      by_cases hs : c ∈ Y ∧ c ∉ X
      · refine (hE X (mem_union_left _ (mem_image.2 ⟨(X, Y), ?_, rfl⟩))).2 ⟨hXF, hXG⟩
        exact mem_filter.2 ⟨mem_union_left _ hp, hs⟩
      · exact (hred X ((hdec X Y h hs).trans hY)).2 ⟨hXF, hXG⟩
    · have hYn : Y ∉ Og := fun h' => hXG (hG'.1 h (hOg' h'))
      have hXn : X ∉ Og := fun h' => hXG (hOg' h')
      have hXc : Xᶜ ∉ Og := fun h' => hYOg (hOgu (compl_le_compl h) h')
      have hp : (Y, X) ∈ pairsT Og := by
        rw [pairsT, mem_filter, mem_product]
        exact ⟨⟨mem_Tset.2 ⟨hYn, hYOg⟩, mem_Tset.2 ⟨hXn, hXc⟩⟩, lt_of_le_of_ne h (Ne.symm hXY)⟩
      by_cases hs : c ∈ X ∧ c ∉ Y
      · refine (hE X (mem_union_right _ (mem_image.2 ⟨(Y, X), ?_, rfl⟩))).2 ⟨hXF, hXG⟩
        exact mem_filter.2 ⟨mem_union_right _ hp, hs⟩
      · exact (hred X ((hdec Y X h hs).symm.trans hY)).2 ⟨hXF, hXG⟩
  exact hbl X key.1 key.2 hcomp

attribute [local irreducible] M W in
/-- The upper bound of Theorem 1(i). -/
theorem upper_two (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.logb 2 (M 2 n) ≤ (1 / 2 + ε) * W n := by
  classical
  set δ := min ε 1 / 100 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 100 := by
    rw [hδ]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hδε : 100 * δ ≤ ε := by
    have := min_le_left ε 1
    rw [hδ]; linarith
  have hlog : ∀ᶠ n : ℕ in atTop, 2 * Real.log n + 1 ≤ δ * n := by
    have h1 := (Real.isLittleO_log_id_atTop.bound (c := δ / 4) (by positivity))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / δ)] with n h hn h2
    rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hn)), id,
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
    rw [div_le_iff₀ hδ0] at h2
    linarith
  filter_upwards [dual_codes δ hδ0, gn_tendsto.eventually (eventually_le_nhds hδ0), hlog,
    eventually_ge_atTop 2] with n ⟨C, hC, hcodes⟩ hg hln hn2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hW0 : (0 : ℝ) ≤ W n := Nat.cast_nonneg _
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn2
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hD1, -, hD3, -⟩ := Dn_facts n (by omega)
  set D := Dn n with hD
  -- the codes
  set e : ℝ := 2 * (2 * (1 + δ) * W n * D * Nat.log 2 D / n) with he
  set r : ℝ := (1 + δ) / 2 * W n with hr
  set base := (C ×ˢ C ×ˢ (univ : Finset (Fin n)) ×ˢ (univ : Finset Bool)).filter fun k =>
    ((endsE k.1 k.2.1 k.2.2.1).card : ℝ) ≤ e ∧ ((res k.1 k.2.1 k.2.2.1 k.2.2.2).card : ℝ) ≤ r
    with hbase
  set K := base.sigma fun k =>
    (endsE k.1 k.2.1 k.2.2.1).powerset ×ˢ (res k.1 k.2.1 k.2.2.1 k.2.2.2).powerset with hK
  set good := univ.filter fun U : Finset (Finset (Fin n)) => IsMaxKUnion 2 U with hgood
  have hrep : ∀ U ∈ good, ∃ F G Of Og : Finset (Finset (Fin n)), ∃ c : Fin n, ∃ b : Bool,
      IsDual F ∧ IsDual G ∧ U = F ∪ G ∧ Of ⊆ F ∧ Og ⊆ G ∧
      IsUpperSet (Of : Set (Finset (Fin n))) ∧ IsUpperSet (Og : Set (Finset (Fin n))) ∧
      (Of, Og, c, b) ∈ base := by
    intro U hU
    have hU' := (mem_filter.1 hU).2
    obtain ⟨F, G, -, hF, hG, rfl⟩ := isKUnion_two.1 hU'.1
    rw [isMaxInt_iff_isDual] at hF hG
    obtain ⟨Of, hOfC, hOfu, hOf, hOfT, hOfD⟩ := hcodes F hF
    obtain ⟨Og, hOgC, hOgu, hOg, hOgT, hOgD⟩ := hcodes G hG
    obtain ⟨c, hc⟩ := exists_good_coordinate (by omega) hOfu hOgu hOfD hOgD
    obtain ⟨b, hb⟩ : ∃ b, 2 * (res Of Og c b).card
        ≤ (res Of Og c true).card + (res Of Og c false).card := by
      rcases le_total (res Of Og c true).card (res Of Og c false).card with h | h
      · exact ⟨true, by omega⟩
      · exact ⟨false, by omega⟩
    refine ⟨F, G, Of, Og, c, b, hF, hG, rfl, hOf, hOg, hOfu, hOgu, ?_⟩
    refine mem_filter.2 ⟨by simp [hOfC, hOgC], ?_, ?_⟩
    · dsimp only
      have h1 : (endsE Of Og c).card ≤ 2 * (sep Of Og c).card := by
        have := card_union_le ((sep Of Og c).image Prod.fst) ((sep Of Og c).image Prod.snd)
        have h1 := card_image_le (s := sep Of Og c) (f := Prod.fst)
        have h2 := card_image_le (s := sep Of Og c) (f := Prod.snd)
        unfold endsE
        omega
      have h2 : ((sep Of Og c).card : ℝ) ≤ 2 * (1 + δ) * W n * D * Nat.log 2 D / n := by
        rw [le_div_iff₀ hn0]
        have h3 : ((n : ℝ)) * (sep Of Og c).card
            ≤ ((Tset Of).card + (Tset Og).card) * D * Nat.log 2 D := by exact_mod_cast hc
        have h4 : ((Tset Of).card : ℝ) + (Tset Og).card ≤ 2 * (1 + δ) * W n := by linarith
        have h5 := mul_le_mul_of_nonneg_right h4
          (show (0 : ℝ) ≤ D * Nat.log 2 D by positivity)
        linarith
      have h6 : ((endsE Of Og c).card : ℝ) ≤ 2 * (sep Of Og c).card := by exact_mod_cast h1
      linarith
    · dsimp only
      have h1 := two_mul_card_res Of Og c
      have h2 : ((4 * (res Of Og c b).card : ℕ) : ℝ) ≤ (Tset Of).card + (Tset Og).card := by
        exact_mod_cast (show 4 * (res Of Og c b).card
          ≤ (Tset Of).card + (Tset Og).card by omega)
      push_cast at h2
      rw [hr]
      linarith
  choose! F G Of Og c b hF hG hU hOf hOg hOfu hOgu hmem using hrep
  set code : Finset (Finset (Fin n)) →
      (Σ _ : Finset (Finset (Fin n)) × Finset (Finset (Fin n)) × Fin n × Bool,
        Finset (Finset (Fin n)) × Finset (Finset (Fin n))) := fun U =>
    ⟨(Of U, Og U, c U, b U),
      ((endsE (Of U) (Og U) (c U)).filter fun X => X ∈ F U ∧ X ∉ G U,
        (res (Of U) (Og U) (c U) (b U)).filter fun X => X ∈ F U ∧ X ∉ G U)⟩ with hcode
  have hmaps : ∀ U ∈ good, code U ∈ K := fun U hUg =>
    mem_sigma.2 ⟨hmem U hUg, mem_product.2
      ⟨mem_powerset.2 (filter_subset _ _), mem_powerset.2 (filter_subset _ _)⟩⟩
  have hinj : Set.InjOn code good := by
    intro U hUg V hVg h
    rw [mem_coe] at hUg hVg
    simp only [hcode, Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := h
    rw [← h1, ← h2, ← h3] at h5
    rw [← h1, ← h2, ← h3, ← h4] at h6
    have hmU : IsMaxKUnion 2 (F U ∪ G U) := hU U hUg ▸ (mem_filter.1 hUg).2
    have hmV : IsMaxKUnion 2 (F V ∪ G V) := hU V hVg ▸ (mem_filter.1 hVg).2
    have hOfV : Of U ⊆ F V := h1 ▸ hOf V hVg
    have hOgV : Og U ⊆ G V := h2 ▸ hOg V hVg
    have hdata : ∀ (S A B : Finset (Finset (Fin n))) (A' B' : Finset (Finset (Fin n))),
        (S.filter fun X => X ∈ A ∧ X ∉ B) = (S.filter fun X => X ∈ A' ∧ X ∉ B') →
        ∀ X ∈ S, ((X ∈ A ∧ X ∉ B) ↔ (X ∈ A' ∧ X ∉ B')) := by
      intro S A B A' B' h X hX
      have := Finset.ext_iff.1 h X
      simpa only [mem_filter, hX, true_and] using this
    have hE := hdata _ _ _ _ _ h5
    have hR := hdata _ _ _ _ _ h6
    have hred : ∀ X : Finset (Fin n), decide (c U ∈ X) = b U →
        ((X ∈ F U ∧ X ∉ G U) ↔ (X ∈ F V ∧ X ∉ G V)) := by
      intro X hX
      have one : ∀ A B A' B' : Finset (Finset (Fin n)), IsDual A → IsDual B → IsDual B' →
          Of U ⊆ A → Og U ⊆ B → Of U ⊆ A' → Og U ⊆ B' →
          X ∈ A → X ∉ B → ¬ (X ∈ Tset (Of U) ∨ X ∈ Tset (Og U)) → X ∈ A' ∧ X ∉ B' := by
        intro A B A' B' dA dB dB' a1 a2 a3 a4 hXA hXB hT
        rw [not_or, mem_Tset, mem_Tset] at hT
        have p : X ∈ Of U := by
          by_contra p
          exact (dA.2 X).1 (a1 (not_not.1 fun q => hT.1 ⟨p, q⟩)) hXA
        have q : Xᶜ ∈ Og U := by
          by_contra q
          exact hXB (a2 (not_not.1 fun p' => hT.2 ⟨p', q⟩))
        exact ⟨a3 p, (dB'.2 X).1 (a4 q)⟩
      by_cases hT : X ∈ Tset (Of U) ∨ X ∈ Tset (Og U)
      · have hmemres : ∀ A B : Finset (Finset (Fin n)), IsDual A → Of U ⊆ A → Og U ⊆ B →
            X ∈ A → X ∉ B → X ∈ res (Of U) (Og U) (c U) (b U) := by
          intro A B dA a1 a2 hXA hXB
          exact mem_filter.2 ⟨mem_univ _, hX, hT, fun h => (dA.2 X).1 (a1 h) hXA,
            fun h => hXB (a2 h)⟩
        constructor
        · intro h
          exact (hR X (hmemres _ _ (hF U hUg) (hOf U hUg) (hOg U hUg) h.1 h.2)).1 h
        · intro h
          exact (hR X (hmemres _ _ (hF V hVg) hOfV hOgV h.1 h.2)).2 h
      · exact ⟨fun h => one _ _ _ _ (hF U hUg) (hG U hUg) (hG V hVg) (hOf U hUg) (hOg U hUg)
            hOfV hOgV h.1 h.2 hT,
          fun h => one _ _ _ _ (hF V hVg) (hG V hVg) (hG U hUg) hOfV hOgV (hOf U hUg)
            (hOg U hUg) h.1 h.2 hT⟩
    have hblue : ∀ X : Finset (Fin n), decide (c U ∈ X) = b U →
        ((X ∈ G U ∧ X ∉ F U) ↔ (X ∈ G V ∧ X ∉ F V)) := by
      intro X hX
      constructor
      · exact blue_agree hn2 (hF U hUg) (hG U hUg) (hF V hVg) (hG V hVg)
          hmU hmV (hOfu U hUg) (hOgu U hUg) hOfV hOgV (hOf U hUg) (hOg U hUg) (c U) (b U) hE hred
          X hX
      · exact blue_agree hn2 (hF V hVg) (hG V hVg) (hF U hUg) (hG U hUg)
          hmV hmU (hOfu U hUg) (hOgu U hUg) (hOf U hUg) (hOg U hUg) hOfV hOgV (c U) (b U)
          (fun X h => (hE X h).symm) (fun X h => (hred X h).symm) X hX
    have swap : ∀ (A B : Finset (Finset (Fin n))), IsDual A → IsDual B → ∀ X,
        ((X ∈ A ∧ X ∉ B) ↔ (Xᶜ ∈ B ∧ Xᶜ ∉ A)) := by
      intro A B dA dB X
      rw [dA.2, dB.2, not_not, and_comm]
    have hside : ∀ X : Finset (Fin n), decide (c U ∈ X) ≠ b U → decide (c U ∈ Xᶜ) = b U := by
      intro X hX
      rw [show decide (c U ∈ Xᶜ) = !decide (c U ∈ X) by simp [mem_compl]]
      revert hX
      cases decide (c U ∈ X) <;> cases b U <;> simp
    have hred' : ∀ X : Finset (Fin n), (X ∈ F U ∧ X ∉ G U) ↔ (X ∈ F V ∧ X ∉ G V) := by
      intro X
      by_cases hX : decide (c U ∈ X) = b U
      · exact hred X hX
      · rw [swap _ _ (hF U hUg) (hG U hUg), swap _ _ (hF V hVg) (hG V hVg)]
        exact hblue _ (hside X hX)
    have hblue' : ∀ X : Finset (Fin n), (X ∈ G U ∧ X ∉ F U) ↔ (X ∈ G V ∧ X ∉ F V) := by
      intro X
      rw [swap _ _ (hG U hUg) (hF U hUg), swap _ _ (hG V hVg) (hF V hVg)]
      exact hred' _
    have incl : ∀ A B A' : Finset (Finset (Fin n)), IsDual A → IsDual B → IsDual A' →
        IsMaxKUnion 2 (A ∪ B) → (∀ X, X ∈ A → X ∉ B → X ∈ A') → A ⊆ A' := by
      intro A B A' dA dB dA' hmAB h Y hY
      obtain ⟨X, hXY, hXA, hXB⟩ := generated_by_private hcard dA dB hmAB hY
      exact dA'.1 hXY (h X hXA hXB)
    have hsubUV : F U ∪ G U ⊆ F V ∪ G V := by
      refine union_subset_union ?_ ?_
      · exact incl _ _ _ (hF U hUg) (hG U hUg) (hF V hVg) hmU
          fun X h1 h2 => ((hred' X).1 ⟨h1, h2⟩).1
      · exact incl _ _ _ (hG U hUg) (hF U hUg) (hG V hVg)
          (union_comm (F U) (G U) ▸ hmU) fun X h1 h2 => ((hblue' X).1 ⟨h1, h2⟩).1
    rw [hU U hUg, hU V hVg]
    exact (hmU.2 _ hmV.1 hsubUV).symm
  have hM : M 2 n ≤ K.card := by
    unfold M unionCount
    exact card_le_card_of_injOn code hmaps hinj
  have hMpos : 0 < M 2 n := by
    unfold M
    exact unionCount_pos (by norm_num) hcard
  have hKpos : 0 < K.card := hMpos.trans_le hM
  have hbne : base.Nonempty := by
    obtain ⟨x, hx⟩ := card_pos.1 hKpos
    exact ⟨x.1, (mem_sigma.1 hx).1⟩
  have hCpos : 0 < C.card := by
    obtain ⟨k, hk⟩ := hbne
    exact card_pos.2 ⟨_, (mem_product.1 (mem_filter.1 hk).1).1⟩
  have hKle : (K.card : ℝ) ≤ (C.card : ℝ) * C.card * n * 2 * (2 : ℝ) ^ (e + r) := by
    have h1 : (K.card : ℝ) ≤ base.card * (2 : ℝ) ^ (e + r) := by
      rw [hK, card_sigma, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun k hk => ?_
      have h := (mem_filter.1 hk).2
      rw [card_product, card_powerset, card_powerset, ← pow_add, Nat.cast_pow, Nat.cast_ofNat,
        ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      exact add_le_add h.1 h.2
    have h2 : base.card ≤ C.card * C.card * n * 2 := by
      refine (card_filter_le _ _).trans (le_of_eq ?_)
      rw [card_product, card_product, card_product, card_univ, Fintype.card_fin, card_univ,
        Fintype.card_bool]
      ring
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast h2
  have hC0 : (0 : ℝ) < C.card := by exact_mod_cast hCpos
  have h1 : Real.logb 2 (M 2 n) ≤ 2 * Real.logb 2 C.card + Real.logb 2 n + 1 + (e + r) := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by exact_mod_cast hMpos)
      (le_trans (Nat.cast_le.2 hM) hKle)
    have hCC : (C.card : ℝ) * C.card ≠ 0 := mul_ne_zero hC0.ne' hC0.ne'
    have hCn : (C.card : ℝ) * C.card * n ≠ 0 := mul_ne_zero hCC hn0.ne'
    have h2e : (2 : ℝ) ^ (e + r) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    rw [Real.logb_mul (mul_ne_zero hCn two_ne_zero) h2e, Real.logb_mul hCn two_ne_zero,
      Real.logb_mul hCC hn0.ne', Real.logb_mul hC0.ne' hC0.ne',
      Real.logb_self_eq_one (by norm_num), Real.logb_rpow (by norm_num) (by norm_num)] at h
    linarith
  have h2 : Real.logb 2 n + 1 ≤ δ * W n := by
    have h3 : Real.logb 2 n ≤ 2 * Real.log n := by
      have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      have := Real.log_two_gt_d9
      rw [Real.logb, div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * Real.log 2 by linarith) hl
      linarith
    have h4 : (n : ℝ) ≤ W n := by
      have := Nat.choose_le_middle 1 n
      rw [Nat.choose_one_right] at this
      unfold W
      exact_mod_cast this
    have h5 := mul_le_mul_of_nonneg_left h4 hδ0.le
    linarith
  have h3 : e ≤ 16 * (1 + δ) * δ * W n := by
    have h4 : (Nat.log 2 D : ℝ) ≤ 2 * (Real.log D + 1) := by
      have h5 := Real.natLog_le_logb D 2
      have hl : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast hD1)
      have := Real.log_two_gt_d9
      refine h5.trans ?_
      rw [Nat.cast_ofNat, Real.logb, div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * Real.log 2 by linarith)
        (show 0 ≤ Real.log D + 1 by linarith)
      linarith
    have h6 : (D : ℝ) * Nat.log 2 D / n ≤ 4 * δ := by
      have h7 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) D)
      have h8 := div_le_div_of_nonneg_right h7 hn0.le
      have h9 : (D : ℝ) * (2 * (Real.log D + 1)) / n = 2 * (D * (Real.log D + 1) / n) := by ring
      linarith
    have h10 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 4 * (1 + δ) * (W n : ℝ) by positivity)
    have h11 : e = 4 * (1 + δ) * W n * (D * Nat.log 2 D / n) := by rw [he]; ring
    linarith
  have h12 : 2 * δ + δ + 16 * (1 + δ) * δ + (1 + δ) / 2 ≤ 1 / 2 + ε := by
    have := mul_le_mul_of_nonneg_right hδ1 hδ0.le
    linarith
  have h13 := mul_le_mul_of_nonneg_right h12 hW0
  linarith

end Upper

end ErdosKleitmanMaximalUnions
