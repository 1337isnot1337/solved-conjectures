import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The finite product probability space of `G(n,p)`: independent Bernoulli coordinates
indexed by the unordered pairs of distinct vertices. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Finset

namespace BrownCameronStability

/-- Unordered pairs of distinct vertices of `Fin n`. -/
abbrev Pairs (n : ℕ) := {z : Sym2 (Fin n) // ¬ z.IsDiag}

/-- Sample space: an edge indicator for each pair. -/
abbrev Omega (n : ℕ) := Pairs n → Bool

variable {n : ℕ}

/-- Product weight of an outcome. -/
noncomputable def wt (p : ℝ) (ω : Omega n) : ℝ := ∏ e, if ω e then p else 1 - p

/-- Expectation. -/
noncomputable def ex (p : ℝ) (f : Omega n → ℝ) : ℝ := ∑ ω, wt p ω * f ω

open Classical in
/-- Indicator of an event. -/
noncomputable def ind (A : Omega n → Prop) (ω : Omega n) : ℝ := if A ω then 1 else 0

/-- Probability of an event. -/
noncomputable def pr (p : ℝ) (A : Omega n → Prop) : ℝ := ex p (ind A)

section Generic

variable {p : ℝ}

lemma ind_nonneg (A : Omega n → Prop) (ω : Omega n) : 0 ≤ ind A ω := by
  unfold ind; split_ifs <;> norm_num

lemma ind_le_one (A : Omega n → Prop) (ω : Omega n) : ind A ω ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma ind_of {A : Omega n → Prop} {ω : Omega n} (h : A ω) : ind A ω = 1 := by
  unfold ind; simp [h]

lemma ind_of_not {A : Omega n → Prop} {ω : Omega n} (h : ¬ A ω) : ind A ω = 0 := by
  unfold ind; simp [h]

lemma wt_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (ω : Omega n) : 0 ≤ wt p ω := by
  unfold wt
  apply Finset.prod_nonneg
  intro e _
  split_ifs <;> linarith

lemma sum_wt (p : ℝ) : ∑ ω : Omega n, wt p ω = 1 := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Pairs n => (Finset.univ : Finset Bool))
    (fun _ b => if b then p else 1 - p)
  rw [Fintype.piFinset_univ] at h
  unfold wt
  rw [← h]
  simp

lemma ex_add (f g : Omega n → ℝ) : ex p (fun ω => f ω + g ω) = ex p f + ex p g := by
  unfold ex; rw [← Finset.sum_add_distrib]; congr 1; ext ω; ring

lemma ex_smul (c : ℝ) (f : Omega n → ℝ) : ex p (fun ω => c * f ω) = c * ex p f := by
  unfold ex; rw [Finset.mul_sum]; congr 1; ext ω; ring

lemma ex_sub (f g : Omega n → ℝ) : ex p (fun ω => f ω - g ω) = ex p f - ex p g := by
  unfold ex; rw [← Finset.sum_sub_distrib]; congr 1; ext ω; ring

lemma ex_const (c : ℝ) : ex p (fun _ : Omega n => c) = c := by
  unfold ex; rw [← Finset.sum_mul, sum_wt, one_mul]

lemma ex_sum {ι : Type*} (s : Finset ι) (f : ι → Omega n → ℝ) :
    ex p (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, ex p (f i) := by
  unfold ex
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma ex_mono (hp : 0 ≤ p) (hp1 : p ≤ 1) {f g : Omega n → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    ex p f ≤ ex p g := by
  unfold ex
  apply Finset.sum_le_sum
  intro ω _
  exact mul_le_mul_of_nonneg_left (h ω) (wt_nonneg hp hp1 ω)

lemma ex_congr {f g : Omega n → ℝ} (h : ∀ ω, f ω = g ω) : ex p f = ex p g := by
  unfold ex; congr 1; ext ω; rw [h]

lemma pr_congr {A B : Omega n → Prop} (h : ∀ ω, A ω ↔ B ω) : pr p A = pr p B := by
  have : A = B := funext fun ω => propext (h ω)
  subst this; rfl

lemma pr_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (A : Omega n → Prop) : 0 ≤ pr p A := by
  have := ex_mono hp hp1 (f := fun _ => (0:ℝ)) (g := ind A) (fun ω => ind_nonneg A ω)
  rwa [ex_const] at this

lemma pr_le_one (hp : 0 ≤ p) (hp1 : p ≤ 1) (A : Omega n → Prop) : pr p A ≤ 1 := by
  have := ex_mono hp hp1 (f := ind A) (g := fun _ => (1:ℝ)) (fun ω => ind_le_one A ω)
  rwa [ex_const] at this

lemma pr_mono (hp : 0 ≤ p) (hp1 : p ≤ 1) {A B : Omega n → Prop} (h : ∀ ω, A ω → B ω) :
    pr p A ≤ pr p B := by
  apply ex_mono hp hp1
  intro ω
  by_cases hA : A ω
  · rw [ind_of hA, ind_of (h ω hA)]
  · rw [ind_of_not hA]; exact ind_nonneg _ _

lemma pr_true : pr p (fun _ : Omega n => True) = 1 := by
  unfold pr
  rw [← ex_const (p := p) (n := n) 1]
  apply ex_congr; intro ω; exact ind_of trivial

lemma pr_not (A : Omega n → Prop) : pr p (fun ω => ¬ A ω) = 1 - pr p A := by
  unfold pr
  rw [← ex_const (p := p) (n := n) 1, ← ex_sub]
  apply ex_congr; intro ω
  by_cases h : A ω
  · rw [ind_of h, ind_of_not (by simpa using h)]; ring
  · rw [ind_of_not h, ind_of (show ¬ A ω from h)]; ring

lemma pr_or_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (A B : Omega n → Prop) :
    pr p (fun ω => A ω ∨ B ω) ≤ pr p A + pr p B := by
  unfold pr
  rw [← ex_add]
  apply ex_mono hp hp1
  intro ω
  by_cases hA : A ω
  · rw [ind_of (Or.inl hA), ind_of hA]; linarith [ind_nonneg B ω]
  · by_cases hB : B ω
    · rw [ind_of (Or.inr hB), ind_of hB]; linarith [ind_nonneg A ω]
    · rw [ind_of_not (by tauto), ind_of_not hA, ind_of_not hB]; norm_num

/-- Markov's inequality for a nonnegative variable at level `c > 0`. -/
lemma markov (hp : 0 ≤ p) (hp1 : p ≤ 1) (f : Omega n → ℝ) (hf : ∀ ω, 0 ≤ f ω) {c : ℝ}
    (hc : 0 < c) : pr p (fun ω => c ≤ f ω) ≤ ex p f / c := by
  rw [le_div_iff₀ hc]
  unfold pr
  rw [mul_comm, ← ex_smul]
  apply ex_mono hp hp1
  intro ω
  by_cases h : c ≤ f ω
  · rw [ind_of h]; linarith
  · rw [ind_of_not h]; nlinarith [hf ω]

/-- Chebyshev's inequality. -/
lemma chebyshev (hp : 0 ≤ p) (hp1 : p ≤ 1) (f : Omega n → ℝ) (m : ℝ) {c : ℝ} (hc : 0 < c) :
    pr p (fun ω => c ≤ |f ω - m|) ≤ ex p (fun ω => (f ω - m) ^ 2) / c ^ 2 := by
  have h := markov hp hp1 (fun ω => (f ω - m) ^ 2) (fun ω => sq_nonneg _) (pow_pos hc 2)
  refine le_trans (pr_mono hp hp1 ?_) h
  intro ω hω
  have h0 : 0 ≤ c := hc.le
  calc c ^ 2 ≤ |f ω - m| ^ 2 := pow_le_pow_left₀ h0 hω 2
    _ = (f ω - m) ^ 2 := sq_abs _

/-- An event depends only on the coordinates outside `F`. -/
def DepOutside (F : Finset (Pairs n)) (A : Omega n → Prop) : Prop :=
  ∀ ω ω' : Omega n, (∀ e, e ∉ F → ω e = ω' e) → (A ω ↔ A ω')

/-- Flipping one coordinate. -/
def flip (e : Pairs n) (ω : Omega n) : Omega n := Function.update ω e (!ω e)

lemma flip_flip (e : Pairs n) (ω : Omega n) : flip e (flip e ω) = ω := by
  unfold flip
  ext e'
  by_cases h : e' = e
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- Single-coordinate independence. -/
lemma pr_coord_false_and (p : ℝ) (e : Pairs n) (B : Omega n → Prop)
    (hB : ∀ ω, B ω ↔ B (flip e ω)) :
    pr p (fun ω => ω e = false ∧ B ω) = (1 - p) * pr p B := by
  classical
  let τ : Equiv.Perm (Omega n) :=
    { toFun := flip e, invFun := flip e, left_inv := flip_flip e, right_inv := flip_flip e }
  set R : Omega n → ℝ := fun ω => ∏ e' ∈ Finset.univ.erase e, if ω e' then p else 1 - p with hR
  have hwt : ∀ ω, wt p ω = (if ω e then p else 1 - p) * R ω := by
    intro ω; unfold wt; rw [hR]
    exact (Finset.mul_prod_erase _ (fun e' => if ω e' then p else 1 - p) (Finset.mem_univ e)).symm
  have hRflip : ∀ ω, R (flip e ω) = R ω := by
    intro ω; rw [hR]; simp only
    apply Finset.prod_congr rfl
    intro e' he'
    have hne : e' ≠ e := Finset.ne_of_mem_erase he'
    simp [flip, Function.update_of_ne hne]
  have hflip_e : ∀ ω, flip e ω e = !ω e := by intro ω; simp [flip]
  -- the two halves
  set Sf := ∑ ω, wt p ω * ind (fun ω => ω e = false ∧ B ω) ω with hSf
  set St := ∑ ω, wt p ω * ind (fun ω => ω e = true ∧ B ω) ω with hSt
  have hsplit : pr p B = Sf + St := by
    unfold pr ex
    rw [hSf, hSt, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    rw [← mul_add]
    congr 1
    cases hω : ω e
    · by_cases hb : B ω
      · rw [ind_of hb, ind_of ⟨hω, hb⟩, ind_of_not (by simp [hω])]; ring
      · rw [ind_of_not hb, ind_of_not (by tauto), ind_of_not (by tauto)]; ring
    · by_cases hb : B ω
      · rw [ind_of hb, ind_of_not (by simp [hω]), ind_of ⟨hω, hb⟩]; ring
      · rw [ind_of_not hb, ind_of_not (by tauto), ind_of_not (by tauto)]; ring
  have hSt' : St = ∑ ω, wt p (flip e ω) * ind (fun ω => ω e = false ∧ B ω) ω := by
    rw [hSt]
    refine (Fintype.sum_equiv τ _ _ ?_).symm
    intro ω
    show wt p (flip e ω) * ind (fun ω => ω e = false ∧ B ω) ω =
      wt p (flip e ω) * ind (fun ω => ω e = true ∧ B ω) (flip e ω)
    congr 1
    unfold ind
    congr 1
    apply propext
    show (ω e = false ∧ B ω) ↔ (flip e ω e = true ∧ B (flip e ω))
    rw [hflip_e, ← hB]
    cases ω e <;> simp
  have key : (1 - p) * St = p * Sf := by
    rw [hSt', hSf, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : ω e = false ∧ B ω
    · rw [ind_of h, hwt, hwt, hRflip, hflip_e, h.1]; simp; ring
    · rw [ind_of_not h]; ring
  unfold pr ex at hsplit ⊢
  rw [hsplit]
  show Sf = (1 - p) * (Sf + St)
  linarith

/-- **Independence of disjoint edge sets.** -/
theorem pr_absent_and (p : ℝ) (F : Finset (Pairs n)) (A : Omega n → Prop)
    (hA : DepOutside F A) :
    pr p (fun ω => (∀ e ∈ F, ω e = false) ∧ A ω) = (1 - p) ^ F.card * pr p A := by
  classical
  induction F using Finset.induction_on generalizing A with
  | empty => simp
  | insert e F heF ih =>
    have hA' : DepOutside F A := by
      intro ω ω' h
      apply hA
      intro e' he'
      apply h
      intro hm; exact he' (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem heF, pow_succ, mul_comm ((1 - p) ^ F.card), mul_assoc,
      ← ih A hA']
    rw [← pr_coord_false_and p e]
    · apply pr_congr
      intro ω
      simp only [Finset.mem_insert, forall_eq_or_imp]
      tauto
    · intro ω
      have hagree : ∀ e', e' ∉ insert e F → ω e' = flip e ω e' := by
        intro e' he'
        have hne : e' ≠ e := fun h => he' (h ▸ Finset.mem_insert_self e F)
        simp [flip, Function.update_of_ne hne]
      have hF : ∀ e' ∈ F, flip e ω e' = ω e' := by
        intro e' he'
        have hne : e' ≠ e := fun h => heF (h ▸ he')
        simp [flip, Function.update_of_ne hne]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun e' he' => by rw [hF e' he']; exact h1 e' he', (hA _ _ hagree).1 h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun e' he' => by rw [← hF e' he']; exact h1 e' he', (hA _ _ hagree).2 h2⟩

theorem pr_absent (p : ℝ) (F : Finset (Pairs n)) :
    pr p (fun ω => ∀ e ∈ F, ω e = false) = (1 - p) ^ F.card := by
  have := pr_absent_and p F (fun _ => True) (fun _ _ _ => Iff.rfl)
  rw [pr_true, mul_one] at this
  rw [← this]
  apply pr_congr; intro ω; simp

end Generic

section Graph

lemma ite_pos' {α : Type*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

lemma ite_neg' {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

variable {p : ℝ}

/-- The pairs of distinct vertices lying inside `S`. -/
def pairsOf (S : Finset (Fin n)) : Finset (Pairs n) :=
  Finset.univ.filter (fun e => ∀ v ∈ e.1, v ∈ S)

/-- `S` is independent in the outcome `ω`. -/
def IndepIn (ω : Omega n) (S : Finset (Fin n)) : Prop := ∀ e ∈ pairsOf S, ω e = false

lemma mem_pairsOf {S : Finset (Fin n)} {e : Pairs n} : e ∈ pairsOf S ↔ ∀ v ∈ e.1, v ∈ S := by
  simp [pairsOf]

lemma pairsOf_inter (S T : Finset (Fin n)) : pairsOf S ∩ pairsOf T = pairsOf (S ∩ T) := by
  ext e
  simp only [Finset.mem_inter, mem_pairsOf]
  exact ⟨fun h v hv => ⟨h.1 v hv, h.2 v hv⟩,
    fun h => ⟨fun v hv => (h v hv).1, fun v hv => (h v hv).2⟩⟩

lemma card_pairsOf (S : Finset (Fin n)) : (pairsOf S).card = S.card.choose 2 := by
  classical
  rw [← Sym2.card_image_offDiag S, ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext z
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, mem_pairsOf, Finset.mem_image,
    Finset.mem_offDiag, Prod.exists, Function.uncurry_apply_pair]
  induction z using Sym2.ind with
  | _ a b =>
  constructor
  · rintro ⟨⟨z, hz⟩, h, rfl⟩
    refine ⟨a, b, ⟨h a (Sym2.mem_mk_left a b), h b (Sym2.mem_mk_right a b), ?_⟩, rfl⟩
    intro hab; exact hz (Sym2.mk_isDiag_iff.mpr hab)
  · rintro ⟨x, y, ⟨hx, hy, hxy⟩, hxyab⟩
    refine ⟨⟨s(a, b), ?_⟩, ?_, rfl⟩
    · rw [← hxyab, Sym2.mk_isDiag_iff]; exact hxy
    · intro v hv
      have hv' : v ∈ s(a, b) := hv
      rw [Sym2.mem_iff] at hv'
      rcases Sym2.eq_iff.mp hxyab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hv' with rfl | rfl <;> assumption

lemma pairsOf_eq_empty {S : Finset (Fin n)} (h : S.card ≤ 1) : pairsOf S = ∅ := by
  rw [← Finset.card_eq_zero, card_pairsOf]
  rcases (show S.card = 0 ∨ S.card = 1 by omega) with h' | h' <;> rw [h'] <;> rfl

lemma card_pairsOf_union (S T : Finset (Fin n)) :
    (pairsOf S ∪ pairsOf T).card + (S ∩ T).card.choose 2 =
      S.card.choose 2 + T.card.choose 2 := by
  classical
  rw [← card_pairsOf, ← card_pairsOf, ← card_pairsOf, ← pairsOf_inter]
  exact Finset.card_union_add_card_inter _ _

/-- The `h`-subsets of the vertex set. -/
def kSets (n h : ℕ) : Finset (Finset (Fin n)) := Finset.powersetCard h Finset.univ

lemma card_kSets (n h : ℕ) : (kSets n h).card = n.choose h := by
  simp [kSets]

open Classical in
/-- The number of independent `h`-sets. -/
noncomputable def X (h : ℕ) (ω : Omega n) : ℕ := ((kSets n h).filter (fun S => IndepIn ω S)).card

lemma X_cast (h : ℕ) (ω : Omega n) :
    (X h ω : ℝ) = ∑ S ∈ kSets n h, ind (fun ω => IndepIn ω S) ω := by
  classical
  unfold X ind
  rw [Finset.card_filter]
  push_cast
  rfl

lemma pr_indep (p : ℝ) (S : Finset (Fin n)) :
    pr p (fun ω => IndepIn ω S) = (1 - p) ^ S.card.choose 2 := by
  rw [← card_pairsOf, ← pr_absent]
  rfl

lemma pr_indep_and (p : ℝ) (S T : Finset (Fin n)) :
    pr p (fun ω => IndepIn ω S ∧ IndepIn ω T) = (1 - p) ^ (pairsOf S ∪ pairsOf T).card := by
  classical
  rw [← pr_absent]
  apply pr_congr
  intro ω
  simp only [IndepIn, Finset.mem_union]
  constructor
  · rintro ⟨h1, h2⟩ e (he | he)
    · exact h1 e he
    · exact h2 e he
  · intro h; exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩

/-- The mean `binom(n,h) q^{binom(h,2)}`. -/
noncomputable def mu (n h : ℕ) (q : ℝ) : ℝ := (n.choose h : ℝ) * q ^ h.choose 2

lemma ex_X (p : ℝ) (h : ℕ) : ex p (fun ω : Omega n => (X h ω : ℝ)) = mu n h (1 - p) := by
  rw [ex_congr (fun ω => X_cast h ω), ex_sum]
  have : ∀ S ∈ kSets n h, ex p (ind (fun ω => IndepIn ω S)) = (1 - p) ^ h.choose 2 := by
    intro S hS
    have hc : S.card = h := (Finset.mem_powersetCard.mp hS).2
    rw [← hc]; exact pr_indep p S
  rw [Finset.sum_congr rfl this, Finset.sum_const, card_kSets, nsmul_eq_mul]
  rfl

lemma ind_and (A B : Omega n → Prop) (ω : Omega n) :
    ind A ω * ind B ω = ind (fun ω => A ω ∧ B ω) ω := by
  unfold ind; split_ifs <;> simp_all

lemma ex_X_sq (p : ℝ) (h : ℕ) : ex p (fun ω : Omega n => (X h ω : ℝ) ^ 2) =
    ∑ S ∈ kSets n h, ∑ T ∈ kSets n h, (1 - p) ^ (pairsOf S ∪ pairsOf T).card := by
  have e1 : ∀ ω, (X h ω : ℝ) ^ 2 = ∑ S ∈ kSets n h, ∑ T ∈ kSets n h,
      ind (fun ω => IndepIn ω S ∧ IndepIn ω T) ω := by
    intro ω
    rw [X_cast, sq, Finset.sum_mul_sum]
    simp_rw [ind_and]
  rw [ex_congr e1, ex_sum]
  apply Finset.sum_congr rfl; intro S _
  rw [ex_sum]
  apply Finset.sum_congr rfl; intro T _
  exact pr_indep_and p S T

/-- Ordered pairs of distinct `h`-sets sharing at least two vertices. -/
noncomputable def D (p : ℝ) (n h : ℕ) : ℝ :=
  ∑ S ∈ kSets n h, ∑ T ∈ (kSets n h).filter (fun T => T ≠ S ∧ 2 ≤ (S ∩ T).card),
    (1 - p) ^ (pairsOf S ∪ pairsOf T).card

lemma D_nonneg (hp1 : p ≤ 1) (h : ℕ) : 0 ≤ D p n h := by
  unfold D
  apply Finset.sum_nonneg; intro S _
  apply Finset.sum_nonneg; intro T _
  apply pow_nonneg; linarith

lemma ex_X_sq_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℕ) :
    ex p (fun ω : Omega n => (X h ω : ℝ) ^ 2) ≤ mu n h (1 - p) ^ 2 + mu n h (1 - p) + D p n h := by
  classical
  have hq : 0 ≤ 1 - p := by linarith
  rw [ex_X_sq]
  have pt : ∀ S ∈ kSets n h, ∀ T ∈ kSets n h, (1 - p) ^ (pairsOf S ∪ pairsOf T).card ≤
      (if T = S then (1 - p) ^ h.choose 2 else 0) + (1 - p) ^ (2 * h.choose 2) +
      (if T ≠ S ∧ 2 ≤ (S ∩ T).card then (1 - p) ^ (pairsOf S ∪ pairsOf T).card else 0) := by
    intro S hS T hT
    have hSc : S.card = h := (Finset.mem_powersetCard.mp hS).2
    have hTc : T.card = h := (Finset.mem_powersetCard.mp hT).2
    have hu := card_pairsOf_union S T
    by_cases hTS : T = S
    · subst hTS
      rw [ite_pos' rfl, Finset.union_self, card_pairsOf, hTc, ite_neg' (by simp)]
      have : 0 ≤ (1 - p) ^ (2 * h.choose 2) := by positivity
      linarith
    · rw [ite_neg' hTS]
      by_cases h2 : 2 ≤ (S ∩ T).card
      · rw [ite_pos' ⟨hTS, h2⟩]
        have : 0 ≤ (1 - p) ^ (2 * h.choose 2) := by positivity
        linarith
      · rw [ite_neg' (by tauto)]
        have h01 : (S ∩ T).card ≤ 1 := by omega
        have hc0 : (S ∩ T).card.choose 2 = 0 := by
          rcases (show (S ∩ T).card = 0 ∨ (S ∩ T).card = 1 by omega) with h' | h' <;>
            rw [h'] <;> rfl
        rw [hc0, hSc, hTc, add_zero] at hu
        rw [hu, two_mul]
        linarith
  calc ∑ S ∈ kSets n h, ∑ T ∈ kSets n h, (1 - p) ^ (pairsOf S ∪ pairsOf T).card
      ≤ ∑ S ∈ kSets n h, ∑ T ∈ kSets n h,
        ((if T = S then (1 - p) ^ h.choose 2 else 0) + (1 - p) ^ (2 * h.choose 2) +
        (if T ≠ S ∧ 2 ≤ (S ∩ T).card then (1 - p) ^ (pairsOf S ∪ pairsOf T).card else 0)) := by
        apply Finset.sum_le_sum; intro S hS
        apply Finset.sum_le_sum; intro T hT
        exact pt S hS T hT
    _ = mu n h (1 - p) ^ 2 + mu n h (1 - p) + D p n h := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, card_kSets,
          nsmul_eq_mul, D, Finset.sum_filter]
        rw [Finset.sum_ite_of_true (fun S hS => hS)]
        simp only [Finset.sum_const, card_kSets, nsmul_eq_mul, mu]
        rw [pow_mul']
        ring

lemma ex_X_var_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℕ) :
    ex p (fun ω : Omega n => ((X h ω : ℝ) - mu n h (1 - p)) ^ 2) ≤ mu n h (1 - p) + D p n h := by
  have e : ∀ ω : Omega n, ((X h ω : ℝ) - mu n h (1 - p)) ^ 2 =
      (X h ω : ℝ) ^ 2 + (-(2 * mu n h (1 - p)) * (X h ω : ℝ) + mu n h (1 - p) ^ 2) := by
    intro ω; ring
  rw [ex_congr e, ex_add, ex_add, ex_smul, ex_const, ex_X]
  have := ex_X_sq_le hp0 hp1 h (n := n)
  nlinarith

/-- Chebyshev concentration for the count of independent `h`-sets. -/
lemma pr_X_dev (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hmu : 0 < mu n h (1 - p)) :
    pr p (fun ω : Omega n => ε * mu n h (1 - p) ≤ |(X h ω : ℝ) - mu n h (1 - p)|) ≤
      (mu n h (1 - p) + D p n h) / (ε * mu n h (1 - p)) ^ 2 := by
  refine le_trans (chebyshev hp0 hp1 _ _ (mul_pos hε hmu)) ?_
  apply div_le_div_of_nonneg_right (ex_X_var_le hp0 hp1 h) (by positivity)

/-- Markov for the number of independent `h`-sets. -/
lemma pr_X_pos (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℕ) :
    pr p (fun ω : Omega n => 1 ≤ X h ω) ≤ mu n h (1 - p) := by
  have := markov hp0 hp1 (fun ω : Omega n => (X h ω : ℝ)) (fun ω => by positivity) one_pos
  rw [div_one, ex_X] at this
  refine le_trans (le_of_eq ?_) this
  apply pr_congr; intro ω; simp


lemma pr_add_ind {A B C : Omega n → Prop} (h : ∀ ω, ind A ω = ind B ω + ind C ω) :
    pr p A = pr p B + pr p C := by
  unfold pr; rw [← ex_add]; exact ex_congr h

/-- **Avoidance recursion (Janson-type upper bound).** For every `k`,
`Pr(X_k = 0) ≤ (1 - s)^M + D_k` with `s = q^{binom(k,2)}`, `M = binom(n,k)` and `D_k` the sum
over ordered pairs of distinct `k`-sets sharing at least two vertices. -/
theorem pr_X_eq_zero_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    pr p (fun ω : Omega n => X k ω = 0) ≤
      (1 - (1 - p) ^ k.choose 2) ^ n.choose k + D p n k := by
  classical
  set K := kSets n k with hK
  set M := K.card with hMdef
  have hM : M = n.choose k := card_kSets n k
  set q := 1 - p with hqdef
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set s := q ^ k.choose 2 with hsdef
  have hs0 : 0 ≤ s := pow_nonneg hq0 _
  have hs1 : s ≤ 1 := pow_le_one₀ hq0 hq1
  let σ : Fin M → Finset (Fin n) := fun i => (K.equivFin.symm i).1
  have hσK : ∀ i, σ i ∈ K := fun i => (K.equivFin.symm i).2
  have hσinj : Function.Injective σ := fun i j h =>
    K.equivFin.symm.injective (Subtype.ext h)
  have hσc : ∀ i, (σ i).card = k := fun i => (Finset.mem_powersetCard.mp (hσK i)).2
  have reindex : ∀ f : Finset (Fin n) → ℝ, ∑ i : Fin M, f (σ i) = ∑ S ∈ K, f S := by
    intro f
    rw [← Finset.sum_coe_sort K]
    exact Fintype.sum_equiv K.equivFin.symm _ _ (fun i => rfl)
  let E : Fin M → Omega n → Prop := fun i ω => IndepIn ω (σ i)
  let A : ℕ → Omega n → Prop := fun m ω => ∀ j : Fin M, j.1 < m → ¬ E j ω
  let err : Fin M → ℝ := fun i => ∑ j : Fin M,
    if j < i ∧ 2 ≤ (σ j ∩ σ i).card then q ^ (pairsOf (σ i) ∪ pairsOf (σ j)).card else 0
  have err_nonneg : ∀ i, 0 ≤ err i := by
    intro i; apply Finset.sum_nonneg; intro j _; split_ifs <;> positivity
  have hstep : ∀ m (hm : m < M), pr p (A (m + 1)) ≤ (1 - s) * pr p (A m) + err ⟨m, hm⟩ := by
    intro m hm
    set i : Fin M := ⟨m, hm⟩ with hi
    -- splitting
    have hsplit : pr p (A m) = pr p (A (m + 1)) + pr p (fun ω => E i ω ∧ A m ω) := by
      apply pr_add_ind
      intro ω
      by_cases hA : A m ω
      · by_cases hE : E i ω
        · have h3 : ¬ A (m + 1) ω := fun h => h i (by simp [hi]) hE
          rw [ind_of (A := A m) hA, ind_of (A := fun ω => E i ω ∧ A m ω) ⟨hE, hA⟩,
            ind_of_not (A := A (m + 1)) h3]
          ring
        · have h3 : A (m + 1) ω := by
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
            · exact hA j hj
            · have : j = i := Fin.ext hj
              rw [this]; exact hE
          rw [ind_of (A := A m) hA, ind_of_not (A := fun ω => E i ω ∧ A m ω) (fun h => hE h.1),
            ind_of (A := A (m + 1)) h3]
          ring
      · have h3 : ¬ A (m + 1) ω := fun h => hA (fun j hj => h j (by omega))
        rw [ind_of_not (A := A m) hA, ind_of_not (A := fun ω => E i ω ∧ A m ω) (fun h => hA h.2),
          ind_of_not (A := A (m + 1)) h3]
        ring
    -- prior nonneighbours
    let A' : Omega n → Prop := fun ω => ∀ j : Fin M, j.1 < m → (σ j ∩ σ i).card ≤ 1 → ¬ E j ω
    have hindep : pr p (fun ω => E i ω ∧ A' ω) = s * pr p A' := by
      have h := pr_absent_and p (pairsOf (σ i)) A' (by
        intro ω ω' hagree
        have key : ∀ j : Fin M, (σ j ∩ σ i).card ≤ 1 → (E j ω ↔ E j ω') := by
          intro j hj
          have hdisj : ∀ e ∈ pairsOf (σ j), e ∉ pairsOf (σ i) := by
            intro e he he'
            have : e ∈ pairsOf (σ j) ∩ pairsOf (σ i) := Finset.mem_inter.mpr ⟨he, he'⟩
            rw [pairsOf_inter, pairsOf_eq_empty hj] at this
            simp at this
          simp only [E, IndepIn]
          constructor
          · intro h e he; rw [← hagree e (hdisj e he)]; exact h e he
          · intro h e he; rw [hagree e (hdisj e he)]; exact h e he
        simp only [A']
        constructor
        · intro h j hj h1 hE; exact h j hj h1 ((key j h1).2 hE)
        · intro h j hj h1 hE; exact h j hj h1 ((key j h1).1 hE))
      rw [card_pairsOf, hσc] at h
      exact h
    have hAA' : pr p (A m) ≤ pr p A' := by
      apply pr_mono hp0 hp1
      intro ω h j hj _; exact h j hj
    have herr : pr p (fun ω => E i ω ∧ A' ω) ≤ pr p (fun ω => E i ω ∧ A m ω) + err i := by
      have hpt : ∀ ω, ind (fun ω => E i ω ∧ A' ω) ω ≤ ind (fun ω => E i ω ∧ A m ω) ω +
          ∑ j : Fin M, (if j < i ∧ 2 ≤ (σ j ∩ σ i).card then
            ind (fun ω => IndepIn ω (σ i) ∧ IndepIn ω (σ j)) ω else 0) := by
        intro ω
        have hsum0 : 0 ≤ ∑ j : Fin M, (if j < i ∧ 2 ≤ (σ j ∩ σ i).card then
            ind (fun ω => IndepIn ω (σ i) ∧ IndepIn ω (σ j)) ω else 0) := by
          apply Finset.sum_nonneg; intro j _; split_ifs
          · exact ind_nonneg _ _
          · exact le_refl _
        by_cases h1 : E i ω ∧ A' ω
        · by_cases h2 : A m ω
          · rw [ind_of h1, ind_of ⟨h1.1, h2⟩]; linarith
          · rw [ind_of h1]
            simp only [A, not_forall, not_not] at h2
            obtain ⟨j, hj, hEj⟩ := h2
            have hj2 : 2 ≤ (σ j ∩ σ i).card := by
              by_contra hc; exact h1.2 j hj (by omega) hEj
            have hji : j < i := by
              rw [Fin.lt_def]; simpa [hi] using hj
            have : (1 : ℝ) ≤ ∑ j : Fin M, (if j < i ∧ 2 ≤ (σ j ∩ σ i).card then
                ind (fun ω => IndepIn ω (σ i) ∧ IndepIn ω (σ j)) ω else 0) := by
              have hle := Finset.single_le_sum (f := fun j : Fin M =>
                (if j < i ∧ 2 ≤ (σ j ∩ σ i).card then
                ind (fun ω => IndepIn ω (σ i) ∧ IndepIn ω (σ j)) ω else 0))
                (fun j _ => by split_ifs; exact ind_nonneg _ _; exact le_refl _)
                (Finset.mem_univ j)
              rw [ite_pos' ⟨hji, hj2⟩, ind_of ⟨h1.1, hEj⟩] at hle
              exact hle
            linarith [ind_nonneg (fun ω => E i ω ∧ A m ω) ω]
        · rw [ind_of_not h1]
          linarith [ind_nonneg (fun ω => E i ω ∧ A m ω) ω]
      have := ex_mono hp0 hp1 hpt
      rw [ex_add, ex_sum] at this
      refine le_trans this (le_of_eq ?_)
      unfold pr
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      split_ifs
      · exact pr_indep_and p (σ i) (σ j)
      · exact ex_const 0
    have hA'0 : 0 ≤ pr p A' := pr_nonneg hp0 hp1 _
    nlinarith
  -- iterate
  have hiter : ∀ m (hm : m ≤ M), pr p (A m) ≤ (1 - s) ^ m +
      ∑ i : Fin M, (if i.1 < m then err i else 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      have : pr p (A 0) = 1 := by
        rw [← pr_true (p := p) (n := n)]
        apply pr_congr; intro ω; simp [A]
      rw [this]; simp
    | succ m ih =>
      intro hm
      have hm' : m < M := by omega
      have h1 := hstep m hm'
      have h2 := ih (by omega)
      have hsplit : ∑ i : Fin M, (if i.1 < m + 1 then err i else 0) =
          ∑ i : Fin M, (if i.1 < m then err i else 0) + err ⟨m, hm'⟩ := by
        have : ∀ i : Fin M, (if i.1 < m + 1 then err i else 0) =
            (if i.1 < m then err i else 0) + (if ⟨m, hm'⟩ = i then err i else 0) := by
          intro i
          by_cases h : i.1 < m
          · rw [ite_pos' (by omega), ite_pos' h, ite_neg' (by intro h'; rw [← h'] at h; simp at h)]
            ring
          · by_cases h' : i.1 = m
            · have : (⟨m, hm'⟩ : Fin M) = i := Fin.ext h'.symm
              rw [ite_pos' (by omega), ite_neg' h, ite_pos' this]; ring
            · rw [ite_neg' (by omega), ite_neg' h, ite_neg' (by intro h''; rw [← h''] at h'; simp at h')]
              ring
        rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_ite_eq]
        simp
      have hsum0 : 0 ≤ ∑ i : Fin M, (if i.1 < m then err i else 0) := by
        apply Finset.sum_nonneg; intro i _; split_ifs
        · exact err_nonneg i
        · exact le_refl _
      rw [hsplit, pow_succ]
      have h1s : 0 ≤ 1 - s := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h2 h1s]
  have hfinal := hiter M le_rfl
  have hAM : pr p (fun ω : Omega n => X k ω = 0) = pr p (A M) := by
    apply pr_congr
    intro ω
    simp only [A, E, X, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h j _; exact h (hσK j)
    · intro h S hS
      obtain ⟨j, hj⟩ : ∃ j, σ j = S := ⟨K.equivFin ⟨S, hS⟩, by simp [σ]⟩
      rw [← hj]; exact h j j.2
  rw [hAM, ← hM]
  refine le_trans hfinal (add_le_add_right ?_ _)
  -- the error sum is at most D
  have hle : ∑ i : Fin M, (if i.1 < M then err i else 0) ≤
      ∑ i : Fin M, ∑ j : Fin M, (if σ j ≠ σ i ∧ 2 ≤ (σ i ∩ σ j).card then
        q ^ (pairsOf (σ i) ∪ pairsOf (σ j)).card else 0) := by
    apply Finset.sum_le_sum; intro i _
    rw [ite_pos' i.2]
    apply Finset.sum_le_sum; intro j _
    by_cases h : j < i ∧ 2 ≤ (σ j ∩ σ i).card
    · rw [ite_pos' h, ite_pos' ⟨fun he => (ne_of_lt h.1) (hσinj he), by
        rw [Finset.inter_comm]; exact h.2⟩]
    · rw [ite_neg' h]; split_ifs <;> positivity
  refine le_trans hle (le_of_eq ?_)
  unfold D
  rw [← reindex]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_filter]
  exact reindex (fun T => if T ≠ σ i ∧ 2 ≤ (σ i ∩ T).card then
    q ^ (pairsOf (σ i) ∪ pairsOf T).card else 0)

lemma card_overlap_le (h i : ℕ) (S : Finset (Fin n)) (hS : S.card = h) :
    ((kSets n h).filter (fun T => (S ∩ T).card = i)).card ≤ h.choose i * n.choose (h - i) := by
  classical
  have := Finset.card_le_card_of_injOn (fun T => (S ∩ T, T \ S))
    (s := (kSets n h).filter (fun T => (S ∩ T).card = i))
    (t := (S.powersetCard i) ×ˢ ((Finset.univ : Finset (Fin n)).powersetCard (h - i)))
    (by
      intro T hT
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, kSets, Finset.mem_powersetCard] at hT
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_left, hT.2⟩, Finset.subset_univ _, ?_⟩
      rw [Finset.card_sdiff, Finset.inter_comm] at *
      rw [hT.1.2, hT.2])
    (by
      intro T _ T' _ hTT'
      simp only [Prod.mk.injEq] at hTT'
      ext x
      constructor
      · intro hx
        by_cases hxS : x ∈ S
        · have : x ∈ S ∩ T := Finset.mem_inter.mpr ⟨hxS, hx⟩
          rw [hTT'.1] at this; exact (Finset.mem_inter.mp this).2
        · have : x ∈ T \ S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
          rw [hTT'.2] at this; exact (Finset.mem_sdiff.mp this).1
      · intro hx
        by_cases hxS : x ∈ S
        · have : x ∈ S ∩ T' := Finset.mem_inter.mpr ⟨hxS, hx⟩
          rw [← hTT'.1] at this; exact (Finset.mem_inter.mp this).2
        · have : x ∈ T' \ S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
          rw [← hTT'.2] at this; exact (Finset.mem_sdiff.mp this).1)
  simpa [Finset.card_product, Finset.card_powersetCard, hS] using this

/-- Grouping the overlap sum by intersection size. -/
theorem D_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℕ) :
    D p n h ≤ ∑ i ∈ Finset.Icc 2 (h - 1), (n.choose h : ℝ) * (h.choose i : ℝ) *
      (n.choose (h - i) : ℝ) * (1 - p) ^ (2 * h.choose 2 - i.choose 2) := by
  classical
  have hq0 : 0 ≤ 1 - p := by linarith
  unfold D
  have inner : ∀ S ∈ kSets n h,
      ∑ T ∈ (kSets n h).filter (fun T => T ≠ S ∧ 2 ≤ (S ∩ T).card),
        (1 - p) ^ (pairsOf S ∪ pairsOf T).card ≤
      ∑ i ∈ Finset.Icc 2 (h - 1), (h.choose i : ℝ) * (n.choose (h - i) : ℝ) *
        (1 - p) ^ (2 * h.choose 2 - i.choose 2) := by
    intro S hS
    have hSc : S.card = h := (Finset.mem_powersetCard.mp hS).2
    set F := (kSets n h).filter (fun T => T ≠ S ∧ 2 ≤ (S ∩ T).card) with hF
    have hmaps : ∀ T ∈ F, (S ∩ T).card ∈ Finset.Icc 2 (h - 1) := by
      intro T hT
      rw [hF, Finset.mem_filter] at hT
      have hTc : T.card = h := (Finset.mem_powersetCard.mp hT.1).2
      rw [Finset.mem_Icc]
      refine ⟨hT.2.2, ?_⟩
      have hle : (S ∩ T).card ≤ h := hSc ▸ Finset.card_le_card Finset.inter_subset_left
      by_contra hc
      have heq : (S ∩ T).card = S.card := by omega
      have h1 : S ∩ T = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2 : S ⊆ T := by rw [← h1]; exact Finset.inter_subset_right
      have h3 : S = T := Finset.eq_of_subset_of_card_le h2 (by omega)
      exact hT.2.1 h3.symm
    have hval : ∀ T ∈ F, (1 - p) ^ (pairsOf S ∪ pairsOf T).card =
        (1 - p) ^ (2 * h.choose 2 - (S ∩ T).card.choose 2) := by
      intro T hT
      rw [hF, Finset.mem_filter] at hT
      have hTc : T.card = h := (Finset.mem_powersetCard.mp hT.1).2
      have hu := card_pairsOf_union S T
      rw [hSc, hTc] at hu
      congr 1; omega
    rw [Finset.sum_congr rfl hval, ← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_le_sum
    intro i hi
    have hconst : ∀ T ∈ F.filter (fun T => (S ∩ T).card = i),
        (1 - p) ^ (2 * h.choose 2 - (S ∩ T).card.choose 2) =
          (1 - p) ^ (2 * h.choose 2 - i.choose 2) := by
      intro T hT; rw [(Finset.mem_filter.mp hT).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq0 _)
    have hsub : F.filter (fun T => (S ∩ T).card = i) ⊆
        (kSets n h).filter (fun T => (S ∩ T).card = i) := by
      intro T hT
      simp only [hF, Finset.mem_filter] at hT ⊢
      exact ⟨hT.1.1, hT.2⟩
    have := (Finset.card_le_card hsub).trans (card_overlap_le h i S hSc)
    exact_mod_cast this
  calc _ ≤ ∑ S ∈ kSets n h, ∑ i ∈ Finset.Icc 2 (h - 1), (h.choose i : ℝ) *
        (n.choose (h - i) : ℝ) * (1 - p) ^ (2 * h.choose 2 - i.choose 2) :=
        Finset.sum_le_sum inner
    _ = _ := by
        rw [Finset.sum_const, card_kSets, nsmul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring

end Graph

section Bridge

/-- The simple graph of an outcome. -/
def toGraph (ω : Omega n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {z | ∃ h : ¬ z.IsDiag, ω ⟨z, h⟩ = true}

lemma toGraph_adj_iff (ω : Omega n) {a b : Fin n} (hz : ¬ (s(a, b)).IsDiag) :
    (toGraph ω).Adj a b ↔ ω ⟨s(a, b), hz⟩ = true := by
  have hab : a ≠ b := fun h => hz (Sym2.mk_isDiag_iff.mpr h)
  simp only [toGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h, hω⟩, _⟩; exact hω
  · intro h; exact ⟨⟨hz, h⟩, hab⟩

lemma toGraph_injective : Function.Injective (toGraph (n := n)) := by
  intro ω ω' h
  funext e
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | _ a b =>
  have h1 := toGraph_adj_iff ω hz
  have h2 := toGraph_adj_iff ω' hz
  rw [h] at h1
  rw [h1] at h2
  exact Bool.eq_iff_iff.mpr h2

lemma toGraph_surjective : Function.Surjective (toGraph (n := n)) := by
  classical
  intro G
  refine ⟨fun e => decide (e.1 ∈ G.edgeSet), ?_⟩
  ext a b
  by_cases hab : a = b
  · subst hab; simp
  · have hz : ¬ (s(a, b)).IsDiag := fun h => hab (Sym2.mk_isDiag_iff.mp h)
    rw [toGraph_adj_iff _ hz]
    simp

lemma toGraph_bijective : Function.Bijective (toGraph (n := n)) :=
  ⟨toGraph_injective, toGraph_surjective⟩

lemma card_edgeFinset_toGraph (ω : Omega n) [Fintype (toGraph ω).edgeSet] :
    (toGraph ω).edgeFinset.card = (Finset.univ.filter (fun e : Pairs n => ω e = true)).card := by
  classical
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext z
  rw [SimpleGraph.mem_edgeFinset]
  simp only [toGraph, SimpleGraph.edgeSet_fromEdgeSet,
    Set.mem_sdiff, Set.mem_ofPred_eq, Sym2.mem_diagSet, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨⟨h, hω⟩, _⟩; exact ⟨⟨z, h⟩, hω, rfl⟩
  · rintro ⟨⟨z', h⟩, hω, rfl⟩; exact ⟨⟨h, hω⟩, h⟩

lemma wt_eq (p : ℝ) (ω : Omega n) [Fintype (toGraph ω).edgeSet] :
    wt p ω = p ^ (toGraph ω).edgeFinset.card *
      (1 - p) ^ (n.choose 2 - (toGraph ω).edgeFinset.card) := by
  classical
  rw [card_edgeFinset_toGraph]
  unfold wt
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Pairs n)))
    (fun e => ω e = true)
  have h2 : (Finset.univ : Finset (Pairs n)).card = n.choose 2 := by
    rw [Finset.card_univ, Sym2.card_subtype_not_diag, Fintype.card_fin]
  omega

lemma isIndepSet_toGraph_iff (ω : Omega n) (S : Finset (Fin n)) :
    (toGraph ω).IsIndepSet (S : Set (Fin n)) ↔ IndepIn ω S := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h e he
    obtain ⟨z, hz⟩ := e
    rw [mem_pairsOf] at he
    induction z using Sym2.ind with
    | _ a b =>
    have hab : a ≠ b := fun h => hz (Sym2.mk_isDiag_iff.mpr h)
    have ha : a ∈ S := he a (Sym2.mem_mk_left a b)
    have hb : b ∈ S := he b (Sym2.mem_mk_right a b)
    have := h (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
    simp only at this
    rw [toGraph_adj_iff ω hz] at this
    simpa using this
  · intro h a ha b hb hab hadj
    have hz : ¬ (s(a, b)).IsDiag := fun h => hab (Sym2.mk_isDiag_iff.mp h)
    rw [toGraph_adj_iff ω hz] at hadj
    have hmem : (⟨s(a, b), hz⟩ : Pairs n) ∈ pairsOf S := by
      rw [mem_pairsOf]
      intro v hv
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_coe.mp ha
      · exact Finset.mem_coe.mp hb
    rw [h _ hmem] at hadj
    exact Bool.false_ne_true hadj

end Bridge

end BrownCameronStability
