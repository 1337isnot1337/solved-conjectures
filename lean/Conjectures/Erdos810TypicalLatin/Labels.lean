import Conjectures.Erdos810TypicalLatin.Defs

/-!
# Selections from random labels

The lower-bound constructions of `LATIN-DEVIATIONS.md` (Section 1), `LATIN-EXPONENT.md`
(Section 2) and `LATIN-PROFILE.md` (Theorem 1) all use the same device.  Give every row, column
and symbol of a fixed Latin square an independent uniform label in the parts `X`, `Y`, `Z` of a
template `F`, keep a cell when its label triple lies in `F`, and thin the kept cells independently,
retaining each with probability `1/(m+1)`.

A cell is kept with probability `q(F)/(m+1)`.  A repeated diagonal in rows `i < i'` and columns
`j ≠ j'` with three different symbols survives with probability exactly `h(F)/(m+1)^4`, and with
two different symbols (an intercalate) with probability `hI(F)/(m+1)^4`.  There are at most
`n·C(n,2)` such configurations, of which at most `2 I(L)` come from intercalates, and every bad
rectangle has one.  Deleting a cell from each surviving bad rectangle gives `labels_lower_bound`:

`n^2 q/(m+1) - n C(n,2) h/(m+1)^4 - 2 I(L) hI/(m+1)^4 ≤ R(L)`.
-/

namespace Erdos810TypicalLatin

open Finset LatinSquareSymbolCoverage

variable {n : ℕ}

/-! ## Configurations with a repeated diagonal -/

open Classical in
/-- Ordered configurations `(i, i', j, j')` with `i < i'`, `j ≠ j'` and `L i j = L i' j'`. -/
noncomputable def reps (L : Square n) : Finset (Fin n × Fin n × Fin n × Fin n) :=
  univ.filter fun Q => Q.1 < Q.2.1 ∧ Q.2.2.1 ≠ Q.2.2.2 ∧ L Q.1 Q.2.2.1 = L Q.2.1 Q.2.2.2

/-- The four cells `(i,j), (i',j'), (i,j'), (i',j)` of a configuration lie in `S`. -/
def InSel4 (S : Finset (Cell n)) (Q : Fin n × Fin n × Fin n × Fin n) : Prop :=
  (Q.1, Q.2.2.1) ∈ S ∧ (Q.2.1, Q.2.2.2) ∈ S ∧ (Q.1, Q.2.2.2) ∈ S ∧ (Q.2.1, Q.2.2.1) ∈ S

open Classical in
/-- The number of configurations with a repeated diagonal inside `S`. -/
noncomputable def B2 (L : Square n) (S : Finset (Cell n)) : ℕ :=
  ((reps L).filter (InSel4 S)).card

/-- Every fully selected bad rectangle yields a configuration with a repeated diagonal. -/
lemma B_le_B2 (L : Square n) (S : Finset (Cell n)) : B L S ≤ B2 L S := by
  classical
  let f : Fin n × Fin n × Fin n × Fin n → Fin n × Fin n × Fin n × Fin n := fun r =>
    if L r.1 r.2.2.1 = L r.2.1 r.2.2.2 then r else (r.1, r.2.1, r.2.2.2, r.2.2.1)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro r hr
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, rects, Finset.mem_filter, Finset.mem_univ,
      true_and] at hr
    obtain ⟨⟨hii, hjj⟩, hb, h1, h2, h3, h4⟩ := hr
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, reps, Finset.mem_filter,
      Finset.mem_univ, true_and, InSel4, f]
    split_ifs with he
    · exact ⟨⟨hii, hjj.ne, he⟩, h1, h4, h2, h3⟩
    · have he' : L r.1 r.2.2.2 = L r.2.1 r.2.2.1 := hb.resolve_left he
      exact ⟨⟨hii, hjj.ne', he'⟩, h2, h3, h1, h4⟩
  · intro r hr s hs hrs
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, rects, Finset.mem_filter, Finset.mem_univ,
      true_and] at hr hs
    obtain ⟨i, i', j, j'⟩ := r
    obtain ⟨k, k', l, l'⟩ := s
    simp only at hr hs
    simp only [f] at hrs
    split_ifs at hrs with h1 h2 h2 <;> simp only [Prod.mk.injEq] at hrs
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hrs; rfl
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hrs
      exact absurd hr.1.2 (lt_asymm hs.1.2)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hrs
      exact absurd hr.1.2 (lt_asymm hs.1.2)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hrs; rfl

/-- At most `n·C(n,2)` configurations: `(i, i', j)` determines `j'`. -/
lemma card_reps_le {L : Square n} (hL : IsLatin L) : (reps L).card ≤ n * n.choose 2 := by
  classical
  let P : Finset ((Fin n × Fin n) × Fin n) :=
    ((univ : Finset (Fin n × Fin n)).filter fun p : Fin n × Fin n => p.1 < p.2) ×ˢ univ
  have hP : P.card = n * n.choose 2 := by
    rw [Finset.card_product, card_univ, Fintype.card_fin, mul_comm]
    congr 1
    have := Finset.card_powersetCard 2 (univ : Finset (Fin n))
    rw [card_univ, Fintype.card_fin] at this
    rw [← this]
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [Finset.mem_powersetCard, Finset.card_pair hp.ne]
    · intro p hp p' hp' he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
      have h1 : p.1 ∈ ({p'.1, p'.2} : Finset (Fin n)) := he ▸ by simp
      have h2 : p.2 ∈ ({p'.1, p'.2} : Finset (Fin n)) := he ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hp.ne
      · exact Prod.ext h1 h2
      · have : p'.2 < p'.1 := by rw [← h1, ← h2]; exact hp
        exact absurd hp' (lt_asymm this)
      · exact absurd (h1.trans h2.symm) hp.ne
    · intro s hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hs).2
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨(a, b), by simp [h], rfl⟩
      · exact ⟨(b, a), by simp [h], Finset.pair_comm b a⟩
  rw [← hP]
  refine Finset.card_le_card_of_injOn (fun Q => ((Q.1, Q.2.1), Q.2.2.1)) ?_ ?_
  · intro Q hQ
    simp only [reps, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hQ
    simp [P, hQ.1]
  · intro Q hQ Q' hQ' he
    simp only [reps, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hQ hQ'
    simp only [Prod.mk.injEq] at he
    obtain ⟨i, i', j, j'⟩ := Q
    obtain ⟨k, k', l, l'⟩ := Q'
    simp only at he hQ hQ'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
    have : j' = l' := hL.row i' (hQ.2.2.symm.trans hQ'.2.2)
    rw [this]

/-- Configurations whose other diagonal also repeats come from intercalates, two each. -/
lemma card_reps_inter_le (L : Square n) :
    ((reps L).filter fun Q => L Q.1 Q.2.2.2 = L Q.2.1 Q.2.2.1).card ≤ 2 * I L := by
  classical
  set T := (reps L).filter fun Q => L Q.1 Q.2.2.2 = L Q.2.1 Q.2.2.1
  have hsplit : T.card = (T.filter fun Q => Q.2.2.1 < Q.2.2.2).card +
      (T.filter fun Q => ¬ Q.2.2.1 < Q.2.2.2).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have h1 : (T.filter fun Q => Q.2.2.1 < Q.2.2.2).card ≤ I L := by
    refine Finset.card_le_card_of_injOn id ?_ (Set.injOn_id _)
    intro Q hQ
    simp only [T, reps, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
      true_and] at hQ
    simp only [rects, IsIntercalate, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter,
      Finset.mem_univ, true_and, id]
    exact ⟨⟨hQ.1.1.1, hQ.2⟩, hQ.1.1.2.2, hQ.1.2⟩
  have h2 : (T.filter fun Q => ¬ Q.2.2.1 < Q.2.2.2).card ≤ I L := by
    refine Finset.card_le_card_of_injOn (fun Q => (Q.1, Q.2.1, Q.2.2.2, Q.2.2.1)) ?_ ?_
    · intro Q hQ
      simp only [T, reps, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter,
        Finset.mem_univ, true_and] at hQ
      simp only [rects, IsIntercalate, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨⟨hQ.1.1.1, lt_of_le_of_ne (not_lt.1 hQ.2) hQ.1.1.2.1.symm⟩, hQ.1.2,
        hQ.1.1.2.2⟩
    · intro Q _ Q' _ he
      simp only [Prod.mk.injEq] at he
      exact Prod.ext he.1 (Prod.ext he.2.1 (Prod.ext he.2.2.2 he.2.2.1))
  omega

/-! ## The random labels -/

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Labels of rows, columns and symbols, and a thinning label on cells. -/
abbrev Lab (n m : ℕ) (X Y Z : Type*) :=
  (Fin n → X) × (Fin n → Y) × (Fin n → Z) × (Cell n → Fin (m + 1))

open Classical in
/-- The selected cells: label triple in `F` and thinning label `0`. -/
noncomputable def sel {m : ℕ} (F : Set (X × Y × Z)) (L : Square n) (ω : Lab n m X Y Z) :
    Finset (Cell n) :=
  univ.filter fun c => (ω.1 c.1, ω.2.1 c.2, ω.2.2.1 (L c.1 c.2)) ∈ F ∧ ω.2.2.2 c = 0

/-- The thinning indicator. -/
noncomputable def thin {m : ℕ} (a : Fin (m + 1)) : ℝ := if a = 0 then 1 else 0

/-- The indicator that a cell is selected. -/
noncomputable def keep {m : ℕ} (F : Set (X × Y × Z)) (L : Square n) (ω : Lab n m X Y Z)
    (c : Cell n) : ℝ :=
  ind F (ω.1 c.1) (ω.2.1 c.2) (ω.2.2.1 (L c.1 c.2)) * thin (ω.2.2.2 c)

omit [Fintype X] [Fintype Y] [Fintype Z] in
lemma keep_eq {m : ℕ} (F : Set (X × Y × Z)) (L : Square n) (ω : Lab n m X Y Z) (c : Cell n) :
    keep F L ω c = if c ∈ sel F L ω then 1 else 0 := by
  classical
  unfold keep sel thin
  by_cases h1 : (ω.1 c.1, ω.2.1 c.2, ω.2.2.1 (L c.1 c.2)) ∈ F
  · by_cases h2 : ω.2.2.2 c = 0
    · simp [ind_of_mem h1, h1, h2]
    · simp [h2]
  · simp [ind_of_not_mem h1, h1]

lemma ex_lab (m : ℕ) (f : Lab n m X Y Z → ℝ) :
    ex f = ex (fun α : Fin n → X => ex (fun γ : Fin n → Y => ex (fun ζ : Fin n → Z =>
      ex (fun θ : Cell n → Fin (m + 1) => f (α, γ, ζ, θ))))) := by
  rw [ex_prod]
  refine ex_congr fun α => ?_
  rw [ex_prod]
  refine ex_congr fun γ => ?_
  rw [ex_prod]

lemma ex_thin (m : ℕ) : ex (fun a : Fin (m + 1) => thin a) = 1 / (m + 1) := by
  unfold ex thin
  rw [Finset.sum_ite_eq' univ (0 : Fin (m + 1)) (fun _ => (1 : ℝ))]
  simp

/-- A cell is kept with probability `q(F)/(m+1)`. -/
lemma ex_keep (m : ℕ) (F : Set (X × Y × Z)) (L : Square n) (c : Cell n) :
    ex (fun ω : Lab n m X Y Z => keep F L ω c) = q F / (m + 1) := by
  rw [ex_lab]
  unfold keep
  simp only [ex_mul_left]
  have ht : ex (fun θ : Cell n → Fin (m + 1) => thin (θ c)) = 1 / (m + 1) := by
    rw [ex_apply c (fun a => thin a), ex_thin]
  simp only [ht]
  simp only [ex_mul_right]
  rw [div_eq_mul_one_div (q F)]
  congr 1
  have e1 : ∀ (α : Fin n → X) (γ : Fin n → Y), ex (fun ζ : Fin n → Z => ind F (α c.1) (γ c.2) (ζ (L c.1 c.2))) =
      ex (fun z : Z => ind F (α c.1) (γ c.2) z) := fun α γ => ex_apply _ _
  simp only [e1]
  have e2 : ∀ α : Fin n → X, ex (fun γ : Fin n → Y => ex (fun z : Z => ind F (α c.1) (γ c.2) z)) =
      ex (fun y : Y => ex (fun z : Z => ind F (α c.1) y z)) :=
    fun α => ex_apply c.2 (fun y => ex (fun z : Z => ind F (α c.1) y z))
  simp only [e2]
  rw [ex_apply c.1 (fun x => ex (fun y : Y => ex (fun z : Z => ind F x y z)))]
  unfold q
  rw [ex_prod]
  refine ex_congr fun x => ?_
  rw [ex_prod]

/-- The thinning labels of four distinct cells are all zero with probability `(m+1)^{-4}`. -/
lemma ex_thin4 (m : ℕ) {a b c d : Cell n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ex (fun θ : Cell n → Fin (m + 1) => thin (θ a) * thin (θ b) * thin (θ c) * thin (θ d)) =
      (1 / (m + 1)) ^ 4 := by
  rw [ex_apply₄ hab hac had hbc hbd hcd (fun x y z w => thin x * thin y * thin z * thin w)]
  simp only [ex_mul_left, ex_mul_right, ex_thin]
  ring

omit [Fintype X] [Fintype Y] [Fintype Z] in
/-- The product of the keep indicators of a configuration. -/
lemma keep4_eq {m : ℕ} (F : Set (X × Y × Z)) (L : Square n) (ω : Lab n m X Y Z)
    (Q : Fin n × Fin n × Fin n × Fin n) (hQ : L Q.1 Q.2.2.1 = L Q.2.1 Q.2.2.2) :
    keep F L ω (Q.1, Q.2.2.1) * keep F L ω (Q.2.1, Q.2.2.2) * keep F L ω (Q.1, Q.2.2.2) *
      keep F L ω (Q.2.1, Q.2.2.1) =
    hterm F (ω.1 Q.1) (ω.1 Q.2.1) (ω.2.1 Q.2.2.1) (ω.2.1 Q.2.2.2)
        (ω.2.2.1 (L Q.1 Q.2.2.1)) (ω.2.2.1 (L Q.1 Q.2.2.2)) (ω.2.2.1 (L Q.2.1 Q.2.2.1)) *
      (thin (ω.2.2.2 (Q.1, Q.2.2.1)) * thin (ω.2.2.2 (Q.2.1, Q.2.2.2)) *
        thin (ω.2.2.2 (Q.1, Q.2.2.2)) * thin (ω.2.2.2 (Q.2.1, Q.2.2.1))) := by
  unfold keep hterm
  simp only
  rw [← hQ]
  ring

/-- Survival probability of a configuration with a repeated diagonal and three symbols. -/
lemma ex_keep4_three {m : ℕ} (F : Set (X × Y × Z)) {L : Square n} (hL : IsLatin L)
    {Q : Fin n × Fin n × Fin n × Fin n} (hQ : Q ∈ reps L)
    (h3 : L Q.1 Q.2.2.2 ≠ L Q.2.1 Q.2.2.1) :
    ex (fun ω : Lab n m X Y Z => keep F L ω (Q.1, Q.2.2.1) * keep F L ω (Q.2.1, Q.2.2.2) *
      keep F L ω (Q.1, Q.2.2.2) * keep F L ω (Q.2.1, Q.2.2.1)) = h F * (1 / (m + 1)) ^ 4 := by
  classical
  obtain ⟨i, i', j, j'⟩ := Q
  simp only [reps, Finset.mem_filter, Finset.mem_univ, true_and] at hQ h3
  obtain ⟨hii, hjj, he⟩ := hQ
  have hii' : i ≠ i' := hii.ne
  have hzw : L i j ≠ L i j' := fun h => hjj (hL.row i h)
  have hzt : L i j ≠ L i' j := by
    rw [he]; exact fun h => hjj (hL.row i' h).symm
  simp only [ex_congr (keep4_eq F L · (i, i', j, j') he)]
  rw [ex_lab]
  simp only [ex_mul_left]
  have hc : ∀ {a b : Fin n} {c d : Fin n}, (a, b) ≠ (c, d) ↔ a ≠ c ∨ b ≠ d := by
    intros; rw [Ne, Prod.mk.injEq, not_and_or]
  rw [ex_congr fun α => ex_congr fun γ => ex_congr fun ζ => congrArg _
    (ex_thin4 m (a := (i, j)) (b := (i', j')) (c := (i, j')) (d := (i', j))
      (hc.2 (Or.inl hii')) (hc.2 (Or.inr hjj)) (hc.2 (Or.inl hii')) (hc.2 (Or.inl hii'.symm))
      (hc.2 (Or.inr hjj.symm)) (hc.2 (Or.inl hii')))]
  simp only [ex_mul_right]
  congr 1
  have e1 : ∀ (α : Fin n → X) (γ : Fin n → Y), ex (fun ζ : Fin n → Z => hterm F (α i) (α i') (γ j) (γ j')
      (ζ (L i j)) (ζ (L i j')) (ζ (L i' j))) =
      ex (fun z : Z => ex (fun w : Z => ex (fun t : Z =>
        hterm F (α i) (α i') (γ j) (γ j') z w t))) :=
    fun α γ => ex_apply₃ hzw hzt h3 _
  simp only [e1]
  have e2 : ∀ α : Fin n → X, ex (fun γ : Fin n → Y => ex (fun z : Z => ex (fun w : Z => ex (fun t : Z =>
      hterm F (α i) (α i') (γ j) (γ j') z w t)))) =
      ex (fun y : Y => ex (fun v : Y => ex (fun z : Z => ex (fun w : Z => ex (fun t : Z =>
        hterm F (α i) (α i') y v z w t))))) :=
    fun α => ex_apply₂ hjj (fun y v => ex (fun z : Z => ex (fun w : Z => ex (fun t : Z =>
        hterm F (α i) (α i') y v z w t))))
  simp only [e2]
  rw [ex_apply₂ hii' (fun x u => ex (fun y : Y => ex (fun v : Y => ex (fun z : Z =>
    ex (fun w : Z => ex (fun t : Z => hterm F x u y v z w t))))))]
  unfold h
  simp only [ex_prod (Ω := X), ex_prod (Ω := Y), ex_prod (Ω := Z)]

/-- Survival probability of a configuration coming from an intercalate. -/
lemma ex_keep4_two {m : ℕ} (F : Set (X × Y × Z)) {L : Square n} (hL : IsLatin L)
    {Q : Fin n × Fin n × Fin n × Fin n} (hQ : Q ∈ reps L)
    (h2 : L Q.1 Q.2.2.2 = L Q.2.1 Q.2.2.1) :
    ex (fun ω : Lab n m X Y Z => keep F L ω (Q.1, Q.2.2.1) * keep F L ω (Q.2.1, Q.2.2.2) *
      keep F L ω (Q.1, Q.2.2.2) * keep F L ω (Q.2.1, Q.2.2.1)) = hI F * (1 / (m + 1)) ^ 4 := by
  classical
  obtain ⟨i, i', j, j'⟩ := Q
  simp only [reps, Finset.mem_filter, Finset.mem_univ, true_and] at hQ h2
  obtain ⟨hii, hjj, he⟩ := hQ
  have hii' : i ≠ i' := hii.ne
  have hzw : L i j ≠ L i j' := fun h => hjj (hL.row i h)
  simp only [ex_congr (keep4_eq F L · (i, i', j, j') he)]
  rw [ex_lab]
  simp only [ex_mul_left]
  have hc : ∀ {a b : Fin n} {c d : Fin n}, (a, b) ≠ (c, d) ↔ a ≠ c ∨ b ≠ d := by
    intros; rw [Ne, Prod.mk.injEq, not_and_or]
  rw [ex_congr fun α => ex_congr fun γ => ex_congr fun ζ => congrArg _
    (ex_thin4 m (a := (i, j)) (b := (i', j')) (c := (i, j')) (d := (i', j))
      (hc.2 (Or.inl hii')) (hc.2 (Or.inr hjj)) (hc.2 (Or.inl hii')) (hc.2 (Or.inl hii'.symm))
      (hc.2 (Or.inr hjj.symm)) (hc.2 (Or.inl hii')))]
  simp only [ex_mul_right]
  congr 1
  simp only [← h2]
  have e1 : ∀ (α : Fin n → X) (γ : Fin n → Y), ex (fun ζ : Fin n → Z => hterm F (α i) (α i') (γ j) (γ j')
      (ζ (L i j)) (ζ (L i j')) (ζ (L i j'))) =
      ex (fun z : Z => ex (fun w : Z => hterm F (α i) (α i') (γ j) (γ j') z w w)) :=
    fun α γ => ex_apply₂ hzw (fun z w => hterm F (α i) (α i') (γ j) (γ j') z w w)
  simp only [e1]
  have e2 : ∀ α : Fin n → X, ex (fun γ : Fin n → Y => ex (fun z : Z => ex (fun w : Z =>
      hterm F (α i) (α i') (γ j) (γ j') z w w))) =
      ex (fun y : Y => ex (fun v : Y => ex (fun z : Z => ex (fun w : Z =>
        hterm F (α i) (α i') y v z w w)))) :=
    fun α => ex_apply₂ hjj (fun y v => ex (fun z : Z => ex (fun w : Z =>
        hterm F (α i) (α i') y v z w w)))
  simp only [e2]
  rw [ex_apply₂ hii' (fun x u => ex (fun y : Y => ex (fun v : Y => ex (fun z : Z =>
    ex (fun w : Z => hterm F x u y v z w w)))))]
  unfold hI
  simp only [ex_prod (Ω := X), ex_prod (Ω := Y), ex_prod (Ω := Z)]

omit [Fintype X] [Fintype Y] [Fintype Z] in
lemma B2_sel_eq {m : ℕ} (F : Set (X × Y × Z)) (L : Square n) (ω : Lab n m X Y Z) :
    (B2 L (sel F L ω) : ℝ) = ∑ Q ∈ reps L, keep F L ω (Q.1, Q.2.2.1) *
      keep F L ω (Q.2.1, Q.2.2.2) * keep F L ω (Q.1, Q.2.2.2) * keep F L ω (Q.2.1, Q.2.2.1) := by
  classical
  unfold B2
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  simp only [keep_eq, InSel4]
  by_cases h1 : (Q.1, Q.2.2.1) ∈ sel F L ω <;> by_cases h2 : (Q.2.1, Q.2.2.2) ∈ sel F L ω <;>
    by_cases h3 : (Q.1, Q.2.2.2) ∈ sel F L ω <;> by_cases h4 : (Q.2.1, Q.2.2.1) ∈ sel F L ω <;>
    simp [h1, h2, h3, h4]

omit [Fintype X] [Fintype Y] [Fintype Z] in
lemma card_sel_eq {m : ℕ} (F : Set (X × Y × Z)) (L : Square n) (ω : Lab n m X Y Z) :
    ((sel F L ω).card : ℝ) = ∑ c : Cell n, keep F L ω c := by
  classical
  simp only [keep_eq]
  rw [Finset.sum_boole]
  simp

/-- **Selections from random labels.** For every Latin square `L`, template `F` and `m ≥ 0`,
`n^2 q/(m+1) - n C(n,2) h/(m+1)^4 - 2 I(L) hI/(m+1)^4 ≤ R(L)`. -/
theorem labels_lower_bound {L : Square n} (hL : IsLatin L) (F : Set (X × Y × Z)) (m : ℕ) :
    (n : ℝ) ^ 2 * q F / (m + 1) - (n * n.choose 2 : ℕ) * h F / (m + 1) ^ 4 -
      2 * (I L : ℝ) * hI F / (m + 1) ^ 4 ≤ R L := by
  classical
  have hX : Nonempty (Lab n m X Y Z) ∨ IsEmpty (Lab n m X Y Z) := (isEmpty_or_nonempty _).symm
  -- the expected value of `|S| - B2(S)`
  set E := ex (fun ω : Lab n m X Y Z => ((sel F L ω).card : ℝ) - B2 L (sel F L ω)) with hE
  have hEval : E = (n : ℝ) ^ 2 * q F / (m + 1) -
      ((((reps L).filter (fun Q => ¬ L Q.1 Q.2.2.2 = L Q.2.1 Q.2.2.1)).card : ℝ) *
          (h F * (1 / (m + 1)) ^ 4) +
       (((reps L).filter (fun Q => L Q.1 Q.2.2.2 = L Q.2.1 Q.2.2.1)).card : ℝ) *
          (hI F * (1 / (m + 1)) ^ 4)) := by
    rw [hE, ex_sub]
    simp only [card_sel_eq, B2_sel_eq, ex_sum]
    congr 1
    · simp only [ex_keep, Finset.sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast; ring
    · rw [← Finset.sum_filter_add_sum_filter_not (reps L)
        (fun Q : Fin n × Fin n × Fin n × Fin n => L Q.1 Q.2.2.2 = L Q.2.1 Q.2.2.1), add_comm]
      congr 1
      · rw [Finset.sum_congr rfl fun Q hQ => ex_keep4_three F hL (Finset.mem_filter.1 hQ).1
          (Finset.mem_filter.1 hQ).2, Finset.sum_const, nsmul_eq_mul]
      · rw [Finset.sum_congr rfl fun Q hQ => ex_keep4_two F hL (Finset.mem_filter.1 hQ).1
          (Finset.mem_filter.1 hQ).2, Finset.sum_const, nsmul_eq_mul]
  have hbound : (n : ℝ) ^ 2 * q F / (m + 1) - (n * n.choose 2 : ℕ) * h F / (m + 1) ^ 4 -
      2 * (I L : ℝ) * hI F / (m + 1) ^ 4 ≤ E := by
    rw [hEval]
    have hc3 : (((reps L).filter (fun Q => ¬ L Q.1 Q.2.2.2 = L Q.2.1 Q.2.2.1)).card : ℝ) ≤
        (n * n.choose 2 : ℕ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (card_reps_le hL)
    have hc2 : (((reps L).filter (fun Q => L Q.1 Q.2.2.2 = L Q.2.1 Q.2.2.1)).card : ℝ) ≤
        2 * (I L : ℝ) := by
      exact_mod_cast card_reps_inter_le L
    have hh := h_nonneg F
    have hi := hI_nonneg F
    have hm : (0 : ℝ) < m + 1 := by positivity
    have e3 : (((reps L).filter (fun Q => ¬ L Q.1 Q.2.2.2 = L Q.2.1 Q.2.2.1)).card : ℝ) *
        (h F * (1 / (m + 1)) ^ 4) ≤ (n * n.choose 2 : ℕ) * h F / (m + 1) ^ 4 := by
      rw [div_pow, one_pow, mul_one_div, ← mul_div_assoc]
      gcongr
    have e2 : (((reps L).filter (fun Q => L Q.1 Q.2.2.2 = L Q.2.1 Q.2.2.1)).card : ℝ) *
        (hI F * (1 / (m + 1)) ^ 4) ≤ 2 * (I L : ℝ) * hI F / (m + 1) ^ 4 := by
      rw [div_pow, one_pow, mul_one_div, ← mul_div_assoc]
      gcongr
    linarith
  rcases hX with hne | hemp
  · obtain ⟨ω, hω⟩ := exists_ge_ex (fun ω : Lab n m X Y Z => ((sel F L ω).card : ℝ) -
      B2 L (sel F L ω))
    have h1 := card_sub_B_le_R hL (sel F L ω)
    have h2 : (B L (sel F L ω) : ℝ) ≤ B2 L (sel F L ω) := by exact_mod_cast B_le_B2 L _
    linarith
  · -- with no labels at all, some part is empty and `q = 0`
    have : q F = 0 ∨ n = 0 := by
      by_contra hcon
      push Not at hcon
      have hn : 0 < n := Nat.pos_of_ne_zero hcon.2
      have hq := hcon.1
      have hX' : Nonempty X := by
        by_contra hX; rw [not_nonempty_iff] at hX
        exact hq (by simp [q, ex, Fintype.card_eq_zero])
      have hY' : Nonempty Y := by
        by_contra hY; rw [not_nonempty_iff] at hY
        exact hq (by simp [q, ex, Fintype.card_eq_zero])
      have hZ' : Nonempty Z := by
        by_contra hZ; rw [not_nonempty_iff] at hZ
        exact hq (by simp [q, ex, Fintype.card_eq_zero])
      obtain ⟨x⟩ := hX'; obtain ⟨y⟩ := hY'; obtain ⟨z⟩ := hZ'
      exact hemp.false (fun _ => x, fun _ => y, fun _ => z, fun _ => 0)
    have hR : (0 : ℝ) ≤ R L := Nat.cast_nonneg _
    have hh := h_nonneg F
    have hi := hI_nonneg F
    rcases this with hq | hn
    · rw [hq]
      have : 0 ≤ (n * n.choose 2 : ℕ) * h F / (m + 1) ^ 4 := by positivity
      have : 0 ≤ 2 * (I L : ℝ) * hI F / (m + 1) ^ 4 := by positivity
      simp only [mul_zero, zero_div]
      linarith
    · subst hn
      have : I L = 0 := by simp [I, rects]
      simp [this]

end Erdos810TypicalLatin
