import Conjectures.LatinSquareSymbolCoverage.Matching
import Conjectures.LatinSquareSymbolCoverage.Rectangle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.List.FinRange

/-!
# A random Latin square built from triples

The construction of `RECTANGLES.md`: process `m` marked labels of each class by uniform perfect
matchings, then complete the remaining tripartite graph by the theorem of Barber, Kühn, Lo,
Osthus and Taylor, which is assumed here as the named hypothesis `BarberKuhnLoOsthusTaylor`.
-/

namespace LatinSquareSymbolCoverage

open Finset Filter

variable {n : ℕ}

/-! ## The cited decomposition theorem -/

/-- A tripartite graph on three classes of size `n` is given by `E : Fin 3 → Finset _`, where
`(x, y) ∈ E k` is an edge between label `x` of class `k + 1` and label `y` of class `k + 2`.
It is `K₃`-divisible if every vertex has equally many neighbours in the two other classes. -/
def Divisible (E : Fin 3 → Finset (Fin n × Fin n)) : Prop :=
  ∀ k v, (univ.filter fun y => (v, y) ∈ E (k + 2)).card
    = (univ.filter fun y => (y, v) ∈ E (k + 1)).card

/-- **Barber, Kühn, Lo, Osthus and Taylor, Theorem 1.2(i) with `r = 3`** (arXiv:1603.01043).
This is a published theorem which is *not* proved here. For every `ε > 0` and every large `n`, a
`K₃`-divisible tripartite graph on three classes of size `n`, in which every vertex has at least
`(24/25 + ε) n` neighbours in each other class, decomposes into triangles. -/
def BarberKuhnLoOsthusTaylor : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ E : Fin 3 → Finset (Fin n × Fin n),
    Divisible E →
    (∀ k v, (24 / 25 + ε) * n ≤ (univ.filter fun y => (v, y) ∈ E (k + 2)).card ∧
      (24 / 25 + ε) * n ≤ (univ.filter fun y => (y, v) ∈ E (k + 1)).card) →
    ∃ D : Finset (Fin 3 → Fin n), (∀ t ∈ D, ∀ k, (t (k + 1), t (k + 2)) ∈ E k) ∧
      ∀ k, ∀ e ∈ E k, ∃! t, t ∈ D ∧ t (k + 1) = e.1 ∧ t (k + 2) = e.2

/-! ## Labels of the three classes in a Latin square -/

/-- The label of class `k` (row, column, symbol) of the entry in position `p`. -/
def coord (L : Square n) (k : Fin 3) (p : Fin n × Fin n) : Fin n := ![p.1, p.2, L p.1 p.2] k

/-- The labels of class `k` met by no entry whose other two labels lie in `X` (class `k + 1`) and
in `Y` (class `k + 2`). -/
def missedIn (L : Square n) (k : Fin 3) (X Y : Finset (Fin n)) : Finset (Fin n) :=
  univ \ (univ.filter fun p => coord L (k + 1) p ∈ X ∧ coord L (k + 2) p ∈ Y).image (coord L k)

lemma card_missedIn_two (L : Square n) (X Y : Finset (Fin n)) :
    (missedIn L 2 X Y).card = missed L X Y := by
  have h0 : (2 : Fin 3) + 1 = 0 := by decide
  have h1 : (2 : Fin 3) + 2 = 1 := by decide
  unfold missedIn missed symbols
  refine congrArg (fun S => (univ \ S).card) ?_
  refine congr_arg₂ image rfl ?_
  ext p
  simp [h0, h1, coord]

/-- In a Latin square any two labels of an entry determine it. -/
lemma coord_determines {L : Square n} (hL : IsLatin L) {i j : Fin 3} (hij : i ≠ j)
    {p q : Fin n × Fin n} (hi : coord L i p = coord L i q) (hj : coord L j p = coord L j q) :
    p = q := by
  have rowsym : p.1 = q.1 → L p.1 p.2 = L q.1 q.2 → p = q := fun h1 h2 =>
    Prod.ext h1 (hL.row p.1 (h2.trans (by rw [h1])))
  have colsym : p.2 = q.2 → L p.1 p.2 = L q.1 q.2 → p = q := fun h1 h2 =>
    Prod.ext (hL.col p.2 (show L p.1 p.2 = L q.1 p.2 from h2.trans (by rw [h1]))) h1
  fin_cases i <;> fin_cases j <;> simp [coord] at hij hi hj <;>
    first
    | exact Prod.ext hi hj
    | exact Prod.ext hj hi
    | exact rowsym hi hj
    | exact rowsym hj hi
    | exact colsym hi hj
    | exact colsym hj hi

/-! ## The process -/

/-- A turn: a class and a label of that class. -/
abbrev Turn (n : ℕ) := Fin 3 × Fin n

/-- A set of triples; `t k` is the label of class `k`. -/
abbrev Triples (n : ℕ) := Finset (Fin 3 → Fin n)

/-- The pair formed by label `x` of class `i` and label `y` of class `j` is not yet used. -/
def Free (T : Triples n) (i j : Fin 3) (x y : Fin n) : Prop := ∀ t ∈ T, ¬(t i = x ∧ t j = y)

/-- The labels of class `s` still adjacent to the label of the turn `p`. -/
noncomputable def nbr (T : Triples n) (p : Turn n) (s : Fin 3) : Finset (Fin n) := by
  classical
  exact univ.filter fun x => Free T p.1 s p.2 x

/-- The triple with label `v` in class `j` and labels `x`, `y` in the next two classes. -/
def tri (j : Fin 3) (v x y : Fin n) : Fin 3 → Fin n :=
  fun i => if i = j then v else if i = j + 1 then x else y

/-- The perfect matchings available at a turn. -/
noncomputable def mats (T : Triples n) (p : Turn n) : Finset (Finset (Fin n × Fin n)) :=
  pm (nbr T p (p.1 + 1)) (nbr T p (p.1 + 2)) (Free T (p.1 + 1) (p.1 + 2))

/-- The triples after the turn `p` with matching `M`. -/
def next (T : Triples n) (p : Turn n) (M : Finset (Fin n × Fin n)) : Triples n :=
  T ∪ M.image fun q => tri p.1 p.2 q.1 q.2

/-- The expectation of `f` over the final state, starting from `T` and playing the turns `ts`. -/
noncomputable def run : List (Turn n) → Triples n → (Triples n → ℝ) → ℝ
  | [], T, f => f T
  | p :: ts, T, f => avg (mats T p) fun M => run ts (next T p M) f

/-- The properties preserved by the turns `P`: the triples form a partial Latin square, each was
made at a processed label, and every processed label is used up. -/
structure Inv (P : List (Turn n)) (T : Triples n) : Prop where
  latin : ∀ t ∈ T, ∀ t' ∈ T, ∀ i j : Fin 3, i ≠ j → t i = t' i → t j = t' j → t = t'
  src : ∀ t ∈ T, ∃ p ∈ P, t p.1 = p.2
  full : ∀ p ∈ P, ∀ j : Fin 3, j ≠ p.1 → ∀ y, ∃ t ∈ T, t p.1 = p.2 ∧ t j = y

lemma inv_nil : Inv ([] : List (Turn n)) ∅ :=
  ⟨fun _ ht => absurd ht (notMem_empty _), fun _ ht => absurd ht (notMem_empty _),
    fun _ hp => absurd hp List.not_mem_nil⟩

lemma fin3_cases (j i : Fin 3) : i = j ∨ i = j + 1 ∨ i = j + 2 := by
  revert i j; decide

lemma fin3_ne (j : Fin 3) : j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 2 ≠ j + 1 := by
  revert j; decide

lemma tri_self (j : Fin 3) (v x y : Fin n) : tri j v x y j = v := by simp [tri]

lemma tri_one (j : Fin 3) (v x y : Fin n) : tri j v x y (j + 1) = x := by
  simp [tri, (fin3_ne j).1]

lemma tri_two (j : Fin 3) (v x y : Fin n) : tri j v x y (j + 2) = y := by
  simp [tri, (fin3_ne j).2.1, (fin3_ne j).2.2]

lemma mem_nbr {T : Triples n} {p : Turn n} {s : Fin 3} {x : Fin n} :
    x ∈ nbr T p s ↔ Free T p.1 s p.2 x := by
  classical
  simp [nbr]

lemma mem_next {T : Triples n} {p : Turn n} {M : Finset (Fin n × Fin n)} {t : Fin 3 → Fin n} :
    t ∈ next T p M ↔ t ∈ T ∨ ∃ q ∈ M, tri p.1 p.2 q.1 q.2 = t := by
  simp [next]

/-- The number of triples through label `x` of class `k`. -/
def deg3 (T : Triples n) (k : Fin 3) (x : Fin n) : ℕ := (T.filter fun t => t k = x).card

lemma card_image_deg {P : List (Turn n)} {T : Triples n} (h : Inv P T) {k j : Fin 3} (hjk : j ≠ k)
    (x : Fin n) : ((T.filter fun t => t k = x).image fun t => t j).card = deg3 T k x := by
  refine card_image_of_injOn fun t ht t' ht' e => ?_
  obtain ⟨ht, h1⟩ := mem_filter.1 ht
  obtain ⟨ht', h2⟩ := mem_filter.1 ht'
  exact h.latin t ht t' ht' k j hjk.symm (h1.trans h2.symm) e

/-- The labels of class `j` already paired with label `x` of class `k`. -/
lemma filter_not_free {T : Triples n} (k j : Fin 3) (x : Fin n)
    [DecidablePred (Free T k j x)] :
    (univ.filter fun y => ¬Free T k j x y) = (T.filter fun t => t k = x).image fun t => t j := by
  ext y
  simp [Free, and_assoc]

lemma card_nbr {P : List (Turn n)} {T : Triples n} (h : Inv P T) {p : Turn n} {s : Fin 3}
    (hs : s ≠ p.1) : (nbr T p s).card + deg3 T p.1 p.2 = n := by
  classical
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun x => Free T p.1 s p.2 x)
  rw [filter_not_free, card_image_deg h hs, card_univ, Fintype.card_fin] at h1
  have h2 : nbr T p s = univ.filter fun x => Free T p.1 s p.2 x := by
    ext x; simp [mem_nbr]
  rw [h2]
  exact h1

/-- A label not yet processed lies in at most as many triples as there are processed labels. -/
lemma deg3_le {P : List (Turn n)} {T : Triples n} (h : Inv P T) {k : Fin 3} {x : Fin n}
    (hx : (k, x) ∉ P) : deg3 T k x ≤ P.length := by
  classical
  have : ∀ t : Fin 3 → Fin n, ∃ p : Turn n, t ∈ T → p ∈ P ∧ t p.1 = p.2 := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨p, hp⟩ := h.src t ht
      exact ⟨p, fun _ => hp⟩
    · exact ⟨(k, x), fun h => absurd h ht⟩
  choose f hf using this
  refine le_trans (card_le_card_of_injOn f (t := P.toFinset) (fun t ht => ?_) ?_)
    (List.toFinset_card_le P)
  · exact List.mem_toFinset.2 (hf t (mem_filter.1 ht).1).1
  · intro t ht t' ht' e
    obtain ⟨ht, h1⟩ := mem_filter.1 ht
    obtain ⟨ht', h2⟩ := mem_filter.1 ht'
    have hne : (f t).1 ≠ k := by
      intro hk
      apply hx
      have h3 := (hf t ht).2
      rw [hk, h1] at h3
      have : f t = (k, x) := Prod.ext hk h3.symm
      exact this ▸ (hf t ht).1
    refine h.latin t ht t' ht' k (f t).1 hne.symm (h1.trans h2.symm) ?_
    exact (hf t ht).2.trans (by rw [e]; exact (hf t' ht').2.symm)

lemma not_mem_of_mem_nbr {P : List (Turn n)} {T : Triples n} (h : Inv P T) {p : Turn n}
    {s : Fin 3} (hs : s ≠ p.1) {x : Fin n} (hx : x ∈ nbr T p s) : (s, x) ∉ P := by
  intro hP
  obtain ⟨t, ht, h1, h2⟩ := h.full _ hP p.1 hs.symm p.2
  exact mem_nbr.1 hx t ht ⟨h2, h1⟩

/-- At every turn the remaining graph is dense. -/
lemma dense_turn {P : List (Turn n)} {T : Triples n} (h : Inv P T) {p : Turn n} :
    Dense (nbr T p (p.1 + 1)) (nbr T p (p.1 + 2)) (Free T (p.1 + 1) (p.1 + 2)) P.length := by
  classical
  have h1 := card_nbr h (p := p) (fin3_ne p.1).1
  have h2 := card_nbr h (p := p) (fin3_ne p.1).2.1
  refine ⟨by omega, fun x hx S _ hS => ?_, fun y hy S _ hS => ?_⟩
  · have hxP := not_mem_of_mem_nbr h (fin3_ne p.1).1 hx
    refine le_trans (card_le_card fun y hy => ?_)
      (le_trans (card_image_deg h (fin3_ne (p.1 + 1)).1 x).le (deg3_le h hxP))
    have h3 : p.1 + 1 + 1 = p.1 + 2 := by
      generalize p.1 = j; revert j; decide
    rw [h3, ← filter_not_free]
    exact mem_filter.2 ⟨mem_univ _, hS y hy⟩
  · have hyP := not_mem_of_mem_nbr h (fin3_ne p.1).2.1 hy
    refine le_trans (card_le_card fun x hx => ?_)
      (le_trans (card_image_deg h (fin3_ne (p.1 + 2)).2.1 y).le (deg3_le h hyP))
    have h3 : p.1 + 2 + 2 = p.1 + 1 := by
      generalize p.1 = j; revert j; decide
    rw [h3, ← filter_not_free]
    exact mem_filter.2 ⟨mem_univ _, fun hf => hS x hx fun t ht ⟨e1, e2⟩ => hf t ht ⟨e2, e1⟩⟩

lemma mats_nonempty {P : List (Turn n)} {T : Triples n} (h : Inv P T) {p : Turn n} (hp : p ∉ P)
    (hP : 3 * P.length ≤ n) : (mats T p).Nonempty := by
  have h1 := card_nbr h (p := p) (fin3_ne p.1).1
  have h2 := deg3_le h (k := p.1) (x := p.2) hp
  exact (dense_turn h).pm_nonempty (by omega)

lemma inv_next {P : List (Turn n)} {T : Triples n} (h : Inv P T) {p : Turn n}
    {M : Finset (Fin n × Fin n)} (hM : M ∈ mats T p) : Inv (P ++ [p]) (next T p M) := by
  obtain ⟨j, v⟩ := p
  obtain ⟨hsub, hleft, hright, hadj⟩ := mem_pm.1 hM
  have hq : ∀ q ∈ M, Free T j (j + 1) v q.1 ∧ Free T j (j + 2) v q.2 ∧
      Free T (j + 1) (j + 2) q.1 q.2 := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_product.1 (hsub hq)
    exact ⟨mem_nbr.1 h1, mem_nbr.1 h2, hadj q hq⟩
  -- a new triple never repeats a pair of an old one
  have mixed : ∀ q ∈ M, ∀ t' ∈ T, ∀ a b : Fin 3, a ≠ b → tri j v q.1 q.2 a = t' a →
      tri j v q.1 q.2 b = t' b → False := by
    intro q hqM t' ht' a b hab ha hb
    obtain ⟨f1, f2, f3⟩ := hq q hqM
    rcases fin3_cases j a with ea | ea | ea <;> rcases fin3_cases j b with eb | eb | eb <;>
      rw [ea] at ha hab <;> rw [eb] at hb hab <;>
      simp only [tri_self, tri_one, tri_two] at ha hb
    · exact hab rfl
    · exact f1 t' ht' ⟨ha.symm, hb.symm⟩
    · exact f2 t' ht' ⟨ha.symm, hb.symm⟩
    · exact f1 t' ht' ⟨hb.symm, ha.symm⟩
    · exact hab rfl
    · exact f3 t' ht' ⟨ha.symm, hb.symm⟩
    · exact f2 t' ht' ⟨hb.symm, ha.symm⟩
    · exact f3 t' ht' ⟨hb.symm, ha.symm⟩
    · exact hab rfl
  refine ⟨?_, ?_, ?_⟩
  · intro t ht t' ht' a b hab ha hb
    rcases mem_next.1 ht with ht | ⟨q, hqM, rfl⟩ <;>
      rcases mem_next.1 ht' with ht' | ⟨q', hqM', rfl⟩
    · exact h.latin t ht t' ht' a b hab ha hb
    · exact (mixed q' hqM' t ht a b hab ha.symm hb.symm).elim
    · exact (mixed q hqM t' ht' a b hab ha hb).elim
    · have : q = q' := by
        have key : ∀ a : Fin 3, a ≠ j → tri j v q.1 q.2 a = tri j v q'.1 q'.2 a → q = q' := by
          intro a haj e
          rcases fin3_cases j a with rfl | rfl | rfl
          · exact absurd rfl haj
          · simp only [tri_one] at e
            exact Prod.ext e (pm_right hM hqM (e ▸ hqM' : (q.1, q'.2) ∈ M))
          · simp only [tri_two] at e
            exact Prod.ext (pm_left hM hqM (e ▸ hqM' : (q'.1, q.2) ∈ M)) e
        by_cases haj : a = j
        · exact key b (fun hbj => hab (haj.trans hbj.symm)) hb
        · exact key a haj ha
      rw [this]
  · intro t ht
    rcases mem_next.1 ht with ht | ⟨q, -, rfl⟩
    · obtain ⟨p, hp, e⟩ := h.src t ht
      exact ⟨p, List.mem_append_left _ hp, e⟩
    · exact ⟨(j, v), List.mem_append_right _ (List.mem_singleton_self _), tri_self _ _ _ _⟩
  · intro p hp s hs y
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨t, ht, h1⟩ := h.full p hp s hs y
      exact ⟨t, mem_next.2 (Or.inl ht), h1⟩
    obtain rfl := List.mem_singleton.1 hp
    change s ≠ j at hs
    change ∃ t ∈ next T (j, v) M, t j = v ∧ t s = y
    by_cases hf : Free T j s v y
    · have hy : y ∈ nbr T (j, v) s := mem_nbr.2 hf
      rcases fin3_cases j s with rfl | rfl | rfl
      · exact absurd rfl hs
      · obtain ⟨z, hz, -⟩ := hleft y hy
        exact ⟨_, mem_next.2 (Or.inr ⟨(y, z), hz, rfl⟩), tri_self _ _ _ _, tri_one _ _ _ _⟩
      · obtain ⟨z, hz, -⟩ := hright y hy
        exact ⟨_, mem_next.2 (Or.inr ⟨(z, y), hz, rfl⟩), tri_self _ _ _ _, tri_two _ _ _ _⟩
    · simp only [Free, not_forall, not_not] at hf
      obtain ⟨t, ht, h1⟩ := hf
      exact ⟨t, mem_next.2 (Or.inl ht), h1⟩

/-! ## Expectations over the run -/

lemma run_add (ts : List (Turn n)) (T : Triples n) (f g : Triples n → ℝ) :
    run ts T (fun U => f U + g U) = run ts T f + run ts T g := by
  induction ts generalizing T with
  | nil => rfl
  | cons p ts ih => simp only [run, ih, avg_add]

lemma run_mul_left (ts : List (Turn n)) (T : Triples n) (c : ℝ) (f : Triples n → ℝ) :
    run ts T (fun U => c * f U) = c * run ts T f := by
  induction ts generalizing T with
  | nil => rfl
  | cons p ts ih => simp only [run, ih, avg_mul_left]

lemma run_sum {ι : Type*} (s : Finset ι) (ts : List (Turn n)) (T : Triples n)
    (f : ι → Triples n → ℝ) : run ts T (fun U => ∑ i ∈ s, f i U) = ∑ i ∈ s, run ts T (f i) := by
  induction ts generalizing T with
  | nil => rfl
  | cons p ts ih =>
    simp only [run, ih, avg]
    rw [sum_comm, sum_div]

lemma run_append (ts ts' : List (Turn n)) (T : Triples n) (f : Triples n → ℝ) :
    run (ts ++ ts') T f = run ts T fun U => run ts' U f := by
  induction ts generalizing T with
  | nil => rfl
  | cons p ts ih => simp only [List.cons_append, run, ih]

/-- Monotonicity, only over the states that can be reached. -/
lemma run_mono {ts : List (Turn n)} : ∀ {P : List (Turn n)} {T : Triples n}, Inv P T →
    (P ++ ts).Nodup → ∀ {f g : Triples n → ℝ},
    (∀ U, Inv (P ++ ts) U → T ⊆ U → (∀ t ∈ U, t ∉ T → ∃ p ∈ ts, t p.1 = p.2) → f U ≤ g U) →
    run ts T f ≤ run ts T g := by
  induction ts with
  | nil =>
    intro P T h _ f g hfg
    exact hfg T (by simpa using h) subset_rfl fun t ht h' => absurd ht h'
  | cons p ts ih =>
    intro P T h hnd f g hfg
    refine avg_mono fun M hM => ?_
    have e : P ++ p :: ts = (P ++ [p]) ++ ts := by simp
    rw [e] at hnd hfg
    refine ih (inv_next h hM) hnd fun U hU hTU hnew => ?_
    refine hfg U hU (subset_union_left.trans hTU) fun t ht htT => ?_
    by_cases ht' : t ∈ next T p M
    · rcases mem_next.1 ht' with h | ⟨q, -, rfl⟩
      · exact absurd h htT
      · exact ⟨p, List.mem_cons_self, tri_self _ _ _ _⟩
    · obtain ⟨p', hp', e'⟩ := hnew t ht ht'
      exact ⟨p', List.mem_cons_of_mem _ hp', e'⟩

lemma run_const {ts : List (Turn n)} : ∀ {P : List (Turn n)} {T : Triples n}, Inv P T →
    (P ++ ts).Nodup → 3 * (P ++ ts).length ≤ n → ∀ c : ℝ, run ts T (fun _ => c) = c := by
  induction ts with
  | nil => intros; rfl
  | cons p ts ih =>
    intro P T h hnd hlen c
    have e : P ++ p :: ts = (P ++ [p]) ++ ts := by simp
    have hp : p ∉ P := fun hp =>
      (List.disjoint_of_nodup_append hnd) hp List.mem_cons_self
    have hne := mats_nonempty h hp (by rw [List.length_append] at hlen; omega)
    rw [e] at hnd hlen
    have : ∀ M ∈ mats T p, run ts (next T p M) (fun _ => c) = c := fun M hM =>
      ih (inv_next h hM) hnd hlen c
    change avg (mats T p) (fun M => run ts (next T p M) fun _ => c) = c
    rw [avg, sum_congr rfl this, ← avg, avg_const hne]

end LatinSquareSymbolCoverage
