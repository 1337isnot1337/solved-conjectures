import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.Tactic

/-! # Counterexample to Hart–Rowley, Conjecture 6.2(ii)

We work in the Coxeter presentation itself. Left multiplication rewrites
a word to one of 96 normal forms. A finite action separates these forms
and certifies their lengths by a bound for each generator.
-/

namespace HartRowleyOdd

def diagram : CoxeterMatrix (Fin 5) where
  M i j := if i = j then 1 else if i.val < 2 ∧ j.val < 2 then 6 else 2
  isSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

abbrev State := Fin 12 × Bool × Bool × Bool

def start : State := (0, false, false, false)

-- Each initial letter gives a perfect matching of the twelve vertices.
def move (i : Fin 5) (q : State) : State :=
  let (d, a, b, c) := q
  match i.val with
  | 0 => (![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10] d, a, b, c)
  | 1 => (![2, 4, 0, 6, 1, 8, 3, 10, 5, 11, 7, 9] d, a, b, c)
  | 2 => (d, !a, b, c)
  | 3 => (d, a, !b, c)
  | _ => (d, a, b, !c)

def ringWord : Fin 12 → List (Fin 5) :=
  ![[], [0], [1], [0, 1], [1, 0], [0, 1, 0], [1, 0, 1], [0, 1, 0, 1], [1, 0, 1, 0],
      [0, 1, 0, 1, 0], [1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 1]]

def put (i : Fin 5) (b : Bool) (l : List (Fin 5)) := if b then i :: l else l

def word (q : State) : List (Fin 5) :=
  put 2 q.2.1 (put 3 q.2.2.1 (put 4 q.2.2.2 (ringWord q.1)))

def run (l : List (Fin 5)) (q : State) := l.foldr move q

set_option maxHeartbeats 1200000

private def actGen (i : Fin 5) : Function.End State := move i

private theorem rels : diagram.IsLiftable actGen := by
  have test : ∀ i j : Fin 5, ∀ q : State,
      ((actGen i * actGen j) ^ diagram i j : Function.End State) q = q := by
    decide +kernel
  intro i j
  exact funext (test i j)

private theorem reaches : ∀ q, run (word q) start = q := by decide +kernel

private theorem lipschitz : ∀ (i : Fin 5) (q : State),
    (word (move i q)).length ≤ (word q).length + 1 := by decide +kernel

noncomputable section

abbrev system : CoxeterSystem diagram diagram.Group := diagram.toCoxeterSystem
local notation "W" => diagram.Group
local notation "S" => diagram.toCoxeterSystem.simple
local notation "π" => diagram.toCoxeterSystem.wordProd

private def action : W →* Function.End State := system.lift ⟨_, rels⟩

private lemma act_word (l : List (Fin 5)) (q : State) :
    action (π l) q = run l q := by
  induction l with
  | nil => rw [system.wordProd_nil, map_one]; rfl
  | cons i l ih =>
    have gen : action (S i) = actGen i := system.lift_apply_simple rels i
    rw [system.wordProd_cons, map_mul, gen]
    change move i (action (π l) q) = move i (run l q)
    rw [ih]

private lemma toggle (i : Fin 5) (a : Bool) (l : List (Fin 5)) :
    S i * π (put i a l) = π (put i (!a) l) := by
  cases a with
  | false => exact system.wordProd_cons i l |>.symm
  | true => exact system.simple_mul_simple_cancel_left (w := π l) i

private lemma slide (i j : Fin 5) (h : diagram i j = 2) (a : Bool) (l l' : List (Fin 5))
    (hl : S i * π l = π l') : S i * π (put j a l) = π (put j a l') := by
  have comm : S i * S j = S j * S i := by
    change π [i, j] = π [j, i]
    have e := system.wordProd_braidWord_eq i j
    have rev : diagram j i = 2 := (diagram.isSymm.apply i j).trans h
    unfold CoxeterSystem.braidWord at e
    rw [h, rev] at e
    exact e
  cases a with
  | false => exact hl
  | true =>
    change S i * π (j :: l) = π (j :: l')
    rw [system.wordProd_cons, system.wordProd_cons, ← mul_assoc, comm, mul_assoc, hl]

private lemma long_eq : π [0, 1, 0, 1, 0, 1] = π [1, 0, 1, 0, 1, 0] :=
  system.wordProd_braidWord_eq 0 1

private lemma ring0 (d : Fin 12) :
    S 0 * π (ringWord d) =
      π (ringWord (![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10] d)) := by
  fin_cases d <;> first | rfl | exact system.simple_mul_simple_cancel_left _

private lemma ring1 (d : Fin 12) :
    S 1 * π (ringWord d) =
      π (ringWord (![2, 4, 0, 6, 1, 8, 3, 10, 5, 11, 7, 9] d)) := by
  fin_cases d <;> try (first | rfl | exact system.simple_mul_simple_cancel_left _)
  · exact long_eq.symm
  · change S 1 * π [0, 1, 0, 1, 0, 1] = π [0, 1, 0, 1, 0]
    rw [long_eq, system.wordProd_cons, system.simple_mul_simple_cancel_left]

private lemma normal_step (i : Fin 5) (q : State) :
    S i * π (word q) = π (word (move i q)) := by
  rcases q with ⟨d, a, b, c⟩
  fin_cases i
  · exact slide 0 2 rfl a _ _ (slide 0 3 rfl b _ _ (slide 0 4 rfl c _ _ (ring0 d)))
  · exact slide 1 2 rfl a _ _ (slide 1 3 rfl b _ _ (slide 1 4 rfl c _ _ (ring1 d)))
  · exact toggle 2 a _
  · exact slide 3 2 rfl a _ _ (toggle 3 b _)
  · exact slide 4 2 rfl a _ _ (slide 4 3 rfl b _ _ (toggle 4 c _))

private def normal : State ≃ W where
  toFun q := π (word q)
  invFun w := action w start
  left_inv q := (act_word _ _).trans (reaches q)
  right_inv w := by
    change π (word (action w start)) = w
    apply system.simple_induction_left w
    · rw [map_one]; exact system.wordProd_nil
    · intro w i ih
      have gen : action (S i) = actGen i := system.lift_apply_simple rels i
      rw [map_mul, gen]
      change π (word (move i (action w start))) = S i * w
      rw [← normal_step, ih]

private lemma word_bound (l : List (Fin 5)) : (word (run l start)).length ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih => exact (lipschitz i (run l start)).trans (Nat.succ_le_succ ih)

private lemma length_eq (q : State) : system.length (normal q) = (word q).length := by
  refine le_antisymm (system.length_wordProd_le (word q)) ?_
  obtain ⟨l, h, hw⟩ := system.exists_isReduced (normal q)
  have he : q = run l start := by
    rw [← act_word, ← hw]
    exact (normal.symm_apply_apply q).symm
  rw [hw, h.eq]
  exact he.symm ▸ word_bound l

private lemma square_eq (q : State) : normal q ^ 2 = 1 ↔ run (word q) q = start := by
  rw [← normal.symm.injective.eq_iff, pow_two]
  change action (normal q * normal q) start = action 1 start ↔ _
  rw [map_one, map_mul]
  change action (π (word q)) (action (π (word q)) start) = start ↔ _
  rw [act_word, act_word, reaches]

def count {B G : Type} {M : CoxeterMatrix B} [Group G] (cs : CoxeterSystem M G)
    (j : ℕ) : ℕ := Nat.card {w : G // w ^ 2 = 1 ∧ cs.length w = 2 * j + 1}

private def tally (j : ℕ) : ℕ :=
  Fintype.card {q : State // run (word q) q = start ∧ (word q).length = 2 * j + 1}

private lemma count_eq (j : ℕ) : count system j = tally j := by
  unfold count tally
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (normal.subtypeEquiv fun q => by
    simp only [square_eq, length_eq])).symm

theorem odd_counts :
    count system 0 = 5 ∧ count system 1 = 9 ∧ count system 2 = 8 ∧ count system 3 = 9 ∧ count system 4 = 1 := by
  simp only [count_eq]
  decide +kernel

def WeaklyUnimodal (f : ℕ → ℕ) : Prop :=
  ∃ m, (∀ i j, i ≤ j → j ≤ m → f i ≤ f j) ∧ (∀ i j, m ≤ i → i ≤ j → f j ≤ f i)

/-- The odd involution counts of a finite Coxeter system fail weak unimodality. -/
theorem counterexample :
    ∃ (M : CoxeterMatrix (Fin 5)), Finite M.Group ∧ Nat.card M.Group = 96 ∧
      ¬ WeaklyUnimodal (count M.toCoxeterSystem) := by
  refine ⟨diagram, Finite.of_equiv _ normal, ?_, ?_⟩
  · rw [← Nat.card_congr normal, Nat.card_eq_fintype_card]
    decide
  · rintro ⟨m, up, down⟩
    change ∀ i j, i ≤ j → j ≤ m → count system i ≤ count system j at up
    change ∀ i j, m ≤ i → i ≤ j → count system j ≤ count system i at down
    obtain ⟨_, h₁, h₂, h₃, _⟩ := odd_counts
    by_cases h : 2 ≤ m
    · have := up 1 2 (by decide) h
      omega
    · have := down 2 3 (by omega) (by decide)
      omega

end
end HartRowleyOdd
