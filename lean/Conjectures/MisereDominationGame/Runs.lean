import Conjectures.MisereDominationGame.Positions
import Mathlib.Tactic.Abel

/-! # Runs of undominated vertices in a padded path

A padded path state is a Boolean list (`true` = undominated) with an extra dominated
sentinel at each end.  A move clears a window of three consecutive entries. -/

namespace MisereDominationGame

/-- Maximal run lengths of `true` entries (separated by single `false` entries; zeros allowed). -/
def runsAux : List Bool → ℕ → List ℕ
  | [], k => [k]
  | true :: l, k => runsAux l (k + 1)
  | false :: l, k => k :: runsAux l 0

def runs (l : List Bool) : List ℕ := runsAux l 0

/-- Summary of a list of heaps. -/
def lsum (L : List ℕ) : Sm := msum (L : Multiset ℕ)

@[simp] theorem lsum_nil : lsum [] = 0 := by simp [lsum]
@[simp] theorem lsum_cons (a : ℕ) (L : List ℕ) : lsum (a :: L) = sig a + lsum L := by
  simp [lsum, ← Multiset.cons_coe]
@[simp] theorem lsum_append (L M : List ℕ) : lsum (L ++ M) = lsum L + lsum M := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, add_assoc]

/-- Summary of a Boolean path state. -/
def summ (l : List Bool) : Sm := lsum (runs l)

theorem runsAux_append_false (A B : List Bool) (k : ℕ) :
    runsAux (A ++ false :: B) k = runsAux A k ++ runs B := by
  induction A generalizing k with
  | nil => simp [runsAux, runs]
  | cons x A ih => cases x <;> simp [runsAux, ih]

theorem runsAux_replicate (m : ℕ) (B : List Bool) (k : ℕ) :
    runsAux (List.replicate m true ++ B) k = runsAux B (k + m) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, runsAux, ih]; congr 1; omega

theorem runsAux_split (X : List Bool) (k : ℕ) :
    ∃ X₁ α, ∀ Z, runsAux (X ++ Z) k = X₁ ++ runsAux Z α := by
  induction X generalizing k with
  | nil => exact ⟨[], k, fun Z => by simp⟩
  | cons x X ih =>
    cases x
    · obtain ⟨X₁, α, h⟩ := ih 0
      exact ⟨k :: X₁, α, fun Z => by simp [runsAux, h]⟩
    · obtain ⟨X₁, α, h⟩ := ih (k + 1)
      exact ⟨X₁, α, fun Z => by simp [runsAux, h]⟩

theorem runsAux_head (Y : List Bool) : ∃ q Y₁, ∀ m, runsAux Y m = (m + q) :: Y₁ := by
  induction Y with
  | nil => exact ⟨0, [], fun m => by simp [runsAux]⟩
  | cons y Y ih =>
    cases y
    · exact ⟨0, runs Y, fun m => by simp [runsAux, runs]⟩
    · obtain ⟨q, Y₁, h⟩ := ih
      exact ⟨q + 1, Y₁, fun m => by simp [runsAux, h]; omega⟩

theorem summ_append_false (A B : List Bool) : summ (A ++ false :: B) = summ A + summ B := by
  simp [summ, runs, runsAux_append_false]

theorem summ_false_cons (B : List Bool) : summ (false :: B) = summ B := by
  simp [summ, runs, runsAux, sig_zero]

theorem summ_nil : summ [] = 0 := by simp [summ, runs, runsAux, sig_zero]

theorem summ_rep_false (m : ℕ) (B : List Bool) :
    summ (List.replicate m true ++ false :: B) = sig m + summ B := by
  simp [summ, runs, runsAux_replicate, runsAux]

theorem summ_rep (m : ℕ) : summ (List.replicate m true) = sig m := by
  have := runsAux_replicate m [] 0
  simp only [List.append_nil] at this
  simp [summ, runs, this, runsAux]

theorem coe_middle (X Y : List ℕ) (h : ℕ) :
    ((X ++ h :: Y : List ℕ) : Multiset ℕ) = h ::ₘ ((X ++ Y : List ℕ) : Multiset ℕ) := by
  rw [Multiset.cons_coe]; exact Multiset.coe_eq_coe.2 List.perm_middle

theorem lsum_eq_msum (L : List ℕ) : lsum L = msum (L : Multiset ℕ) := rfl

/-! ## Validity of padded states -/

/-- No undominated–dominated–undominated pattern (every gap has length at least two). -/
def NoTFT (p : List Bool) : Prop :=
  ∀ i, ¬ (p[i]? = some true ∧ p[i + 1]? = some false ∧ p[i + 2]? = some true)

/-- Padded path state: no gap of length one, sentinels at both ends, and some real
dominated vertex (so every run is bordered). -/
def Valid (p : List Bool) : Prop :=
  NoTFT p ∧ p.head? = some false ∧ p.getLast? = some false ∧
    ∃ j, 1 ≤ j ∧ j + 2 ≤ p.length ∧ p[j]? = some false

theorem noTFT_contra {U V : List Bool} (h : NoTFT (U ++ [true, false, true] ++ V)) : False := by
  apply h U.length
  simp

theorem clear_get (A B : List Bool) (a b c : Bool) (j : ℕ) :
    (A ++ [false, false, false] ++ B)[j]? =
      if A.length ≤ j ∧ j < A.length + 3 then some false else (A ++ [a, b, c] ++ B)[j]? := by
  split_ifs with hc
  · obtain ⟨d, rfl⟩ : ∃ d, j = A.length + d := ⟨j - A.length, by omega⟩
    have : d < 3 := by omega
    interval_cases d <;> simp
  · by_cases h1 : j < A.length
    · simp [List.append_assoc, List.getElem?_append_left h1]
    · obtain ⟨d, rfl⟩ : ∃ d, j = A.length + 3 + d := ⟨j - A.length - 3, by omega⟩
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      simp [show A.length + 3 + d - A.length = d + 3 by omega]

theorem some_ft : (some false : Option Bool) ≠ some true := by simp

theorem valid_clear' {A B : List Bool} {a b c : Bool} (hT : NoTFT (A ++ [a, b, c] ++ B))
    (hh : (A ++ [a, b, c] ++ B).head? = some false)
    (hl : (A ++ [a, b, c] ++ B).getLast? = some false) :
    Valid (A ++ [false, false, false] ++ B) := by
  have hg := clear_get A B a b c
  have hlen : (A ++ [false, false, false] ++ B).length = (A ++ [a, b, c] ++ B).length := by simp
  refine ⟨?_, ?_, ?_, A.length + 1, by omega, by simp; omega, by rw [hg]; simp⟩
  · intro i ⟨h1, h2, h3⟩
    rw [hg] at h1 h2 h3
    split_ifs at h1 h2 h3 <;> first
      | omega | exact hT i ⟨h1, h2, h3⟩ | exact (some_ft h1).elim | exact (some_ft h3).elim
  · rw [List.head?_eq_getElem?, hg]
    rw [List.head?_eq_getElem?] at hh
    split_ifs <;> simp_all
  · rw [List.getLast?_eq_getElem?, hg, hlen]
    rw [List.getLast?_eq_getElem?] at hl
    split_ifs <;> simp_all

theorem valid_clear {A B : List Bool} {a b c : Bool} (hv : Valid (A ++ [a, b, c] ++ B)) :
    Valid (A ++ [false, false, false] ++ B) :=
  valid_clear' hv.1 hv.2.1 hv.2.2.1

/-! ## A legal window move is a heap move -/

theorem summ_eq_lsum (l : List Bool) : summ l = lsum (runs l) := rfl

theorem finish_move {L : List ℕ} {X Y : List ℕ} {h : ℕ} {C S : Sm} (hL : L = X ++ h :: Y)
    (hC : Opt h C) (hS : S = lsum X + lsum Y + C) :
    ∃ h r C, (L : Multiset ℕ) = h ::ₘ r ∧ Opt h C ∧ S = msum r + C :=
  ⟨h, ((X ++ Y : List ℕ) : Multiset ℕ), C, by rw [hL, coe_middle], hC, by
    rw [hS, ← lsum_eq_msum, lsum_append]⟩

theorem move_heap (A B : List Bool) (a b c : Bool) (hmove : a = true ∨ b = true ∨ c = true)
    (hT : ¬ (a = true ∧ b = false ∧ c = true)) :
    ∃ h r C, ((runs (A ++ [a, b, c] ++ B) : List ℕ) : Multiset ℕ) = h ::ₘ r ∧ Opt h C ∧
      summ (A ++ [false, false, false] ++ B) = msum r + C := by
  obtain ⟨X₁, α, hX⟩ := runsAux_split A 0
  obtain ⟨q, Y₁, hY⟩ := runsAux_head B
  have hB : runsAux B 0 = q :: Y₁ := by simpa using hY 0
  have e1 : runs (A ++ [a, b, c] ++ B) = X₁ ++ runsAux ([a, b, c] ++ B) α := by
    simp only [runs, List.append_assoc]; exact hX _
  have e2 : summ (A ++ [false, false, false] ++ B) =
      lsum X₁ + sig α + (sig q + lsum Y₁) := by
    simp only [summ, runs, List.append_assoc]
    rw [hX]; simp [runsAux, hB, sig_zero, add_assoc]
  rw [e1, e2]
  cases a <;> cases b <;> cases c <;> simp only [List.cons_append, List.nil_append, runsAux, hY]
    <;> simp at hmove hT
  · -- F F T
    refine finish_move (X := X₁ ++ [α, 0]) (h := 1 + q) (Y := Y₁) (by simp)
      (by simpa using opt1 (h := 1 + q) (by omega)) ?_
    simp [sig_zero]; abel
  · -- F T F
    refine finish_move (X := X₁ ++ [α]) (h := 1) (Y := q :: Y₁) (by simp) (opt1 (by omega)) ?_
    simp [sig_zero]
  · -- F T T
    refine finish_move (X := X₁ ++ [α]) (h := 2 + q) (Y := Y₁) (by simp)
      (by simpa using opt2 (h := 2 + q) (by omega)) ?_
    simp; abel
  · -- T F F
    refine finish_move (X := X₁) (h := α + 1) (Y := 0 :: q :: Y₁) (by simp)
      (by simpa using opt1 (h := α + 1) (by omega)) ?_
    simp [sig_zero]; abel
  · -- T T F
    refine finish_move (X := X₁) (h := α + 2) (Y := q :: Y₁) (by simp)
      (by simpa using opt2 (h := α + 2) (by omega)) ?_
    simp; abel
  · -- T T T
    refine finish_move (X := X₁) (h := α + 3 + q) (Y := Y₁) (by simp)
      (opt3 α q (by omega)) ?_
    abel

/-! ## Every heap move is realized by a legal window move -/

theorem runsAux_cons_eq (l : List Bool) (k a : ℕ) (rest : List ℕ) (h : runsAux l k = a :: rest) :
    ∃ j, a = k + j ∧ ((l = List.replicate j true ∧ rest = []) ∨
      ∃ l₀, l = List.replicate j true ++ false :: l₀ ∧ runs l₀ = rest) := by
  induction l generalizing k with
  | nil => simp [runsAux] at h; exact ⟨0, by omega, Or.inl ⟨rfl, h.2⟩⟩
  | cons x l ih =>
    cases x
    · simp [runsAux] at h
      exact ⟨0, by omega, Or.inr ⟨l, by simp, by rw [runs, ← h.2]⟩⟩
    · simp only [runsAux] at h
      obtain ⟨j, hj, hl⟩ := ih (k + 1) h
      refine ⟨j + 1, by omega, ?_⟩
      rcases hl with ⟨rfl, hr⟩ | ⟨l₀, rfl, hr⟩
      · exact Or.inl ⟨by simp [List.replicate_succ], hr⟩
      · exact Or.inr ⟨l₀, by simp [List.replicate_succ], hr⟩

theorem runs_rep_false (m : ℕ) (P : List Bool) :
    runs (List.replicate m true ++ false :: P) = m :: runs P := by
  simp [runs, runsAux_replicate, runsAux]

theorem runs_rep (m : ℕ) : runs (List.replicate m true) = [m] := by
  have := runsAux_replicate m [] 0
  simp only [List.append_nil] at this
  simp [runs, this, runsAux]

theorem decomp (X : List ℕ) (p : List Bool) (h : ℕ) (Y : List ℕ) (hr : runs p = X ++ h :: Y) :
    ∃ P Q, p = P ++ List.replicate h true ++ Q ∧
      ((P = [] ∧ X = []) ∨ ∃ P₀, P = P₀ ++ [false] ∧ runs P₀ = X) ∧
      (Q = [] ∨ ∃ Q₀, Q = false :: Q₀ ∧ runs Q₀ = Y) := by
  induction X generalizing p with
  | nil =>
    obtain ⟨j, hj, hl⟩ := runsAux_cons_eq p 0 h Y (by simpa [runs] using hr)
    simp only [zero_add] at hj; subst hj
    rcases hl with ⟨rfl, -⟩ | ⟨l₀, rfl, hl₀⟩
    · exact ⟨[], [], by simp, Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
    · exact ⟨[], false :: l₀, by simp, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨l₀, rfl, hl₀⟩⟩
  | cons x X ih =>
    obtain ⟨j, hj, hl⟩ := runsAux_cons_eq p 0 x (X ++ h :: Y) (by simpa [runs] using hr)
    simp only [zero_add] at hj; subst hj
    rcases hl with ⟨-, hnil⟩ | ⟨l₀, rfl, hl₀⟩
    · simp at hnil
    · obtain ⟨P, Q, rfl, hP, hQ⟩ := ih l₀ hl₀
      refine ⟨List.replicate x true ++ false :: P, Q, by simp, Or.inr ?_, hQ⟩
      rcases hP with ⟨rfl, rfl⟩ | ⟨P₀, rfl, hP₀⟩
      · exact ⟨List.replicate x true, by simp, by rw [runs_rep]⟩
      · exact ⟨List.replicate x true ++ false :: P₀, by simp, by rw [runs_rep_false, hP₀]⟩

theorem opt_pos {h : ℕ} {C : Sm} (hC : Opt h C) : 1 ≤ h := by
  rcases hC with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨a, b, rfl, -⟩ <;> omega

theorem realize (p : List Bool) (hv : Valid p) (h : ℕ) (r : Multiset ℕ) (C : Sm)
    (hr : ((runs p : List ℕ) : Multiset ℕ) = h ::ₘ r) (hC : Opt h C) :
    ∃ A a b c B, p = A ++ [a, b, c] ++ B ∧ (a = true ∨ b = true ∨ c = true) ∧
      summ (A ++ [false, false, false] ++ B) = msum r + C := by
  have hmem : h ∈ runs p := by
    have : h ∈ (h ::ₘ r) := Multiset.mem_cons_self _ _
    rw [← hr] at this; exact Multiset.mem_coe.1 this
  obtain ⟨X, Y, hXY⟩ := List.append_of_mem hmem
  have hrXY : r = ((X ++ Y : List ℕ) : Multiset ℕ) := by
    rw [hXY, coe_middle] at hr; exact ((Multiset.cons_inj_right h).1 hr).symm
  have h1 := opt_pos hC
  obtain ⟨P, Q, rfl, hP, hQ⟩ := decomp X p h Y hXY
  obtain ⟨hT, hh, hl, j, hj1, hj2, hj⟩ := hv
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  rcases hP with ⟨rfl, -⟩ | ⟨P₀, rfl, hP₀⟩
  · simp [List.replicate_succ] at hh
  rcases hQ with rfl | ⟨Q₀, rfl, hQ₀⟩
  · have e : P₀ ++ [false] ++ List.replicate (m + 1) true ++ [] =
        (P₀ ++ [false] ++ List.replicate m true) ++ [true] := by simp [List.replicate_succ']
    rw [e, List.getLast?_concat] at hl; simp at hl
  have hmr : msum r = summ P₀ + summ Q₀ := by
    rw [hrXY, ← lsum_eq_msum, lsum_append, summ, summ, hP₀, hQ₀]
  rw [hmr]
  rcases hC with ⟨-, rfl⟩ | ⟨h2, rfl⟩ | ⟨a, b, hab, rfl⟩
  · -- remove one token, using a genuine border
    simp only [Nat.add_sub_cancel]
    rcases Q₀ with _ | ⟨x, Q₁⟩
    · rcases List.eq_nil_or_concat P₀ with rfl | ⟨P₁, x, rfl⟩
      · exfalso
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        simp at hj2
        have : j' < m + 1 := by omega
        rw [List.getElem?_append_left (by simpa using this)] at hj
        simp [this] at hj
      · simp only [List.concat_eq_append] at *
        cases x
        · refine ⟨P₁, false, false, true, List.replicate m true ++ [false], by
            simp [List.replicate_succ], by simp, ?_⟩
          have e : P₁ ++ [false, false, false] ++ (List.replicate m true ++ [false]) =
              P₁ ++ false :: (false :: false :: (List.replicate m true ++ false :: [])) := by simp
          rw [e, summ_append_false, summ_false_cons, summ_false_cons, summ_rep_false, summ_nil,
            summ_append_false, summ_nil]
          simp
        · exfalso; apply noTFT_contra (U := P₁) (V := List.replicate m true ++ [false])
          simpa [List.replicate_succ] using hT
    · cases x
      · refine ⟨P₀ ++ false :: List.replicate m true, true, false, false, Q₁, by
          simp [List.replicate_succ'], by simp, ?_⟩
        have e : P₀ ++ false :: List.replicate m true ++ [false, false, false] ++ Q₁ =
            P₀ ++ false :: (List.replicate m true ++ false :: (false :: false :: Q₁)) := by simp
        rw [e, summ_append_false, summ_rep_false, summ_false_cons, summ_false_cons]
        abel
      · exfalso; apply noTFT_contra (U := P₀ ++ false :: List.replicate m true) (V := Q₁)
        simpa [List.replicate_succ'] using hT
  · -- remove two tokens
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine ⟨P₀ ++ false :: List.replicate k true, true, true, false, Q₀, by
      simp [List.replicate_succ'], by simp, ?_⟩
    have e : P₀ ++ false :: List.replicate k true ++ [false, false, false] ++ Q₀ =
        P₀ ++ false :: (List.replicate k true ++ false :: (false :: false :: Q₀)) := by simp
    rw [e, summ_append_false, summ_rep_false, summ_false_cons, summ_false_cons]
    simp only [show k + 1 + 1 - 2 = k by omega]
    abel
  · -- remove three tokens and split
    refine ⟨P₀ ++ false :: List.replicate a true, true, true, true,
      List.replicate b true ++ false :: Q₀, ?_, by simp, ?_⟩
    · rw [show m + 1 = a + 3 + b by omega]
      simp [List.replicate_add]
    · have e : P₀ ++ false :: List.replicate a true ++ [false, false, false] ++
            (List.replicate b true ++ false :: Q₀) =
          P₀ ++ false :: (List.replicate a true ++ false :: (false :: false ::
            (List.replicate b true ++ false :: Q₀))) := by simp
      rw [e, summ_append_false, summ_rep_false, summ_false_cons, summ_false_cons,
        summ_rep_false]
      abel

end MisereDominationGame
