import Conjectures.SaganWilsonPlacticStability
import Conjectures.BksSkewNormality.Lists

/-!
# Insertion with a recording word

Words are read with the newest letter first.  Prepending a letter inserts it into the first column
of a semistandard tableau, given as the list of its columns; the recording word lists the columns
that receive the new cells.  The relation `RS w P q` is a bijection between words and pairs
consisting of a tableau and a recording word of the same shape, and a strict increase of the word
is a weak decrease of the recording word.  The Knuth relations and the single column bump are those
of `Conjectures.SaganWilsonPlacticStability`.
-/

open SaganWilsonPlacticStability (KEq Knuth cnt cnt_cons cnt_append cnt_add_one_le IsColumn
  IsTableau column_cases kEq_bump)

namespace BksSkewNormality

/-- `Ins x P P' c`: inserting `x` into the columns `P` gives `P'`, with the new cell in column
`c`. -/
inductive Ins : ℕ → List (List ℕ) → List (List ℕ) → ℕ → Prop
  | nil (x : ℕ) : Ins x [] [[x]] 0
  | stop (x : ℕ) (C : List ℕ) (Cs : List (List ℕ)) (h : ∀ c ∈ C, c < x) :
      Ins x (C :: Cs) ((x :: C) :: Cs) 0
  | bump (x y : ℕ) (A B : List ℕ) (Cs Ds : List (List ℕ)) (c : ℕ) (hxy : x ≤ y)
      (hA : ∀ a ∈ A, y < a) (hB : ∀ b ∈ B, b < x) (h : Ins y Cs Ds c) :
      Ins x ((A ++ y :: B) :: Cs) ((A ++ x :: B) :: Ds) (c + 1)

/-- A semistandard tableau without empty columns. -/
def Tab (P : List (List ℕ)) : Prop := IsTableau P ∧ ∀ C ∈ P, C ≠ []

theorem Tab.nil : Tab [] := ⟨⟨by simp, by simp⟩, by simp⟩

theorem Tab.tail {C : List ℕ} {P : List (List ℕ)} (h : Tab (C :: P)) : Tab P :=
  ⟨⟨fun D hD => h.1.1 D (by simp [hD]), (List.pairwise_cons.1 h.1.2).2⟩,
    fun D hD => h.2 D (by simp [hD])⟩

/-- The length of column `j`. -/
def len (P : List (List ℕ)) (j : ℕ) : ℕ := (P.getD j []).length

theorem Ins.exists (x : ℕ) {P : List (List ℕ)} (h : Tab P) : ∃ P' c, Ins x P P' c := by
  induction P generalizing x with
  | nil => exact ⟨_, _, .nil x⟩
  | cons C Cs ih =>
    have hcol := h.1.1 C (by simp)
    rcases column_cases hcol x with hC | ⟨A, y, B, rfl, hxy, hB⟩
    · exact ⟨_, _, .stop x C Cs hC⟩
    · obtain ⟨P', c, hI⟩ := ih y h.tail
      exact ⟨_, _, .bump x y A B Cs P' c hxy
        (fun a ha => (List.pairwise_append.1 hcol).2.2 a ha y (by simp)) hB hI⟩

theorem split_unique {x y y' : ℕ} {A A' B B' : List ℕ} (e : A ++ y :: B = A' ++ y' :: B')
    (h : x ≤ y) (h' : x ≤ y') (hA : ∀ a ∈ A, y < a) (hA' : ∀ a ∈ A', y' < a)
    (hB : ∀ b ∈ B, b < x) (hB' : ∀ b ∈ B', b < x) : A = A' ∧ y = y' ∧ B = B' := by
  have f1 : ∀ {A B : List ℕ} {y : ℕ}, x ≤ y → (∀ a ∈ A, y < a) → (∀ b ∈ B, b < x) →
      (A ++ y :: B).filter (fun t => x ≤ t) = A ++ [y] ∧
      (A ++ y :: B).filter (fun t => ¬ x ≤ t) = B := by
    intro A B y h hA hB
    have h1 : A.filter (fun t => x ≤ t) = A := List.filter_eq_self.2 fun a ha => by
      have := hA a ha; simp; omega
    have h2 : A.filter (fun t => ¬ x ≤ t) = [] := List.filter_eq_nil_iff.2 fun a ha => by
      have := hA a ha; simp; omega
    have h3 : B.filter (fun t => x ≤ t) = [] := List.filter_eq_nil_iff.2 fun a ha => by
      have := hB a ha; simp; omega
    have h4 : B.filter (fun t => ¬ x ≤ t) = B := List.filter_eq_self.2 fun a ha => by
      have := hB a ha; simp; omega
    rw [List.filter_append, List.filter_append, List.filter_cons, List.filter_cons, h1, h2, h3, h4]
    simp [h]
  have a1 := f1 h hA hB
  have a2 := f1 h' hA' hB'
  rw [e] at a1
  have := a1.1.symm.trans a2.1
  obtain ⟨r1, r2⟩ := List.append_inj' this rfl
  exact ⟨r1, by simpa using r2, a1.2.symm.trans a2.2⟩

theorem split_unique' {x x' y : ℕ} {A A' B B' : List ℕ} (e : A ++ x :: B = A' ++ x' :: B')
    (h : x ≤ y) (h' : x' ≤ y) (hA : ∀ a ∈ A, y < a) (hA' : ∀ a ∈ A', y < a)
    (hB : ∀ b ∈ B, b < x) (hB' : ∀ b ∈ B', b < x') : A = A' ∧ x = x' ∧ B = B' := by
  have f1 : ∀ {A B : List ℕ} {x : ℕ}, x ≤ y → (∀ a ∈ A, y < a) → (∀ b ∈ B, b < x) →
      (A ++ x :: B).filter (fun t => y < t) = A ∧
      (A ++ x :: B).filter (fun t => ¬ y < t) = x :: B := by
    intro A B x h hA hB
    have h1 : A.filter (fun t => y < t) = A := List.filter_eq_self.2 fun a ha => by
      have := hA a ha; simp; omega
    have h2 : A.filter (fun t => ¬ y < t) = [] := List.filter_eq_nil_iff.2 fun a ha => by
      have := hA a ha; simp; omega
    have h3 : (x :: B).filter (fun t => y < t) = [] := List.filter_eq_nil_iff.2 fun a ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · simp; omega
      · have := hB a ha; simp; omega
    have h4 : (x :: B).filter (fun t => ¬ y < t) = x :: B := List.filter_eq_self.2 fun a ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · simp; omega
      · have := hB a ha; simp; omega
    rw [List.filter_append, List.filter_append, h1, h2, h3, h4]
    simp
  have a1 := f1 h hA hB
  have a2 := f1 h' hA' hB'
  rw [e] at a1
  have := a1.2.symm.trans a2.2
  exact ⟨a1.1.symm.trans a2.1, by simpa using this⟩

theorem Ins.unique {x : ℕ} {P P₁ P₂ : List (List ℕ)} {c₁ c₂ : ℕ} (h₁ : Ins x P P₁ c₁)
    (h₂ : Ins x P P₂ c₂) : P₁ = P₂ ∧ c₁ = c₂ := by
  induction h₁ generalizing P₂ c₂ with
  | nil x => cases h₂; exact ⟨rfl, rfl⟩
  | stop x C Cs h =>
    cases h₂ with
    | stop => exact ⟨rfl, rfl⟩
    | bump _ y A B _ Ds c hxy hA hB h' => have := h y (by simp); omega
  | bump x y A B Cs Ds c hxy hA hB h ih =>
    generalize hP : (A ++ y :: B) :: Cs = P at h₂
    cases h₂ with
    | nil => simp at hP
    | stop _ C Cs' h' =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hP
      have := h' y (by simp); omega
    | bump _ y' A' B' Cs' Ds' c' hxy' hA' hB' h' =>
      obtain ⟨e, rfl⟩ := List.cons.inj hP
      obtain ⟨rfl, rfl, rfl⟩ := split_unique e hxy hxy' hA hA' hB hB'
      obtain ⟨rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl⟩

/-- Reverse insertion is single valued. -/
theorem Ins.inj {x₁ x₂ : ℕ} {P₁ P₂ P : List (List ℕ)} {c : ℕ} (t₁ : Tab P₁) (t₂ : Tab P₂)
    (h₁ : Ins x₁ P₁ P c) (h₂ : Ins x₂ P₂ P c) : x₁ = x₂ ∧ P₁ = P₂ := by
  induction h₁ generalizing x₂ P₂ with
  | nil x =>
    generalize hP : [[x]] = P at h₂
    cases h₂ with
    | nil => simpa using hP
    | stop _ C Cs h' =>
      obtain ⟨e, rfl⟩ := List.cons.inj hP
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact absurd rfl (t₂.2 [] (by simp))
  | stop x C Cs h =>
    generalize hP : (x :: C) :: Cs = P at h₂
    cases h₂ with
    | nil =>
      obtain ⟨e, rfl⟩ := List.cons.inj hP
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact absurd rfl (t₁.2 [] (by simp))
    | stop _ C' Cs' h' =>
      obtain ⟨e, rfl⟩ := List.cons.inj hP
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact ⟨rfl, rfl⟩
  | bump x y A B Cs Ds c hxy hA hB h ih =>
    generalize hP : (A ++ x :: B) :: Ds = P at h₂
    cases h₂ with
    | bump _ y' A' B' Cs' Ds' c' hxy' hA' hB' h' =>
      obtain ⟨e, rfl⟩ := List.cons.inj hP
      obtain ⟨rfl, rfl⟩ := ih t₁.tail t₂.tail h'
      obtain ⟨rfl, rfl, rfl⟩ := split_unique' e hxy hxy' hA hA' hB hB'
      exact ⟨rfl, rfl⟩

theorem cnt_bump (A B : List ℕ) {x y : ℕ} (hxy : x ≤ y) (t : ℕ) :
    cnt (A ++ x :: B) t = cnt (A ++ y :: B) t + if x ≤ t ∧ t < y then 1 else 0 := by
  simp only [cnt_append, cnt_cons]
  split_ifs <;> omega

/-- Insertion keeps the tableau, and all new columns stay below any column that contains the
letter and dominates the old ones. -/
theorem Ins.tab_aux {x : ℕ} {P P' : List (List ℕ)} {c : ℕ} (h : Ins x P P' c) (hP : Tab P) :
    Tab P' ∧ KEq (x :: P.flatten) P'.flatten ∧
      ∀ D, x ∈ D → (∀ C ∈ P, cnt C ≤ cnt D) → ∀ C ∈ P', cnt C ≤ cnt D := by
  induction h with
  | nil x =>
    refine ⟨⟨⟨by simp, by simp⟩, by simp⟩, .refl _, fun D hx _ C hC t => ?_⟩
    obtain rfl : C = [x] := by simpa using hC
    by_cases ht : x ≤ t
    · have : 0 < cnt D t := List.countP_pos_iff.2 ⟨x, hx, by simpa using ht⟩
      simpa [cnt, ht] using this
    · simp [cnt, ht]
  | stop x C Cs h =>
    have hcol := hP.1.1 C (by simp)
    have hpw := List.pairwise_cons.1 hP.1.2
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, .refl _, fun D hx hD E hE => ?_⟩
    · intro D hD
      rcases List.mem_cons.1 hD with rfl | hD
      · exact List.pairwise_cons.2 ⟨h, hcol⟩
      · exact hP.tail.1.1 D hD
    · refine List.pairwise_cons.2 ⟨fun D hD t => (hpw.1 D hD t).trans ?_, hpw.2⟩
      rw [cnt_cons]; exact Nat.le_add_right _ _
    · intro D hD
      rcases List.mem_cons.1 hD with rfl | hD
      · simp
      · exact hP.tail.2 D hD
    · rcases List.mem_cons.1 hE with rfl | hE
      · intro t
        rw [cnt_cons]
        split_ifs with ht
        · exact cnt_add_one_le hx (hD C (by simp)) ht fun c hc _ => h c hc
        · exact hD C (by simp) t
      · exact hD E (by simp [hE])
  | bump x y A B Cs Ds c hxy hA hB h ih =>
    have hcol := hP.1.1 _ (List.mem_cons_self)
    have hpw := List.pairwise_cons.1 hP.1.2
    obtain ⟨hDs, hk, hdom⟩ := ih hP.tail
    obtain ⟨hAc, hyB, hAB⟩ := List.pairwise_append.1 hcol
    have hge : cnt (A ++ y :: B) ≤ cnt (A ++ x :: B) := fun t => by
      rw [cnt_bump A B hxy t]; exact Nat.le_add_right _ _
    have hnew : ∀ E ∈ Ds, cnt E ≤ cnt (A ++ x :: B) := fun E hE =>
      (hdom (A ++ y :: B) (by simp) hpw.1 E hE).trans hge
    refine ⟨⟨⟨?_, List.pairwise_cons.2 ⟨hnew, hDs.1.2⟩⟩, ?_⟩, ?_, ?_⟩
    · intro D hD
      rcases List.mem_cons.1 hD with rfl | hD
      · refine List.pairwise_append.2 ⟨hAc, List.pairwise_cons.2
          ⟨hB, (List.pairwise_cons.1 hyB).2⟩, fun a ha b hb => ?_⟩
        have := hA a ha
        rcases List.mem_cons.1 hb with rfl | hb
        · show b < a; omega
        · have := hB b hb; show b < a; omega
      · exact hDs.1.1 D hD
    · intro D hD
      rcases List.mem_cons.1 hD with rfl | hD
      · simp
      · exact hDs.2 D hD
    · have k₁ := KEq.append_right (kEq_bump hcol hxy hB) Cs.flatten
      have k₂ := KEq.append_left hk (A ++ x :: B)
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.flatten_cons] at *
      exact .trans _ _ _ k₁ k₂
    · intro D hx hD E hE
      have h₁ : cnt (A ++ x :: B) ≤ cnt D := by
        intro t
        rw [cnt_bump A B hxy t]
        split_ifs with ht
        · refine cnt_add_one_le hx (hD _ (by simp)) ht.1 fun c hc hct => ?_
          rcases List.mem_append.1 hc with hc | hc
          · have := hA c hc; omega
          · rcases List.mem_cons.1 hc with rfl | hc
            · omega
            · exact hB c hc
        · exact hD _ (by simp) t
      rcases List.mem_cons.1 hE with rfl | hE
      · exact h₁
      · exact (hnew E hE).trans h₁

theorem Ins.len {x : ℕ} {P P' : List (List ℕ)} {c : ℕ} (h : Ins x P P' c) (j : ℕ) :
    len P' j = len P j + if j = c then 1 else 0 := by
  induction h generalizing j with
  | nil x => cases j <;> simp [BksSkewNormality.len]
  | stop x C Cs h => cases j <;> simp [BksSkewNormality.len]
  | bump x y A B Cs Ds c hxy hA hB h ih =>
    cases j with
    | zero => simp [BksSkewNormality.len]
    | succ j => simpa [BksSkewNormality.len] using ih j

/-- The row bumping lemma: a larger letter lands weakly to the left, a weakly smaller one strictly
to the right. -/
theorem Ins.desc {x x' : ℕ} {P P₁ P₂ : List (List ℕ)} {c c' : ℕ} (h : Ins x P P₁ c)
    (h' : Ins x' P₁ P₂ c') : x < x' ↔ c' ≤ c := by
  induction h generalizing x' P₂ c' with
  | nil x =>
    generalize hP : [[x]] = P at h'
    cases h' with
    | nil => simp at hP
    | stop _ C Cs h =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hP
      have := h x (by simp); omega
    | bump _ y A B Cs Ds c hxy hA hB h =>
      obtain ⟨e, rfl⟩ := List.cons.inj hP
      have : y ∈ [x] := by rw [e]; simp
      simp at this; omega
  | stop x C Cs h =>
    generalize hP : (x :: C) :: Cs = P at h'
    cases h' with
    | nil => simp at hP
    | stop _ C' Cs' h' =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hP
      have := h' x (by simp); omega
    | bump _ y A B Cs Ds c hxy hA hB h' =>
      obtain ⟨e, rfl⟩ := List.cons.inj hP
      have : y ∈ x :: C := by rw [e]; simp
      rcases List.mem_cons.1 this with rfl | hy
      · omega
      · have := h y hy; omega
  | bump x y A B Cs Ds c hxy hA hB h ih =>
    generalize hP : (A ++ x :: B) :: Ds = P at h'
    cases h' with
    | nil => simp at hP
    | stop _ C' Cs' h' =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hP
      have := h' x (by simp); omega
    | bump _ y' A' B' Cs' Ds' c' hxy' hA' hB' h' =>
      obtain ⟨e, rfl⟩ := List.cons.inj hP
      have h1 := ih h'
      have h2 : x < x' ↔ y < y' := by
        constructor
        · intro hx
          have : y' ∈ A ++ x :: B := by rw [e]; simp
          rcases List.mem_append.1 this with hy | hy
          · exact hA y' hy
          · rcases List.mem_cons.1 hy with rfl | hy
            · omega
            · have := hB y' hy; omega
        · intro hy
          by_contra hx
          have : x ∈ A' ++ y' :: B' := by rw [← e]; simp
          rcases List.mem_append.1 this with hy | hy
          · have := hA' x hy; omega
          · rcases List.mem_cons.1 hy with rfl | hy
            · omega
            · have := hB' x hy; omega
      rw [h2, h1]; omega

theorem head_le_length {C D : List ℕ} (h : cnt D ≤ cnt C) : D.length ≤ C.length := by
  have h1 : ∀ E : List ℕ, ∀ t, (∀ e ∈ E, e ≤ t) → cnt E t = E.length := fun E t ht =>
    List.countP_eq_length.2 fun e he => by simpa using ht e he
  have h2 : ∀ E : List ℕ, ∃ t, ∀ e ∈ E, e ≤ t := fun E => ⟨E.sum, fun e he => List.le_sum_of_mem he⟩
  obtain ⟨t, ht⟩ := h2 D
  rw [← h1 D t ht]
  exact (h t).trans List.countP_le_length

/-- A letter `≤ y` in a column splits it at the largest such letter. -/
theorem column_cases' {C : List ℕ} (hC : IsColumn C) (y : ℕ) :
    (∀ c ∈ C, y < c) ∨ ∃ A x B, C = A ++ x :: B ∧ x ≤ y ∧ ∀ a ∈ A, y < a := by
  induction C with
  | nil => simp
  | cons c C ih =>
    have hC' := List.pairwise_cons.1 hC
    by_cases hc : y < c
    · rcases ih hC'.2 with h | ⟨A, x, B, rfl, hx, hA⟩
      · exact .inl (by simpa [hc] using h)
      · exact .inr ⟨c :: A, x, B, rfl, hx, by simpa [hc] using hA⟩
    · exact .inr ⟨[], c, C, rfl, by omega, by simp⟩

/-- After insertion the first column contains the letter and dominates the old columns. -/
theorem Ins.head {x : ℕ} {P P' : List (List ℕ)} {c : ℕ} (h : Ins x P P' c) (hP : Tab P) :
    ∃ D' ∈ P', x ∈ D' ∧ ∀ D ∈ P, cnt D ≤ cnt D' := by
  have hpw : ∀ C Cs, P = C :: Cs → ∀ D ∈ P, cnt D ≤ cnt C := by
    rintro C Cs rfl D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · exact le_rfl
    · exact (List.pairwise_cons.1 hP.1.2).1 D hD
  cases h with
  | nil x => exact ⟨[x], by simp, by simp, by simp⟩
  | stop x C Cs h =>
    refine ⟨x :: C, by simp, by simp, fun D hD => (hpw C Cs rfl D hD).trans fun t => ?_⟩
    rw [cnt_cons]; exact Nat.le_add_right _ _
  | bump x y A B Cs Ds c hxy hA hB h =>
    refine ⟨A ++ x :: B, by simp, by simp, fun D hD => (hpw _ Cs rfl D hD).trans fun t => ?_⟩
    rw [cnt_bump A B hxy t]; exact Nat.le_add_right _ _

/-- Reverse insertion from a corner. -/
theorem Ins.exists_inv {P' : List (List ℕ)} (hP : Tab P') (c : ℕ)
    (hc : BksSkewNormality.len P' (c + 1) < BksSkewNormality.len P' c) :
    ∃ x P, Ins x P P' c ∧ Tab P := by
  induction c generalizing P' with
  | zero =>
    cases P' with
    | nil => simp [BksSkewNormality.len] at hc
    | cons C Cs =>
      have hcol := hP.1.1 C (by simp)
      have hpw := List.pairwise_cons.1 hP.1.2
      cases C with
      | nil => exact absurd rfl (hP.2 [] (by simp))
      | cons x C =>
        have hx := List.pairwise_cons.1 hcol
        cases Cs with
        | nil =>
          by_cases hC : C = []
          · subst hC; exact ⟨x, [], .nil x, .nil⟩
          · exact ⟨x, [C], .stop x C [] hx.1, ⟨⟨by simpa using hx.2, by simp⟩, by simpa using hC⟩⟩
        | cons D Cs =>
          have hlen : D.length ≤ C.length := by
            simp [BksSkewNormality.len] at hc; omega
          have hD0 : D ≠ [] := hP.2 D (by simp)
          have hC0 : C ≠ [] := by
            rintro rfl; exact hD0 (List.length_eq_zero_iff.1 (by simpa using hlen))
          have key : cnt D ≤ cnt C := by
            intro t
            by_cases ht : x ≤ t
            · refine le_trans List.countP_le_length (hlen.trans (le_of_eq ?_))
              exact (List.countP_eq_length.2 fun e he => by
                have : e < x := hx.1 e he
                simp; omega).symm
            · have := hpw.1 D (by simp) t
              rw [cnt_cons] at this; simpa [ht] using this
          refine ⟨x, C :: D :: Cs, .stop x C _ hx.1, ⟨⟨?_, ?_⟩, ?_⟩⟩
          · intro E hE
            rcases List.mem_cons.1 hE with rfl | hE
            · exact hx.2
            · exact hP.tail.1.1 E hE
          · refine List.pairwise_cons.2 ⟨fun E hE => ?_, hpw.2⟩
            rcases List.mem_cons.1 hE with rfl | hE
            · exact key
            · exact ((List.pairwise_cons.1 hpw.2).1 E hE).trans key
          · intro E hE
            rcases List.mem_cons.1 hE with rfl | hE
            · exact hC0
            · exact hP.tail.2 E hE
  | succ c ih =>
    cases P' with
    | nil => simp [BksSkewNormality.len] at hc
    | cons C Cs =>
      have hcol := hP.1.1 C (by simp)
      have hpw := List.pairwise_cons.1 hP.1.2
      obtain ⟨y, Ps, hI, hT⟩ := ih hP.tail (by simpa [BksSkewNormality.len] using hc)
      obtain ⟨D', hD', hyD, hdom⟩ := hI.head hT
      have hE := hpw.1 D' hD'
      have hpos : 0 < cnt C y :=
        lt_of_lt_of_le (List.countP_pos_iff.2 ⟨y, hyD, by simp⟩) (hE y)
      rcases column_cases' hcol y with h | ⟨A, x, B, rfl, hxy, hA⟩
      · obtain ⟨z, hz, hz'⟩ := List.countP_pos_iff.1 hpos
        have := h z hz; simp at hz'; omega
      · obtain ⟨hAc, hxB, hAB⟩ := List.pairwise_append.1 hcol
        have hB := (List.pairwise_cons.1 hxB).1
        refine ⟨x, (A ++ y :: B) :: Ps, .bump x y A B Ps Cs c hxy hA hB hI, ⟨⟨?_, ?_⟩, ?_⟩⟩
        · intro E hE
          rcases List.mem_cons.1 hE with rfl | hE
          · refine List.pairwise_append.2 ⟨hAc, List.pairwise_cons.2
              ⟨fun b hb => ?_, (List.pairwise_cons.1 hxB).2⟩, fun a ha b hb => ?_⟩
            · have : b < x := hB b hb
              show b < y; omega
            · have := hA a ha
              rcases List.mem_cons.1 hb with rfl | hb
              · exact this
              · have : b < x := hB b hb
                show b < a; omega
          · exact hT.1.1 E hE
        · refine List.pairwise_cons.2 ⟨fun E hEm t => ?_, hT.1.2⟩
          have h1 := cnt_bump A B hxy t
          have h2 : cnt E t ≤ cnt (A ++ x :: B) t := (hdom E hEm).trans hE t
          show cnt E t ≤ cnt (A ++ y :: B) t
          split_ifs at h1 with ht
          · have h3 : cnt E t ≤ cnt D' t := hdom E hEm t
            have h4 := SaganWilsonPlacticStability.cnt_lt_of_mem hyD ht.2 le_rfl
            have h5 : cnt D' y ≤ cnt (A ++ x :: B) y := hE y
            have h6 : cnt (A ++ x :: B) y = cnt (A ++ x :: B) t :=
              SaganWilsonPlacticStability.cnt_eq_of_gap ht.2.le fun c hc hcy => by
                rcases List.mem_append.1 hc with hc | hc
                · have := hA c hc; omega
                · rcases List.mem_cons.1 hc with rfl | hc
                  · exact ht.1
                  · have : c < x := hB c hc
                    omega
            omega
          · omega
        · intro E hE
          rcases List.mem_cons.1 hE with rfl | hE
          · simp
          · exact hT.2 E hE

/-! ## Words, tableaux and recording words -/

/-- `RS w P q`: the word `w`, newest letter first, has insertion tableau `P` and recording word `q`,
also newest first. -/
inductive RS : List ℕ → List (List ℕ) → List ℕ → Prop
  | nil : RS [] [] []
  | cons {w : List ℕ} {P : List (List ℕ)} {q : List ℕ} (x : ℕ) {P' : List (List ℕ)} {c : ℕ}
      (h : RS w P q) (hI : Ins x P P' c) : RS (x :: w) P' (c :: q)

/-- Every suffix of the word, added to `m`, gives a partition. -/
def PthR (m : ℕ → ℕ) : List ℕ → Prop
  | [] => True
  | a :: t => (Antitone fun i => m i + (a :: t).count i) ∧ PthR m t

theorem RS.tab {w : List ℕ} {P : List (List ℕ)} {q : List ℕ} (h : RS w P q) : Tab P := by
  induction h with
  | nil => exact .nil
  | cons x h hI ih => exact (hI.tab_aux ih).1

theorem RS.keq {w : List ℕ} {P : List (List ℕ)} {q : List ℕ} (h : RS w P q) : KEq w P.flatten := by
  induction h with
  | nil => exact .refl _
  | cons x h hI ih => exact .trans _ _ _ (KEq.append_left ih [x]) (hI.tab_aux h.tab).2.1

theorem RS.len {w : List ℕ} {P : List (List ℕ)} {q : List ℕ} (h : RS w P q) (j : ℕ) :
    len P j = q.count j := by
  induction h with
  | nil => simp [BksSkewNormality.len]
  | cons x h hI ih =>
    rw [hI.len, ih, List.count_cons]
    simp only [beq_iff_eq, @eq_comm _ j]

theorem Tab.antitone_len {P : List (List ℕ)} (h : Tab P) : Antitone (BksSkewNormality.len P) := by
  refine antitone_nat_of_succ_le fun j => ?_
  induction P generalizing j with
  | nil => simp [BksSkewNormality.len]
  | cons C P ih =>
    cases j with
    | succ j => simpa [BksSkewNormality.len] using ih h.tail j
    | zero =>
      cases P with
      | nil => simp [BksSkewNormality.len]
      | cons D P =>
        simpa [BksSkewNormality.len] using
          head_le_length ((List.pairwise_cons.1 h.1.2).1 D (by simp))

theorem RS.pthR {w : List ℕ} {P : List (List ℕ)} {q : List ℕ} (h : RS w P q) : PthR 0 q := by
  induction h with
  | nil => trivial
  | cons x h hI ih =>
    refine ⟨?_, ih⟩
    have h1 := (h.cons x hI).tab.antitone_len
    have h2 : BksSkewNormality.len _ = _ := funext (h.cons x hI).len
    rw [h2] at h1
    simpa using h1

theorem RS.length {w : List ℕ} {P : List (List ℕ)} {q : List ℕ} (h : RS w P q) :
    q.length = w.length := by
  induction h with
  | nil => rfl
  | cons x h hI ih => simp [ih]

theorem RS.exists (w : List ℕ) : ∃ P q, RS w P q := by
  induction w with
  | nil => exact ⟨_, _, .nil⟩
  | cons x w ih =>
    obtain ⟨P, q, h⟩ := ih
    obtain ⟨P', c, hI⟩ := Ins.exists x h.tab
    exact ⟨_, _, h.cons x hI⟩

theorem RS.unique {w : List ℕ} {P P₂ : List (List ℕ)} {q q₂ : List ℕ} (h : RS w P q)
    (h₂ : RS w P₂ q₂) : P = P₂ ∧ q = q₂ := by
  induction h generalizing P₂ q₂ with
  | nil => cases h₂; exact ⟨rfl, rfl⟩
  | cons x h hI ih =>
    cases h₂ with
    | cons _ h' hI' =>
      obtain ⟨rfl, rfl⟩ := ih h'
      obtain ⟨rfl, rfl⟩ := hI.unique hI'
      exact ⟨rfl, rfl⟩

theorem RS.inj {w w₂ : List ℕ} {P : List (List ℕ)} {q : List ℕ} (h : RS w P q)
    (h₂ : RS w₂ P q) : w = w₂ := by
  induction h generalizing w₂ with
  | nil => cases h₂; rfl
  | cons x h hI ih =>
    cases h₂ with
    | cons _ h' hI' =>
      obtain ⟨rfl, rfl⟩ := hI.inj h.tab h'.tab hI'
      rw [ih h']

theorem RS.surj {q : List ℕ} {P : List (List ℕ)} (hP : Tab P) (hq : PthR 0 q)
    (hlen : ∀ j, BksSkewNormality.len P j = q.count j) : ∃ w, RS w P q := by
  induction q generalizing P with
  | nil =>
    cases P with
    | nil => exact ⟨_, .nil⟩
    | cons C P =>
      have := hlen 0
      simp only [BksSkewNormality.len, List.getD_cons_zero, List.count_nil,
        List.length_eq_zero_iff] at this
      exact absurd this (hP.2 C (by simp))
  | cons c q ih =>
    have hq' : Antitone fun i => (0 : ℕ → ℕ) i + q.count i := by
      cases q with
      | nil => intro _ _ _; simp
      | cons d q => exact hq.2.1
    have h1 := hq' (Nat.le_succ c)
    simp only [Pi.zero_apply, zero_add, Nat.succ_eq_add_one] at h1
    obtain ⟨x, P₀, hI, hT⟩ := Ins.exists_inv hP c (by
      rw [hlen, hlen]
      simp only [List.count_cons, beq_self_eq_true, ite_true, beq_iff_eq]
      rw [ite_eq_right (by omega)]; omega)
    obtain ⟨w, hw⟩ := ih hT hq.2 fun j => by
      have h2 := hlen j
      rw [hI.len, List.count_cons] at h2
      simp only [beq_iff_eq, @eq_comm _ j] at h2
      omega
    exact ⟨_, hw.cons x hI⟩

/-- Strict increases of the word are weak decreases of the recording word. -/
theorem RS.desc {w : List ℕ} {x x' : ℕ} {P : List (List ℕ)} {q : List ℕ}
    (h : RS (x' :: x :: w) P q) : ∃ c c' t P₀, q = c' :: c :: t ∧ RS (x :: w) P₀ (c :: t) ∧
      (x < x' ↔ c' ≤ c) := by
  cases h with
  | cons _ h hI =>
    cases h with
    | cons _ h hI₀ => exact ⟨_, _, _, _, rfl, h.cons x hI₀, hI₀.desc hI⟩

theorem dsc_append (l : List ℕ) (a b : ℕ) :
    dsc (l ++ [a, b]) = dsc (l ++ [a]) ++ [decide (a < b)] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => simp [dsc]
    | cons y l => simpa [dsc] using ih

/-- In the order of the labels, the descents of the word are the non-ascents of the recording
word. -/
theorem RS.dsc_eq {w : List ℕ} {P : List (List ℕ)} {q : List ℕ} (h : RS w P q) :
    dsc w.reverse = (dsc q.reverse).map (! ·) := by
  induction w generalizing P q with
  | nil => cases h; rfl
  | cons x' w ih =>
    cases w with
    | nil =>
      cases h with
      | cons _ h hI => cases h; rfl
    | cons x w =>
      obtain ⟨c, c', t, P₀, rfl, h', hd⟩ := h.desc
      have := ih h'
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at this ⊢
      rw [dsc_append, dsc_append, this, List.map_append]
      congr 1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      by_cases hx : x < x'
      · have := hd.1 hx; simp [hx]; omega
      · have := mt hd.2 hx; simp [hx]; omega

end BksSkewNormality
