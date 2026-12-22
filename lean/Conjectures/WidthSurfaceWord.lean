import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Nodup
import Mathlib.Data.Prod.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Tactic.Common

/-!
# Cyclic words of directed edges

A one-face embedding is recorded by its boundary walk, a cyclic list of directed edges. Two ways
of adding a pair of paths keep the walk connected: a pair of paths between two vertices, and a
pair of loops at one vertex.
-/

namespace WidthSurface

open Relation

variable {α : Type*}

/-- Consecutive entries of a list. -/
def Next : List α → α → α → Prop
  | a :: b :: t, x, y => (x = a ∧ y = b) ∨ Next (b :: t) x y
  | _, _, _ => False

/-- Consecutive entries of a cyclic list. -/
def Cyc (l : List α) (x y : α) : Prop := Next l x y ∨ (l.getLast? = some x ∧ l.head? = some y)

theorem next_append (A B : List α) (x y : α) : Next (A ++ B) x y ↔
    Next A x y ∨ Next B x y ∨ (A.getLast? = some x ∧ B.head? = some y) := by
  induction A with
  | nil => simp [Next]
  | cons a A ih => cases A with
    | nil => cases B with
      | nil => simp [Next]
      | cons b B =>
        simp only [List.singleton_append, Next, false_or, List.getLast?_singleton,
          List.head?_cons, Option.some.injEq]
        rw [eq_comm (a := a), eq_comm (a := b)]
        tauto
    | cons b A =>
      simp only [List.cons_append, Next, List.getLast?_cons_cons] at ih ⊢
      rw [ih, or_assoc]

theorem Next.mem {l : List α} {x y : α} (h : Next l x y) : x ∈ l ∧ y ∈ l := by
  induction l with
  | nil => exact h.elim
  | cons a l ih => cases l with
    | nil => exact h.elim
    | cons b l =>
      rcases h with ⟨rfl, rfl⟩ | h
      · simp
      · exact ⟨.tail _ (ih h).1, .tail _ (ih h).2⟩

theorem Next.eq_append {l : List α} {x y : α} (h : Next l x y) :
    ∃ p q, l = p ++ x :: y :: q := by
  induction l with
  | nil => exact h.elim
  | cons a l ih => cases l with
    | nil => exact h.elim
    | cons b l =>
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ⟨[], l, rfl⟩
      · obtain ⟨p, q, e⟩ := ih h
        exact ⟨a :: p, q, by rw [e]; rfl⟩

theorem next_reverse (l : List α) (x y : α) : Next l.reverse x y ↔ Next l y x := by
  induction l with
  | nil => simp [Next]
  | cons a l ih =>
    rw [List.reverse_cons, next_append, ih]
    cases l with
    | nil => simp [Next]
    | cons b l =>
      simp only [Next, List.getLast?_reverse, List.head?_cons, Option.some.injEq, false_or]
      rw [eq_comm (a := a), eq_comm (a := b)]
      tauto

theorem next_map {β : Type*} (f : α → β) (l : List α) (x y : β) :
    Next (l.map f) x y ↔ ∃ x' y', Next l x' y' ∧ f x' = x ∧ f y' = y := by
  induction l with
  | nil => simp [Next]
  | cons a l ih => cases l with
    | nil => simp [Next]
    | cons b l =>
      simp only [List.map_cons, Next] at ih ⊢
      rw [ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨x', y', h, h'⟩)
        · exact ⟨a, b, .inl ⟨rfl, rfl⟩, rfl, rfl⟩
        · exact ⟨x', y', .inr h, h'⟩
      · rintro ⟨x', y', ⟨rfl, rfl⟩ | h, rfl, rfl⟩
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨x', y', h, rfl, rfl⟩

theorem next_range (n i j : ℕ) : Next (List.range n) i j ↔ j = i + 1 ∧ i + 1 < n := by
  induction n with
  | zero => simp [Next]
  | succ n ih =>
    rw [List.range_succ, next_append, ih]
    rcases n with _ | n
    · simp [Next]
    · simp only [Next, List.getLast?_range, List.head?_cons, Option.some.injEq, false_or]
      simp
      omega

theorem cyc_append (A B : List α) (x y : α) : Cyc (A ++ B) x y ↔ Cyc (B ++ A) x y := by
  unfold Cyc
  rw [next_append, next_append]
  rcases A.eq_nil_or_concat with rfl | ⟨A', a, rfl⟩
  · simp [Next]
  rcases B.eq_nil_or_concat with rfl | ⟨B', b, rfl⟩
  · simp [Next]
  have h1 : ∀ C : List α, (A' ++ [a] ++ C).head? = (A' ++ [a]).head? := by
    intro C; cases A' <;> rfl
  have h2 : ∀ C : List α, (B' ++ [b] ++ C).head? = (B' ++ [b]).head? := by
    intro C; cases B' <;> rfl
  have h3 : (A' ++ [a] ++ (B' ++ [b])).getLast? = some b := by
    rw [← List.append_assoc]; exact List.getLast?_concat
  have h4 : (B' ++ [b] ++ (A' ++ [a])).getLast? = some a := by
    rw [← List.append_assoc]; exact List.getLast?_concat
  rw [List.concat_eq_append, List.concat_eq_append, h1, h2, h3, h4, List.getLast?_concat,
    List.getLast?_concat]
  tauto

theorem isRotated_split {l l' : List α} (h : l ~r l') : ∃ A B, l = A ++ B ∧ l' = B ++ A := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨l.take (n % l.length), l.drop (n % l.length), (List.take_append_drop _ _).symm, ?_⟩
  exact List.rotate_eq_drop_append_take_mod

theorem cyc_rot {l l' : List α} (h : l ~r l') (x y : α) : Cyc l x y ↔ Cyc l' x y := by
  obtain ⟨A, B, rfl, rfl⟩ := isRotated_split h
  exact cyc_append A B x y

theorem Cyc.mem {l : List α} {x y : α} (h : Cyc l x y) : x ∈ l ∧ y ∈ l := by
  rcases h with h | ⟨h, h'⟩
  · exact h.mem
  · exact ⟨List.mem_of_getLast? h, List.mem_of_head? h'⟩

/-- Cut a cyclic list between two consecutive entries. -/
theorem Cyc.cut {l : List α} {x y : α} (h : Cyc l x y) :
    ∃ l', l ~r l' ∧ l'.head? = some y ∧ l'.getLast? = some x := by
  rcases h with h | ⟨h, h'⟩
  · obtain ⟨p, q, rfl⟩ := h.eq_append
    refine ⟨(y :: q) ++ (p ++ [x]), ?_, by simp,
      by rw [← List.append_assoc]; exact List.getLast?_concat⟩
    rw [show p ++ x :: y :: q = (p ++ [x]) ++ (y :: q) by simp]
    exact List.isRotated_append
  · exact ⟨l, .refl _, h', h⟩

/-- Cut a cyclic list with distinct entries at two places. -/
theorem Cyc.cut₂ {l : List α} {x y s t : α} (h : Cyc l x y) (h' : Cyc l s t)
    (hne : y ≠ t) : ∃ A B, l ~r (A ++ B) ∧ A.head? = some y ∧
      A.getLast? = some s ∧ B.head? = some t ∧ B.getLast? = some x := by
  obtain ⟨m, hm, h1, h2⟩ := h.cut
  rw [cyc_rot hm] at h'
  rcases h' with h' | ⟨_, h'⟩
  · obtain ⟨p, q, rfl⟩ := h'.eq_append
    refine ⟨p ++ [s], t :: q, by simpa using hm, ?_, by simp, rfl, ?_⟩
    · cases p <;> simpa using h1
    · rw [show p ++ s :: t :: q = (p ++ [s]) ++ (t :: q) by simp, List.getLast?_append] at h2
      cases e : (t :: q).getLast? with
      | none => simp at e
      | some z => rw [e] at h2; simpa using h2
  · rw [h1] at h'; exact absurd (Option.some.inj h') hne

/-! ### Boundary walks -/

variable {X : Type*}

/-- The boundary walk of a one-face embedding of a simple graph without vertices of degree one. -/
structure Ring (W : List (X × X)) : Prop where
  nodup : W.Nodup
  symm : ∀ {a b}, (a, b) ∈ W → (b, a) ∈ W
  irrefl : ∀ {a b}, (a, b) ∈ W → a ≠ b
  chain : ∀ {d e}, Cyc W d e → d.2 = e.1
  norev : ∀ {a v b}, Cyc W (a, v) (v, b) → a ≠ b
  link : ∀ {v b c}, (v, b) ∈ W → (v, c) ∈ W →
    ReflTransGen (fun b a => Cyc W (a, v) (v, b)) b c

theorem Ring.rot {W W' : List (X × X)} (h : W ~r W') (hW : Ring W) : Ring W' where
  nodup := h.nodup_iff.1 hW.nodup
  symm {a b} := by rw [← h.mem_iff, ← h.mem_iff]; exact hW.symm
  irrefl {a b} := by rw [← h.mem_iff]; exact hW.irrefl
  chain {d e} := by rw [← cyc_rot h]; exact hW.chain
  norev {a v b} := by rw [← cyc_rot h]; exact hW.norev
  link {v b c} := by
    rw [← h.mem_iff, ← h.mem_iff]
    intro h1 h2
    exact ReflTransGen.mono (fun _ _ h' => (cyc_rot h _ _).1 h') _ _ (hW.link h1 h2)

/-- The directed edges along a sequence of vertices. -/
def fw (f : ℕ → X) (n : ℕ) : List (X × X) := (List.range n).map fun i => (f i, f (i + 1))

/-- The same path backwards. -/
def bw (f : ℕ → X) (n : ℕ) : List (X × X) := ((fw f n).map Prod.swap).reverse

theorem mem_fw {f : ℕ → X} {n : ℕ} {d : X × X} : d ∈ fw f n ↔ ∃ i < n, d = (f i, f (i + 1)) := by
  simp [fw, eq_comm]

theorem mem_bw {f : ℕ → X} {n : ℕ} {d : X × X} : d ∈ bw f n ↔ ∃ i < n, d = (f (i + 1), f i) := by
  simp [bw, fw, eq_comm]

theorem next_fw {f : ℕ → X} {n : ℕ} {d e : X × X} : Next (fw f n) d e ↔
    ∃ i, i + 1 < n ∧ d = (f i, f (i + 1)) ∧ e = (f (i + 1), f (i + 2)) := by
  rw [fw, next_map]
  constructor
  · rintro ⟨i, j, h, rfl, rfl⟩
    obtain ⟨rfl, h2⟩ := (next_range _ _ _).1 h
    exact ⟨i, h2, rfl, rfl⟩
  · rintro ⟨i, h, rfl, rfl⟩
    exact ⟨i, i + 1, (next_range _ _ _).2 ⟨rfl, h⟩, rfl, rfl⟩

theorem next_bw {f : ℕ → X} {n : ℕ} {d e : X × X} : Next (bw f n) d e ↔
    ∃ i, i + 1 < n ∧ d = (f (i + 2), f (i + 1)) ∧ e = (f (i + 1), f i) := by
  rw [bw, next_reverse, next_map]
  constructor
  · rintro ⟨x, y, h, rfl, rfl⟩
    obtain ⟨i, h2, rfl, rfl⟩ := next_fw.1 h
    exact ⟨i, h2, rfl, rfl⟩
  · rintro ⟨i, h, rfl, rfl⟩
    exact ⟨_, _, next_fw.2 ⟨i, h, rfl, rfl⟩, rfl, rfl⟩

theorem head_fw (f : ℕ → X) {n : ℕ} (h : 0 < n) : (fw f n).head? = some (f 0, f 1) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [fw, List.range_succ_eq_map]

theorem last_fw (f : ℕ → X) {n : ℕ} (h : 0 < n) :
    (fw f n).getLast? = some (f (n - 1), f n) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [fw, List.range_succ]

theorem head_bw (f : ℕ → X) {n : ℕ} (h : 0 < n) : (bw f n).head? = some (f n, f (n - 1)) := by
  rw [bw, List.head?_reverse, List.getLast?_map, last_fw f h]; rfl

theorem last_bw (f : ℕ → X) {n : ℕ} (h : 0 < n) : (bw f n).getLast? = some (f 1, f 0) := by
  rw [bw, List.getLast?_reverse, List.head?_map, head_fw f h]; rfl

theorem length_fw (f : ℕ → X) (n : ℕ) : (fw f n).length = n := by simp [fw]

theorem length_bw (f : ℕ → X) (n : ℕ) : (bw f n).length = n := by simp [bw, fw]

end WidthSurface
