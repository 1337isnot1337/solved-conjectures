import Conjectures.CompoundTraceOracleBudget

/-! Evaluate the list of permanent requests before taking medians.
The second stage receives only the stored rational answers. -/

namespace CompoundTrace.RandomTape
open Finset Amplification IntegerQuery

namespace Batch

variable {J : Type}

structure Table (J : Type) where
  rows : List (J × ℚ)
  calls : ℕ
  charged : ℕ

/-- A job returns a rescaled estimate and its charge. -/
def collect (job : J → ℚ × ℕ) : List J → Table J
  | [] => ⟨[],0,0⟩
  | j :: js =>
    let (q,c) := job j
    let b := collect job js
    ⟨(j,q) :: b.rows, b.calls+1, c+b.charged⟩

theorem trace (job : J → ℚ × ℕ) (js : List J) :
    (collect job js).rows.map Prod.fst = js ∧ (collect job js).calls = js.length := by
  induction js with
  | nil => exact ⟨rfl,rfl⟩
  | cons j js ih => simp only [collect,List.map_cons,ih.1,ih.2,List.length_cons,and_self]

variable [DecidableEq J]

theorem cost (job : J → ℚ × ℕ) {js : List J} (hn : js.Nodup) :
    (collect job js).charged = ∑ j ∈ js.toFinset, (job j).2 := by
  induction js with
  | nil => simp [collect]
  | cons j js ih =>
    obtain ⟨h,hn⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,sum_insert (by simpa using h),collect]
    exact congrArg ((job j).2 + ·) (ih hn)

/-- Lookup returns both the stored value and the number of key comparisons. -/
def lookup (j : J) : List (J × ℚ) → ℚ × ℕ
  | [] => (0,0)
  | (i,q) :: rs =>
    if j = i then (q,1)
    else
      let (x,c) := lookup j rs
      (x,c+1)

theorem lookup_le (j : J) (rows : List (J × ℚ)) :
    (lookup j rows).2 ≤ rows.length := by
  induction rows with
  | nil => exact le_rfl
  | cons h rs ih =>
    obtain ⟨i,q⟩ := h
    by_cases he : j = i
    · simp [lookup,he]
    simpa only [lookup,ite_eq_right he,List.length_cons,Nat.add_le_add_iff_right] using ih

theorem lookup_collect (job : J → ℚ × ℕ) {js : List J} {j : J} (hj : j ∈ js) :
    (lookup j (collect job js).rows).1 = (job j).1 := by
  induction js with
  | nil => simp at hj
  | cons i js ih =>
    by_cases he : j = i
    · simp [collect,lookup,he]
    simpa only [collect,lookup,ite_eq_right he] using ih ((List.mem_cons.mp hj).resolve_left he)

end Batch


open Batch

variable {I : Type} [Fintype I] {A d : ℕ}

def plan (Q : I → I → ℚ) (ε δ : ℚ) : List (Calls Q ε δ) :=
  List.finRange _ ×ˢ List.finRange _

theorem plan_nodup (Q : I → I → ℚ) (ε δ : ℚ) :
    (plan Q ε δ).Nodup :=
  (List.nodup_finRange _).product (List.nodup_finRange _)

theorem plan_mem (Q : I → I → ℚ) (ε δ : ℚ) (j : Calls Q ε δ) : j ∈ plan Q ε δ :=
  List.mem_product.mpr ⟨List.mem_finRange j.1,List.mem_finRange j.2⟩

theorem plan_full (Q : I → I → ℚ) (ε δ : ℚ) :
    (plan Q ε δ).toFinset = univ := by
  ext j
  simp only [List.mem_toFinset,plan_mem,mem_univ]

variable [LinearOrder I] (O : Oracle A d) (e : I ≃ Fin (Fintype.card I))
  (Q : I → I → ℚ) (ε δ : ℚ) (k : Degree I) (c : Charge A d) (ω : Tape A d Q ε δ)

def ask (j : Calls Q ε δ) : ℚ × ℕ :=
  let M := matrix e Q ε j.2
  let x := ω j.1
  let y := O.draw (order Q ε) (width Q ε) M x
  (y.value / scale (closed (request Q ε j.2)), c (order Q ε) (width Q ε) M x)

def batch := collect (ask O e Q ε δ c ω) (plan Q ε δ)

theorem batch_trace :
    (batch O e Q ε δ c ω).rows.map Prod.fst = plan Q ε δ ∧
    (batch O e Q ε δ c ω).calls = Fintype.card (Calls Q ε δ) ∧
    (batch O e Q ε δ c ω).charged = totalCharge e Q ε δ c ω := by
  obtain ⟨ht,hc⟩ := Batch.trace (ask O e Q ε δ c ω) (plan Q ε δ)
  have hn := plan_nodup Q ε δ
  unfold batch
  refine ⟨ht,?_,?_⟩
  · rw [hc,← List.toFinset_card_of_nodup hn,plan_full,card_univ]
  rw [cost _ hn,plan_full]
  rfl

theorem lookup_bound (j : Calls Q ε δ) :
    (lookup j (batch O e Q ε δ c ω).rows).2 ≤ (polynomial A d).eval (parameter Q ε δ) := by
  have ht := (batch_trace O e Q ε δ c ω).1
  have h : Tables A d Q ε δ ((polynomial A d).eval (parameter Q ε δ)) := tables Q ε δ
  refine (lookup_le _ _).trans ?_
  rw [← List.length_map (f:=Prod.fst),ht,← List.toFinset_card_of_nodup (plan_nodup Q ε δ),
    plan_full,card_univ]
  exact h.calls

def finish (rows : List (Calls Q ε δ × ℚ)) :=
  approximation Q ε k (AssignmentSolver.solve Q).e fun a =>
    median (3 * rounds (Fintype.card (Schedule Q ε)) δ) fun i => (lookup (i,a) rows).1

theorem finish_eq :
    finish Q ε δ k (batch O e Q ε δ c ω).rows = output O e Q ε δ k ω := by
  unfold finish output
  refine congrArg (approximation Q ε k (AssignmentSolver.solve Q).e) ?_
  funext a
  unfold answers Amplification.estimates
  refine congrArg (median (3 * rounds (Fintype.card (Schedule Q ε)) δ)) ?_
  funext i
  exact lookup_collect (ask O e Q ε δ c ω) (plan_mem Q ε δ (i,a))

structure Report where
  result : ℚ
  calls : ℕ
  charged : ℕ

def execute : Report :=
  let b := batch O e Q ε δ c ω
  ⟨finish Q ε δ k b.rows,b.calls,b.charged⟩

theorem execute_eq :
    execute O e Q ε δ k c ω =
      ⟨output O e Q ε δ k ω,Fintype.card (Calls Q ε δ),totalCharge e Q ε δ c ω⟩ := by
  obtain ⟨_,hn,hc⟩ := batch_trace O e Q ε δ c ω
  dsimp only [execute]
  rw [finish_eq,hn,hc]

/-- Every request is issued once. The total charge is bounded for every
tape when the external per-call charge is bounded. -/
theorem batch_reduction (hQ : ∀ i j, 0 ≤ Q i j) (he : 0 < ε) (h1 : ε < 1) (hd : 0 < δ)
    (hc : c.Bounded) :
    let L := (polynomial A d).eval (parameter Q ε δ)
    let run := execute O e Q ε δ k c
    (∀ x, (run x).calls = Fintype.card (Calls Q ε δ) ∧ (run x).calls ≤ L ∧
      (run x).charged ≤ L ∧ 0 ≤ (run x).result) ∧
    (rho (lift Q) k = 0 → ∀ x, (run x).result = 0) ∧
    1-(δ:ℝ) ≤ chance fair (fun x => Close ε (rho (lift Q) k) (run x).result) := by
  obtain ⟨ht,_,hb,hn,hz,hp⟩ := oracle_reduction O e Q ε δ k hQ he h1 hd
  simp only [execute_eq]
  exact ⟨fun x => ⟨trivial,ht.calls,hb c hc x,hn x⟩,hz,hp⟩

end CompoundTrace.RandomTape
