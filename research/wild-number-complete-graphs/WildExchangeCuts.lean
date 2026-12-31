import WildTwoExchanges
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset

/-!
# Checking the cuts of an eleven-triple layout

The bits of a 4096-bit natural number run over all subsets of the eleven
blocks and the root. For each port we mark the cuts its matching edge
leaves, in the direction from that port to its mate.
-/

set_option exponentiation.threshold 4096

namespace WildExchange
open Finset WildFour

private def index : Option Block → Fin 12
  | none => 11
  | some i => i.castSucc

private def side (j : Fin 4096) :=
  univ.filter fun b : Option Block => j.val.testBit (index b).val

private theorem side_bij : Function.Bijective side := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [Block, Fintype.card_finset]⟩
  intro j k e
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 12
  · have onto : ∀ a : Fin 12, ∃ b, index b = a := by decide +kernel
    obtain ⟨b, hb⟩ := onto ⟨i, hi⟩
    have h : b ∈ side j ↔ b ∈ side k := by rw [e]
    apply Bool.eq_iff_iff.mpr
    simpa only [side, mem_filter, mem_univ, true_and, hb] using h
  · have bound : 4096 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 12 ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (j.isLt.trans_le bound), Nat.testBit_lt_two_pow (k.isLt.trans_le bound)]

private theorem empty_side : side 0 = ∅ := by
  ext b
  simp [side]

private theorem all_side : side 4095 = univ := by
  have h : ∀ b : Option Block, (4095 : ℕ).testBit (index b).val = true := by decide +kernel
  ext b
  simp [side, h]

private def full : ℕ := 2^4096 - 1

/-- Alternating runs of zeroes and ones of length 2^i. -/
private def digit (i : Fin 12) : ℕ :=
  let run := 2 ^ (2 ^ i.val)
  full / (run + 1) * run

private theorem full_bit (n : ℕ) : full.testBit n = decide (n < 4096) :=
  Nat.testBit_two_pow_sub_one 4096 n

private theorem digit_test (i : Fin 12) (j : Fin 4096) :
    (digit i).testBit j.val = j.val.testBit i.val := by
  -- Shifting the complemented column by one run gives the column back.
  have flip : ∀ k : Fin 12, digit k = (full ^^^ digit k) <<< (2 ^ k.val) := by
    decide +kernel
  suffices ∀ n < 4096, (digit i).testBit n = n.testBit i.val from this _ j.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [flip i, Nat.testBit_shiftLeft]
    by_cases ge : n ≥ 2 ^ i.val
    · have lt : n - 2 ^ i.val < n := Nat.sub_lt
        (lt_of_lt_of_le (Nat.two_pow_pos _) ge) (Nat.two_pow_pos _)
      rw [decide_eq_true ge, Bool.true_and, Nat.testBit_xor, full_bit,
        decide_eq_true (lt_trans lt hn), Bool.true_xor, ih _ lt (lt_trans lt hn)]
      exact (Nat.testBit_two_pow_add_eq (n - 2 ^ i.val) i.val).symm.trans
        (by rw [Nat.add_sub_of_le ge])
    · rw [decide_eq_false ge, Bool.false_and, Nat.testBit_lt_two_pow (lt_of_not_ge ge)]

private def ports : List (Option Port) := none ::
  (List.finRange 11).flatMap fun b => (List.finRange 3).map fun i => some (b, i)

private theorem all_ports (p : Option Port) : p ∈ ports := by
  cases p with
  | none => exact List.mem_cons_self
  | some p => exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨p.1, List.mem_finRange _, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩)

variable {V C : Type*} (F : Factorization V C) (L : Layout V) (c : C)

private def mask (m : V → V) (ps : List (Option Port)) : ℕ :=
  ps.foldr (fun p acc =>
    let q := L.symm (m (L p))
    (digit (index (p.map Prod.fst)) &&& (full ^^^ digit (index (q.map Prod.fst)))) ||| acc)
    (1 ||| 2^4095)

private def mark := mask L (F.mate c)

private theorem mark_spec (j : Fin 4096) (ps : List (Option Port)) :
    (mark F L c ps).testBit j.val = false ↔
    j ≠ 0 ∧ j ≠ 4095 ∧ ∀ p ∈ ps, p.map Prod.fst ∈ side j →
        (L.symm (F.mate c (L p))).map Prod.fst ∈ side j := by
  induction ps with
  | nil =>
    change ((1 ||| 2^4095 : ℕ).testBit j.val = false) ↔ _
    rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow,
      ← Bool.not_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero]
    rw [decide_eq_false_iff_not, show 4095 = j.val ↔ j.val = 4095 from eq_comm]
    simp only [Ne, Fin.ext_iff, List.not_mem_nil, false_implies, implies_true, and_true]
    rfl
  | cons p ps ih =>
    change ((digit (index (p.map Prod.fst)) &&& (full ^^^ digit (index
      ((L.symm (F.mate c (L p))).map Prod.fst)))) ||| mark F L c ps).testBit j.val = false ↔ _
    rw [Nat.testBit_or, Bool.or_eq_false_iff, ih]
    have hf : full.testBit j.val = true := by rw [full_bit, decide_eq_true j.isLt]
    simp only [Nat.testBit_and, Nat.testBit_xor, hf, digit_test,
      side, mem_filter, mem_univ, true_and, List.forall_mem_cons]
    simp only [Bool.and_eq_false_imp, Bool.true_bne, Bool.not_eq_false']
    tauto

/-- A set bit witnesses an outgoing edge or one of the two trivial cuts. -/
def failedTest : Bool := (mark F L c ports &&& full) != full

theorem failedTest_iff : failedTest F L c = true ↔ Fails F L c := by
  simp only [failedTest, bne_iff_ne]
  constructor
  · intro h
    have miss : ∃ j : Fin 4096, (mark F L c ports).testBit j.val = false := by
      by_contra! hn
      apply h
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      by_cases hi : i < 4096
      · rw [show (mark F L c ports).testBit i = true from Bool.eq_true_of_not_eq_false (hn ⟨i, hi⟩), Bool.true_and]
      · rw [full_bit, decide_eq_false hi, Bool.and_false]
    obtain ⟨j, hj⟩ := miss
    obtain ⟨ne, nu, closed⟩ := (mark_spec F L c j ports).mp hj
    exact ⟨side j, nonempty_iff_ne_empty.mpr (by rw [← empty_side]; exact side_bij.1.ne ne),
      by rw [← all_side]; exact side_bij.1.ne nu, fun p => closed p (all_ports p)⟩
  · rintro ⟨U, ne, nu, closed⟩ eq
    obtain ⟨j, rfl⟩ := side_bij.2 U
    have h := (mark_spec F L c j ports).mpr
      ⟨fun e => ne.ne_empty (by rw [e, empty_side]), fun e => nu (by rw [e, all_side]),
        fun p _ => closed p⟩
    have bit := congrArg (fun w : ℕ => w.testBit j.val) eq
    simp only [Nat.testBit_and, h, full_bit, decide_eq_true j.isLt, Bool.false_and] at bit
    contradiction

/-- The same cut test on a partner map, without a surrounding colouring. -/
def mapTest (m : V → V) : Bool := (mask L m ports &&& full) != full

/-- Transport one matching back along a relabelling of the vertices. -/
theorem mapTest_iff {W : Type*} (P : Layout W) (e : W ≃ V) :
    mapTest P (fun x => e.symm (F.mate c (e x))) = true ↔ Fails F (P.trans e) c := by
  rw [← failedTest_iff]
  rfl

/-! Test many possible second moves in one integer. At offset 4096 i
we use another copy of the preceding cut representation. This time both
directions of an edge are marked simultaneously, using exclusive or. -/

private def rank : Option Port → ℕ
  | none => 0
  | some (b,i) => 3*b.val+i.val+1

private theorem at_rank : ∀ p, ports[rank p]? = some p := by decide +kernel

private theorem rank_inj {p q : Option Port} (h : rank p = rank q) : p = q := by
  have e := at_rank p
  rwa [h, at_rank, Option.some.injEq, eq_comm] at e

private def flip (t : Move) := Equiv.swap (some t.1) (some t.2)

private def grid (p : Option Port) : List Move → ℕ
  | [] => 0
  | t :: ts => digit (index ((flip t p).map Prod.fst)) ||| (grid p ts <<< 4096)

-- Tabulate one column per port. Only the lookup index depends on the mate.
private def column (ts : List Move) (p : Option Port) :=
  ((ports.map (fun q => grid q ts))[rank p]?).getD 0

private theorem column_bit {ts : List Move} {i : ℕ} {t : Move} (hi : ts[i]? = some t)
    (p : Option Port) (j : Fin 4096) :
    (column ts p).testBit (4096*i+j.val) = true ↔ (flip t p).map Prod.fst ∈ side j := by
  simp only [column, List.getElem?_map, at_rank, Option.map_some, Option.getD_some,
    side, mem_filter, mem_univ, true_and]
  have small : ∀ x : Fin 12, digit x < 2^4096 := by decide +kernel
  induction ts generalizing i with
  | nil => simp at hi
  | cons s ts ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst s
      rw [grid, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.mul_zero, zero_add,
        decide_eq_false (show ¬j.val ≥ 4096 by omega), Bool.false_and, Bool.or_false, digit_test]
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      have high : 4096 ≤ 4096*(i+1)+j.val := by omega
      rw [grid, Nat.testBit_or, Nat.testBit_lt_two_pow ((small _).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) high)), Bool.false_or,
        Nat.testBit_shiftLeft, decide_eq_true high, Bool.true_and,
        show 4096*(i+1)+j.val-4096=4096*i+j.val by omega]
      exact ih hi

private def nextPort (p : Option Port) := L.symm (F.mate c (L p))

private theorem next_twice (p : Option Port) : nextPort F L c (nextPort F L c p) = p := by
  simp [nextPort, F.invol]

private def marked (ts : List Move) (ps : List (Option Port)) :=
  ps.foldr (fun p acc =>
    let q := nextPort F L c p
    if rank p < rank q then ((column ts p ^^^ column ts q) ||| acc) else acc) 0

private def inside (U : Finset (Option Block)) (t : Move) (p : Option Port) : Prop :=
  (flip t p).map Prod.fst ∈ U

private theorem marked_spec {ts : List Move} {i : ℕ} {t : Move} (hi : ts[i]? = some t)
    (j : Fin 4096) (ps : List (Option Port)) :
    (marked F L c ts ps).testBit (4096*i+j.val) = false ↔
    ∀ p ∈ ps, rank p < rank (nextPort F L c p) →
      (inside (side j) t p ↔ inside (side j) t (nextPort F L c p)) := by
  induction ps with
  | nil => simp [marked]
  | cons p ps ih =>
    let q := nextPort F L c p
    change ((if rank p < rank q then ((column ts p ^^^ column ts q) ||| marked F L c ts ps)
      else marked F L c ts ps) : ℕ).testBit _ = false ↔ _
    by_cases h : rank p < rank q
    · rw [ite_eq_left h, Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_xor, ih,
        List.forall_mem_cons]
      apply and_congr_left'
      rw [show (rank p < rank (nextPort F L c p)) = True from eq_true h, true_implies]
      change _ ↔ (inside (side j) t p ↔ inside (side j) t q)
      simp only [inside, ← column_bit hi]
      cases (column ts p).testBit (4096*i+j.val) <;>
        cases (column ts q).testBit (4096*i+j.val) <;> decide
    · rw [ite_eq_right h, ih, List.forall_mem_cons]
      simp only [q] at h
      simp [h]

private theorem marked_closed {ts : List Move} {i : ℕ} {t : Move} (hi : ts[i]? = some t)
    (j : Fin 4096) :
    (marked F L c ts ports).testBit (4096*i+j.val) = false ↔
    ∀ p : Option Port, p.map Prod.fst ∈ side j →
        ((change L t).symm (F.mate c (change L t p))).map Prod.fst ∈ side j := by
  rw [marked_spec _ _ _ hi]
  constructor
  · intro h u hu
    let p := flip t u
    let q := nextPort F L c p
    have hp : inside (side j) t p := by simpa [inside, p, flip] using hu
    change inside (side j) t q
    rcases lt_trichotomy (rank p) (rank q) with lt | eq | gt
    · exact (h p (all_ports _) lt).mp hp
    · exact rank_inj eq ▸ hp
    · have e := h q (all_ports q)
      rw [show nextPort F L c q = p from next_twice _ _ _ _] at e
      exact (e gt).mpr hp
  · intro h p _ _
    have follow (u) : inside (side j) t u → inside (side j) t (nextPort F L c u) := by
      intro hx
      have r := h (flip t u) hx
      simpa only [inside, flip, change, nextPort, Equiv.symm_trans_apply,
        Equiv.trans_apply, Equiv.symm_swap, Equiv.swap_apply_self] using r
    exact ⟨follow p, by simpa only [next_twice] using follow (nextPort F L c p)⟩

variable (G : Factorization V (Fin 33))

private def common (ts : List Move) : ℕ :=
  let one := fun c => marked G L c ts ports
  (List.finRange 32).foldr (fun c acc => one c.castSucc &&& acc) (one 32)

private theorem common_spec (ts : List Move) (n : ℕ) :
    (common L G ts).testBit n = true ↔ ∀ d, (marked G L d ts ports).testBit n = true := by
  have aux (l : List (Fin 32)) :
      (l.foldr (fun c acc => marked G L c.castSucc ts ports &&& acc)
        (marked G L 32 ts ports)).testBit n = true ↔
      (marked G L 32 ts ports).testBit n = true ∧
        ∀ d ∈ l, (marked G L d.castSucc ts ports).testBit n = true := by
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.foldr_cons, Nat.testBit_and, Bool.and_eq_true, ih, List.forall_mem_cons]
      tauto
  rw [common, aux]
  constructor
  · rintro ⟨last,rest⟩ d
    have cases : ∀ v : Fin 33, v = 32 ∨ ∃ u : Fin 32, u.castSucc = v := by decide +kernel
    rcases cases d with rfl | ⟨u,rfl⟩
    · exact last
    · exact rest u (List.mem_finRange _)
  · exact fun h => ⟨h _, fun _ _ => h _⟩

private def passes (mask i : ℕ) : Bool :=
  (((mask >>> (4096*i)) &&& full) ||| (1 ||| 2^4095)) == full

private theorem passes_iff {ts : List Move} {i : ℕ} {t : Move} (hi : ts[i]? = some t) :
    passes (common L G ts) i = true ↔ bad G (change L t) = ∅ := by
  rw [passes, beq_iff_eq]
  constructor
  · intro h
    apply eq_empty_of_forall_notMem
    intro d hd
    obtain ⟨U, ne, nt, shut⟩ := (mem_bad _ _ _).mp hd
    obtain ⟨j, rfl⟩ := side_bij.2 U
    have nz : j.val ≠ 0 := fun z => ne.ne_empty
      ((congrArg side (show j=0 from Fin.ext z)).trans empty_side)
    have nl : j.val ≠ 4095 := fun z => nt
      ((congrArg side (show j=4095 from Fin.ext z)).trans all_side)
    have bit := congrArg (fun v : ℕ => v.testBit j.val) h
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
      full_bit, Nat.testBit_two_pow, decide_eq_true j.isLt, Bool.and_true, Bool.or_eq_true,
      Bool.or_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq,
      common_spec] at bit
    rcases bit with bit | he | he
    · have fail := (marked_closed G L d hi j).mpr shut
      have has := bit d
      rw [fail] at has
      contradiction
    · exact nz he
    · exact nl he.symm
  · intro h
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, full_bit,
      Nat.testBit_two_pow]
    by_cases small : n < 4096
    · rw [decide_eq_true small, Bool.and_true, Bool.or_eq_true,
        Bool.or_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq]
      by_cases nz : n = 0
      · exact Or.inr (Or.inl nz)
      by_cases nl : n = 4095
      · exact Or.inr (Or.inr nl.symm)
      left
      rw [common_spec]
      intro d
      let j : Fin 4096 := ⟨n,small⟩
      apply Bool.eq_true_of_not_eq_false
      intro e
      have fail : d ∈ bad G (change L t) := by
        apply (mem_bad _ _ _).mpr
        refine ⟨side j, nonempty_iff_ne_empty.mpr ?_, ?_, (marked_closed _ _ _ hi j).mp e⟩
        · rw [← empty_side]
          exact side_bij.1.ne (show j ≠ 0 from fun he => nz (congrArg Fin.val he))
        · rw [← all_side]
          exact side_bij.1.ne (show j ≠ 4095 from fun he => nl (congrArg Fin.val he))
      simp [h] at fail
    · have z : (1 : ℕ).testBit n = false := by
        rw [← Bool.not_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero]
        omega
      rw [z, decide_eq_false small, decide_eq_false (by omega : ¬4095=n)]
      simp

/-- Filter any list of second moves by testing all their cuts in parallel. -/
def winning (ts : List Move) : List Move :=
  let mask := common L G ts
  (ts.zipIdx.filter (fun w => passes mask w.2)).map Prod.fst

theorem winning_spec (ts : List Move) :
    winning L G ts = ts.filter (fun t => decide (bad G (change L t) = ∅)) := by
  rw [winning]
  have eq : (ts.zipIdx.filter fun w => passes (common L G ts) w.2) =
      (ts.zipIdx.filter ((fun t => decide (bad G (change L t) = ∅)) ∘ Prod.fst)) := by
    apply List.filter_congr
    intro w hw
    exact Bool.eq_iff_iff.mpr ((passes_iff L G (List.mem_zipIdx_iff_getElem?.mp hw)).trans
      decide_eq_true_iff.symm)
  rw [eq, ← List.filter_map, List.zipIdx_map_fst]

/-! Evaluate an arbitrary list of layouts against one partner map.
A good bit in every nontrivial position of a block certifies success.
We need just this implication for the price bound. -/

namespace Bundle
abbrev Vertex := Fin 34

private def width := 2^2048 - 1

private def half (i : Fin 12) := digit i &&& width
private def extend (j : Fin 2048) : Fin 4096 := ⟨j.val,by omega⟩

private theorem width_bit (n : ℕ) : width.testBit n = decide (n < 2048) :=
  Nat.testBit_two_pow_sub_one 2048 n

private theorem half_test (i : Fin 12) (j : Fin 2048) :
    (half i).testBit j.val = (extend j).val.testBit i.val := by
  rw [half,Nat.testBit_and,width_bit,decide_eq_true j.isLt,Bool.and_true]
  exact digit_test i (extend j)

private def line : List (Fin 12) → ℕ
  | [] => 0
  | i :: ps => half i ||| (line ps <<< 2048)

variable {n : ℕ} (A : Fin n → Layout Vertex)

def labels (x : Vertex) (i : Fin n) := index (((A i).symm x).map Prod.fst)

def panels (names : Vertex → Fin n → Fin 12) (x : Vertex) : ℕ :=
  (((List.finRange 34).map fun v => line ((List.finRange n).map (names v)))[x.val]?).getD 0

private theorem get_index {d : ℕ} (i : Fin d) : (List.finRange d)[i.val]? = some i := by
  simp

private theorem line_bit {ps : List (Fin 12)} {i : ℕ} {P : Fin 12}
    (hi : ps[i]? = some P) (j : Fin 2048) :
    (line ps).testBit (2048*i+j.val) = (extend j).val.testBit P.val := by
  have small : ∀ b : Fin 12, half b < 2^2048 := by decide +kernel
  induction ps generalizing i with
  | nil => simp at hi
  | cons Q ps ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hi
      subst Q
      rw [line,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.mul_zero,zero_add,
        decide_eq_false (show ¬ j.val ≥ 2048 by omega),Bool.false_and,Bool.or_false,half_test]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      have high : 2048 ≤ 2048*(i+1)+j.val := by omega
      rw [line,Nat.testBit_or,Nat.testBit_lt_two_pow ((small _).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) high)),Bool.false_or,
        Nat.testBit_shiftLeft,decide_eq_true high,Bool.true_and,
        show 2048*(i+1)+j.val-2048=2048*i+j.val by omega]
      exact ih hi

private theorem lines_bit (x : Vertex) (i : Fin n) (j : Fin 2048) :
    (panels (labels A) x).testBit (2048*i.val+j.val) = true ↔
    ((A i).symm x).map Prod.fst ∈ side (extend j) := by
  rw [panels,List.getElem?_map,get_index,Option.map_some,Option.getD_some,
    line_bit (P := labels A x i) (by rw [List.getElem?_map,get_index]; rfl) j]
  simp [side,labels]

private def edges (G : Vertex → ℕ) (m : Vertex → Vertex) (vs : List Vertex) :=
  vs.foldr (fun v t =>
    if v < m v then ((G v ^^^ G (m v)) ||| t) else t) 0

private def passesHalf (mask i : ℕ) : Bool :=
  (((mask >>> (2048*i)) &&& width) ||| 1) == width

def pass (G : Vertex → ℕ) (m : Vertex → Vertex) (i : Fin n) :=
  passesHalf (edges G m (List.finRange 34)) i.val

def safe (m : Vertex → Vertex) (i : Fin n) := pass (panels (labels A)) m i

theorem safe_ok {D : Type*} (B : Factorization Vertex D) (d : D) (i : Fin n)
    (h : safe A (B.mate d) i = true) : ¬ Fails B (A i) d := by
  rintro ⟨S,ne,nt,shut⟩
  let L := A i
  let flag := fun x => (L.symm x).map Prod.fst
  have fwd (x) (hx : flag x ∈ S) : flag (B.mate d x) ∈ S := by
    simpa only [flag,L,Equiv.apply_symm_apply] using shut (L.symm x) hx
  let U := if none ∈ S then Sᶜ else S
  have neU : U ≠ ∅ := by
    unfold U
    split
    · simpa using nt
    exact ne.ne_empty
  have out : none ∉ U := by
    unfold U
    split
    · exact fun h => (mem_compl.mp h) ‹none ∈ S›
    exact ‹none ∉ S›
  have sameSide (x) : flag x ∈ U ↔ flag (B.mate d x) ∈ U := by
    have e : flag x ∈ S ↔ flag (B.mate d x) ∈ S :=
      ⟨fwd _,fun hx => by simpa only [B.invol] using fwd _ hx⟩
    unfold U
    split
    · simp only [mem_compl,e]
    exact e
  obtain ⟨a,ea⟩ := side_bij.2 U
  have hi : a.val < 2048 := by
    by_contra! low
    apply out
    rw [← ea]
    exact mem_filter.mpr ⟨mem_univ _,
      Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (i := 11) low a.isLt⟩
  let j : Fin 2048 := ⟨a.val,hi⟩
  have nz : j.val ≠ 0 := fun e => neU
    (ea.symm.trans ((congrArg side (show a=0 from Fin.ext e)).trans empty_side))
  have z (vs) : (edges (panels (labels A)) (B.mate d) vs).testBit (2048*i.val+j.val) = false := by
    induction vs with
    | nil => simp [edges]
    | cons v vs ih =>
      have same : (panels (labels A) v).testBit (2048*i.val+j.val) =
          (panels (labels A) (B.mate d v)).testBit (2048*i.val+j.val) := by
        apply Bool.eq_iff_iff.mpr
        rw [lines_bit,lines_bit]
        rw [show extend j = a from rfl,ea]
        exact sameSide v
      unfold edges at ih ⊢
      rw [List.foldr_cons]
      split
      · rw [Nat.testBit_or,Nat.testBit_xor,same,ih]
        simp
      exact ih
  rw [safe,pass,passesHalf,beq_iff_eq] at h
  have bit := congrArg (fun v : ℕ => v.testBit j.val) h
  rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,width_bit,
    decide_eq_true j.isLt,Bool.and_true,z,Bool.false_or,Nat.testBit_one_eq_true_iff_self_eq_zero] at bit
  exact nz bit

def damage (G : Vertex → ℕ) (wt : Fin n → ℕ) (m : Vertex → Vertex) :=
  ((List.finRange n).map fun i => if pass G m i then 0 else wt i).sum

theorem damage_bound {D : Type*} (B : Factorization Vertex D) (d : D) (wt : Fin n → ℕ) :
    ∑ i ∈ univ.filter (fun j => safe A (B.mate d) j = false), wt i =
      damage (panels (labels A)) wt (B.mate d) := by
  rw [sum_filter,Fin.sum_univ_def,damage]
  unfold safe
  congr 1
  apply List.map_congr_left
  intro i _
  cases h : pass (panels (labels A)) (B.mate d) i <;> simp

end Bundle

end WildExchange
