import WildTransferColumns
import WildTransferTally

/-!
# Turning the tested bit into a split

An allowed list of six edge labels determines a bit in the table. If
its price or its blank count puts it among the candidates and no edge
label repeats, the zero mask forces one of the ten splits to work.
-/

namespace WildFour.Factorization.Rooted.Transfer
open Finset WildExtensions

private theorem or_clear {α : Type*} {k m : ℕ} (xs : List α) (f : α → ℕ) :
    (xs.foldl (fun v x => v ||| f x) m).testBit k = false ↔
      m.testBit k = false ∧ ∀ x ∈ xs, (f x).testBit k = false := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.testBit_or, and_assoc]

private theorem and_set {α : Type*} {k m : ℕ} (xs : List α) (f : α → ℕ) :
    (xs.foldl (fun v x => v &&& f x) m).testBit k = true ↔
      m.testBit k = true ∧ ∀ x ∈ xs, (f x).testBit k = true := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.testBit_and, and_assoc]

variable {r : Row} {cs : List Column} {es : List ℕ} {k : ℕ}

private theorem select_clear
    (hit : List.Forall₂ (fun c e => ∀ p : ℕ → Bool, (selectBits c p).testBit k = p e) cs es)
    (p : ℕ → Bool) (clear : ∀ c ∈ cs, (selectBits c p).testBit k = false) :
    ∀ e ∈ es, p e = false := by
  induction hit with
  | nil => simp
  | @cons c e cs es h _ ih =>
    rw [List.forall_mem_cons] at clear ⊢
    exact ⟨(h p).symm.trans clear.1, ih clear.2⟩

/-- Doubles through the root and doubles counted across the two triples
are disjoint. In particular a single crossing costs at most 7+3. -/
private theorem split_bound (es : List ℕ) (a b : ℕ) :
    (es.filter fun e => e &&& 1 != 0).length + (es.filter (joint a b)).length ≤ es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.filter_cons, List.length_cons]
    split
    · rename_i h
      have hj : joint a b e = false := by
        unfold joint
        rw [beq_eq_false_iff_ne.mpr (bne_iff_ne.mp h)]
        rfl
      rw [ite_eq_right (by rw [hj]; decide), List.length_cons]
      omega
    · split
      · rw [List.length_cons]
        omega
      · omega

private theorem easy_win {a : ℕ} (ha : a ∈ splits)
    (hit : List.Forall₂ (fun c e => ∀ p : ℕ → Bool, (selectBits c p).testBit k = p e)
      cs (supports r es))
    (good : (hard .s46 cs (tally (cs.map fun c => selectBits c fun e => e &&& 1 != 0))
      a).testBit k = false) : Win r es := by
  let ds := supports r es
  let b := 126 ^^^ a
  let block (e : ℕ) := e == a + 1 || e == b + 1
  let root (e : ℕ) := e &&& 1 != 0
  let j := tally (cs.map (selectBits · (joint a b)))
  let h := tally (cs.map (selectBits · root))
  let banned := cs.foldl (fun m c => m ||| selectBits c block) 0
  change (banned ||| j.four ||| (j.three &&& h.two) ||| (j.two &&& h.five)).testBit k =
    false at good
  simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at good
  obtain ⟨⟨⟨clear, four⟩, three⟩, two⟩ := good
  refine ⟨a, ha, ?_, ?_⟩
  · have empty := select_clear hit block ((or_clear cs (selectBits · block)).mp clear).2
    simpa [block, b] using empty
  · have hbits : TallySpec k h (ds.countP root) := tally_map hit root
    have jbits : TallySpec k j (ds.countP (joint a b)) := tally_map hit (joint a b)
    rw [jbits.four] at four
    rw [jbits.three, hbits.two] at three
    rw [jbits.two, hbits.five] at two
    simp only [decide_eq_false_iff_not, List.countP_eq_length_filter] at four three two
    have short : ds.length ≤ 8 := by
      simp only [ds, supports, List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_zip]
      have len : vertices.length = 6 := rfl
      omega
    have both : (ds.filter root).length + (ds.filter (joint a b)).length ≤ 8 :=
      (split_bound ds a b).trans short
    change (ds.filter root).length + 3 * (ds.filter (joint a b)).length ≤ 10
    omega

private theorem repeat_clear
    (hit : List.Forall₂ (fun c e => ∀ p : ℕ → Bool, (selectBits c p).testBit k = p e) cs es)
    (ad : Admissible r es) :
    (edges.foldl (fun m e => m ||| (tally (cs.map (selectBits · (· == e)))).two) 0).testBit k =
      false := by
  apply (or_clear edges (fun e => (tally (cs.map (selectBits · (· == e)))).two)).mpr
  refine ⟨Nat.zero_testBit k, ?_⟩
  intro e he
  rw [(tally_map hit (· == e)).two, List.countP_eq_length_filter, decide_eq_false_iff_not]
  exact Nat.not_le.mpr (Nat.lt_succ_of_le (ad.2 e he))

private def wanted (r : Row) (opt : Option ℕ) (all : ℕ) (cs : List Column) : ℕ :=
  match opt with
  | none => underpriced r all cs
  | some n =>
    let b := tally (cs.map (selectBits · (· == 0)))
    if n == 0 then all ^^^ b.one else b.one ^^^ b.two

private theorem wanted_set {all : ℕ} {opt : Option ℕ}
    (hit : List.Forall₂ (fun c e => ∀ p : ℕ → Bool, (selectBits c p).testBit k = p e) cs es)
    (ha : all.testBit k = true) (pay : Cheap r opt es) :
    (wanted r opt all cs).testBit k = true := by
  cases opt with
  | none => exact underpriced_bit hit ha pay.2.1 pay.1 pay.2.2
  | some n =>
    obtain ⟨eq, le⟩ := pay
    have cnt := tally_map hit (· == 0)
    rw [List.countP_eq_length_filter] at cnt
    change TallySpec k _ (blanks es) at cnt
    rw [eq] at cnt
    rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
    · simp [wanted, Nat.testBit_xor, ha, cnt.one]
    · simp [wanted, Nat.testBit_xor, cnt.one, cnt.two]

private theorem unresolved_win {all want : ℕ}
    (hit : List.Forall₂ (fun c e => ∀ p : ℕ → Bool, (selectBits c p).testBit k = p e) cs es)
    (ends_hit : List.Forall₂ (fun c e => ∀ p : ℕ → Bool, (selectBits c p).testBit k = p e)
      (WildExtensions.ends r all cs) (supports r es))
    (ha : all.testBit k = true) (hw : want.testBit k = true)
    (ad : Admissible r es) (ok : unresolved r .s46 all cs want = 0) : Win r es := by
  let repeated := edges.foldl (fun m e =>
    m ||| (tally (cs.map (selectBits · (· == e)))).two) 0
  let candidates := want &&& (all ^^^ repeated)
  have candidate : candidates.testBit k = true := by
    have distinct : repeated.testBit k = false := repeat_clear hit ad
    unfold candidates
    rw [Nat.testBit_and, hw, Nat.testBit_xor, ha, distinct]
    rfl
  let ds := WildExtensions.ends r all cs
  let h := tally (ds.map fun c => selectBits c fun e => e &&& 1 != 0)
  change splits.foldl (fun m a => m &&& hard .s46 ds h a) candidates = 0 at ok
  by_contra miss
  have bits := (and_set (k := k) (m := candidates) splits (hard .s46 ds h)).mpr
    ⟨candidate, fun a ha => by
      by_contra bad
      exact miss (easy_win ha ends_hit (Bool.eq_false_iff.mpr bad))⟩
  rw [ok, Nat.zero_testBit] at bits
  contradiction

/-- The old zero-mask check yields a legal split with score at most 46
for each admissible assignment passing the price or blank test. -/
theorem local_win {opt : Option ℕ} (ok : noViolation r opt = true)
    (ad : Admissible r es) (pay : Cheap r opt es) : Win r es := by
  let all := ones (lengthOf r)
  let cols := columns r all
  obtain ⟨idx, lt, hit⟩ := realize ad.1
  have ha := testBit_ones_of_lt lt
  have hw := wanted_set hit ha pay
  have zero : unresolved r .s46 all cols (wanted r opt all cols) = 0 := by
    cases opt <;> exact eq_of_beq ok
  exact unresolved_win hit (realize_ends lt hit) ha hw ad zero

end WildFour.Factorization.Rooted.Transfer
