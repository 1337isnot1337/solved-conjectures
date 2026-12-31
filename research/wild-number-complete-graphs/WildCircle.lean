import WildExchangeCuts

/-!
# Three residents per team before moving the marks

Write the ordinary vertices as eleven rows with three entries per
row. Two entries stay in each row and the third moves to the next
row of a fixed circle. As in the circle construction of Boruszewski,
the occupancy of a closed set then determines two bits at each row.
-/

namespace WildExchange.Cyclic
open Finset WildFour

abbrev Point := Option Port
abbrev Layer := Fin 3
abbrev Line := Layout Point

def reflect (h i : Block) : Block := 2*h-i

def nextRow (i : Block) : Block :=
  [1,2,7,5,8,9,0,4,10,6,3][i.val]?.getD 0

def prevRow (i : Block) : Block :=
  [6,0,1,10,7,3,9,2,4,5,8][i.val]?.getD 0

private theorem reverse_rows : ∀ i, nextRow (prevRow i) = i := by decide +kernel
private theorem twice : ∀ h i, reflect h (reflect h i) = i := by decide +kernel
private theorem fixed : ∀ h, reflect h h = h := by decide +kernel

/-- Reflect the row and allow arbitrary assignments within a pair
of rows. The home row has the singleton as its fourth point. -/
def regular (m : Point → Point) (h : Block) :=
  ∀ i : Block, i ≠ h → ∀ j : Layer, ∃ t, m (some (i,j)) = some (reflect h i,t)

def name (P : Line) (v : Point) := (P.symm v).map Prod.fst

def circular (P : Line) : Prop :=
  P none = none ∧ ∀ i : Block, ∃ z : Layer, ∀ j : Layer,
    name P (some (i,j)) = some (if j = z then nextRow i else i)

instance (P : Line) : Decidable (circular P) := by unfold circular; infer_instance

private def walk (h : Block) : ℕ → Block
  | 0 => h
  | n+1 => reflect h (nextRow (reflect h (prevRow (walk h n))))

private theorem visit : ∀ h i, ∃ n : Fin 11, walk h n.val = i := by decide +kernel

private def occupied (P : Line) (S : Finset (Option Block)) (i : Block) :=
  univ.filter fun j : Layer => name P (some (i,j)) ∈ S

private theorem occupancy {P : Line} (form : circular P) (S : Finset (Option Block)) (i : Block) :
    (occupied P S i).card = (if some i ∈ S then 2 else 0) +
      if some (nextRow i) ∈ S then 1 else 0 := by
  obtain ⟨z,flag⟩ := form.2 i
  by_cases hit : some i ∈ S
  · by_cases moved : some (nextRow i) ∈ S
    · have eq : occupied P S i = univ := by
        ext j
        simp only [occupied,mem_filter,flag]
        split <;> simp [hit,moved]
      simp [eq,hit,moved,Layer]
    have eq : occupied P S i = univ.erase z := by
      ext j
      simp only [occupied,mem_filter,flag,mem_erase]
      split <;> simp_all
    simp [eq,hit,moved,card_erase_of_mem,Layer]
  by_cases moved : some (nextRow i) ∈ S
  · have eq : occupied P S i = {z} := by
      ext j
      simp only [occupied,mem_filter,flag,mem_singleton]
      split <;> simp_all
    simp [eq,hit,moved]
  have eq : occupied P S i = ∅ := by
    ext j
    simp only [occupied,mem_filter,flag]
    split <;> simp [hit,moved]
  simp [eq,hit,moved]

private theorem dominates {P : Line} {S : Finset (Option Block)} {m : Point → Point}
    {h i : Block} (inj : Function.Injective m) (shape : regular m h)
    (closed : ∀ v, name P v ∈ S → name P (m v) ∈ S) :
    (occupied P S i).card ≤ (occupied P S (reflect h i)).card := by
  by_cases home : i = h
  · rw [home,fixed]
  obtain ⟨f,go⟩ := Classical.axiomOfChoice (shape i home)
  apply card_le_card_of_injOn f
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,by
      have := closed _ (mem_filter.mp hj).2
      rwa [go] at this⟩
  intro a _ b _ ab
  have e := inj ((go a).trans (by rw [ab,← go]))
  exact (Prod.mk.inj (Option.some.inj e)).2

private theorem uniform {P : Line} {S : Finset (Option Block)} {m : Point → Point}
    {h : Block} (form : circular P) (inj : Function.Injective m) (shape : regular m h)
    (closed : ∀ v, name P v ∈ S → name P (m v) ∈ S) (i : Block) :
    some i ∈ S ↔ some h ∈ S := by
  have bits (b : Block) : (some b ∈ S ↔ some (reflect h b) ∈ S) ∧
      (some (nextRow b) ∈ S ↔ some (nextRow (reflect h b)) ∈ S) := by
    have hi := dominates (i := b) inj shape closed
    have lo := dominates (i := reflect h b) inj shape closed
    rw [twice] at lo
    have eq := Nat.le_antisymm hi lo
    rw [occupancy form,occupancy form] at eq
    split_ifs at eq <;> first | contradiction | omega | tauto
  have same (n : ℕ) : some (walk h n) ∈ S ↔ some h ∈ S := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih =>
      rw [walk,← (bits _).1,← (bits _).2,reverse_rows]
      exact ih
  obtain ⟨n,hn⟩ := visit h i
  exact hn ▸ same n.val

variable {C : Type*}

/-- The fixed circle handles every choice of bijections between
reflected rows, with an arbitrary matching at the home row. -/
theorem regular_ok (F : Factorization Point C) (c : C) (P : Line)
    (e : Equiv.Perm Point) {h : Block} (form : circular P)
    (shape : regular (fun x => e.symm (F.mate c (e x))) h) :
    ¬ Fails F (P.trans e) c := by
  rintro ⟨S,⟨a,ha⟩,proper,shut⟩
  let m := fun x => e.symm (F.mate c (e x))
  have inv : Function.Involutive m := by
    intro v
    simp [m,F.invol]
  have closed (v) (hv : name P v ∈ S) : name P (m v) ∈ S := by
    have := shut (P.symm v) hv
    simpa only [name,m,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.symm_trans_apply] using this
  have eq := uniform form inv.injective shape closed
  have home : name P none = none := by
    have : P.symm none = none := P.symm_apply_eq.mpr form.1.symm
    simp [name,this]
  have link : ∃ j, name P (m none) = some j := by
    cases step : P.symm (m none) with
    | none =>
      have : m none = none := (P.symm_apply_eq.mp step).trans form.1
      exact (F.ne c (e none) (e.symm_apply_eq.mp this)).elim
    | some p => exact ⟨p.1,by simp [name,step]⟩
  obtain ⟨j,hj⟩ := link
  have all (b : Option Block) : b ∈ S ↔ some h ∈ S := by
    cases b with
    | some i => exact eq i
    | none =>
      have atRoot : name P none ∈ S ↔ name P (m none) ∈ S :=
        ⟨closed _,fun h' => by simpa only [inv none] using closed _ h'⟩
      rw [home,hj] at atRoot
      exact atRoot.trans (eq j)
  exact proper (eq_univ_of_forall fun b => (all b).mpr ((all a).mp ha))

end WildExchange.Cyclic
