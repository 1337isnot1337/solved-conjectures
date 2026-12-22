import Conjectures.CompoundTraceBinaryRequest

/-! Materialize the closed requests in the same order as the integer
packet builder. Charge two table lookups and an insertion per entry.
The row and grid vectors each charge a further insertion per row. -/

namespace CompoundTrace.RandomTape.Binary
open Finset

variable {I : Type} [Fintype I] [LinearOrder I] (e : I ≃ Fin (Fintype.card I))
  (Q : I → I → ℚ) (ε : ℚ)

abbrev Requests := Vector (Vector (Vector Calc (order Q ε)) (order Q ε))
  (2*steps (Fintype.card I) (digits Q) (duration (Fintype.card I) ε)+1)

def inputWidth :=
  requestWord (Fintype.card I) (digits Q) (duration (Fintype.card I) ε)

def materialize : Requests Q ε :=
  Vector.ofFn fun a : Schedule Q ε =>
    let u := index e Q ε a
    Vector.ofFn fun i : Fin (order Q ε) =>
      Vector.ofFn fun j : Fin (order Q ε) =>
        entryCalc e Q (inputWidth Q ε) a (u.symm i) (u.symm j)

def fetch (v : Requests Q ε) (a : Schedule Q ε) (i j : Fin (order Q ε)) :=
  v[a.val][i.val][j.val]

def buildWork (v : Requests Q ε) :=
  ∑ a : Schedule Q ε, (1 + ∑ i : Fin (order Q ε),
    (1 + ∑ j : Fin (order Q ε), ((fetch Q ε v a i j).work+3)))

theorem materialize_spec (hQ : ∀ i j, 0 ≤ Q i j) (a : Schedule Q ε)
    (i j : Fin (order Q ε)) :
    let y := fetch Q ε (materialize e Q ε) a i j
    let u := index e Q ε a
    let t := duration (Fintype.card I) ε
    Canonical (inputWidth Q ε) y.out (closed (request Q ε a) (u.symm i) (u.symm j)) ∧
    y.work ≤ entryCost (inputWidth Q ε) (steps (Fintype.card I) (digits Q) t)
      (Fintype.card I) (t-1) := by
  simp only [fetch,materialize,Vector.getElem_ofFn]
  exact entry_spec e Q hQ (duration_pos _ _) le_rfl a _ _

def requestBudget (x : ℕ) :=
  let w := 2+3*x*(x+1)+x+1+(x+1)
  let n := x*x
  (2*x+1)*(1+n*(1+n*(entryCost w x x x+3)))

private theorem entry_mono {w s n m x : ℕ}
    (hw : w ≤ 2+3*x*(x+1)+x+1+(x+1)) (hs : s ≤ x) (hn : n ≤ x) (hm : m ≤ x) :
    entryCost w s n m ≤ entryCost (2+3*x*(x+1)+x+1+(x+1)) x x x := by
  unfold entryCost inputCost scalarCost multCost unitCost reduceCost euclidCost divisionCost
  gcongr

theorem request_bound (hQ : ∀ i j, 0 ≤ Q i j) {x : ℕ} (hn : Fintype.card I ≤ x)
    (hb : digits Q ≤ x) (ht : duration (Fintype.card I) ε ≤ x)
    (hs : steps (Fintype.card I) (digits Q) (duration (Fintype.card I) ε) ≤ x) :
    buildWork Q ε (materialize e Q ε) ≤ requestBudget x := by
  let w := 2+3*x*(x+1)+x+1+(x+1)
  let c := entryCost w x x x+3
  have hu : inputWidth Q ε ≤ w := by
    unfold inputWidth requestWord layerSize scalarSize w
    gcongr
  have he := entry_mono hu hs hn ((Nat.sub_le _ 1).trans ht)
  have hi := Nat.mul_le_mul ht hn
  have hj : Fintype.card (Schedule Q ε) ≤ 2*x+1 :=
    (Fintype.card_fin _).le.trans (Nat.succ_le_succ (Nat.mul_le_mul_left _ hs))
  have h (a : Schedule Q ε) (i : Fin (order Q ε)) :
      ∑ j : Fin (order Q ε), ((fetch Q ε (materialize e Q ε) a i j).work+3) ≤ x*x*c := by
    calc
      _ ≤ ∑ _ : Fin (order Q ε), c := sum_le_sum fun j _ =>
        Nat.add_le_add_right ((materialize_spec e Q ε hQ a i j).2.trans he) _
      _ ≤ _ := by
        rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
        exact Nat.mul_le_mul_right _ hi
  have hr (a : Schedule Q ε) :
      ∑ i : Fin (order Q ε), (1+∑ j : Fin (order Q ε),
        ((fetch Q ε (materialize e Q ε) a i j).work+3)) ≤ x*x*(1+x*x*c) := by
    calc
      _ ≤ ∑ _ : Fin (order Q ε), (1+x*x*c) := sum_le_sum fun i _ => Nat.add_le_add_left (h a i) _
      _ ≤ _ := by
        rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
        exact Nat.mul_le_mul_right _ hi
  unfold buildWork
  calc
    _ ≤ ∑ _ : Schedule Q ε, (1+x*x*(1+x*x*c)) := sum_le_sum fun a _ => Nat.add_le_add_left (hr a) _
    _ ≤ _ := by
      rw [sum_const,card_univ,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hj

end CompoundTrace.RandomTape.Binary
