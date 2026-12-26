import Std

/-!
# From obstructions to a count of completions

A part is a partition of the nine points. Its three members are triples of
points. A test on a list of marked triples bounds several nonnegative sums.
The finite obstruction checks in completion.cpp supply the exclusion premise.
-/
namespace WildCompletion

variable {T I : Type}

/-- The two possible branches at a vertex of the outstanding cover graph. -/
theorem splitCover (edges : T → T → Prop) (selected : List T)
    (covers : ∀ x y, edges x y → x ∈ selected ∨ y ∈ selected) (v : T) :
    v ∈ selected ∨ ∀ y, edges v y → y ∈ selected := by
  by_cases hv : v ∈ selected
  · exact Or.inl hv
  · exact Or.inr fun y hy => (covers v y hy).resolve_left hv

/-- Picking a selected endpoint on each edge of a matching gives a list
without duplicates. Thus the matching size is a lower bound. -/
theorem matchingBound (edges : List (T × T)) (selected : List T)
    (pick : T × T → T) (picked : ∀ e ∈ edges, pick e ∈ selected)
    (endpoint : ∀ e ∈ edges, pick e = e.1 ∨ pick e = e.2)
    (separate : edges.Pairwise (fun e f =>
      e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)) :
    edges.length ≤ selected.length := by
  have nodup : (edges.map pick).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact separate.imp_of_mem fun {x y} hx hy h eq => by
      rcases endpoint x hx with h₁ | h₁ <;> rcases endpoint y hy with h₂ | h₂ <;>
        rw [h₁, h₂] at eq <;> grind
  have sub : edges.map pick ⊆ selected := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact picked e he
  simpa using nodup.length_le_of_subset sub

def hits (parts : List (List T)) (marks : List T) : Prop :=
  ∀ p ∈ parts, ∃ t ∈ p, t ∈ marks

def wins [DecidableEq T] (parts : List (List T)) (marks : List T) : List (List T) :=
  parts.filter fun p => !(p.any fun t => marks.contains t)

theorem addCharges (w : T → Nat) (b : Nat) (bound : ∀ t, w t ≤ b)
    (extras : List T) : (extras.map w).sum ≤ extras.length * b := by
  induction extras with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have := bound t
    omega

/-- The blocker test applies to lists too, as deleting repeated marks
leaves all hits intact and cannot increase any nonnegative sum.
A slack for k additional marks guarantees more than k successes. -/
theorem completionCount [DecidableEq T] (parts : List (List T))
    (pick : List T → T) (choose : ∀ p ∈ parts, pick p ∈ p)
    (marks : List T) (weight : I → T → Nat) (cost cap : I → Nat)
    (k limit : Nat) (small : marks.length + k ≤ limit)
    (bounded : ∀ i t, weight i t ≤ cost i)
    (slack : ∀ i, (marks.map (weight i)).sum + k * cost i ≤ cap i)
    (exclusion : ∀ B : List T, B.length ≤ limit →
      (∀ i, (B.map (weight i)).sum ≤ cap i) → ¬ hits parts B) :
    k < (wins parts marks).length := by
  apply Nat.lt_of_not_le
  intro few
  let extra := (wins parts marks).map pick
  have size : extra.length ≤ k := by simpa [extra] using few
  apply exclusion (marks ++ extra)
  · rw [List.length_append]
    omega
  · intro i
    rw [List.map_append, List.sum_append]
    have hw := Nat.le_trans (addCharges _ _ (bounded i) extra)
      (Nat.mul_le_mul_right (cost i) size)
    have := slack i
    omega
  · intro p hp
    by_cases h : ∃ t ∈ p, t ∈ marks
    · obtain ⟨t, ht, hm⟩ := h
      exact ⟨t, ht, List.mem_append.mpr (Or.inl hm)⟩
    · have hw : p ∈ wins parts marks := by
        simp [wins, hp, not_exists] at h ⊢
        exact h
      exact ⟨pick p, choose p hp,
        List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p, hw, rfl⟩))⟩

-- A size-45 blocker at the sharp threshold of the first test.
def witness : List Nat :=
  [13, 14, 21, 22, 25, 26, 35, 38, 44, 52, 56, 67, 69, 76, 84, 88, 97, 98, 131, 140,
   148, 161, 162, 193, 194, 224, 259, 261, 262, 265, 266, 273, 274, 289, 292, 296,
   304, 322, 324, 328, 336, 352, 388, 392, 400]

def bits : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x % 2 + bits n (x / 2)

def setsOfSize (k : Nat) : List Nat :=
  (List.range 512).filter fun x => bits 9 x == k

def free : List Nat := (setsOfSize 3).filter fun t => !witness.contains t

def fourSum (s : Nat) : Nat :=
  (witness.map fun t =>
    let x := t &&& s
    if x == t then 3 else if x &&& (x-1) != 0 then 1 else 0).sum

set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

theorem sharp45 :
    (witness.length == 45 && witness.eraseDups.length == 45 &&
     witness.all (fun t => t < 512 && bits 9 t == 3) && free.length == 39 &&
     free.all (fun u => free.all fun v => u &&& v != 0 || witness.contains (511-u-v)) &&
     ((setsOfSize 1).map fun x => (witness.filter fun t => t &&& x != 0).length).max? == some 19 &&
     ((setsOfSize 4).map fourSum).max? == some 29) = true := by
  decide +kernel

end WildCompletion
