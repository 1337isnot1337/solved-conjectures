import Conjectures.GyarfasNearlyBipartite.GridData

/-!
# Every switching of the six-by-six Möbius grid contains a totally odd subdivision

The path certificate and the search tree are checked by kernel evaluation.
-/

namespace GyarfasNearlyBipartite

open SimpleGraph Finset

/-- `u` is in the first row and `v` is the vertex of the last row in the reversed column. -/
def seamRel {h w : ℕ} (u v : Fin h × Fin w) : Prop :=
  u.1.val = 0 ∧ v.1.val + 1 = h ∧ u.2.val + v.2.val + 1 = w

instance {h w : ℕ} (u v : Fin h × Fin w) : Decidable (seamRel u v) := by
  unfold seamRel; infer_instance

/-- The rectangular grid with `h` rows and `w` columns whose first row is joined to its last row by
the matching that reverses the order of the columns. -/
def mobiusGrid (h w : ℕ) : SimpleGraph (Fin h × Fin w) :=
  SimpleGraph.fromRel fun u v =>
    (u.1 = v.1 ∧ u.2.val + 1 = v.2.val) ∨ (u.2 = v.2 ∧ u.1.val + 1 = v.1.val) ∨ seamRel u v

instance (h w : ℕ) : DecidableRel (mobiusGrid h w).Adj := by unfold mobiusGrid; infer_instance

/-- The canonical signature: one on the seam and zero on the rectangle. -/
def seamSign {h w : ℕ} (u v : Fin h × Fin w) : ZMod 2 :=
  if seamRel u v ∨ seamRel v u then 1 else 0

/-- The vertex with number `6 y + x`. -/
def vertex (n : ℕ) : Fin 6 × Fin 6 := (Fin.ofNat 6 (n / 6), Fin.ofNat 6 n)

/-- The place of the path `ij` in the order `01 02 03 12 13 23`. -/
def pathIndex (i j : Fin 4) : ℕ := if i.val = 0 then j.val - 1 else i.val + j.val

/-- The path `ij` of entry `k` of the certificate. -/
def gridPath (k : ℕ) (i j : Fin 4) : List (Fin 6 × Fin 6) :=
  ((gridPaths.getD k []).getD (pathIndex i j) []).map vertex

/-- The branch vertices of entry `k`. -/
def gridBranch (k : ℕ) (i : Fin 4) : Fin 6 × Fin 6 :=
  if i.val = 3 then (gridPath k 0 3).getLastD (vertex 0)
    else (gridPath k i 3).headD (vertex 0)

/-- The path `ij` of entry `k` is a path between the right branch vertices, and contains no other
branch vertex. -/
def PathValid (k : ℕ) (i j : Fin 4) : Prop :=
  (gridPath k i j).head? = some (gridBranch k i) ∧
  (gridPath k i j).getLast? = some (gridBranch k j) ∧ (gridPath k i j).Nodup ∧
  (gridPath k i j).IsChain (mobiusGrid 6 6).Adj ∧
  ∀ m, gridBranch k m ∈ gridPath k i j → m = i ∨ m = j

instance (k : ℕ) (i j : Fin 4) : Decidable (PathValid k i j) := by
  unfold PathValid; infer_instance

/-- The paths `ij` and `k'l` of entry `k` meet only in branch vertices. -/
def PathsMeet (k : ℕ) (i j k' l : Fin 4) : Prop :=
  ∀ x ∈ gridPath k i j, x ∈ gridPath k k' l → ∃ m, x = gridBranch k m

instance (k : ℕ) (i j k' l : Fin 4) : Decidable (PathsMeet k i j k' l) := by
  unfold PathsMeet; infer_instance

/-- The six paths of entry `k` form a subdivision in the grid. -/
def EntryValid (k : ℕ) : Prop :=
  (∀ i j : Fin 4, i ≠ j → gridBranch k i ≠ gridBranch k j) ∧
  (∀ i j : Fin 4, i < j → PathValid k i j) ∧
  ∀ i j k' l : Fin 4, i < j → k' < l → (i, j) ≠ (k', l) → PathsMeet k i j k' l

instance (k : ℕ) : Decidable (EntryValid k) := by unfold EntryValid; infer_instance

theorem entryValid_a : ∀ k < 17, EntryValid k := by decide +kernel
theorem entryValid_b : ∀ k < 17, EntryValid (k + 17) := by decide +kernel
theorem entryValid_c : ∀ k < 17, EntryValid (k + 34) := by decide +kernel
theorem entryValid_d : ∀ k < 17, EntryValid (k + 51) := by decide +kernel

theorem entryValid (k : ℕ) (hk : k < 68) : EntryValid k := by
  rcases Nat.lt_or_ge k 17 with h | h
  · exact entryValid_a k h
  rcases Nat.lt_or_ge k 34 with h' | h'
  · have := entryValid_b (k - 17) (by omega)
    rwa [Nat.sub_add_cancel h] at this
  rcases Nat.lt_or_ge k 51 with h'' | h''
  · have := entryValid_c (k - 34) (by omega)
    rwa [Nat.sub_add_cancel h'] at this
  · have := entryValid_d (k - 51) (by omega)
    rwa [Nat.sub_add_cancel h''] at this

/-- The parity of a list of vertices in the canonical signature, as a Boolean. -/
def listParity : List ℕ → Bool
  | a :: b :: l => (Nat.beq (a + b) 35 && (Nat.ble a 5 || Nat.ble b 5)) ^^ listParity (b :: l)
  | _ => false

/-- The bits in `v`, known at the places in `m`, make every path of the list odd. -/
def pathsOdd (m v : ℕ) (ps : List (List ℕ)) : Bool :=
  ps.all fun p => match p with
    | [] => false
    | a :: l => m.testBit a && m.testBit (l.getLastD a) &&
        (v.testBit a ^^ v.testBit (l.getLastD a) ^^ listParity (a :: l))

/-- Check a search tree, where `v` holds the bits assigned so far at the places in `m`. -/
def SearchTree.check : SearchTree → ℕ → ℕ → Bool
  | .leaf k, m, v => Nat.blt k 68 && pathsOdd m v (gridPaths.getD k [])
  | .node i s t, m, v => !m.testBit i && SearchTree.check s (m ||| 2 ^ i) v &&
      SearchTree.check t (m ||| 2 ^ i) (v ||| 2 ^ i)

theorem searchTree_check : searchTree.check 0 0 = true := by decide +kernel

theorem SearchTree.check_sound (c : ℕ → Bool) : ∀ (t : SearchTree) (m v : ℕ),
    t.check m v = true → (∀ i, v.testBit i = (m.testBit i && c i)) →
    ∃ k < 68, ∀ a l, a :: l ∈ gridPaths.getD k [] →
      (c a ^^ c (l.getLastD a) ^^ listParity (a :: l)) = true := by
  intro t
  induction t with
  | leaf k =>
    intro m v h hv
    simp only [check, Bool.and_eq_true, Nat.blt_eq, pathsOdd, List.all_eq_true] at h
    refine ⟨k, h.1, fun a l hl => ?_⟩
    have := h.2 _ hl
    simp only [Bool.and_eq_true] at this
    rw [hv, hv, this.1.1, this.1.2] at this
    simpa using this.2
  | node i s t ihs iht =>
    intro m v h hv
    simp only [check, Bool.and_eq_true, Bool.not_eq_true'] at h
    by_cases hc : c i = true
    · refine iht _ _ h.2 fun j => ?_
      rw [Nat.testBit_or, Nat.testBit_or, hv, Nat.testBit_two_pow]
      by_cases hij : i = j
      · subst hij; simp [hc]
      · simp [hij]
    · refine ihs _ _ h.1.2 fun j => ?_
      rw [Nat.testBit_or, hv, Nat.testBit_two_pow]
      by_cases hij : i = j
      · subst hij; simp [hc]
      · simp [hij]

/-- The entry of the certificate for given bits. -/
theorem exists_entry (c : ℕ → Bool) : ∃ k < 68, ∀ a l, a :: l ∈ gridPaths.getD k [] →
    (c a ^^ c (l.getLastD a) ^^ listParity (a :: l)) = true :=
  searchTree.check_sound c 0 0 searchTree_check (by simp)

end GyarfasNearlyBipartite
