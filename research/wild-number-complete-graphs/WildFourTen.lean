import WildFourRainbow

/-!
# A ten-vertex set without a rainbow five-set in a one-factorization of K16

Rows are indexed by the fifteen colours. Reading a row in hexadecimal from
right to left gives the mates of vertices 0 through 15 in that colour.
All finite checks below use kernel reduction.
-/

namespace WildFour.Factorization
open Finset

private def row (c : Fin 15) : ℕ :=
  match c.val with
  |  0 => 0xdafbce8905621437
  |  1 => 0xcbafed4352798601
  |  2 => 0xbdeafc6239107854
  |  3 => 0xacbedf1023456798
  |  4 => 0xefcd217590834ba6
  |  5 => 0x9350abf648d7e12c
  |  6 => 0x784169aefb3d50c2
  |  7 => 0x8672145fde9a0cb3
  |  8 => 0x4713862bea0fc9d5
  |  9 => 0x296530e78dc1bf4a
  | 10 => 0x359702d4c1e8fa6b
  | 11 => 0x6184570dafbc23e9
  | 12 => 0x1406783abc2e95fd
  | 13 => 0x502893bc14f6ad7e
  | 14 => 0x023945c167abde8f
  | _ => 0

private def partner (c : Fin 15) (x : Fin 16) : Fin 16 :=
  ⟨(row c >>> (4 * x.val)) % 16, Nat.mod_lt _ (by decide)⟩

private theorem rows : ∀ (c : Fin 15) (x : Fin 16),
    partner c x ≠ x ∧ partner c (partner c x) = x := by
  decide +kernel

private theorem covered : ∀ x y : Fin 16, ∃ c : Fin 15,
    x ≠ y → ∀ d, c = d ↔ partner d x = y := by
  have check : ((List.finRange 16).all fun x =>
      (List.finRange 16).all fun y => (List.finRange 15).any fun c =>
        decide (x = y) || (List.finRange 15).all fun d => decide (c = d ↔ partner d x = y)) =
      true := by decide +kernel
  simpa only [List.all_eq_true, List.any_eq_true, List.mem_finRange, true_implies,
    true_and, Bool.or_eq_true, decide_eq_true_eq, or_iff_not_imp_left] using check

/-- The fifteen rows specify the matchings. On every off-diagonal pair
the colour is the unique row matching its endpoints. -/
noncomputable def tenExample : Factorization (Fin 16) (Fin 15) where
  colour x y := (covered x y).choose
  symm := by
    intro x y
    by_cases eq : x = y
    · subst y
      rfl
    apply ((covered x y).choose_spec eq _).mpr
    have edge := ((covered y x).choose_spec (Ne.symm eq) _).mp rfl
    exact (congrArg (partner _) edge.symm).trans (rows _ y).2
  mate := partner
  ne c x := (rows c x).1
  edge d x y ne := (covered x y).choose_spec ne d

private def inputs : List (Fin 16) := [0,1,2,3,4,5,6,7,8,9]

private theorem checked : ((inputs.sublistsLen 5).all fun W =>
    (List.finRange 15).any fun c =>
      (W.countP fun x => W.contains (partner c x)) == 4) = true := by
  decide +kernel

/-- The ten prescribed vertices are 0 through 9. -/
def tenVertices : Finset (Fin 16) := inputs.toFinset

private theorem distinct : inputs.Nodup := by decide +kernel

theorem ten_card : tenVertices.card = 10 := by
  rw [tenVertices, List.toFinset_card_of_nodup distinct]
  rfl

/-- Every five-element subset of the prescribed ten has a colour with
four endpoints, hence two matching edges, in the subset. -/
theorem ten_repeated (W : Finset (Fin 16)) (sub : W ⊆ tenVertices) (size : W.card = 5) :
    ∃ c, (tenExample.ends W c).card = 4 := by
  -- Filtering the prescribed list puts W in the checked enumeration.
  let L := inputs.filter fun x => decide (x ∈ W)
  have eq : L.toFinset = W := by
    ext x
    simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hx => ⟨List.mem_toFinset.mp (sub hx), hx⟩⟩
  have nd : L.Nodup := distinct.filter _
  have len : L.length = 5 := by rw [← List.toFinset_card_of_nodup nd, eq, size]
  have mem : L ∈ inputs.sublistsLen 5 := List.mem_sublistsLen.mpr ⟨List.filter_sublist, len⟩
  obtain ⟨c, _, hits⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked L mem)
  refine ⟨c, ?_⟩
  have ends_eq : tenExample.ends W c = (L.filter fun x => L.contains (partner c x)).toFinset := by
    rw [← eq]
    ext x
    change x ∈ L.toFinset.filter (fun y => partner c y ∈ L.toFinset) ↔ _
    simp only [mem_filter, List.mem_toFinset, List.mem_filter, List.contains_iff_mem]
  rw [ends_eq, List.toFinset_card_of_nodup (nd.filter _), ← List.countP_eq_length_filter]
  exact beq_iff_eq.mp hits

private theorem empty_of_repetition {V C : Type*} [DecidableEq V]
    (F : Factorization V C) (U : Finset V)
    (blocked : ∀ W ⊆ U, W.card = 5 → ∃ c, (F.ends W c).card = 4) :
    F.rainbowFives U = ∅ := by
  classical
  apply eq_empty_of_forall_notMem
  intro W hw
  obtain ⟨mem, ok⟩ := mem_filter.mp hw
  obtain ⟨sub, size⟩ := mem_powersetCard.mp mem
  obtain ⟨c, four⟩ := blocked W sub size
  have := ok c
  omega

theorem ten_no_rainbow : tenExample.rainbowFives tenVertices = ∅ :=
  empty_of_repetition tenExample tenVertices ten_repeated

/-- A one-factorization of K16 can have ten prescribed vertices with no
rainbow five-set. -/
theorem ten_witness : ∃ (F : Factorization (Fin 16) (Fin 15)) (U : Finset (Fin 16)),
    U.card = 10 ∧ (∀ W ⊆ U, W.card = 5 → ∃ c, (F.ends W c).card = 4) ∧
      F.rainbowFives U = ∅ :=
  ⟨tenExample, tenVertices, ten_card, ten_repeated, ten_no_rainbow⟩

end WildFour.Factorization
