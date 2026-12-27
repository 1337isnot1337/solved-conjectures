import StarDefs

/-! # Enumerating uniform edges and extending an ordered prefix -/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {r : ℕ}

/-- Choose one enumeration of each edge. The vertex set of a row recovers
its edge, so no rows coincide even if distinct edges overlap. -/
theorem row_relation (E : Finset (Finset A)) (uniform : Uniform E r) :
    ∃ R : Finset (Fin r → A), R.card = E.card ∧
      ∀ x ∈ R, Function.Injective x ∧ univ.image x ∈ E := by
  let enum (e : ↥E) := (equivFinOfCardEq (uniform e.1 e.2)).symm
  let row (e : ↥E) (j : Fin r) : A := (enum e j).1
  have recover (e : ↥E) : univ.image (row e) = e.1 := by
    ext v
    constructor
    · intro hv
      obtain ⟨j, _, rfl⟩ := mem_image.mp hv
      exact (enum e j).2
    intro hv
    obtain ⟨j, eq⟩ := (enum e).surjective ⟨v, hv⟩
    exact mem_image.mpr ⟨j, mem_univ _, congrArg Subtype.val eq⟩
  have inj : Function.Injective row := by
    intro e f eq
    apply Subtype.ext
    rw [← recover e, ← recover f, eq]
  refine ⟨E.attach.image row, by rw [card_image_of_injective _ inj, card_attach], ?_⟩
  intro x hx
  obtain ⟨e, _, rfl⟩ := mem_image.mp hx
  exact ⟨fun _ _ eq => (enum e).injective (Subtype.ext eq), by rw [recover]; exact e.2⟩

/-- The next coordinate lies in the current suffix and contributes a
fresh vertex to the i-vertex prefix of any injective row. -/
theorem extend_prefix {l : List (Fin r)} (nd : l.Nodup) (all : l.toFinset = univ)
    {i : ℕ} (hi : i < r) {x : Fin r → A} (inj : Function.Injective x) :
    ∃ y ∈ l.drop i, (l.take (i+1)).toFinset = insert y (l.take i).toFinset ∧
      (l.drop (i+1)).toFinset ⊆ (l.drop i).toFinset ∧
      x y ∉ (l.take i).toFinset.image x ∧ ((l.take i).toFinset.image x).card = i := by
  have len : l.length = r := by
    rw [← List.toFinset_card_of_nodup nd, all, card_univ, Fintype.card_fin]
  have lt : i < l.length := by omega
  have split := List.drop_eq_getElem_cons lt
  have mem : l[i] ∈ l.drop i := by rw [split]; exact List.mem_cons.mpr (.inl rfl)
  have parts : (l.take i ++ l.drop i).Nodup := by rwa [List.take_append_drop]
  refine ⟨l[i], mem, ?_, ?_, ?_, ?_⟩
  · rw [List.take_succ_eq_append_getElem lt, List.toFinset_append, union_comm]
    simp
  · rw [split, List.toFinset_cons]
    exact subset_insert _ _
  · intro h
    obtain ⟨j, hj, eq⟩ := mem_image.mp h
    exact (List.nodup_append.mp parts).2.2 j (List.mem_toFinset.mp hj) _ mem (inj eq)
  rw [card_image_of_injective _ inj, List.toFinset_card_of_nodup (List.nodup_append.mp parts).1,
    List.length_take, min_eq_left lt.le]

end Stars

/-! # Selecting a partite family of ordered edges -/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {r : ℕ}

/-- Force the prescribed colours on an injective row. Recording the old
colours at its r positions lets us recover the original colouring. -/
private theorem matching_colours (x : Fin r → A) (inj : Function.Injective x) :
    (univ : Finset (A → Fin r)).card ≤
      r^r * (univ.filter fun c : A → Fin r => ∀ j, c (x j) = j).card := by
  let old : Finset (Fin r → Fin r) := univ
  have count : old.card = r^r := by
    rw [show old = univ from rfl, card_univ, Fintype.card_fun, Fintype.card_fin]
  let encode (c : A → Fin r) := (c ∘ x, Function.extend x id c)
  rw [← count, ← card_product]
  apply card_le_card_of_injOn encode
  · intro c _
    exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
      fun j => inj.extend_apply id c j⟩⟩
  intro c _ d _ eq
  funext a
  by_cases ha : ∃ j, x j = a
  · obtain ⟨j, rfl⟩ := ha
    exact congrFun (congrArg Prod.fst eq) j
  have h : Function.extend x id c a = Function.extend x id d a :=
    congrFun (congrArg Prod.snd eq) a
  rwa [Function.extend_apply' _ _ _ ha, Function.extend_apply' _ _ _ ha] at h

/-- Some r-colouring matches at least a 1/r^r fraction of the chosen
enumerations of the edges. Their jth coordinates all lie in colour class j. -/
theorem partite_rows (E : Finset (Finset A)) (uniform : Uniform E r) (hr : 0 < r) :
    ∃ (c : A → Fin r) (R : Finset (Fin r → A)), E.card ≤ r^r * R.card ∧
      ∀ x ∈ R, (Function.Injective x ∧ univ.image x ∈ E) ∧ ∀ j, c (x j) = j := by
  obtain ⟨S, size, rows⟩ := row_relation E uniform
  let C : Finset (A → Fin r) := univ
  let hit (c : A → Fin r) := S.filter fun x => ∀ j, c (x j) = j
  have ne : C.Nonempty := ⟨fun _ => ⟨0, hr⟩, mem_univ _⟩
  obtain ⟨c, _, best⟩ := exists_max_image C (fun d => (hit d).card) ne
  refine ⟨c, hit c, ?_, fun x hx => ⟨rows x (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩⟩
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ne)
  calc
    C.card * E.card = ∑ _x ∈ S, C.card := by rw [sum_const, smul_eq_mul, size, Nat.mul_comm]
    _ ≤ ∑ x ∈ S, r^r * (C.filter fun d => ∀ j, d (x j) = j).card :=
      sum_le_sum fun x hx => matching_colours x (rows x hx).1
    _ = r^r * ∑ d ∈ C, (hit d).card := by
      rw [← mul_sum]
      congr 1
      simp only [hit, card_filter]
      exact sum_comm
    _ ≤ r^r * (C.card * (hit c).card) :=
      Nat.mul_le_mul_left _ (sum_le_card_nsmul C (fun d => (hit d).card) _ best)
    _ = C.card * (r^r * (hit c).card) := Nat.mul_left_comm _ _ _

end Stars
