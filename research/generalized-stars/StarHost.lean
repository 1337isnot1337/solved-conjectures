import StarRoutes
import StarTrimming

/-! # A uniform family from coordinate-labelled rows -/

namespace Stars
open Finset

variable {r b n i T : ℕ}

/-- The label at position j records both j and the value there. -/
private def rowEdge (e : Fin r × Fin b ↪ Fin n) (x : Fin r → Fin b) : Finset (Fin n) :=
  univ.image (fun j => e (j, x j))

private theorem row_mem (e : Fin r × Fin b ↪ Fin n) (x : Fin r → Fin b) (j : Fin r) (a : Fin b) :
    e (j, a) ∈ rowEdge e x ↔ x j = a := by
  simp [rowEdge, e.injective.eq_iff]

private theorem row_inj (e : Fin r × Fin b ↪ Fin n) :
    Function.Injective (rowEdge e) := by
  intro x z same
  funext j
  apply (row_mem e x j (z j)).mp
  rw [same]
  exact (row_mem e z j (z j)).mpr rfl

private theorem label_inj (e : Fin r × Fin b ↪ Fin n) (x : Fin r → Fin b) :
    Function.Injective (fun j => e (j, x j)) :=
  fun _ _ eq => congrArg Prod.fst (e.injective eq)

/-- If P occurs in the row of x, then it specifies exactly |P| coordinates. -/
private theorem fixed_positions (e : Fin r × Fin b ↪ Fin n) (x : Fin r → Fin b)
    (P : Finset (Fin n)) (sub : P ⊆ rowEdge e x) :
    ∃ S : Finset (Fin r), S.card = P.card ∧ ∀ j, j ∈ S ↔ e (j, x j) ∈ P := by
  let S := univ.filter fun j => e (j, x j) ∈ P
  have mem (j : Fin r) : j ∈ S ↔ e (j, x j) ∈ P := by simp [S]
  have eq : S.image (fun j => e (j, x j)) = P := by
    ext v
    constructor
    · intro hv
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      exact (mem j).mp hj
    intro hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp (sub hv)
    exact mem_image.mpr ⟨j, (mem j).mpr hv, rfl⟩
  exact ⟨S, (card_image_of_injective S (label_inj e x)).symm.trans (congrArg card eq), mem⟩

/-- Distinct rows give distinct r-edges. Once P is fixed, the remaining
vertices in all edges through P lie in at most r−i coordinate classes,
each containing at most T values from a single fiber. -/
theorem host_from_embedding (e : Fin r × Fin b ↪ Fin n) (R : Finset (Fin r → Fin b))
    (fib : ∀ S : Finset (Fin r), S.card = i → ∀ y : Fin r, ∀ x ∈ R,
      ((fiber R S x).image (fun z => z y)).card ≤ T) :
    ∃ E : Finset (Finset (Fin n)), Uniform E r ∧ E.card = R.card ∧
      ∀ P : Finset (Fin n), P.card = i →
        (((E.filter fun F => P ⊆ F).biUnion id) \ P).card ≤ (r-i)*T := by
  let E := R.image (rowEdge e)
  refine ⟨E, ?_, card_image_of_injective R (row_inj e), ?_⟩
  · intro F hF
    obtain ⟨x, _, rfl⟩ := mem_image.mp hF
    rw [rowEdge, card_image_of_injective _ (label_inj e x), card_univ, Fintype.card_fin]
  intro P size
  by_cases h : (E.filter fun F => P ⊆ F).Nonempty
  · obtain ⟨F, hF⟩ := h
    obtain ⟨hF, sub⟩ := mem_filter.mp hF
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hF
    obtain ⟨S, count, mem⟩ := fixed_positions e x P sub
    have cardS := count.trans size
    let labels (j : Fin r) := ((fiber R S x).image (fun z => z j)).image (fun a => e (j,a))
    have cover : ((E.filter fun F => P ⊆ F).biUnion id) \ P ⊆
        (univ \ S).biUnion labels := by
      intro v hv
      obtain ⟨hv, out⟩ := mem_sdiff.mp hv
      obtain ⟨G, hG, vg⟩ := mem_biUnion.mp hv
      obtain ⟨hG, pg⟩ := mem_filter.mp hG
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hG
      have agree : Agree S x z :=
        fun j hj => ((row_mem e z j (x j)).mp (pg ((mem j).mp hj))).symm
      obtain ⟨j, _, rfl⟩ := mem_image.mp vg
      have free : j ∉ S := fun hj => out (agree j hj ▸ (mem j).mp hj)
      have inFib := mem_fiber.mpr ⟨hz, agree⟩
      exact mem_biUnion.mpr ⟨j, mem_sdiff.mpr ⟨mem_univ _, free⟩,
        mem_image.mpr ⟨z j, mem_image.mpr ⟨z, inFib, rfl⟩, rfl⟩⟩
    have low (j : Fin r) (_ : j ∈ univ \ S) : (labels j).card ≤ T :=
      card_image_le.trans (fib S cardS j x hx)
    have cap := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ T low)
    rwa [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, cardS] at cap
  simp [not_nonempty_iff_eq_empty.mp h]

/-- Place the r disjoint coordinate classes in an n-vertex host. -/
theorem host_from_relation (fit : r * b ≤ n) (R : Finset (Fin r → Fin b))
    (fib : ∀ S : Finset (Fin r), S.card = i → ∀ y : Fin r, ∀ x ∈ R,
      ((fiber R S x).image (fun z => z y)).card ≤ T) :
    ∃ E : Finset (Finset (Fin n)), Uniform E r ∧ E.card = R.card ∧
      ∀ P : Finset (Fin n), P.card = i →
        (((E.filter fun F => P ⊆ F).biUnion id) \ P).card ≤ (r-i)*T := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin r × Fin b) (β := Fin n) (by simpa using fit)
  exact host_from_embedding e R fib

end Stars

/-! # From a trimmed relation to a uniform family with small class supports -/

namespace Stars
open Finset

/-- Embed each coordinate and value as a vertex of its own class. If a
prefix occurs in some edge, all other edges containing it come from a
single fiber on the corresponding coordinates. Its support in the
designated class has exactly the same size as the projected fiber. -/
theorem class_host {r b n : ℕ} (R : Finset (Fin r → Fin b)) (d : ℕ → ℕ)
    (hr : 0 < r) (fit : r*b ≤ n) (trim : Trimmed R d) :
    ∃ (E : Finset (Finset (Fin n))) (c : Fin n → Fin r),
      Uniform E r ∧ E.card = R.card ∧ (∀ e ∈ E, e.image c = univ) ∧ ClassSmall E c d := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin r × Fin b) (β := Fin n) (by simpa using fit)
  let c : Fin n → Fin r := Function.extend a Prod.fst (fun _ => ⟨0, hr⟩)
  have cls (j : Fin r) (v : Fin b) : c (a (j,v)) = j :=
    a.injective.extend_apply Prod.fst _ (j,v)
  let edge (x : Fin r → Fin b) := univ.image fun j => a (j, x j)
  have occurs (x : Fin r → Fin b) (j : Fin r) : a (j, x j) ∈ edge x :=
    mem_image.mpr ⟨j, mem_univ _, rfl⟩
  have read (x : Fin r → Fin b) (v : Fin n) (hv : v ∈ edge x) :
      a (c v, x (c v)) = v := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    rw [cls]
  have same {x z : Fin r → Fin b} {v : Fin n} (hx : v ∈ edge x) (hz : v ∈ edge z) :
      x (c v) = z (c v) :=
    congrArg Prod.snd (a.injective ((read x v hx).trans (read z v hz).symm))
  refine ⟨R.image edge, c, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    have inj : Function.Injective (fun j => a (j, x j)) :=
      fun _ _ eq => congrArg Prod.fst (a.injective eq)
    exact (card_image_of_injective univ inj).trans (by simp)
  · apply card_image_of_injective
    intro x z eq
    funext j
    have hz : a (j, x j) ∈ edge z := eq ▸ occurs x j
    have h := same (occurs x j) hz
    rwa [cls] at h
  · intro e he
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    exact eq_univ_of_forall fun j => mem_image.mpr ⟨_, occurs x j, cls j (x j)⟩
  intro l nodup full
  obtain ⟨i, j, lo, ij, hi, split, y, hy, bound⟩ := trim l nodup full
  refine ⟨i, j, lo, ij, hi, split, y, hy, ?_⟩
  intro P _ pref
  by_cases hit : ∃ x ∈ R, P ⊆ edge x
  · obtain ⟨x, hx, sub⟩ := hit
    let vals := (fiber R (l.take i).toFinset x).image fun z => z y
    have inj : Function.Injective (fun v => a (y,v)) :=
      fun _ _ eq => congrArg Prod.snd (a.injective eq)
    refine ⟨vals.image (fun v => a (y,v)), ?_, ?_⟩
    · rw [card_image_of_injective _ inj]
      exact bound x hx
    intro e he pe v hv cv
    obtain ⟨z, hz, rfl⟩ := mem_image.mp he
    have ag : Agree (l.take i).toFinset x z := by
      intro k hk
      rw [← pref] at hk
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hk
      exact same (sub hw) (pe hw)
    have eq := read z v hv
    rw [cv] at eq
    exact mem_image.mpr ⟨z y, mem_image.mpr ⟨z, mem_fiber.mpr ⟨hz, ag⟩, rfl⟩, eq⟩
  refine ⟨∅, .inl (by simp), ?_⟩
  intro e he pe
  obtain ⟨x, hx, rfl⟩ := mem_image.mp he
  exact (hit ⟨x, hx, pe⟩).elim

end Stars
