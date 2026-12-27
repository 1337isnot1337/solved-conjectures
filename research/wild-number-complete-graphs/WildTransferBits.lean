import WildTransferDefs

/-!
# Seven-bit vertex sets

The old vertices have one-hot labels 1 through 32 and the new vertex has label
64. The decoder reads the seven low bits. Masks in the transfer are bounded
by 128, so decoding preserves equality as well as incidence.
-/

namespace WildFour.Factorization.Rooted.Transfer
open Finset WildExtensions

theorem vertex_lt {i : ℕ} (hi : i ∈ vertices) : i < 128 :=
  (show ∀ t ∈ vertices, t < 128 by decide +kernel) i hi

theorem edge_lt {e : ℕ} (he : e ∈ edges) : e < 128 :=
  (show ∀ t ∈ edges, t < 128 by decide +kernel) e he

theorem or_mem_edges {i j : ℕ} (hi : i ∈ vertices) (hj : j ∈ vertices) (ne : i ≠ j) :
    (i ||| j) ∈ edges :=
  (show ∀ a ∈ vertices, ∀ b ∈ vertices, a ≠ b → (a ||| b) ∈ edges by decide +kernel)
    i hi j hj ne

theorem edge_ends {e : ℕ} (he : e ∈ edges) :
    ∃ a ∈ vertices, ∃ b ∈ vertices, a ≠ b ∧ e = a ||| b :=
  (show ∀ t ∈ edges, ∃ a ∈ vertices, ∃ b ∈ vertices, a ≠ b ∧ t = a ||| b by
    decide +kernel) e he

theorem bits_subset (a : ℕ) : bits a ⊆ (64 :: vertices).toFinset :=
  filter_subset _ _

theorem bits_zero : bits 0 = ∅ := by decide +kernel

theorem bits_64 : bits 64 = {64} := by decide +kernel

theorem bits_vertex {i : ℕ} (hi : i ∈ vertices) : bits i = {i} :=
  (show ∀ t ∈ vertices, bits t = {t} by decide +kernel) i hi

private theorem is_label {t : ℕ} (ht : t ∈ (64 :: vertices).toFinset) :
    ∃ k : Fin 7, t = 2 ^ k.val :=
  (show ∀ a ∈ 64 :: vertices, ∃ k : Fin 7, a = 2 ^ k.val by decide +kernel)
    t (List.mem_toFinset.mp ht)

private theorem pow_mem_bits (a : ℕ) (k : Fin 7) :
    2 ^ k.val ∈ bits a ↔ a.testBit k.val = true := by
  have ht := (show ∀ i : Fin 7, 2 ^ i.val ∈ 64 :: vertices by decide +kernel) k
  rw [bits, mem_filter, List.mem_toFinset, and_iff_right ht]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and, Nat.testBit_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hi.2.symm ▸ hi.1
  · intro h hz
    have he := congrArg (fun n : ℕ => n.testBit k.val) hz
    simp [Nat.testBit_two_pow_self, h] at he

theorem bits_or (a b : ℕ) : bits (a ||| b) = bits a ∪ bits b := by
  ext t
  by_cases ht : t ∈ (64 :: vertices).toFinset
  · obtain ⟨k,rfl⟩ := is_label ht
    simp only [mem_union, pow_mem_bits, Nat.testBit_or, Bool.or_eq_true]
  · simp only [bits, mem_filter, mem_union, ht, false_and, or_self]

theorem bits_and (a b : ℕ) : bits (a &&& b) = bits a ∩ bits b := by
  ext t
  by_cases ht : t ∈ (64 :: vertices).toFinset
  · obtain ⟨k,rfl⟩ := is_label ht
    simp only [mem_inter, pow_mem_bits, Nat.testBit_and, Bool.and_eq_true]
  · simp only [bits, mem_filter, mem_inter, ht, false_and]

theorem bits_edge_or {i j : ℕ} (hi : i ∈ vertices) (hj : j ∈ vertices) :
    bits (i ||| j) = {i, j} := by
  rw [bits_or, bits_vertex hi, bits_vertex hj, singleton_union]

theorem bits_inj {a b : ℕ} (ha : a < 128) (hb : b < 128) : bits a = bits b ↔ a = b := by
  refine ⟨fun h => Nat.eq_of_testBit_eq fun i => ?_, congrArg bits⟩
  by_cases hi : i < 7
  · rw [Bool.eq_iff_iff, ← pow_mem_bits a ⟨i,hi⟩, ← pow_mem_bits b ⟨i,hi⟩, h]
  · have hle : 128 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hle), Nat.testBit_lt_two_pow (hb.trans_le hle)]

theorem bits_disjoint {a b : ℕ} (ha : a < 128) (_hb : b < 128) :
    Disjoint (bits a) (bits b) ↔ a &&& b = 0 := by
  rw [disjoint_iff_inter_eq_empty, ← bits_and, ← bits_zero,
    bits_inj (Nat.and_le_left.trans_lt ha) (by decide)]

theorem bits_two {a : ℕ} (ha : a < 128) : twoOrMore a = true ↔ 2 ≤ (bits a).card :=
  (show ∀ i : Fin 128, twoOrMore i.val = true ↔ 2 ≤ (bits i.val).card by decide +kernel)
    ⟨a, ha⟩

private theorem digit_lt {r : Row} {is es : List ℕ}
    (h : List.Forall₂ (fun i e => e ∈ choices r i) is es) : ∀ e ∈ es, e < 128 := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | ht
    · rcases List.mem_cons.mp h with h0 | hf
      · simp [h0]
      · exact edge_lt (List.mem_filter.mp hf).1
    · exact ih e ht

theorem supports_lt {r : Row} {es : List ℕ} {d : ℕ} (st : Standard d r)
    (ad : Admissible r es) : ∀ e ∈ supports r es, e < 128 := by
  have initial : r.first.1 ||| r.first.2 < 128 ∧ r.second.1 ||| r.second.2 < 128 := by
    rcases st with ⟨_,rfl⟩ | ⟨_,rfl | rfl⟩ | ⟨_,hr⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact (show ∀ t ∈ rows, t.first.1 ||| t.first.2 < 128 ∧ t.second.1 ||| t.second.2 < 128
        by decide +kernel) r hr
  intro e he
  simp only [supports, List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at he
  rcases he with rfl | rfl | ⟨⟨i,t⟩, hit, rfl⟩
  · exact initial.1
  · exact initial.2
  · obtain ⟨hi,ht⟩ := List.of_mem_zip hit
    change fresh i t < 128
    unfold fresh
    split
    · decide
    · exact Nat.or_lt_two_pow (n := 7)
        (Nat.or_lt_two_pow (by decide) (vertex_lt hi)) (digit_lt ad.1 t ht)

variable {V : Type*}

private theorem lab_vertex (f : ℕ → V) (x : V) {i : ℕ} (hi : i ∈ vertices.toFinset) :
    lab f x i = f i := by
  have hn : i ≠ 64 := fun h => (by decide : 64 ∉ vertices.toFinset) (h ▸ hi)
  simp [lab, hn]

variable [DecidableEq V]

theorem lab_inj {f : ℕ → V} {x : V} (inj : Set.InjOn f ↑vertices.toFinset)
    (hx : x ∉ vertices.toFinset.image f) : Set.InjOn (lab f x) ↑(64 :: vertices).toFinset := by
  intro i hi j hj he
  rw [List.toFinset_cons, mem_coe, mem_insert] at hi hj
  rcases hi with rfl | hi <;> rcases hj with rfl | hj
  · rfl
  · rw [lab_vertex _ _ hj, show lab f x 64 = x by simp [lab]] at he
    exact (hx (he.symm ▸ mem_image_of_mem f hj)).elim
  · rw [lab_vertex _ _ hi, show lab f x 64 = x by simp [lab]] at he
    exact (hx (he ▸ mem_image_of_mem f hi)).elim
  · rw [lab_vertex _ _ hi, lab_vertex _ _ hj] at he
    exact inj hi hj he

theorem lab_image (f : ℕ → V) (x : V) :
    (64 :: vertices).toFinset.image (lab f x) = insert x (vertices.toFinset.image f) := by
  rw [List.toFinset_cons, image_insert, show lab f x 64 = x by simp [lab],
    image_congr (show Set.EqOn (lab f x) f ↑vertices.toFinset from fun _ hi => lab_vertex f x hi)]

theorem decode_inj {f : ℕ → V} (inj : Set.InjOn f ↑(64 :: vertices).toFinset)
    {a b : ℕ} (ha : a < 128) (hb : b < 128) : decode f a = decode f b ↔ a = b := by
  rw [← bits_inj ha hb, decode, decode, ← coe_inj, coe_image, coe_image,
    inj.image_eq_image_iff (coe_subset.mpr (bits_subset _)) (coe_subset.mpr (bits_subset _)),
    coe_inj]

end WildFour.Factorization.Rooted.Transfer
