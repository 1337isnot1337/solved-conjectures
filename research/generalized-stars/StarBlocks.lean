import StarConstruct
import SuffixCode

/-!
# Taking every r-subset of a polynomial graph

A block is larger than a host edge. Two distinct blocks share fewer
than i vertices, so every i-set has all its extensions in one block.
The resulting link support condition has its own counting bound.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {n i r k t : ℕ}

/-- All edges through any i-set use at most t additional vertices in total. -/
def ShortLinks (E : Finset (Finset A)) (i t : ℕ) : Prop :=
  ∀ P : Finset A, P.card = i → (((E.filter fun F => P ⊆ F).biUnion id) \ P).card ≤ t

/-- The exact continuation size is a sufficient obstruction for these links. -/
theorem ShortLinks.avoids {E : Finset (Finset A)} (cap : ShortLinks E i t)
    (d : ℕ → ℕ) (pos : ∀ j ∈ Ico 1 r, 0 < d j) (lo : 1 ≤ i) (hi : i < r)
    (small : t < continuationSize d i r) : ¬ HasStar E r d := by
  rintro ⟨U, b⟩
  obtain ⟨P, W, _, hp, branch⟩ := b.at_level pos (by simp) (by simp) hi.le
  have sz : P.card + (r-i) = r := by omega
  have count := (card_le_card (branch.support pos sz)).trans (cap P hp)
  rw [branch.card_levels (by omega) sz, hp] at count
  exact small.not_ge count

/-- Count incidences between edges and i-subsets. This bound assumes
the link support condition, which is stronger than star avoidance. -/
theorem ShortLinks.edge_bound {E : Finset (Finset (Fin n))} (cap : ShortLinks E i t)
    (uniform : Uniform E r) :
    E.card * r.choose i ≤ n.choose i * t.choose (r-i) := by
  let parts := powersetCard i (univ : Finset (Fin n))
  have count (e : Finset (Fin n)) (he : e ∈ E) :
      (parts.filter (fun P => P ⊆ e)).card = r.choose i := by
    have eq : parts.filter (fun P => P ⊆ e) = powersetCard i e := by
      ext P
      simp only [mem_filter, parts, mem_powersetCard, subset_univ, true_and, and_comm]
    rw [eq, card_powersetCard, uniform e he]
  have link (P : Finset (Fin n)) (hp : P ∈ parts) :
      (E.filter fun F => P ⊆ F).card ≤ t.choose (r-i) := by
    have size := (mem_powersetCard.mp hp).2
    let S := ((E.filter fun F => P ⊆ F).biUnion id) \ P
    have upper : (powersetCard (r-i) S).card ≤ t.choose (r-i) := by
      rw [card_powersetCard]
      exact Nat.choose_le_choose _ (cap P size)
    apply le_trans _ upper
    apply card_le_card_of_injOn (fun F => F \ P)
    · intro F hf
      obtain ⟨fe, sub⟩ := mem_filter.mp hf
      refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro v hv
        obtain ⟨vf, out⟩ := mem_sdiff.mp hv
        exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨F, hf, vf⟩, out⟩
      · rw [card_sdiff_of_subset sub, uniform F fe, size]
    · intro F hf G hg eq
      exact (sdiff_union_of_subset (mem_filter.mp hf).2).symm.trans
        ((congrArg (fun X => X ∪ P) eq).trans (sdiff_union_of_subset (mem_filter.mp hg).2))
  calc
    _ = ∑ e ∈ E, (parts.filter (fun P => P ⊆ e)).card := (sum_const_nat count).symm
    _ = ∑ P ∈ parts, (E.filter fun e => P ⊆ e).card := by
      simp only [card_filter]
      exact sum_comm
    _ ≤ ∑ _P ∈ parts, t.choose (r-i) := sum_le_sum link
    _ = _ := by simp [parts]

/-- Use all r-subsets of blocks, where at most one block covers each i-set. -/
theorem block_lower (d : ℕ → ℕ) (pos : ∀ j ∈ Ico 1 r, 0 < d j) (lo : 1 ≤ i)
    (hi : i < r) (small : k-i < continuationSize d i r)
    (B : Finset (Finset A)) (uniform : Uniform B k)
    (unique : ∀ P : Finset A, P.card = i → ∀ X ∈ B, P ⊆ X → ∀ Y ∈ B, P ⊆ Y → X = Y) :
    ∃ E : Finset (Finset A), Uniform E r ∧ ¬ HasStar E r d ∧ ShortLinks E i (k-i) ∧
      E.card = B.card * k.choose r := by
  let E := B.biUnion (powersetCard r)
  have cap : ShortLinks E i (k-i) := by
    intro P card
    by_cases hit : ∃ X ∈ B, P ⊆ X
    · obtain ⟨X, hx, sub⟩ := hit
      have cover : ((E.filter fun F => P ⊆ F).biUnion id) \ P ⊆ X \ P := by
        intro v hv
        obtain ⟨mem, out⟩ := mem_sdiff.mp hv
        obtain ⟨e, he, ve⟩ := mem_biUnion.mp mem
        obtain ⟨edge, pe⟩ := mem_filter.mp he
        obtain ⟨Y, hy, heY⟩ := mem_biUnion.mp edge
        have ey := (mem_powersetCard.mp heY).1
        rw [unique P card X hx sub Y hy (pe.trans ey)]
        exact mem_sdiff.mpr ⟨ey ve, out⟩
      simpa only [card_sdiff_of_subset sub, uniform X hx, card] using card_le_card cover
    have empty : (E.filter fun F => P ⊆ F) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨edge, pe⟩ := mem_filter.mp he
      obtain ⟨Y, hy, heY⟩ := mem_biUnion.mp edge
      exact hit ⟨Y, hy, pe.trans (mem_powersetCard.mp heY).1⟩
    simp [empty]
  refine ⟨E, ?_, cap.avoids d pos lo hi small, cap, ?_⟩
  · intro e he
    obtain ⟨X, _, ex⟩ := mem_biUnion.mp he
    exact (mem_powersetCard.mp ex).2
  have apart : (↑B : Set (Finset A)).PairwiseDisjoint (powersetCard r) := by
    intro X hx Y hy ne
    apply disjoint_left.mpr
    intro e ex ey
    obtain ⟨sub, size⟩ := mem_powersetCard.mp ex
    obtain ⟨P, pe, card⟩ := exists_subset_card_eq (show i ≤ e.card by omega)
    exact ne (unique P card X hx (pe.trans sub) Y hy (pe.trans (mem_powersetCard.mp ey).1))
  exact (card_biUnion apart).trans (sum_const_nat fun X hx => by
    rw [card_powersetCard, uniform X hx])

/-- Polynomial graphs supply blocks on k classes of q vertices. When i≥2,
one k-set inside each class can also be used. For k=q these are the
vertical lines in the plane construction. -/
private theorem graph_blocks (K : Type*) [Field K] [Fintype K] (lo : 1 ≤ i) (hi : i ≤ k)
    (enough : k ≤ Fintype.card K) (fit : k * Fintype.card K ≤ n) :
    ∃ B : Finset (Finset (Fin n)), Uniform B k ∧
      B.card = (Fintype.card K)^i + (if i = 1 then 0 else k) ∧
      ∀ P : Finset (Fin n), P.card = i → ∀ X ∈ B, P ⊆ X → ∀ Y ∈ B, P ⊆ Y → X = Y := by
  classical
  obtain ⟨C, count, code⟩ := polynomial_code i hi enough
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin k × K) (β := Fin n) (by simpa using fit)
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin k) (β := K) (by simpa using enough)
  let j₀ : Fin k := ⟨0, by omega⟩
  let c : Fin n → Fin k := Function.extend a Prod.fst (fun _ => j₀)
  have cls (j : Fin k) (v : K) : c (a (j,v)) = j :=
    a.injective.extend_apply Prod.fst _ (j,v)
  let graph (x : Fin k → K) := univ.image fun j => a (j, x j)
  let col (j : Fin k) := univ.image fun t => a (j, b t)
  have col_class {j : Fin k} {v : Fin n} (hv : v ∈ col j) : c v = j := by
    obtain ⟨t, _, rfl⟩ := mem_image.mp hv
    exact cls _ _
  have graph_read {x : Fin k → K} {v : Fin n} (hv : v ∈ graph x) :
      a (c v, x (c v)) = v := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    rw [cls]
  have card_graph (x : Fin k → K) : (graph x).card = k := by
    have inj : Function.Injective (fun j => a (j, x j)) :=
      fun _ _ eq => congrArg Prod.fst (a.injective eq)
    exact (card_image_of_injective univ inj).trans (by simp)
  have card_col (j : Fin k) : (col j).card = k := by
    have inj : Function.Injective (fun t => a (j, b t)) :=
      fun _ _ eq => b.injective (congrArg Prod.snd (a.injective eq))
    exact (card_image_of_injective univ inj).trans (by simp)
  have inj_graph : Function.Injective graph := by
    intro x y eq
    funext j
    have hy : a (j, x j) ∈ graph y := by
      rw [← eq]
      exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
    have value := graph_read hy
    rw [cls] at value
    exact congrArg Prod.snd (a.injective value.symm)
  have inj_col : Function.Injective col := by
    intro j l eq
    have hl : a (j, b j₀) ∈ col l := by
      rw [← eq]
      exact mem_image.mpr ⟨j₀, mem_univ _, rfl⟩
    exact (cls j _).symm.trans (col_class hl)
  have cross {x : Fin k → K} {j : Fin k} {P : Finset (Fin n)}
      (px : P ⊆ graph x) (pj : P ⊆ col j) : P.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    have eq := (col_class (pj hu)).trans (col_class (pj hv)).symm
    have read := graph_read (px hu)
    rw [eq] at read
    exact read.symm.trans (graph_read (px hv))
  let G := C.image graph
  let V := if i = 1 then ∅ else univ.image col
  have vert {X : Finset (Fin n)} (hx : X ∈ V) : 2 ≤ i ∧ ∃ j, col j = X := by
    by_cases one : i = 1
    · simp [V, one] at hx
    have h : X ∈ univ.image col := by simpa only [V, ite_eq_right one] using hx
    obtain ⟨j, _, eq⟩ := mem_image.mp h
    exact ⟨by omega, j, eq⟩
  have dis : Disjoint G V := by
    apply disjoint_left.mpr
    intro X hx hv
    obtain ⟨x, _, rfl⟩ := mem_image.mp hx
    obtain ⟨big, j, eq⟩ := vert hv
    have h := cross (Subset.rfl : graph x ⊆ graph x) (show graph x ⊆ col j by rw [eq])
    rw [card_graph] at h
    omega
  refine ⟨G ∪ V, ?_, ?_, ?_⟩
  · intro X hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hx
      exact card_graph x
    obtain ⟨_, j, rfl⟩ := vert hx
    exact card_col j
  · rw [card_union_of_disjoint dis, show G.card = _ from card_image_of_injective C inj_graph,
      count]
    by_cases one : i = 1
    · simp [V, one]
    simp [V, one, card_image_of_injective _ inj_col]
  intro P hp X hx px Y hy py
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · obtain ⟨x, xc, rfl⟩ := mem_image.mp hx
    obtain ⟨y, yc, rfl⟩ := mem_image.mp hy
    have size : (P.image c).card = i := by
      rw [← hp]
      apply card_image_of_injOn
      intro u hu v hv eq
      have read := graph_read (px hu)
      rw [eq] at read
      exact read.symm.trans (graph_read (px hv))
    apply congrArg graph
    apply code _ size x xc y yc
    intro j hj
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
    exact congrArg Prod.snd (a.injective
      ((graph_read (px hv)).trans (graph_read (py hv)).symm))
  · obtain ⟨x, _, rfl⟩ := mem_image.mp hx
    obtain ⟨big, j, rfl⟩ := vert hy
    have bound := cross px py
    omega
  · obtain ⟨big, j, rfl⟩ := vert hx
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    have bound := cross py px
    omega
  obtain ⟨_, j, rfl⟩ := vert hx
  obtain ⟨_, l, rfl⟩ := vert hy
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < P.card)
  exact congrArg col ((col_class (px hv)).symm.trans (col_class (py hv)))

/-- The graph construction, with every r-subset of each block included. -/
theorem polynomial_block_lower (K : Type*) [Field K] [Fintype K] (d : ℕ → ℕ)
    (pos : ∀ j ∈ Ico 1 r, 0 < d j) (lo : 1 ≤ i) (hi : i < r) (rk : r ≤ k)
    (enough : k ≤ Fintype.card K) (fit : k * Fintype.card K ≤ n)
    (small : k-i < continuationSize d i r) :
    ∃ E : Finset (Finset (Fin n)), Uniform E r ∧ ¬ HasStar E r d ∧ ShortLinks E i (k-i) ∧
      E.card = ((Fintype.card K)^i + (if i = 1 then 0 else k)) * k.choose r := by
  obtain ⟨B, u, count, unique⟩ := graph_blocks K lo (hi.le.trans rk) enough fit
  rw [← count]
  exact block_lower d pos lo hi small B u unique

private theorem plane_pairs (q : ℕ) : (q^2+q) * q.choose 2 = (q^2).choose 2 := by
  have pair (n : ℕ) : n.choose 2 * 2 = n * (n-1) := by
    simpa using Nat.choose_mul (n := n) (show 1 ≤ 2 by decide)
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  rw [Nat.mul_assoc, pair, pair]
  cases q with
  | zero => simp
  | succ s =>
    rw [show (s+1)^2 - 1 = s^2 + 2*s by
      rw [show (s+1)^2 = s^2 + 2*s + 1 by ring, Nat.add_sub_cancel], Nat.add_sub_cancel]
    ring

/-- An exact maximum subject to the two-vertex link support condition.
A plane line contains q vertices and contributes all its r-subsets.
The extremal comparison applies only to families satisfying the same
support bound. -/
theorem plane_link_optimal {q : ℕ} (K : Type*) [Field K] [Fintype K]
    (order : Fintype.card K = q) (d : ℕ → ℕ) (pos : ∀ j ∈ Ico 1 r, 0 < d j)
    (hi : 2 < r) (rk : r ≤ q) (small : q-2 < continuationSize d 2 r) :
    ∃ E : Finset (Finset (Fin (q^2))), Uniform E r ∧ ¬ HasStar E r d ∧
      ShortLinks E 2 (q-2) ∧ E.card = (q^2+q) * q.choose r ∧
      ∀ F : Finset (Finset (Fin (q^2))), Uniform F r → ShortLinks F 2 (q-2) →
        F.card ≤ E.card := by
  obtain ⟨E, u, avoid, cap, count⟩ := polynomial_block_lower (n := q^2) K d pos
    (by decide) hi rk order.ge (by rw [order, sq]) small
  rw [order, ite_eq_right (by decide : ¬ 2 = (1 : ℕ))] at count
  refine ⟨E, u, avoid, cap, count, ?_⟩
  intro F uf cf
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hi.le)
  rw [count, Nat.mul_assoc, Nat.choose_mul hi.le, ← Nat.mul_assoc, plane_pairs]
  exact cf.edge_bound uf

end Stars
