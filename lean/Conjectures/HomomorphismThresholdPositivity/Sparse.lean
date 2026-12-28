import Conjectures.HomomorphismThresholdPositivity.Shift
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand

/-!
# Dense graphs of VC-dimension at most four

The construction of Theorem 3. The random sparse graph of the written proof is replaced by the
graph on `F_q × F_q` in which `(x, y)` and `(x', y')` are adjacent if `y + y' = x x'`. It has no
four-cycle, and two disjoint sets with more than `q³` pairs between them are joined by an
edge. The parts are strips of this plane, indexed by the pairs of a vertex of the template `T` and a vertex
of a shift graph `K`, and only the edges over edges of `T × K` are kept.
-/

namespace HomomorphismThresholdPositivity

open Finset SimpleGraph

/-! ## Point-line incidences -/

/-- Two sets of points of the plane over `F_q` with more than `q³` pairs contain a pair with
`y + y' = x x'`. -/
theorem card_mul_card_le {q : ℕ} [Fact q.Prime] (A B : Finset (ZMod q × ZMod q))
    (h : ∀ p ∈ A, ∀ r ∈ B, p.2 + r.2 ≠ p.1 * r.1) : A.card * B.card ≤ q ^ 3 := by
  classical
  let n : ZMod q × ZMod q → ℕ := fun p => (B.filter fun r => p.2 + r.2 = p.1 * r.1).card
  have hq : 0 < q := (Fact.out : q.Prime).pos
  -- a line has `q` points
  have h1 : ∀ r : ZMod q × ZMod q,
      (univ.filter fun p : ZMod q × ZMod q => p.2 + r.2 = p.1 * r.1).card = q := by
    intro r
    have : (univ.filter fun p : ZMod q × ZMod q => p.2 + r.2 = p.1 * r.1) =
        univ.image fun x : ZMod q => (x, x * r.1 - r.2) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, exists_eq_left]
      constructor
      · intro h
        rw [← h]
        ring
      · rintro rfl
        ring
    rw [this, card_image_of_injective _ fun x y h => (Prod.mk.inj h).1, card_univ, ZMod.card]
  -- two lines have at most one common point
  have h2 : ∀ r r' : ZMod q × ZMod q, r ≠ r' → (univ.filter fun p : ZMod q × ZMod q =>
      p.2 + r.2 = p.1 * r.1 ∧ p.2 + r'.2 = p.1 * r'.1).card ≤ 1 := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hne
    rw [card_le_one]
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp'
    simp only [mem_filter, mem_univ, true_and] at hp hp'
    have e : (x - x') * (a - a') = 0 := by linear_combination hp'.1 - hp.1 + hp.2 - hp'.2
    rcases mul_eq_zero.1 e with e | e
    · have hx : x = x' := sub_eq_zero.1 e
      subst hx
      exact Prod.ext rfl (by linear_combination hp.1 - hp'.1)
    · have ha : a = a' := sub_eq_zero.1 e
      subst ha
      have hb : b = b' := by linear_combination hp.1 - hp.2
      exact absurd (by rw [hb]) hne
  have h3 : ∑ p, n p = q * B.card := by
    simp only [n, card_filter]
    rw [sum_comm]
    simp only [← card_filter, h1, sum_const, smul_eq_mul]
    ring
  have h4 : ∑ p, n p ^ 2 ≤ q * B.card + B.card ^ 2 := by
    have e : ∀ p, n p ^ 2 = ∑ r ∈ B, ∑ r' ∈ B,
        if p.2 + r.2 = p.1 * r.1 ∧ p.2 + r'.2 = p.1 * r'.1 then 1 else 0 := by
      intro p
      simp only [n, card_filter, sq, sum_mul_sum, ← ite_and, mul_ite, mul_one, mul_zero]
      refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
      congr 1
      exact propext and_comm
    simp only [e]
    rw [sum_comm]
    have e2 : ∀ r ∈ B, ∑ p : ZMod q × ZMod q, ∑ r' ∈ B,
        (if p.2 + r.2 = p.1 * r.1 ∧ p.2 + r'.2 = p.1 * r'.1 then 1 else 0) ≤ q + B.card := by
      intro r _
      rw [sum_comm]
      have e3 : ∀ r' ∈ B, ∑ p : ZMod q × ZMod q,
          (if p.2 + r.2 = p.1 * r.1 ∧ p.2 + r'.2 = p.1 * r'.1 then 1 else 0) ≤
          (if r' = r then q else 0) + 1 := by
        intro r' _
        rw [← card_filter]
        split_ifs with hr
        · subst hr
          simp only [and_self, h1]
          omega
        · have := h2 r r' (Ne.symm hr)
          omega
      refine (sum_le_sum e3).trans ?_
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_ite_eq']
      split_ifs
      omega
    refine (sum_le_sum e2).trans ?_
    rw [sum_const, smul_eq_mul]
    exact le_of_eq (by ring)
  have h5 : ∑ p : ZMod q × ZMod q, ((q : ℤ) * n p - B.card) ^ 2 ≤ q ^ 3 * B.card := by
    have h3' : ∑ p, (n p : ℤ) = q * B.card := by exact_mod_cast h3
    have h4' : ∑ p, (n p : ℤ) ^ 2 ≤ q * B.card + B.card ^ 2 := by exact_mod_cast h4
    have e : ∑ p : ZMod q × ZMod q, ((q : ℤ) * n p - B.card) ^ 2 =
        q ^ 2 * ∑ p, (n p : ℤ) ^ 2 - 2 * q * B.card * ∑ p, (n p : ℤ) + q ^ 2 * B.card ^ 2 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_sum]
      congr 1
      · congr 1
        · exact sum_congr rfl fun p _ => by ring
        · exact sum_congr rfl fun p _ => by ring
      · simp [ZMod.card, sq]
    rw [e, h3']
    nlinarith [mul_le_mul_of_nonneg_left h4' (sq_nonneg (q : ℤ))]
  have h6 : (A.card : ℤ) * B.card ^ 2 ≤ q ^ 3 * B.card := by
    refine le_trans ?_ h5
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ => sq_nonneg _)
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun p hp => ?_
    have : n p = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun r hr => h p hp r hr)
    rw [this]
    simp
  rcases Nat.eq_zero_or_pos B.card with hB | hB
  · rw [hB]
    omega
  · have hB' : (0 : ℤ) < B.card := by exact_mod_cast hB
    have : (A.card : ℤ) * B.card ≤ q ^ 3 := by
      by_contra hlt
      have := mul_lt_mul_of_pos_right (not_le.1 hlt) hB'
      rw [mul_assoc, ← sq] at this
      omega
    exact_mod_cast this

/-! ## The dense graph -/

/-- The vertices: `(i, inl (x, k, y))` lies in `V_i`, and `(i, inr _)` in a set `U_i` of the same
size. -/
abbrev SparseV (V S : Type) (k q : ℕ) :=
  V × ((S × Fin k × ZMod q) ⊕ (S × Fin k × ZMod q))

variable {V S : Type} {k q : ℕ}

/-- The point of the plane that belongs to a vertex of `V_i`. -/
def point (ι : (V × S) × Fin k → ZMod q) (i : V) (a : S × Fin k × ZMod q) : ZMod q × ZMod q :=
  (ι ((i, a.1), a.2.1), a.2.2)

/-- The adjacency of the graph for Theorem 3. -/
def sparseAdj (T : SimpleGraph V) (K : SimpleGraph S) (ι : (V × S) × Fin k → ZMod q) :
    SparseV V S k q → SparseV V S k q → Prop
  | (i, .inl a), (j, .inl b) => T.Adj i j ∧ K.Adj a.1 b.1 ∧
      (point ι i a).2 + (point ι j b).2 = (point ι i a).1 * (point ι j b).1
  | (i, .inl _), (j, .inr _) => i = j
  | (i, .inr _), (j, .inl _) => i = j
  | (_, .inr _), (_, .inr _) => False

/-- The graph for Theorem 3: a sparse graph on the union of the sets `V_i`, and all edges between
`U_i` and `V_i`. -/
def sparse (T : SimpleGraph V) (K : SimpleGraph S) (ι : (V × S) × Fin k → ZMod q) :
    SimpleGraph (SparseV V S k q) where
  Adj := sparseAdj T K ι
  symm := ⟨by
    rintro ⟨i, a | a⟩ ⟨j, b | b⟩ h
    · exact ⟨h.1.symm, h.2.1.symm, by rw [add_comm, mul_comm]; exact h.2.2⟩
    · exact Eq.symm h
    · exact Eq.symm h
    · exact h⟩
  loopless := ⟨by
    rintro ⟨i, a | a⟩ h
    · exact h.1.ne rfl
    · exact h⟩

variable {T : SimpleGraph V} {K : SimpleGraph S} {ι : (V × S) × Fin k → ZMod q}

/-- What is known about the start of a walk of length `n` to a vertex of `V_{i₀}` over `x₀`. -/
def SparseInv (T : SimpleGraph V) (K : SimpleGraph S) (i₀ : V) (x₀ : S) (n : ℕ) :
    SparseV V S k q → Prop
  | (i, .inl a) => ∃ w : T.Walk i i₀, (w.length = n ∧ ∃ p : K.Walk a.1 x₀, p.length = n) ∨
      ∃ m, n = w.length + 2 * m + 2
  | (i, .inr _) => ∃ w : T.Walk i i₀, ∃ m, n = w.length + 2 * m + 1

theorem sparseInv_of_walk {i₀ : V} {a₀ : S × Fin k × ZMod q} {u v : SparseV V S k q}
    (w : (sparse T K ι).Walk u v) (hv : v = (i₀, .inl a₀)) :
    SparseInv T K i₀ a₀.1 w.length u := by
  induction w with
  | nil =>
    subst hv
    exact ⟨.nil, .inl ⟨rfl, .nil, rfl⟩⟩
  | @cons u u' v h w ih =>
    have ih := ih hv
    rw [Walk.length_cons]
    generalize w.length = n at *
    obtain ⟨i, a | a⟩ := u <;> obtain ⟨j, b | b⟩ := u'
    · obtain ⟨h1, h2, -⟩ : T.Adj i j ∧ K.Adj a.1 b.1 ∧ _ := h
      obtain ⟨r, ⟨h3, p, h4⟩ | ⟨m, h3⟩⟩ := ih
      · exact ⟨.cons h1 r, .inl ⟨by simp [h3], .cons h2 p, by simp [h4]⟩⟩
      · exact ⟨.cons h1 r, .inr ⟨m, by simp only [Walk.length_cons]; omega⟩⟩
    · obtain rfl : i = j := h
      obtain ⟨r, m, h3⟩ := ih
      exact ⟨r, .inr ⟨m, by omega⟩⟩
    · obtain rfl : i = j := h
      obtain ⟨r, ⟨h3, -⟩ | ⟨m, h3⟩⟩ := ih
      · exact ⟨r, 0, by omega⟩
      · exact ⟨r, m + 1, by omega⟩
    · exact h.elim

/-- The graph has no odd closed walk of length at most `g`. -/
theorem sparse_noOdd {g : ℕ} (hT : NoOdd T (g - 1)) (hK : NoOdd K g) :
    NoOdd (sparse T K ι) g := by
  classical
  have main : ∀ i a (w : (sparse T K ι).Walk (i, .inl a) (i, .inl a)), Odd w.length →
      g < w.length := by
    intro i a w hw
    by_contra hlen
    obtain ⟨r, ⟨h3, p, h4⟩ | ⟨m, h3⟩⟩ := sparseInv_of_walk w rfl
    · have := hK _ p (h4 ▸ hw)
      omega
    · have := hT _ r (by grind)
      omega
  rintro ⟨i, a | a⟩ w hw
  · exact main i a w hw
  · obtain ⟨j, b, h⟩ : ∃ j b, (j, Sum.inl b) ∈ w.support := by
      cases w with
      | nil => simp at hw
      | @cons _ u' _ h w =>
        obtain ⟨j, b | b⟩ := u'
        · exact ⟨j, b, by simp⟩
        · exact h.elim
    simpa using main j b (w.rotate _ h) (by simpa using hw)

open Classical in
/-- The minimum degree is half of the order divided by the order of `T`. -/
theorem sparse_minDegree [Fintype V] [Fintype S] [NeZero q] [Nonempty (SparseV V S k q)] :
    1 / (2 * Fintype.card V : ℝ) * Fintype.card (SparseV V S k q) ≤ (sparse T K ι).minDegree := by
  obtain ⟨v, hv⟩ := (sparse T K ι).exists_minimal_degree_vertex
  have h1 : Fintype.card (S × Fin k × ZMod q) ≤ (sparse T K ι).degree v := by
    have key : ∀ (f : S × Fin k × ZMod q → SparseV V S k q), Function.Injective f →
        (∀ p, (sparse T K ι).Adj v (f p)) → Fintype.card (S × Fin k × ZMod q) ≤
          (sparse T K ι).degree v := by
      intro f hf hA
      rw [← card_univ, ← card_image_of_injective _ hf]
      refine card_le_card fun u hu => ?_
      obtain ⟨p, -, rfl⟩ := mem_image.1 hu
      exact (mem_neighborFinset _ _ _).2 (hA p)
    obtain ⟨i, a | a⟩ := v
    · exact key (fun p => (i, .inr p)) (fun p p' h => by simpa using h) fun p => rfl
    · exact key (fun p => (i, .inl p)) (fun p p' h => by simpa using h) fun p => rfl
  rw [← hv] at h1
  have h2 : Fintype.card (SparseV V S k q) ≤ 2 * Fintype.card V * (sparse T K ι).minDegree := by
    rw [Fintype.card_prod, Fintype.card_sum, mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hV : (0 : ℝ) < 2 * Fintype.card V := by
    have : Nonempty V := ⟨v.1⟩
    have : 0 < Fintype.card V := Fintype.card_pos
    positivity
  rw [one_div, inv_mul_le_iff₀ hV]
  exact_mod_cast h2

/-! ## The VC-dimension -/

/-- Two vertices in the sets `V_i` have at most one common neighbour in these sets. -/
theorem sparse_common [Fact q.Prime] (hι : Function.Injective ι) {i i' j j' : V}
    {a a' b b' : S × Fin k × ZMod q}
    (hne : ((i, .inl a) : SparseV V S k q) ≠ (i', .inl a'))
    (h1 : (sparse T K ι).Adj (j, .inl b) (i, .inl a))
    (h2 : (sparse T K ι).Adj (j, .inl b) (i', .inl a'))
    (h3 : (sparse T K ι).Adj (j', .inl b') (i, .inl a))
    (h4 : (sparse T K ι).Adj (j', .inl b') (i', .inl a')) :
    ((j, .inl b) : SparseV V S k q) = (j', .inl b') := by
  have hp : ∀ {i i' : V} {a a' : S × Fin k × ZMod q}, point ι i a = point ι i' a' →
      ((i, .inl a) : SparseV V S k q) = (i', .inl a') := by
    rintro i i' ⟨x, m, y⟩ ⟨x', m', y'⟩ h
    simp only [point, Prod.mk.injEq] at h
    have := hι h.1
    simp only [Prod.mk.injEq] at this
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := this
    rw [h.2]
  have h1 := h1.2.2
  have h2 := h2.2.2
  have h3 := h3.2.2
  have h4 := h4.2.2
  have hne' : point ι i a ≠ point ι i' a' := fun h => hne (hp h)
  apply hp
  generalize point ι i a = A at *
  generalize point ι i' a' = A' at *
  generalize point ι j b = B at *
  generalize point ι j' b' = B' at *
  obtain ⟨x, y⟩ := A
  obtain ⟨x', y'⟩ := A'
  obtain ⟨u, v⟩ := B
  obtain ⟨u', v'⟩ := B'
  dsimp only at h1 h2 h3 h4
  have e : (u - u') * (x - x') = 0 := by linear_combination h2 - h1 + h3 - h4
  rcases mul_eq_zero.1 e with e | e
  · have hu : u = u' := sub_eq_zero.1 e
    subst hu
    exact Prod.ext rfl (by linear_combination h1 - h3)
  · have hx : x = x' := sub_eq_zero.1 e
    subst hx
    have hy : y = y' := by linear_combination h1 - h2
    exact absurd (by rw [hy]) hne'

open GemHomThreshold in
/-- The VC-dimension of the graph is at most four. -/
theorem sparse_vcDim [Fintype V] [Fintype S] [Fact q.Prime] (hι : Function.Injective ι) :
    graphVCDim (sparse T K ι) ≤ 4 := by
  classical
  refine graphVCDim_le fun D hD => ?_
  rw [← card_filter_add_card_filter_not (s := D) fun v => ∃ a, v.2 = .inl a]
  have hU : (D.filter fun v => ¬ ∃ a, v.2 = .inl a).card ≤ 1 := by
    rw [card_le_one]
    intro u hu v hv
    by_contra hne
    rw [mem_filter] at hu hv
    obtain ⟨⟨i, a | a⟩, hu, hu'⟩ := u, hu
    · exact hu' ⟨a, rfl⟩
    obtain ⟨⟨j, b | b⟩, hv, hv'⟩ := v, hv
    · exact hv' ⟨b, rfl⟩
    obtain ⟨w, hw⟩ := hD D subset_rfl
    obtain ⟨w', hw'⟩ := hD {(i, .inr a)} (by simpa using hu)
    have h1 := (hw _ hu).2 hu
    have h2 := (hw _ hv).2 hv
    have h3 := (hw' _ hu).2 (by simp)
    have h4 := mt (hw' _ hv).1 (by simpa using Ne.symm hne)
    obtain ⟨l, c | c⟩ := w
    swap
    · exact h1
    obtain ⟨l', c' | c'⟩ := w'
    swap
    · exact h3
    obtain rfl : l = i := h1
    obtain rfl : l = j := h2
    exact h4 h3
  have hV : (D.filter fun v => ∃ a, v.2 = .inl a).card ≤ 3 := by
    by_contra hlt
    obtain ⟨D', hD', hc⟩ := exists_subset_card_eq
      (show 4 ≤ (D.filter fun v => ∃ a, v.2 = .inl a).card by omega)
    let e := D'.equivFinOfCardEq hc
    let d : Fin 4 → SparseV V S k q := fun n => (e.symm n).1
    have hd : ∀ n, d n ∈ D := fun n => (mem_filter.1 (hD' (e.symm n).2)).1
    have hdi : Function.Injective d := Subtype.val_injective.comp e.symm.injective
    have hda : ∀ n, ∃ i a, d n = (i, .inl a) := fun n => by
      obtain ⟨a, ha⟩ := (mem_filter.1 (hD' (e.symm n).2)).2
      exact ⟨(d n).1, a, Prod.ext rfl ha⟩
    have hcut : ∀ s : Finset (Fin 4), ∃ u, ∀ n, (sparse T K ι).Adj u (d n) ↔ n ∈ s := by
      intro s
      obtain ⟨u, hu⟩ := hD (s.image d) (image_subset_iff.2 fun n _ => hd n)
      refine ⟨u, fun n => (hu _ (hd n)).trans ?_⟩
      simp [hdi.eq_iff]
    obtain ⟨i₀, a₀, h0⟩ := hda 0
    obtain ⟨i₁, a₁, h1⟩ := hda 1
    -- two vertices of the same kind adjacent to `d 0` and `d 1` have the same trace
    have htr : ∀ s s' : Finset (Fin 4), 0 ∈ s → 1 ∈ s → 0 ∈ s' → 1 ∈ s' → ∀ u u',
        (∀ n, (sparse T K ι).Adj u (d n) ↔ n ∈ s) →
        (∀ n, (sparse T K ι).Adj u' (d n) ↔ n ∈ s') →
        ((∃ a, u.2 = .inl a) ↔ ∃ a, u'.2 = .inl a) → s = s' := by
      intro s s' hs0 hs1 hs0' hs1' u u' hu hu' hk
      have a0 := (hu 0).2 hs0
      have a1 := (hu 1).2 hs1
      have b0 := (hu' 0).2 hs0'
      have b1 := (hu' 1).2 hs1'
      ext n
      rw [← hu, ← hu']
      obtain ⟨j, b | b⟩ := u <;> obtain ⟨j', b' | b'⟩ := u'
      · rw [h0] at a0 b0
        rw [h1] at a1 b1
        rw [sparse_common hι (by rw [← h0, ← h1]; exact hdi.ne (by decide)) a0 a1 b0 b1]
      · simp at hk
      · simp at hk
      · obtain ⟨i, a, h⟩ := hda n
        rw [h]
        rw [h0] at a0 b0
        obtain rfl : j = i₀ := a0
        obtain rfl : j' = j := b0
        exact Iff.rfl
    obtain ⟨u, hu⟩ := hcut {0, 1}
    obtain ⟨v, hv⟩ := hcut {0, 1, 2}
    obtain ⟨w, hw⟩ := hcut {0, 1, 3}
    have n1 : ({0, 1} : Finset (Fin 4)) ≠ {0, 1, 2} := by decide
    have n2 : ({0, 1} : Finset (Fin 4)) ≠ {0, 1, 3} := by decide
    have n3 : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1, 3} := by decide
    have t1 := mt (htr _ _ (by simp) (by simp) (by simp) (by simp) u v hu hv) n1
    have t2 := mt (htr _ _ (by simp) (by simp) (by simp) (by simp) u w hu hw) n2
    have t3 := mt (htr _ _ (by simp) (by simp) (by simp) (by simp) v w hv hw) n3
    tauto
  omega

/-! ## Homomorphic images -/

/-- Some colour class has at least the average size. -/
theorem exists_popular {α X : Type} [Fintype α] [Nonempty α] [Fintype X] [DecidableEq X]
    (f : α → X) : ∃ y, Fintype.card α ≤ Fintype.card X * (univ.filter fun a => f a = y).card := by
  by_contra hno
  push Not at hno
  have hX : Nonempty X := ⟨f (Classical.arbitrary α)⟩
  have h1 := sum_lt_sum_of_nonempty (s := (univ : Finset X)) univ_nonempty fun y _ => hno y
  rw [← mul_sum, ← card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
    (fun _ _ => mem_univ _), sum_const, card_univ, card_univ, smul_eq_mul] at h1
  exact lt_irrefl _ h1

/-- A homomorphism from the graph to a graph on at most `M` vertices gives one from `T`. -/
theorem sparse_image [Fintype V] [Fact q.Prime] (hι : Function.Injective ι) {M : ℕ}
    (hk : M ^ 2 * q < k ^ 2) {X : Type} [Fintype X] (hX : Fintype.card X ≤ M) {F : SimpleGraph X}
    (hK : ¬ K.Colorable (M ^ Fintype.card V)) (φ : sparse T K ι →g F) : Nonempty (T →g F) := by
  classical
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  have : Nonempty (Fin k × ZMod q) := ⟨⟨0, hk0⟩, 0⟩
  -- the most frequent image in each part
  choose f hf using fun p : V × S =>
    exists_popular fun b : Fin k × ZMod q => φ (p.1, .inl (p.2, b))
  have hadj : ∀ i j x x', T.Adj i j → K.Adj x x' → F.Adj (f (i, x)) (f (j, x')) := by
    intro i j x x' hij hx
    by_contra hno
    let B : V × S → Finset (Fin k × ZMod q) := fun p =>
      univ.filter fun b => φ (p.1, .inl (p.2, b)) = f p
    let P : V × S → Finset (ZMod q × ZMod q) := fun p =>
      (B p).image fun b => point ι p.1 (p.2, b)
    have hP : ∀ p, (P p).card = (B p).card := fun p => by
      refine card_image_of_injective _ fun b b' h => ?_
      simp only [point, Prod.mk.injEq] at h
      have := hι h.1
      simp only [Prod.mk.injEq, true_and] at this
      exact Prod.ext this h.2
    have h1 := card_mul_card_le (P (i, x)) (P (j, x')) (by
      intro p hp r hr he
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hp
      obtain ⟨b', hb', rfl⟩ := mem_image.1 hr
      have h2 : (sparse T K ι).Adj (i, .inl (x, b)) (j, .inl (x', b')) := ⟨hij, hx, he⟩
      have h3 := φ.map_adj h2
      rw [(mem_filter.1 hb).2, (mem_filter.1 hb').2] at h3
      exact hno h3)
    rw [hP, hP] at h1
    have h2 : ∀ p, k * q ≤ M * (B p).card := fun p => by
      have := hf p
      rw [Fintype.card_prod, Fintype.card_fin, ZMod.card] at this
      exact this.trans (Nat.mul_le_mul_right _ hX)
    have h3 : (k * q) * (k * q) ≤ M ^ 2 * q ^ 3 := by
      calc (k * q) * (k * q) ≤ (M * (B (i, x)).card) * (M * (B (j, x')).card) :=
            Nat.mul_le_mul (h2 _) (h2 _)
        _ = M ^ 2 * ((B (i, x)).card * (B (j, x')).card) := by ring
        _ ≤ M ^ 2 * q ^ 3 := Nat.mul_le_mul_left _ h1
    have h4 : M ^ 2 * q * q ^ 2 < k ^ 2 * q ^ 2 := Nat.mul_lt_mul_of_pos_right hk (by positivity)
    nlinarith
  by_contra hne
  refine hK ?_
  have h1 : K.Colorable (Fintype.card (V → X)) := by
    refine (Coloring.mk (fun x (i : V) => f (i, x)) ?_).colorable
    intro x x' hx he
    refine hne ⟨⟨fun i => f (i, x), fun {i j} hij => ?_⟩⟩
    have h1 := hadj i j x x' hij hx
    rwa [← congrFun he j] at h1
  rw [Fintype.card_fun] at h1
  exact h1.mono (Nat.pow_le_pow_left hX _)

open Classical in
/-- The construction of Theorem 3 for a template `T`: graphs of VC-dimension at most `4` and minimum
degree at least `|G| / (2 |T|)` without odd closed walks of length at most `g`, whose images on at
most `M` vertices are images of `T`. -/
theorem exists_sparse [Fintype V] {g : ℕ} (hT : IsOddGirth T g) (M : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (G : SimpleGraph U), NoOdd G g ∧
      graphVCDim G ≤ 4 ∧ 1 / (2 * Fintype.card V : ℝ) * Fintype.card U ≤ G.minDegree ∧
      ∀ (X : Type) [Fintype X] (F : SimpleGraph X), Fintype.card X ≤ M → Nonempty (G →g F) →
        Nonempty (T →g F) := by
  have hV : Nonempty V := ⟨hT.1.2.choose⟩
  obtain ⟨S, -, _, -, K, -, -, hK, hKo, -⟩ := exists_gadget (M ^ Fintype.card V) g
  have hS : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hK ⟨h.elim, fun {x} => h.elim x⟩
  let c := Fintype.card (V × S)
  have hc : 0 < c := Fintype.card_pos
  let k := 2 * M ^ 2 * c + 1
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (c * k) (by positivity)
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨ι⟩ : Nonempty ((V × S) × Fin k ↪ ZMod q) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    exact hlt.le
  have hne : Nonempty (SparseV V S k q) := ⟨hV.some, .inl (hS.some, ⟨0, by omega⟩, 0)⟩
  refine ⟨_, inferInstance, hne, sparse T K ι, sparse_noOdd (isOddGirth_iff.1 hT).2.2 hKo,
    sparse_vcDim ι.injective, sparse_minDegree, ?_⟩
  rintro X _ F hX ⟨φ⟩
  refine sparse_image ι.injective ?_ hX hK φ
  have h1 : M ^ 2 * q ≤ (2 * M ^ 2 * c) * k :=
    (Nat.mul_le_mul_left _ hle).trans (le_of_eq (by ring))
  have h2 : (2 * M ^ 2 * c) * k < k * k := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  rw [sq k]
  omega

end HomomorphismThresholdPositivity
