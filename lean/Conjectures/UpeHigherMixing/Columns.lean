import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.NAry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Columns with a missing letter and the forbidden pattern

`Columns m S` is property (P) of the written proof for a set `S` of words of length `m` over the
letters `0, …, k`: at every place at most `k` letters occur, that is, one letter is missing.
`NoPattern k a w` says that the word `w` does not have the letters `0, 1, …, k` at places
`p, p + a, …, p + k a`. The lemmas `noPattern_insert`, `noPattern_defect` and `noPattern_columns`
are the three cases in the proof of Proposition 3, and `NoPattern.join` replaces the case
distinction: a stretch of length at least `k a` splits the word.
-/

namespace UpeHigherMixing

variable {k : ℕ}

/-- The word that consists of `D` copies of `b`. -/
def rep {A : Type*} (D : ℕ) (b : List A) : List A := (List.replicate D b).flatten

lemma length_flatten_of_length {A : Type*} {ℓ : ℕ} {L : List (List A)}
    (hL : ∀ v ∈ L, v.length = ℓ) : L.flatten.length = L.length * ℓ := by
  induction L with
  | nil => simp
  | cons v L ih =>
    rw [List.flatten_cons, List.length_append, ih fun w hw => hL w (by simp [hw]),
      hL v (by simp), List.length_cons]
    ring

@[simp] lemma length_rep {A : Type*} (D : ℕ) (b : List A) : (rep D b).length = D * b.length := by
  rw [rep, length_flatten_of_length (ℓ := b.length) fun v hv => by
    rw [List.eq_of_mem_replicate hv], List.length_replicate]

/-- The letter at the place `q` of a concatenation of words of equal length. -/
lemma getElem?_flatten {A : Type*} {ℓ : ℕ} {L : List (List A)} (hL : ∀ v ∈ L, v.length = ℓ)
    {q : ℕ} (hq : q < L.flatten.length) : ∃ v ∈ L, L.flatten[q]? = v[q % ℓ]? := by
  induction L generalizing q with
  | nil => simp at hq
  | cons v L ih =>
    have hv := hL v (by simp)
    rw [List.flatten_cons, List.length_append] at hq
    rcases Nat.lt_or_ge q ℓ with h | h
    · refine ⟨v, by simp, ?_⟩
      rw [List.flatten_cons, List.getElem?_append_left (by omega), Nat.mod_eq_of_lt h]
    · obtain ⟨u, hu, h1⟩ := ih (fun w hw => hL w (by simp [hw])) (q := q - ℓ) (by omega)
      refine ⟨u, by simp [hu], ?_⟩
      rw [List.flatten_cons, List.getElem?_append_right (by omega), hv, h1,
        Nat.mod_eq_sub_mod h]

lemma getElem?_rep {A : Type*} {D ℓ : ℕ} {b : List A} (hb : b.length = ℓ) {q : ℕ}
    (hq : q < D * ℓ) : (rep D b)[q]? = b[q % ℓ]? := by
  subst hb
  obtain ⟨v, hv, h⟩ := getElem?_flatten (ℓ := b.length) (L := List.replicate D b)
    (fun v hv => by rw [List.eq_of_mem_replicate hv]) (q := q)
    (by have := length_rep D b; rw [rep] at this; omega)
  rw [rep, h, List.eq_of_mem_replicate hv]

/-! ### Columns -/

/-- All words of `S` have length `m`, and at every place some letter does not occur. This is
property (P): at most `k` of the `k + 1` letters occur at each place. -/
def Columns (m : ℕ) (S : Set (List (Fin (k + 1)))) : Prop :=
  (∀ w ∈ S, w.length = m) ∧ ∀ p : ℕ, ∃ j : Fin (k + 1), ∀ w ∈ S, w[p]? ≠ some j

lemma Columns.mono {m : ℕ} {S S' : Set (List (Fin (k + 1)))} (h : Columns m S') (hS : S ⊆ S') :
    Columns m S :=
  ⟨fun w hw => h.1 w (hS hw), fun p => (h.2 p).imp fun _ hj w hw => hj w (hS hw)⟩

/-- At most `k` words have columns with a missing letter. -/
lemma columns_range {m n : ℕ} (hn : n ≤ k) (κ : Fin n → List (Fin (k + 1)))
    (hκ : ∀ i, (κ i).length = m) : Columns m (Set.range κ) := by
  classical
  refine ⟨by rintro _ ⟨i, rfl⟩; exact hκ i, fun p => ?_⟩
  have h : (Finset.univ.image fun i => (κ i)[p]?.getD 0).card < (Finset.univ : Finset
      (Fin (k + 1))).card := by
    refine Finset.card_image_le.trans_lt ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  refine ⟨j, ?_⟩
  rintro _ ⟨i, rfl⟩ h1
  exact hj (Finset.mem_image.2 ⟨i, Finset.mem_univ _, by rw [h1]; rfl⟩)

lemma columns_singleton (hk : 1 ≤ k) (w : List (Fin (k + 1))) : Columns w.length {w} := by
  refine (columns_range (m := w.length) (n := 1) hk (fun _ => w) fun _ => rfl).mono ?_
  rintro _ rfl
  exact ⟨0, rfl⟩

lemma Columns.append {m n : ℕ} {S T : Set (List (Fin (k + 1)))} (hS : Columns m S)
    (hT : Columns n T) : Columns (m + n) (Set.image2 (· ++ ·) S T) := by
  constructor
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    simp [hS.1 s hs, hT.1 t ht]
  · intro p
    rcases Nat.lt_or_ge p m with h | h
    · obtain ⟨j, hj⟩ := hS.2 p
      refine ⟨j, ?_⟩
      rintro _ ⟨s, hs, t, ht, rfl⟩
      have := hS.1 s hs
      simp only
      rw [List.getElem?_append_left (by omega)]
      exact hj s hs
    · obtain ⟨j, hj⟩ := hT.2 (p - m)
      refine ⟨j, ?_⟩
      rintro _ ⟨s, hs, t, ht, rfl⟩
      have := hS.1 s hs
      simp only
      rw [List.getElem?_append_right (by omega), this]
      exact hj t ht

lemma Columns.flatten {m : ℕ} {S : Set (List (Fin (k + 1)))} (hS : Columns m S) (f : ℕ) :
    Columns (f * m) {w | ∃ z : List (List (Fin (k + 1))), z.length = f ∧ (∀ v ∈ z, v ∈ S) ∧
      z.flatten = w} := by
  constructor
  · rintro _ ⟨z, rfl, hz, rfl⟩
    exact length_flatten_of_length fun v hv => hS.1 v (hz v hv)
  · intro p
    obtain ⟨j, hj⟩ := hS.2 (p % m)
    refine ⟨j, ?_⟩
    rintro _ ⟨z, rfl, hz, rfl⟩ h
    obtain ⟨h1, -⟩ := List.getElem?_eq_some_iff.1 h
    obtain ⟨v, hv, h2⟩ := getElem?_flatten (fun v hv => hS.1 v (hz v hv)) h1
    exact hj v (hz v hv) (h2 ▸ h)

/-! ### The forbidden pattern -/

/-- The word `w` does not have the letters `0, 1, …, k` at places `p, p + a, …, p + k a`. -/
def NoPattern (k a : ℕ) (w : List (Fin (k + 1))) : Prop :=
  ¬ ∃ p : ℕ, ∀ i : Fin (k + 1), w[p + i * a]? = some i

variable {a : ℕ}

lemma NoPattern.of_append {u w : List (Fin (k + 1))} (h : NoPattern k a (u ++ w)) :
    NoPattern k a w := by
  rintro ⟨p, hp⟩
  refine h ⟨u.length + p, fun i => ?_⟩
  rw [List.getElem?_append_right (by omega), ← hp i]
  congr 1
  omega

/-- A stretch `v` of length at least `k a` separates its two sides. -/
lemma NoPattern.join {u v w : List (Fin (k + 1))} (h : NoPattern k a (u ++ v))
    (h' : NoPattern k a (v ++ w)) (hv : k * a ≤ v.length) : NoPattern k a (u ++ v ++ w) := by
  rintro ⟨p, hp⟩
  rcases Nat.lt_or_ge p u.length with h1 | h1
  · refine h ⟨p, fun i => ?_⟩
    have h2 : (i : ℕ) * a ≤ k * a := Nat.mul_le_mul_right _ (by omega)
    rw [← hp i, List.getElem?_append_left (l₁ := u ++ v) (by rw [List.length_append]; omega)]
  · refine h' ⟨p - u.length, fun i => ?_⟩
    have h2 := hp i
    rw [List.append_assoc, List.getElem?_append_right (by omega)] at h2
    rw [← h2]
    congr 1
    omega

/-- The case of a typed segment: a concatenation of words of length `ℓ ∣ a` in which every place
modulo `ℓ` misses a letter. -/
lemma noPattern_columns {ℓ : ℕ} (hℓ : ℓ ∣ a) {S : Set (List (Fin (k + 1)))} (hS : Columns ℓ S)
    {L : List (List (Fin (k + 1)))} (hL : ∀ v ∈ L, v ∈ S) : NoPattern k a L.flatten := by
  rintro ⟨p, hp⟩
  obtain ⟨j, hj⟩ := hS.2 (p % ℓ)
  obtain ⟨h1, -⟩ := List.getElem?_eq_some_iff.1 (hp j)
  obtain ⟨v, hv, h2⟩ := getElem?_flatten (fun v hv => hS.1 v (hL v hv)) h1
  have h3 : (p + j * a) % ℓ = p % ℓ := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hℓ.mul_left _), Nat.add_zero, Nat.mod_mod]
  rw [hp j, h3] at h2
  exact hj v (hL v hv) h2.symm

/-- The transition between copies of `b` and copies of `c`. -/
lemma noPattern_two (hk : 2 ≤ k) {b c : List (Fin (k + 1))} (hbc : c.length = b.length)
    (hℓ : b.length ∣ a) (D D' : ℕ) : NoPattern k a (rep D b ++ rep D' c) := by
  have h := columns_range (m := b.length) hk ![b, c] fun i => by fin_cases i <;> simp [hbc]
  have h1 := noPattern_columns hℓ h (L := List.replicate D b ++ List.replicate D' c) fun v hv => by
    rcases List.mem_append.1 hv with hv | hv
    · exact ⟨0, by rw [List.eq_of_mem_replicate hv]; rfl⟩
    · exact ⟨1, by rw [List.eq_of_mem_replicate hv]; rfl⟩
  rwa [List.flatten_append] at h1

/-- The case of an insert whose length is a multiple of `ℓ` and at most `a`. -/
lemma noPattern_insert (hk : 2 ≤ k) {ℓ : ℕ} {b s : List (Fin (k + 1))} (hℓ : b.length = ℓ)
    (hb : ℓ ∣ a) (hs : ℓ ∣ s.length) (hsa : s.length ≤ a) (D D' : ℕ) :
    NoPattern k a (rep D b ++ s ++ rep D' b) := by
  rintro ⟨p, hp⟩
  -- the letter outside the insert
  have key : ∀ i : Fin (k + 1), p + i * a < D * ℓ ∨ D * ℓ + s.length ≤ p + i * a →
      b[p % ℓ]? = some i := by
    intro i hi
    have hmod : (p + i * a) % ℓ = p % ℓ := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hb.mul_left _), Nat.add_zero, Nat.mod_mod]
    have h := hp i
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 h
    simp only [List.length_append, length_rep, hℓ] at hlt
    rcases hi with hi | hi
    · rw [List.append_assoc, List.getElem?_append_left (by rw [length_rep, hℓ]; exact hi),
        getElem?_rep hℓ hi, hmod] at h
      exact h
    · rw [List.getElem?_append_right (by simp only [List.length_append, length_rep, hℓ]; omega)]
        at h
      simp only [List.length_append, length_rep, hℓ] at h
      rw [getElem?_rep hℓ (by omega)] at h
      obtain ⟨t, ht⟩ := hs
      have h2 : (p + i * a - (D * ℓ + s.length)) % ℓ = (p + i * a) % ℓ := by
        rw [← Nat.add_mul_mod_self_left (p + i * a - (D * ℓ + s.length)) ℓ (D + t)]
        congr 1
        have : ℓ * (D + t) = D * ℓ + ℓ * t := by ring
        omega
      rwa [h2, hmod] at h
  have contra : ∀ i j : Fin (k + 1), i ≠ j → b[p % ℓ]? = some i → b[p % ℓ]? = some j → False :=
    fun i j hij h1 h2 => hij (Option.some.inj (h1.symm.trans h2))
  let i0 : Fin (k + 1) := ⟨0, by omega⟩
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let i2 : Fin (k + 1) := ⟨2, by omega⟩
  have k0 := key i0
  have k1 := key i1
  have k2 := key i2
  have c01 := contra i0 i1 (by simp [i0, i1])
  have c02 := contra i0 i2 (by simp [i0, i2])
  have c12 := contra i1 i2 (by simp [i1, i2])
  simp only [i0, i1, i2, Nat.zero_mul, Nat.one_mul, Nat.add_zero] at k0 k1 k2
  by_cases h0 : p < D * ℓ ∨ D * ℓ + s.length ≤ p
  · by_cases h1 : p + a < D * ℓ ∨ D * ℓ + s.length ≤ p + a
    · exact c01 (k0 h0) (k1 h1)
    · exact c02 (k0 h0) (k2 (by omega))
  · exact c12 (k1 (by omega)) (k2 (by omega))

/-- The case of a defect: one letter `0` is inserted in a word of period `ℓ`. -/
lemma noPattern_defect (hk : 2 ≤ k) (ha : 0 < a) {ℓ : ℕ} {b g h : List (Fin (k + 1))}
    (hℓ : b.length = ℓ) (hb : ℓ ∣ a) (hgh : b = g ++ h) (D D' : ℕ) :
    NoPattern k a (rep D b ++ (g ++ 0 :: h) ++ rep D' b) := by
  rintro ⟨p, hp⟩
  have hlen : ℓ = g.length + h.length := by rw [← hℓ, hgh, List.length_append]
  -- the letters before and after the defect
  have hrep : ∀ E : ℕ, rep E b ++ b = rep (E + 1) b := fun E => by
    simp [rep, List.replicate_succ']
  have hrep' : ∀ E : ℕ, b ++ rep E b = rep (E + 1) b := fun E => by
    simp [rep, List.replicate_succ]
  have hmod : ∀ i : ℕ, (p + i * a) % ℓ = p % ℓ := fun i => by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hb.mul_left _), Nat.add_zero, Nat.mod_mod]
  have key1 : ∀ i : Fin (k + 1), p + i * a < D * ℓ + g.length → b[p % ℓ]? = some i := by
    intro i hi
    have h1 := hp i
    rw [show rep D b ++ (g ++ 0 :: h) ++ rep D' b = (rep D b ++ g) ++ (0 :: h ++ rep D' b) by simp,
      List.getElem?_append_left (by simpa [hℓ] using hi)] at h1
    have h2 : (rep D b ++ g ++ h)[p + i * a]? = some i := by
      rw [List.getElem?_append_left (by simpa [hℓ] using hi), h1]
    have h3 : D * ℓ + ℓ = (D + 1) * ℓ := by ring
    rw [List.append_assoc, ← hgh, hrep, getElem?_rep hℓ (by omega), hmod] at h2
    exact h2
  have key2 : ∀ i : Fin (k + 1), D * ℓ + g.length < p + i * a →
      b[(p + ℓ * (D + 1) + ℓ - 1) % ℓ]? = some i := by
    intro i hi
    have h1 := hp i
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 h1
    simp only [List.length_append, length_rep, List.length_cons, hℓ] at hlt
    rw [show rep D b ++ (g ++ 0 :: h) ++ rep D' b =
        (rep D b ++ g ++ [0]) ++ (h ++ rep D' b) by simp,
      List.getElem?_append_right (by simp [hℓ]; omega)] at h1
    have h2 : (g ++ (h ++ rep D' b))[p + i * a - 1 - D * ℓ]? = some i := by
      rw [List.getElem?_append_right (by omega), ← h1]
      congr 1
      simp only [List.length_append, length_rep, List.length_singleton, hℓ]
      omega
    have h3 : D' * ℓ + ℓ = (D' + 1) * ℓ := by ring
    rw [← List.append_assoc, ← hgh, hrep', getElem?_rep hℓ (by omega)] at h2
    rw [← h2]
    congr 1
    obtain ⟨t, ht⟩ : ℓ ∣ i * a := hb.mul_left _
    rcases Nat.eq_zero_or_pos ℓ with h0 | h0
    · rw [h0] at ht hlt
      omega
    have h4 : p + ℓ * (D + 1) + ℓ - 1 + ℓ * t = (p + i * a - 1 - D * ℓ) + ℓ * (2 * D + 2) := by
      have : ℓ * (D + 1) = D * ℓ + ℓ := by ring
      have : ℓ * (2 * D + 2) = D * ℓ + D * ℓ + ℓ + ℓ := by ring
      omega
    rw [← Nat.add_mul_mod_self_left (p + ℓ * (D + 1) + ℓ - 1) ℓ t, h4, Nat.add_mul_mod_self_left]
  have key3 : ∀ i : Fin (k + 1), p + i * a = D * ℓ + g.length → i = 0 := by
    intro i hi
    have h1 := hp i
    rw [show rep D b ++ (g ++ 0 :: h) ++ rep D' b =
        (rep D b ++ g) ++ (0 :: (h ++ rep D' b)) by simp,
      List.getElem?_append_right (by simp [hℓ]; omega)] at h1
    simp only [List.length_append, length_rep, hℓ, hi, Nat.sub_self, List.getElem?_cons_zero] at h1
    exact (Option.some.inj h1).symm
  have contra : ∀ (o : Option (Fin (k + 1))) (i j : Fin (k + 1)), i ≠ j → o = some i →
      o = some j → False := fun o i j hij h1 h2 => hij (Option.some.inj (h1.symm.trans h2))
  let i0 : Fin (k + 1) := ⟨0, by omega⟩
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let i2 : Fin (k + 1) := ⟨2, by omega⟩
  have n1 : p + 1 * a ≠ D * ℓ + g.length := fun h => by simpa [i1, Fin.ext_iff] using key3 i1 h
  have n2 : p + 2 * a ≠ D * ℓ + g.length := fun h => by simpa [i2, Fin.ext_iff] using key3 i2 h
  rcases Nat.lt_or_gt_of_ne n1 with h1 | h1
  · exact contra _ i0 i1 (by simp [i0, i1]) (key1 i0 (by simp only [i0]; omega)) (key1 i1 h1)
  · exact contra _ i1 i2 (by simp [i1, i2]) (key2 i1 h1) (key2 i2 (by simp only [i2]; omega))

/-- Words that begin and end with a separator can be concatenated. -/
lemma noPattern_flatten {B : List (Fin (k + 1))} (hB : k * a ≤ B.length)
    (hBB : NoPattern k a (B ++ B)) {L : List (List (Fin (k + 1)))}
    (hL : ∀ v ∈ L, NoPattern k a v ∧ B <+: v ∧ B <:+ v) : NoPattern k a L.flatten := by
  suffices h : NoPattern k a (B ++ L.flatten) from h.of_append
  induction L with
  | nil => simpa using hBB.of_append
  | cons v L ih =>
    obtain ⟨h1, ⟨s, hs⟩, ⟨t, ht⟩⟩ := hL v (by simp)
    have h2 : NoPattern k a (B ++ v) := by
      rw [← hs, ← List.append_assoc]
      exact hBB.join (hs ▸ h1) hB
    have h3 := NoPattern.join (u := B ++ t) (v := B) (w := L.flatten)
      (by rw [List.append_assoc, ht]; exact h2) (ih fun w hw => hL w (by simp [hw])) hB
    rw [List.flatten_cons, ← ht]
    simpa using h3

end UpeHigherMixing
