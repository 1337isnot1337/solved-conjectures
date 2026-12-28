import Conjectures.FullStarMatching.Rays

/-!
# Templates and the list of quadratic polynomials

Blow-ups of finite triple systems, their sizes (formula (2)), and a computable finite set of
rational quadratic polynomials with progressions of admissible arguments.
-/

namespace FullStarMatching

open Finset

/-! ### Definitions -/

/-- The vertex of the template represented by a vertex of the blow-up. -/
def proj {s l : ℕ} (x : Fin l → ℕ) : Fin s ⊕ (Σ i, Fin (x i)) → Fin s ⊕ Fin l :=
  Sum.map id Sigma.fst

/-- Replace each noncenter `i` of `T` by `x i` twins. -/
def blowUp {s l : ℕ} (T : Finset (Finset (Fin s ⊕ Fin l))) (x : Fin l → ℕ) :
    Finset (Finset (Fin s ⊕ Σ i, Fin (x i))) :=
  univ.filter fun e => e.card = 3 ∧ e.image (proj x) ∈ T

/-- The number of triples of centers in `T`. -/
def coeffC {s l : ℕ} (T : Finset (Finset (Fin s ⊕ Fin l))) : ℕ :=
  (univ.filter fun e : Finset (Fin s) => e.card = 3 ∧ e.image Sum.inl ∈ T).card

/-- The number of triples of `T` with the single noncenter `i`. -/
def coeffD {s l : ℕ} (T : Finset (Finset (Fin s ⊕ Fin l))) (i : Fin l) : ℕ :=
  (univ.filter fun e : Finset (Fin s) => e.card = 2 ∧ insert (Sum.inr i) (e.image Sum.inl) ∈ T).card

/-- The number of centers completing the noncenters `i` and `j` to a triple of `T`. -/
def coeffM {s l : ℕ} (T : Finset (Finset (Fin s ⊕ Fin l))) (i j : Fin l) : ℕ :=
  (univ.filter fun a : Fin s => ({Sum.inl a, Sum.inr i, Sum.inr j} : Finset _) ∈ T).card

/-- The polynomial `a m ^ 2 + b m + c` at the arguments `lo + t * step`; a step `0` stands for the
single argument `lo`. -/
structure Entry where
  /-- The first argument. -/
  lo : ℕ
  /-- The difference of consecutive arguments. -/
  step : ℕ
  /-- The quadratic coefficient. -/
  a : ℚ
  /-- The linear coefficient. -/
  b : ℚ
  /-- The constant coefficient. -/
  c : ℚ
  deriving DecidableEq

/-- The entry applies at `m`. -/
def Entry.Applies (e : Entry) (m : ℕ) : Prop := ∃ t, m = e.lo + t * e.step

/-- The value of the polynomial at `m`. -/
def Entry.value (e : Entry) (m : ℕ) : ℚ := e.a * m ^ 2 + e.b * m + e.c

/-- The quadratic polynomial in `m = m₀ + t * n` with the values `v₀`, `v₁`, `v₂` at
`t = 0, 1, 2`. -/
def interpolate (m₀ n : ℕ) (v₀ v₁ v₂ : ℚ) : Entry where
  lo := m₀
  step := n
  a := (v₂ - 2 * v₁ + v₀) / 2 / n ^ 2
  b := (4 * v₁ - v₂ - 3 * v₀) / 2 / n - 2 * ((v₂ - 2 * v₁ + v₀) / 2) * m₀ / n ^ 2
  c := v₀ - (4 * v₁ - v₂ - 3 * v₀) / 2 * m₀ / n + (v₂ - 2 * v₁ + v₀) / 2 * m₀ ^ 2 / n ^ 2

/-- The sizes of the blow-ups of `T` with multiplicities `x + t y`, where `x` has sum `m₀` and `y`
has sum `n`, as a polynomial in the number `m₀ + t n` of noncenters. -/
def rayEntry {s l : ℕ} (T : Finset (Finset (Fin s ⊕ Fin l))) (m₀ n : ℕ) (x y : Fin l → ℕ) : Entry :=
  interpolate m₀ n (blowUp T x).card (blowUp T fun i => x i + y i).card
    (blowUp T fun i => x i + 2 * y i).card

/-- Vectors of `l` natural numbers with sum `n`. -/
def vectors (l n : ℕ) : Finset (Fin l → ℕ) :=
  (Fintype.piFinset fun _ => range (n + 1)).filter fun x => ∑ i, x i = n

/-- The entries for the templates with `l` noncenters. -/
def rayEntries (s q l : ℕ) : Finset Entry :=
  (univ.filter (Covered s q l)).biUnion fun T =>
    (range (threshold s q + 1)).biUnion fun m₀ => (Icc 1 (denBound s q)).biUnion fun g =>
      (vectors l m₀).biUnion fun x => (vectors l (q * g)).image fun y => rayEntry T m₀ (q * g) x y

/-- The list: single arguments up to the threshold, found by direct enumeration, and all affine
families of blow-ups of templates with at most `36 s ^ 5 q ^ 4` noncenters. -/
def entries (s q : ℕ) : Finset Entry :=
  ((range (threshold s q + 1)).image fun m => ⟨m, 0, 0, 0, E s q m⟩) ∪
    (range (36 * s ^ 5 * q ^ 4 + 1)).biUnion (rayEntries s q)

/-! ### Blow-ups as systems -/

section Bridge
open scoped Classical

variable {s l q : ℕ}

theorem link_blow (S : Sys (Fin s) (Fin l)) (x : Fin l → ℕ) (u v w : Fin s ⊕ Σ i, Fin (x i)) :
    ((S.blow x).link u).Adj v w ↔ (S.link (proj x u)).Adj (proj x v) (proj x w) := by
  rcases u with u | u <;> rcases v with v | v <;> rcases w with w | w <;> exact Iff.rfl

theorem mem_toH_iff {A B : Type*} [Fintype A] [Fintype B] (S : Sys A B) (e : Finset (A ⊕ B)) :
    e ∈ S.toH ↔ ∃ u v w, e = {u, v, w} ∧ (S.link u).Adj v w := by
  rw [Sys.toH, mem_filter]; exact and_iff_right (mem_univ _)

theorem blowUp_eq {T : Finset (Finset (Fin s ⊕ Fin l))} {S : Sys (Fin s) (Fin l)}
    (h : ∀ u v w, ({u, v, w} : Finset _) ∈ T ↔ (S.link u).Adj v w)
    (x : Fin l → ℕ) : blowUp T x = (S.blow x).toH := by
  have key : ∀ u v w, ({u, v, w} : Finset _).image (proj x) ∈ T ↔ ((S.blow x).link u).Adj v w := by
    intro u v w
    rw [link_blow, ← h, image_insert, image_insert, image_singleton]
  ext e
  constructor
  · intro he
    obtain ⟨h1, h2⟩ := (mem_filter.1 he).2
    obtain ⟨u, v, w, -, -, -, rfl⟩ := card_eq_three.1 h1
    exact (mem_toH_iff _ _).2 ⟨u, v, w, by ext z; simp, (key u v w).1 h2⟩
  · intro he
    have h3 := (S.blow x).toH_triple e he
    obtain ⟨u, v, w, h1, h2⟩ := (mem_toH_iff _ _).1 he
    refine mem_filter.2 ⟨mem_univ _, h3, ?_⟩
    have h4 : e = ({u, v, w} : Finset _) := by rw [h1]; ext z; simp
    rw [h4]; exact (key u v w).2 h2

theorem exists_sys_of_covered {T : Finset (Finset (Fin s ⊕ Fin l))} (hq : 1 ≤ q)
    (hT : Covered s q l T) : ∃ S : Sys (Fin s) (Fin l), S.Free q ∧
      ∀ u v w, ({u, v, w} : Finset _) ∈ T ↔ (S.link u).Adj v w := by
  obtain ⟨h1, h2, h3⟩ := hT
  have h : ∀ u v w, ({u, v, w} : Finset _) ∈ T ↔ ((Sys.ofH T).link u).Adj v w := by
    intro u v w
    have := Sys.mem_ofH (A := Fin s) (B := Fin l) (H := T) h1 h3 u v w
    rw [← this]; congr!
  exact ⟨Sys.ofH T, ((Sys.ofH T).free_iff_link q).2 ((Sys.avoids_iff _ h h1 hq).1 h2), h⟩

theorem covered_toH {S : Sys (Fin s) (Fin l)} (hq : 1 ≤ q) (hS : S.Free q) :
    ∃ T, Covered s q l T ∧ ∀ u v w, ({u, v, w} : Finset _) ∈ T ↔ (S.link u).Adj v w := by
  have h : ∀ u v w, ({u, v, w} : Finset _) ∈ S.toH ↔ (S.link u).Adj v w := by
    intro u v w
    rw [← S.mem_toH]; congr!
  exact ⟨S.toH, ⟨S.toH_triple, (Sys.avoids_iff _ h S.toH_triple hq).2 ((S.free_iff_link q).1 hS),
    S.toH_covered⟩, h⟩

theorem card_blowUp {T : Finset (Finset (Fin s ⊕ Fin l))} {S : Sys (Fin s) (Fin l)}
    (h : ∀ u v w, ({u, v, w} : Finset _) ∈ T ↔ (S.link u).Adj v w)
    (x : Fin l → ℕ) : (blowUp T x).card = (S.blow x).val := by
  rw [blowUp_eq h, Sys.card_toH]

/-- Formula (2): the number of triples of a blow-up. -/
theorem card_blowUp_eq (hq : 1 ≤ q) {T : Finset (Finset (Fin s ⊕ Fin l))} (hT : Covered s q l T)
    (x : Fin l → ℕ) : ((blowUp T x).card : ℚ) =
      coeffC T + ∑ i, (coeffD T i : ℚ) * x i + (∑ i, ∑ j, (x i : ℚ) * coeffM T i j * x j) / 2 := by
  obtain ⟨S, -, h⟩ := exists_sys_of_covered hq hT
  rw [card_blowUp h]
  have hC : coeffC T = S.C.card := by
    rw [coeffC]; congr 1
    ext e
    rw [mem_filter]
    constructor
    · rintro ⟨-, h1, h2⟩
      obtain ⟨a, c, d, -, -, -, rfl⟩ := card_eq_three.1 h1
      rw [image_insert, image_insert, image_singleton, h] at h2
      exact (S.linkA_inl a c d).1 h2
    · intro he
      obtain ⟨a, c, d, -, -, -, rfl⟩ := card_eq_three.1 (S.hC e he)
      refine ⟨mem_univ _, S.hC _ he, ?_⟩
      rw [image_insert, image_insert, image_singleton, h]
      exact (S.linkA_inl a c d).2 he
  have hD : ∀ i, coeffD T i = ne (S.D i) := by
    intro i
    rw [coeffD, ne]; symm
    refine card_bij (fun e _ => e.toFinset) (fun e he => ?_) (fun e _ e' _ => ?_) fun e he => ?_
    · induction e with
      | h a c =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
        · rw [Sym2.toFinset_mk_eq]; exact card_pair he.ne
        · rw [Sym2.toFinset_mk_eq, image_insert, image_singleton, h]; exact he
    · intro h1
      ext z; rw [← Sym2.mem_toFinset, h1, Sym2.mem_toFinset]
    · obtain ⟨h1, h2⟩ := (mem_filter.1 he).2
      obtain ⟨a, c, hac, rfl⟩ := card_eq_two.1 h1
      rw [image_insert, image_singleton, h] at h2
      exact ⟨s(a, c), by rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact h2,
        Sym2.toFinset_mk_eq⟩
  have hM : ∀ i j, (coeffM T i j : ℚ) = ∑ a, if (S.G a).Adj i j then 1 else 0 := by
    intro i j
    rw [coeffM, card_filter]; push_cast
    refine sum_congr rfl fun a _ => ?_
    have : ({Sum.inl a, Sum.inr i, Sum.inr j} : Finset _) ∈ T ↔ (S.G a).Adj i j := h _ _ _
    simp only [this]
  have h1 : (∑ a, ne ((S.blow x).G a) : ℚ) = (∑ i, ∑ j, (x i : ℚ) * coeffM T i j * x j) / 2 := by
    rw [eq_div_iff two_ne_zero, sum_mul]
    have : ∀ a, (ne ((S.blow x).G a) : ℚ) * 2 =
        ∑ i, ∑ j, (x i : ℚ) * x j * if (S.G a).Adj i j then 1 else 0 := by
      intro a; rw [mul_comm]; exact_mod_cast two_mul_ne_blow (S.G a) x
    rw [sum_congr rfl fun a _ => this a, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [hM, ← mul_sum]; ring
  have h2 : (∑ y, ne ((S.blow x).D y) : ℚ) = ∑ i, (coeffD T i : ℚ) * x i := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    have : ∀ k : Fin (x i), (S.blow x).D ⟨i, k⟩ = S.D i := fun _ => rfl
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hD]; ring
  rw [Sys.val]; push_cast
  rw [h1, h2, hC]
  have : (S.blow x).C = S.C := rfl
  rw [this]; ring

/-- Blow-ups of templates satisfy the restrictions. -/
theorem blowUp_admissible (hq : 1 ≤ q) {T : Finset (Finset (Fin s ⊕ Fin l))}
    (hT : Covered s q l T) (x : Fin l → ℕ) : Admissible s q (blowUp T x) := by
  obtain ⟨S, hS, h⟩ := exists_sys_of_covered hq hT
  have h1 := (S.blow x).toH_triple
  have h2 := ((S.blow x).toH_avoids hq).2 (Sys.free_blow hq hS x)
  have h3 := (S.blow x).toH_matching
  rw [Fintype.card_fin] at h3
  rw [blowUp_eq h]
  refine ⟨h1, ?_, ?_⟩
  · intro v L hv hL hsub
    refine h2 v L hv hL ?_
    convert hsub
  · intro M hM hd
    exact h3 M hM hd

/-! ### The list -/

/-- The sizes along an affine family are the values of the interpolated entry. -/
theorem rayEntry_value (hq : 1 ≤ q) {T : Finset (Finset (Fin s ⊕ Fin l))} (hT : Covered s q l T)
    {m₀ n : ℕ} (hn : 1 ≤ n) (x y : Fin l → ℕ) (t : ℕ) :
    (rayEntry T m₀ n x y).value (m₀ + t * n) = (blowUp T fun i => x i + t * y i).card := by
  obtain ⟨α, β, h⟩ : ∃ α β : ℚ, ∀ t : ℕ, ((blowUp T fun i => x i + t * y i).card : ℚ) =
      α * t ^ 2 + β * t + (blowUp T x).card := by
    refine ⟨(∑ i, ∑ j, (y i : ℚ) * coeffM T i j * y j) / 2, ∑ i, (coeffD T i : ℚ) * y i +
      (∑ i, ∑ j, ((x i : ℚ) * coeffM T i j * y j + (y i : ℚ) * coeffM T i j * x j)) / 2,
      fun t => ?_⟩
    rw [card_blowUp_eq hq hT, card_blowUp_eq hq hT]
    have e1 : ∑ i, (coeffD T i : ℚ) * ((x i + t * y i : ℕ) : ℚ) =
        ∑ i, (coeffD T i : ℚ) * x i + (∑ i, (coeffD T i : ℚ) * y i) * t := by
      rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by push_cast; ring
    have e2 : ∑ i, ∑ j, ((x i + t * y i : ℕ) : ℚ) * coeffM T i j * ((x j + t * y j : ℕ) : ℚ) =
        ∑ i, ∑ j, (x i : ℚ) * coeffM T i j * x j +
        (∑ i, ∑ j, ((x i : ℚ) * coeffM T i j * y j + (y i : ℚ) * coeffM T i j * x j)) * t +
        (∑ i, ∑ j, (y i : ℚ) * coeffM T i j * y j) * t ^ 2 := by
      simp only [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by push_cast; ring
    rw [e1, e2]; ring
  have h2 := h 2
  have h1 : ((blowUp T fun i => x i + y i).card : ℚ) = α * 1 ^ 2 + β * 1 + (blowUp T x).card := by
    have e1 : (fun i => x i + y i) = fun i => x i + 1 * y i := by funext i; rw [one_mul]
    have e2 : (blowUp T fun i => x i + y i).card = (blowUp T fun i => x i + 1 * y i).card :=
      congrArg (fun z => (blowUp T z).card) e1
    rw [e2, h 1]; push_cast; rfl
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  rw [h t, rayEntry, interpolate, Entry.value, h1, h2]
  push_cast; field_simp; ring

theorem mem_vectors {n : ℕ} {x : Fin l → ℕ} : x ∈ vectors l n ↔ ∑ i, x i = n := by
  rw [vectors, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have := single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [mem_range]; omega

theorem mem_entries {e : Entry} : e ∈ entries s q ↔
    (∃ m ≤ threshold s q, e = ⟨m, 0, 0, 0, E s q m⟩) ∨
    ∃ l ≤ 36 * s ^ 5 * q ^ 4, ∃ T, Covered s q l T ∧ ∃ m₀ ≤ threshold s q, ∃ g, 1 ≤ g ∧
      g ≤ denBound s q ∧ ∃ x y : Fin l → ℕ, ∑ i, x i = m₀ ∧ ∑ i, y i = q * g ∧
        e = rayEntry T m₀ (q * g) x y := by
  rw [entries]
  simp only [rayEntries, mem_union, mem_image, mem_biUnion, mem_range, mem_filter,
    mem_univ, true_and, mem_Icc, mem_vectors, Nat.lt_succ_iff]
  refine or_congr ⟨fun ⟨m, h, he⟩ => ⟨m, h, he.symm⟩, fun ⟨m, h, he⟩ => ⟨m, h, he.symm⟩⟩ ?_
  constructor
  · rintro ⟨l, h1, T, h2, m₀, h3, g, ⟨h4, h5⟩, x, h6, y, h7, h8⟩
    exact ⟨l, h1, T, h2, m₀, h3, g, h4, h5, x, y, h6, h7, h8.symm⟩
  · rintro ⟨l, h1, T, h2, m₀, h3, g, h4, h5, x, y, h6, h7, h8⟩
    exact ⟨l, h1, T, h2, m₀, h3, g, ⟨h4, h5⟩, x, h6, y, h7, h8.symm⟩

/-- Every entry is attained by a construction wherever it applies. -/
theorem entries_attained (hq : 1 ≤ q) {e : Entry} (he : e ∈ entries s q) {m : ℕ}
    (hm : e.Applies m) : ∃ H : Finset (Finset (Fin (m + s))), Admissible s q H ∧
      (H.card : ℚ) = e.value m := by
  obtain ⟨t, ht⟩ := hm
  rcases mem_entries.1 he with ⟨m', -, rfl⟩ | ⟨l, -, T, hT, m₀, -, g, hg, -, x, y, hx, hy, rfl⟩
  · have : m = m' := by simpa using ht
    subst this
    obtain ⟨H, h1, h2⟩ := exists_card_eq_E s q m hq
    exact ⟨H, h1, by simp [Entry.value, h2]⟩
  · have ht' : m = m₀ + t * (q * g) := ht
    subst ht'
    rw [rayEntry_value hq hT (Nat.mul_pos hq hg)]
    have h1 := blowUp_admissible hq hT fun i => x i + t * y i
    let φ : (Fin s ⊕ Σ i, Fin (x i + t * y i)) ≃ Fin (m₀ + t * (q * g) + s) :=
      Fintype.equivFinOfCardEq (by
        simp [sum_add_distrib, ← mul_sum, hx, hy, add_comm])
    obtain ⟨H, h2, h3⟩ := h1.transport φ
    exact ⟨H, h2, by rw [h3]⟩

/-- Some applicable entry has the extremal value. -/
theorem exists_entry (hs : 1 ≤ s) (hq : 2 ≤ q) (m : ℕ) :
    ∃ e ∈ entries s q, e.Applies m ∧ e.value m = E s q m := by
  by_cases hm : m ≤ threshold s q
  · exact ⟨_, mem_entries.2 (Or.inl ⟨m, hm, rfl⟩), ⟨0, by simp⟩, by simp [Entry.value]⟩
  obtain ⟨m₀, g, t, h1, h2, h3, h4, l, S, x, y, h5, h6, h7, h8, h9⟩ := exists_ray hs hq (not_le.1 hm)
  obtain ⟨T, hT, h⟩ := covered_toH (by omega : 1 ≤ q) h6
  refine ⟨_, mem_entries.2 (Or.inr ⟨l, h5, T, hT, m₀, h1, g, h2, h3, x, y, h7, h8, rfl⟩),
    ⟨t, h4⟩, ?_⟩
  have h10 := rayEntry_value (by omega : 1 ≤ q) hT (Nat.mul_pos (show 0 < q by omega) h2) (m₀ := m₀) x y t
  rw [← h4] at h10
  rw [h10, card_blowUp h]
  have h11 := h9 t
  rw [← h4, rest] at h11
  have h12 : ((S.blow fun i => x i + t * y i).val : ℝ) = E s q m := by rw [h11]; ring
  exact_mod_cast h12

end Bridge

end FullStarMatching
