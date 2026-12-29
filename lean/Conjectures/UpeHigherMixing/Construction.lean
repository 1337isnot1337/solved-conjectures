import Conjectures.UpeHigherMixing.Blocks
import Conjectures.UpeHigherMixing.Columns
import Mathlib.Data.List.FinRange
import Mathlib.Data.Set.Finite.List
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The construction

Section 3 of the written proof. A `Level k` is one level of the construction with properties (P) and
(Q). `exists_next` constructs the next level and records in `IsNext` what the later sections use:
the block structure, the forbidden pattern (Proposition 3), the size of the set of types, the
estimate (1), and the free choice of the parts `y` and `z₁, …, z_f`.
-/

namespace UpeHigherMixing

variable {k : ℕ}

/-- One level of the construction. For a type `τ` and `ε ∈ {0, 1}` the words in `B ε τ` have length
`ℓ + ε`. The field `columns` is property (P), and `defect` is property (Q). -/
structure Level (k : ℕ) where
  /-- The length of the words with `ε = 0`. -/
  ℓ : ℕ
  two_le : 2 ≤ ℓ
  /-- The set of types. -/
  Θ : Type
  finite_types : Finite Θ
  nonempty_types : Nonempty Θ
  /-- The words of a given type. -/
  B : Bool → Θ → Set (List (Fin (k + 1)))
  nonempty : ∀ ε τ, (B ε τ).Nonempty
  columns : ∀ ε τ, Columns (ℓ + ε.toNat) (B ε τ)
  /-- The word `b`. -/
  b : List (Fin (k + 1))
  /-- The word `b'`. -/
  b' : List (Fin (k + 1))
  b_mem : ∃ τ, b ∈ B false τ
  b'_mem : ∃ τ, b' ∈ B true τ
  defect : ∃ g h, b = g ++ h ∧ b' = g ++ 0 :: h

namespace Level

attribute [instance] Level.finite_types Level.nonempty_types

variable (M : Level k)

/-- All words of a level. -/
def words : Set (List (Fin (k + 1))) := {w | ∃ ε τ, w ∈ M.B ε τ}

lemma length_false {τ : M.Θ} {w : List (Fin (k + 1))} (h : w ∈ M.B false τ) : w.length = M.ℓ :=
  (M.columns false τ).1 w h

lemma length_true {τ : M.Θ} {w : List (Fin (k + 1))} (h : w ∈ M.B true τ) :
    w.length = M.ℓ + 1 := (M.columns true τ).1 w h

lemma length_b : M.b.length = M.ℓ := M.b_mem.elim fun _ h => M.length_false h

lemma length_b' : M.b'.length = M.ℓ + 1 := M.b'_mem.elim fun _ h => M.length_true h

lemma b_mem_words : M.b ∈ M.words := M.b_mem.elim fun τ h => ⟨false, τ, h⟩

lemma b'_mem_words : M.b' ∈ M.words := M.b'_mem.elim fun τ h => ⟨true, τ, h⟩

lemma length_bounds {w : List (Fin (k + 1))} (h : w ∈ M.words) :
    M.ℓ ≤ w.length ∧ w.length ≤ M.ℓ + 1 := by
  obtain ⟨ε, τ, h⟩ := h
  rw [(M.columns ε τ).1 w h]
  cases ε <;> simp

lemma finite_words : M.words.Finite :=
  (List.finite_length_le (Fin (k + 1)) (M.ℓ + 1)).subset fun _ h => (M.length_bounds h).2

lemma isConcat_rep (D : ℕ) {w : List (Fin (k + 1))} (h : w ∈ M.words) :
    IsConcat M.words (rep D w) :=
  ⟨List.replicate D w, fun v hv => by rwa [List.eq_of_mem_replicate hv], rfl⟩

/-- Every integer `m ≥ ℓ ^ 2` is the length of a concatenation of words. -/
lemma exists_concat_length {m : ℕ} (hm : M.ℓ ^ 2 ≤ m) : ∃ w, IsConcat M.words w ∧ w.length = m := by
  have h2 := M.two_le
  have hr : m % M.ℓ < M.ℓ := Nat.mod_lt _ (by omega)
  have hs : M.ℓ ≤ m / M.ℓ := (Nat.le_div_iff_mul_le (by omega)).2 (by rwa [← sq])
  refine ⟨rep (m / M.ℓ - m % M.ℓ) M.b ++ rep (m % M.ℓ) M.b',
    (M.isConcat_rep _ M.b_mem_words).append (M.isConcat_rep _ M.b'_mem_words), ?_⟩
  rw [List.length_append, length_rep, length_rep, length_b, length_b', Nat.sub_mul, Nat.mul_add,
    Nat.mul_one]
  have h3 := Nat.div_add_mod' m M.ℓ
  have h4 : m % M.ℓ * M.ℓ ≤ m / M.ℓ * M.ℓ := Nat.mul_le_mul_right _ (by omega)
  omega

/-- The word `u`: a concatenation of words in which every word of the level appears and whose length
is a multiple of `ℓ`. -/
lemma exists_u : ∃ L : List (List (Fin (k + 1))), (∀ v ∈ L, v ∈ M.words) ∧ (∀ v ∈ M.words, v ∈ L) ∧
    M.ℓ ∣ L.flatten.length := by
  classical
  have h2 := M.two_le
  let L₀ := M.finite_words.toFinset.toList
  have hL₀ : ∀ v, v ∈ L₀ ↔ v ∈ M.words := by simp [L₀]
  have hr : L₀.flatten.length % M.ℓ < M.ℓ := Nat.mod_lt _ (by omega)
  refine ⟨L₀ ++ List.replicate (M.ℓ - L₀.flatten.length % M.ℓ) M.b', fun v hv => ?_, fun v hv => ?_,
    ?_⟩
  · rcases List.mem_append.1 hv with hv | hv
    · exact (hL₀ v).1 hv
    · rw [List.eq_of_mem_replicate hv]; exact M.b'_mem_words
  · exact List.mem_append_left _ ((hL₀ v).2 hv)
  · rw [List.flatten_append, List.length_append]
    change M.ℓ ∣ _ + (rep _ _).length
    rw [length_rep, length_b']
    refine ⟨L₀.flatten.length / M.ℓ + (M.ℓ - L₀.flatten.length % M.ℓ) + 1, ?_⟩
    have h3 := Nat.div_add_mod L₀.flatten.length M.ℓ
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm _ M.ℓ, Nat.mul_one, Nat.mul_one]
    omega

/-- The set `𝒞` of all concatenations of words that have length `4 ℓ ^ 2`. -/
def C : Set (List (Fin (k + 1))) := {w | IsConcat M.words w ∧ w.length = 4 * M.ℓ ^ 2}

lemma finite_C : M.C.Finite :=
  (List.finite_length_eq (Fin (k + 1)) (4 * M.ℓ ^ 2)).subset fun _ h => h.2

instance : Finite M.C := M.finite_C

instance : Nonempty M.C :=
  (M.exists_concat_length (m := 4 * M.ℓ ^ 2) (by omega)).elim fun w h => ⟨⟨w, h⟩⟩

lemma card_C_le : Nat.card M.C ≤ (k + 1) ^ (4 * M.ℓ ^ 2) := by
  have h := Nat.card_le_card_of_injective
    (fun (w : M.C) (i : Fin (4 * M.ℓ ^ 2)) => w.1.get (i.cast w.2.2.symm)) (fun v w hvw => by
      refine Subtype.ext (List.ext_getElem (v.2.2.trans w.2.2.symm) fun i h1 h2 => ?_)
      exact congrFun hvw ⟨i, by rw [← v.2.2]; exact h1⟩)
  simpa using h

end Level

/-- The words of the next level: `b^D e b^D u b^D y b^D c^D z₁ ⋯ z_f c^D b^D`. -/
def assemble (D : ℕ) (b e u y c : List (Fin (k + 1))) (z : List (List (Fin (k + 1)))) :
    List (Fin (k + 1)) :=
  rep D b ++ e ++ rep D b ++ u ++ rep D b ++ y ++ rep D b ++ rep D c ++ z.flatten ++ rep D c ++
    rep D b

/-- What the later sections use about two consecutive levels `M`, `M'` with waiting time `a`. The
number `m` is the exponent in the estimate (1), and `f` is the number of parts `z`. -/
structure IsNext (M M' : Level k) (m a : ℕ) : Prop where
  blocks : ∀ w ∈ M'.words, ∃ L : List (List (Fin (k + 1))), 3 ≤ L.length ∧ (∀ v ∈ L, v ∈ M.words) ∧
    (∀ v ∈ M.words, v ∈ L) ∧ L.flatten = w
  noPattern : ∀ L : List (List (Fin (k + 1))), (∀ v ∈ L, v ∈ M'.words) → NoPattern k a L.flatten
  card_types : Nat.card M'.Θ ≤ Nat.card M.Θ * (k + 1) ^ (k * (4 * M.ℓ ^ 2))
  size : 2 ^ m * (4 * M.ℓ ^ 2) ≤ M'.ℓ
  free : ∃ f : ℕ, 2 ^ m * M'.ℓ ≤ 2 ^ m * (f * M.ℓ) + M'.ℓ ∧
    ∀ (τ : M.Θ) (κ : Fin k → List (Fin (k + 1))), (∀ i, κ i ∈ M.C) → ∃ τ' : M'.Θ,
      (∃ g, ∀ i, ∃ w ∈ M'.B false τ', κ i <+: w.drop g) ∧
      ∃ s, s + f * M.ℓ ≤ M'.ℓ ∧ ∀ z : Fin f → List (Fin (k + 1)), (∀ i, z i ∈ M.B false τ) →
        ∃ w ∈ M'.B false τ', ∀ i : Fin f, z i <+: w.drop (s + i * M.ℓ)

lemma length_assemble (D : ℕ) (b e u y c : List (Fin (k + 1))) (z : List (List (Fin (k + 1)))) :
    (assemble D b e u y c z).length = 5 * (D * b.length) + 2 * (D * c.length) + e.length +
      u.length + y.length + z.flatten.length := by
  simp only [assemble, List.length_append, length_rep]
  ring

lemma columns_assemble (hk : 1 ≤ k) (D f : ℕ) {m n : ℕ} (b e u c : List (Fin (k + 1)))
    {κ : Fin k → List (Fin (k + 1))} (hκ : ∀ i, (κ i).length = m)
    {S : Set (List (Fin (k + 1)))} (hS : Columns n S) :
    Columns (5 * (D * b.length) + 2 * (D * c.length) + e.length + u.length + m + f * n)
      {w | ∃ i, ∃ z : List (List (Fin (k + 1))), z.length = f ∧ (∀ v ∈ z, v ∈ S) ∧
        assemble D b e u (κ i) c z = w} := by
  have h1 := columns_singleton hk (rep D b ++ e ++ rep D b ++ u ++ rep D b)
  have h2 := columns_range le_rfl κ hκ
  have h3 := columns_singleton hk (rep D b ++ rep D c)
  have h4 := hS.flatten f
  have h5 := columns_singleton hk (rep D c ++ rep D b)
  have h := (((h1.append h2).append h3).append h4).append h5
  have h6 := h.mono (S := {w | ∃ i, ∃ z : List (List (Fin (k + 1))), z.length = f ∧
      (∀ v ∈ z, v ∈ S) ∧ assemble D b e u (κ i) c z = w}) (by
    rintro _ ⟨i, z, hz, hzS, rfl⟩
    exact ⟨_, ⟨_, ⟨_, ⟨_, rfl, _, ⟨i, rfl⟩, rfl⟩, _, rfl, rfl⟩, _, ⟨z, hz, hzS, rfl⟩, rfl⟩, _, rfl,
      by simp [assemble]⟩)
  convert h6 using 1
  simp only [List.length_append, length_rep]
  ring

/-- Proposition 3 for a single word of the next level. -/
lemma noPattern_assemble (hk : 2 ≤ k) {a ℓ D : ℕ} (ha : 0 < a) (hD : D * ℓ = k * a) (hℓ : ℓ ∣ a)
    {b e u y c : List (Fin (k + 1))} (hb : b.length = ℓ)
    (he : e = b ∨ ∃ g h, b = g ++ h ∧ e = g ++ 0 :: h)
    (hu : ℓ ∣ u.length) (hua : u.length ≤ a) (hy : ℓ ∣ y.length) (hya : y.length ≤ a)
    {S : Set (List (Fin (k + 1)))} (hS : Columns ℓ S) (hc : c ∈ S)
    {z : List (List (Fin (k + 1)))} (hz : ∀ v ∈ z, v ∈ S) :
    NoPattern k a (assemble D b e u y c z) := by
  have hcl := hS.1 c hc
  have hB : k * a ≤ (rep D b).length := by rw [length_rep, hb, hD]
  have hC : k * a ≤ (rep D c).length := by rw [length_rep, hcl, hD]
  have h1 : NoPattern k a (rep D b ++ e ++ rep D b) := by
    rcases he with rfl | ⟨g, h, hgh, rfl⟩
    · have := noPattern_two (a := a) hk (rfl : e.length = e.length) (hb ▸ hℓ) (D + 1) D
      rwa [show rep (D + 1) e = rep D e ++ e by simp [rep, List.replicate_succ']] at this
    · exact noPattern_defect hk ha hb hℓ hgh D D
  have h2 := noPattern_insert hk hb hℓ hu hua D D
  have h3 := noPattern_insert hk hb hℓ hy hya D D
  have h4 := noPattern_two hk (hcl.trans hb.symm) (hb ▸ hℓ) D D
  have h5 := noPattern_two hk (hb.trans hcl.symm) (hcl ▸ hℓ) D D
  have h6 : NoPattern k a (rep D c ++ z.flatten ++ rep D c) := by
    have := noPattern_columns hℓ hS (L := List.replicate D c ++ z ++ List.replicate D c)
      fun v hv => by
        rcases List.mem_append.1 hv with hv | hv
        · rcases List.mem_append.1 hv with hv | hv
          · rwa [List.eq_of_mem_replicate hv]
          · exact hz v hv
        · rwa [List.eq_of_mem_replicate hv]
    simpa [rep] using this
  have j1 := NoPattern.join (u := rep D b ++ e) (v := rep D b) (w := u ++ rep D b) h1
    (by simpa using h2) hB
  have j2 := NoPattern.join (u := rep D b ++ e ++ rep D b ++ u) (v := rep D b)
    (w := y ++ rep D b) (by simpa using j1) (by simpa using h3) hB
  have j3 := NoPattern.join (u := rep D b ++ e ++ rep D b ++ u ++ rep D b ++ y) (v := rep D b)
    (w := rep D c) (by simpa using j2) h4 hB
  have j4 := NoPattern.join (u := rep D b ++ e ++ rep D b ++ u ++ rep D b ++ y ++ rep D b)
    (v := rep D c) (w := z.flatten ++ rep D c) j3 (by simpa using h6) hC
  have j5 := NoPattern.join
    (u := rep D b ++ e ++ rep D b ++ u ++ rep D b ++ y ++ rep D b ++ rep D c ++ z.flatten)
    (v := rep D c) (w := rep D b) (by simpa using j4) h5 hC
  exact j5

/-- The word `z i` stands at the offset `i * ℓ` in `z₀ z₁ ⋯`. -/
lemma prefix_drop_flatten {A : Type*} {ℓ : ℕ} {z : List (List A)} (hz : ∀ v ∈ z, v.length = ℓ)
    {i : ℕ} (hi : i < z.length) : z[i] <+: z.flatten.drop (i * ℓ) := by
  induction z generalizing i with
  | nil => simp at hi
  | cons v z ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h := ih (fun w hw => hz w (by simp [hw])) (i := i) (by simpa using hi)
      rw [List.flatten_cons, show (i + 1) * ℓ = ℓ + i * ℓ by ring, ← List.drop_drop,
        List.drop_left' (hz v (by simp))]
      simpa using h

lemma prefix_drop_append {A : Type*} (s v t : List A) : v <+: (s ++ (v ++ t)).drop s.length := by
  rw [List.drop_left]
  exact List.prefix_append _ _

/-- The first level: the words `0 1 ⋯ k y` and `0 0 1 ⋯ k y`, where the type is a list of `k`
letters from which `y` is chosen. -/
def start (hk : 1 ≤ k) : Level k where
  ℓ := k + 2
  two_le := by omega
  Θ := Fin k → Fin (k + 1)
  finite_types := inferInstance
  nonempty_types := inferInstance
  B ε κ := {w | ∃ i, cond ε [0] [] ++ List.finRange (k + 1) ++ [κ i] = w}
  nonempty ε κ := ⟨_, ⟨0, hk⟩, rfl⟩
  columns ε κ := by
    have h := (columns_singleton hk (cond ε [0] [] ++ List.finRange (k + 1))).append
      (columns_range le_rfl (fun i => [κ i]) (m := 1) fun _ => rfl)
    convert h.mono (S := {w | ∃ i, cond ε [0] [] ++ List.finRange (k + 1) ++ [κ i] = w}) (by
      rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl, _, ⟨i, rfl⟩, rfl⟩) using 1
    cases ε <;> simp
  b := List.finRange (k + 1) ++ [0]
  b' := 0 :: (List.finRange (k + 1) ++ [0])
  b_mem := ⟨fun _ => 0, ⟨0, hk⟩, rfl⟩
  b'_mem := ⟨fun _ => 0, ⟨0, hk⟩, rfl⟩
  defect := ⟨[], List.finRange (k + 1) ++ [0], rfl, rfl⟩

/-- The construction of the next level, with a waiting time larger than a given number. -/
theorem exists_next (hk : 2 ≤ k) (M : Level k) (m a₀ : ℕ) :
    ∃ (M' : Level k) (a : ℕ), a₀ < a ∧ IsNext M M' m a := by
  classical
  have h2 := M.two_le
  obtain ⟨Lu, hLu, hLu', hu⟩ := M.exists_u
  set u := Lu.flatten with hudef
  set a := M.ℓ * (u.length + 4 * M.ℓ ^ 2 + a₀ + 1) with ha
  have hale : u.length + 4 * M.ℓ ^ 2 + a₀ + 1 ≤ a := by
    rw [ha]; exact Nat.le_mul_of_pos_left _ (by omega)
  set D := k * (u.length + 4 * M.ℓ ^ 2 + a₀ + 1) with hD
  have hDℓ : D * M.ℓ = k * a := by rw [hD, ha]; ring
  have hD1 : 1 ≤ D := Nat.mul_pos (by omega) (by omega)
  choose c hc using M.nonempty false
  set r := 5 * (D * M.ℓ) + 2 * (D * M.ℓ) + M.ℓ + u.length + 4 * M.ℓ ^ 2 with hr
  set f := 2 ^ m * r with hf
  have hrf : r ≤ f * M.ℓ := by
    rw [hf]
    calc r = 1 * r * 1 := by ring
      _ ≤ 2 ^ m * r * M.ℓ := by gcongr; exacts [Nat.one_le_two_pow, by omega]
  -- the words
  let e : Bool → List (Fin (k + 1)) := fun ε => cond ε M.b' M.b
  have hel : ∀ ε, (e ε).length = M.ℓ + ε.toNat := by
    intro ε; cases ε
    · exact M.length_b
    · exact M.length_b'
  have hem : ∀ ε, e ε ∈ M.words := by
    intro ε; cases ε
    · exact M.b_mem_words
    · exact M.b'_mem_words
  let B' : Bool → M.Θ × (Fin k → M.C) → Set (List (Fin (k + 1))) := fun ε τ =>
    {w | ∃ i, ∃ z : List (List (Fin (k + 1))), z.length = f ∧ (∀ v ∈ z, v ∈ M.B false τ.1) ∧
      assemble D M.b (e ε) u (τ.2 i).1 (c τ.1) z = w}
  let z₀ : M.Θ → List (List (Fin (k + 1))) := fun τ => List.replicate f (c τ)
  have hz₀ : ∀ τ, ∀ v ∈ z₀ τ, v ∈ M.B false τ := fun τ v hv => by
    rw [List.eq_of_mem_replicate hv]; exact hc τ
  let i₀ : Fin k := ⟨0, by omega⟩
  let τ₀ : M.Θ × (Fin k → M.C) := Classical.arbitrary _
  have hmem : ∀ ε τ i, assemble D M.b (e ε) u (τ.2 i).1 (c τ.1) (z₀ τ.1) ∈ B' ε τ := fun ε τ i =>
    ⟨i, z₀ τ.1, by simp [z₀], hz₀ τ.1, rfl⟩
  let M' : Level k :=
    { ℓ := r + f * M.ℓ
      two_le := by omega
      Θ := M.Θ × (Fin k → M.C)
      finite_types := inferInstance
      nonempty_types := inferInstance
      B := B'
      nonempty := fun ε τ => ⟨_, hmem ε τ i₀⟩
      columns := fun ε τ => by
        have h := columns_assemble (by omega) D f M.b (e ε) u (c τ.1) (κ := fun i => (τ.2 i).1)
          (fun i => (τ.2 i).2.2) (M.columns false τ.1)
        convert h using 1
        rw [hel, M.length_b, M.length_false (hc τ.1), hr]
        simp only [Bool.toNat_false, Nat.add_zero]
        ring
      b := assemble D M.b (e false) u (τ₀.2 i₀).1 (c τ₀.1) (z₀ τ₀.1)
      b' := assemble D M.b (e true) u (τ₀.2 i₀).1 (c τ₀.1) (z₀ τ₀.1)
      b_mem := ⟨τ₀, hmem _ _ _⟩
      b'_mem := ⟨τ₀, hmem _ _ _⟩
      defect := by
        obtain ⟨g, h, h3, h4⟩ := M.defect
        refine ⟨rep D M.b ++ g, h ++ rep D M.b ++ u ++ rep D M.b ++ (τ₀.2 i₀).1 ++ rep D M.b ++
          rep D (c τ₀.1) ++ (z₀ τ₀.1).flatten ++ rep D (c τ₀.1) ++ rep D M.b, ?_, ?_⟩
        · have : e false = g ++ h := h3
          simp [assemble, this]
        · have : e true = g ++ 0 :: h := h4
          simp [assemble, this] }
  have hword : ∀ w ∈ M'.words, ∃ ε, ∃ τ : M.Θ × (Fin k → M.C), ∃ i, ∃ z : List (List (Fin (k + 1))),
      z.length = f ∧ (∀ v ∈ z, v ∈ M.B false τ.1) ∧
      assemble D M.b (e ε) u (τ.2 i).1 (c τ.1) z = w := by
    rintro w ⟨ε, τ, i, z, h⟩
    exact ⟨ε, τ, i, z, h⟩
  refine ⟨M', a, by omega, ⟨?_, ?_, ?_, ?_, f, ?_, ?_⟩⟩
  · -- the block structure
    intro w hw
    obtain ⟨ε, τ, i, z, hz, hzS, rfl⟩ := hword w hw
    obtain ⟨Ly, hLy, hLy'⟩ := (τ.2 i).2.1
    have hrb : ∀ v ∈ List.replicate D M.b, v ∈ M.words := fun v hv => by
      rw [List.eq_of_mem_replicate hv]; exact M.b_mem_words
    have hrc : ∀ v ∈ List.replicate D (c τ.1), v ∈ M.words := fun v hv => by
      rw [List.eq_of_mem_replicate hv]; exact ⟨false, _, hc _⟩
    refine ⟨List.replicate D M.b ++ ([e ε] ++ (List.replicate D M.b ++ (Lu ++
      (List.replicate D M.b ++ (Ly ++ (List.replicate D M.b ++ (List.replicate D (c τ.1) ++ (z ++
      (List.replicate D (c τ.1) ++ List.replicate D M.b))))))))), ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, List.length_singleton]
      omega
    · simp only [List.forall_mem_append]
      refine ⟨hrb, ?_, hrb, hLu, hrb, hLy, hrb, hrc, fun v hv => ⟨false, _, hzS v hv⟩, hrc, hrb⟩
      intro v hv
      rw [List.mem_singleton.1 hv]; exact hem ε
    · intro v hv
      simp only [List.mem_append]
      exact Or.inr (Or.inr (Or.inr (Or.inl (hLu' v hv))))
    · simp only [List.flatten_append, hLy', assemble, rep, ← hudef, List.append_assoc]
      simp
  · -- the forbidden pattern
    intro L hL
    have hℓa : M.ℓ ∣ a := ⟨_, rfl⟩
    refine noPattern_flatten (B := rep D M.b) (by rw [length_rep, M.length_b, hDℓ])
      (noPattern_two hk rfl (by rw [M.length_b]; exact hℓa) D D) fun w hw => ?_
    obtain ⟨ε, τ, i, z, hz, hzS, rfl⟩ := hword w (hL w hw)
    refine ⟨noPattern_assemble hk (by omega) hDℓ hℓa M.length_b ?_ hu (by omega) ?_ ?_
      (M.columns false τ.1) (hc τ.1) hzS, ?_, List.suffix_append _ _⟩
    · cases ε
      · exact Or.inl rfl
      · exact Or.inr M.defect
    · rw [(τ.2 i).2.2]; exact ⟨4 * M.ℓ, by ring⟩
    · rw [(τ.2 i).2.2]; omega
    · simp only [assemble, List.append_assoc]
      exact List.prefix_append _ _
  · -- the number of types
    change Nat.card (M.Θ × (Fin k → M.C)) ≤ _
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.mul_comm k, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left M.card_C_le _)
  · -- the length of `y`
    change _ ≤ r + f * M.ℓ
    calc 2 ^ m * (4 * M.ℓ ^ 2) ≤ 2 ^ m * r * 1 := by rw [Nat.mul_one]; gcongr; omega
      _ ≤ f * M.ℓ := by rw [hf]; gcongr; omega
      _ ≤ _ := Nat.le_add_left _ _
  · -- the estimate (1)
    change 2 ^ m * (r + f * M.ℓ) ≤ 2 ^ m * (f * M.ℓ) + (r + f * M.ℓ)
    have : 2 ^ m * r ≤ f * M.ℓ := by
      rw [hf]; exact Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_add]
    omega
  · -- the free parts
    intro τ κ hκ
    let τ' : M.Θ × (Fin k → M.C) := (τ, fun i => ⟨κ i, hκ i⟩)
    refine ⟨τ', ⟨(rep D M.b ++ e false ++ rep D M.b ++ u ++ rep D M.b).length, fun i =>
      ⟨_, hmem false τ' i, ?_⟩⟩, (rep D M.b ++ e false ++ rep D M.b ++ u ++ rep D M.b ++ κ i₀ ++
        rep D M.b ++ rep D (c τ)).length, ?_, fun z hz => ?_⟩
    · have h := prefix_drop_append (rep D M.b ++ e false ++ rep D M.b ++ u ++ rep D M.b) (κ i)
        (rep D M.b ++ rep D (c τ) ++ (z₀ τ).flatten ++ rep D (c τ) ++ rep D M.b)
      convert h using 2
      simp [assemble, τ']
    · change _ ≤ r + f * M.ℓ
      have := hel false
      simp only [Bool.toNat_false, Nat.add_zero] at this
      simp only [List.length_append, length_rep, M.length_b, M.length_false (hc τ), (hκ i₀).2, this,
        hr]
      omega
    · refine ⟨_, ⟨i₀, List.ofFn z, by simp, ?_, rfl⟩, fun i => ?_⟩
      · intro v hv
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hv
        exact hz i
      · have h := prefix_drop_append (rep D M.b ++ e false ++ rep D M.b ++ u ++ rep D M.b ++ κ i₀ ++
          rep D M.b ++ rep D (c τ)) (List.ofFn z).flatten (rep D (c τ) ++ rep D M.b)
        have h1 := prefix_drop_flatten (ℓ := M.ℓ) (z := List.ofFn z) (fun v hv => by
          obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hv
          exact M.length_false (hz i)) (i := i) (by simp)
        rw [List.getElem_ofFn] at h1
        convert prefix_drop_trans h1 h using 2
        simp [assemble, τ']

/-- All levels of the construction with their waiting times. The level `M n` is the level `n + 1`
of the written proof, so the exponent in (1) is `n + 2`. -/
structure Tower (k : ℕ) where
  /-- The levels. -/
  M : ℕ → Level k
  /-- The waiting times. -/
  a : ℕ → ℕ
  strictMono : StrictMono a
  pos : ∀ n, 1 ≤ a n
  next : ∀ n, IsNext (M n) (M (n + 1)) (n + 2) (a n)
  letters : ∀ j, ∃ w ∈ (M 0).words, j ∈ w

theorem exists_tower (hk : 2 ≤ k) : Nonempty (Tower k) := by
  choose M' a ha h using fun (M : Level k) (m a₀ : ℕ) => exists_next hk M m a₀
  let s : ℕ → Level k × ℕ := fun n =>
    Nat.rec (start (by omega), 0) (fun n s => (M' s.1 (n + 2) s.2, a s.1 (n + 2) s.2)) n
  have hs : ∀ n, (s n).2 < (s (n + 1)).2 := fun n => ha _ _ _
  exact ⟨⟨fun n => (s n).1, fun n => (s (n + 1)).2, strictMono_nat_of_lt_succ fun n => hs (n + 1),
    fun n => (Nat.zero_le _).trans_lt (hs n), fun n => h _ _ _, fun j =>
    ⟨_, (start (by omega)).b_mem_words, by simp [start]⟩⟩⟩

end UpeHigherMixing
