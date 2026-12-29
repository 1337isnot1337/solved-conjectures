import Conjectures.IndependentPairsMinimal

/-!
# Block subshifts

Section 2 of the written proof. A block system is a sequence of nonempty finite sets of nonempty
words such that every word of one level is a concatenation of at least three words of the level
before, among which every word of that level appears. Lemma 1 (`BlockSystem.exists_mem_subshift`,
`BlockSystem.isMinimal` and `BlockSystem.dense_forward_orbit`) says that all words that occur in the
words of a block system occur in its subshift and that the subshift is minimal.
-/

namespace UpeHigherMixing

open Filter Topology SymbolicDynamics.FullShift IndependentPairsMinimal

section Lists

variable {A : Type*}

/-- `v` stands in `w` at offset `s` if and only if the letters agree. -/
lemma prefix_drop_iff {v w : List A} {s : ℕ} :
    v <+: w.drop s ↔ ∀ i (h : i < v.length), w[s + i]? = some v[i] := by
  rw [List.prefix_iff_getElem?]
  simp only [List.getElem?_drop]

lemma infix_iff_exists_prefix_drop {v w : List A} : v <:+: w ↔ ∃ s, v <+: w.drop s := by
  constructor
  · rintro ⟨s, t, h⟩
    exact ⟨s.length, t, by rw [← h]; simp⟩
  · rintro ⟨s, h⟩
    exact h.isInfix.trans (List.drop_suffix s w).isInfix

lemma prefix_drop_trans {u v w : List A} {s t : ℕ} (h : u <+: v.drop s) (h' : v <+: w.drop t) :
    u <+: w.drop (t + s) := by
  rw [← List.drop_drop]
  exact h.trans (h'.drop s)

/-- The word of length `m` that starts at the place `p` of the sequence `x`. -/
def window (x : ℤ → A) (p : ℤ) (m : ℕ) : List A := List.ofFn fun i : Fin m => x (p + i)

@[simp] lemma length_window (x : ℤ → A) (p : ℤ) (m : ℕ) : (window x p m).length = m := by
  simp [window]

lemma window_prefix_drop_iff {x : ℤ → A} {p : ℤ} {m : ℕ} {w : List A} {s : ℕ} :
    window x p m <+: w.drop s ↔ ∀ i < m, w[s + i]? = some (x (p + i)) := by
  rw [prefix_drop_iff]
  simp [window]

/-- A long enough stretch of a concatenation contains a complete word. -/
lemma exists_full_block {H : ℕ} (hH : 0 < H) (L : List (List A)) (hL : ∀ v ∈ L, v.length ≤ H)
    (p : ℕ) (hp : p + 2 * H ≤ L.flatten.length) :
    ∃ v ∈ L, ∃ s, p ≤ s ∧ s + v.length ≤ p + 2 * H ∧ v <+: L.flatten.drop s := by
  induction L generalizing p with
  | nil => simp at hp; omega
  | cons v L ih =>
    have hv := hL v (by simp)
    rw [List.flatten_cons, List.length_append] at hp
    rcases Nat.lt_or_ge p v.length with h | h
    · rcases Nat.eq_zero_or_pos p with rfl | h0
      · exact ⟨v, by simp, 0, le_rfl, by omega, by simp⟩
      · cases L with
        | nil => simp at hp; omega
        | cons v' L =>
          have hv' := hL v' (by simp)
          exact ⟨v', by simp, v.length, h.le, by omega, by simp⟩
    · obtain ⟨v', hv', s, h1, h2, h3⟩ := ih (fun w hw => hL w (by simp [hw])) (p - v.length)
        (by omega)
      refine ⟨v', by simp [hv'], v.length + s, by omega, by omega, ?_⟩
      rwa [List.flatten_cons, ← List.drop_drop, List.drop_left]

/-- A stretch of length `ℓ` in a concatenation of words of length at least `ℓ` lies in the
concatenation of two of them. -/
lemma exists_two_blocks {ℓ : ℕ} (hℓ : 0 < ℓ) (L : List (List A)) (hL : ∀ v ∈ L, ℓ ≤ v.length)
    (p : ℕ) (hp : p + ℓ ≤ L.flatten.length) :
    ∃ v ∈ L, ∃ v' ∈ L, ∃ c < v.length, ∀ i < ℓ, L.flatten[p + i]? = (v ++ v')[c + i]? := by
  induction L generalizing p with
  | nil => simp at hp; omega
  | cons v L ih =>
    rw [List.flatten_cons, List.length_append] at hp
    rcases Nat.lt_or_ge p v.length with h | h
    · cases L with
      | nil =>
        refine ⟨v, by simp, v, by simp, p, h, fun i hi => ?_⟩
        simp only [List.flatten_nil, List.length_nil] at hp
        rw [List.flatten_cons, List.getElem?_append_left (by omega),
          List.getElem?_append_left (by omega)]
      | cons v' L =>
        have hv' := hL v' (by simp)
        refine ⟨v, by simp, v', by simp, p, h, fun i hi => ?_⟩
        rw [List.flatten_cons, List.flatten_cons, ← List.append_assoc,
          List.getElem?_append_left (by rw [List.length_append]; omega)]
    · obtain ⟨u, hu, u', hu', c, hc, h1⟩ := ih (fun w hw => hL w (by simp [hw])) (p - v.length)
        (by omega)
      refine ⟨u, by simp [hu], u', by simp [hu'], c, hc, fun i hi => ?_⟩
      rw [← h1 i hi, List.flatten_cons, List.getElem?_append_right (by omega)]
      congr 1
      omega

/-- `w` is a concatenation of words from `S`. -/
def IsConcat (S : Set (List A)) (w : List A) : Prop := ∃ L : List (List A), (∀ v ∈ L, v ∈ S) ∧
  L.flatten = w

lemma IsConcat.of_mem {S : Set (List A)} {w : List A} (h : w ∈ S) : IsConcat S w :=
  ⟨[w], by simpa using h, by simp⟩

lemma IsConcat.append {S : Set (List A)} {v w : List A} (hv : IsConcat S v) (hw : IsConcat S w) :
    IsConcat S (v ++ w) := by
  obtain ⟨L, hL, rfl⟩ := hv
  obtain ⟨L', hL', rfl⟩ := hw
  exact ⟨L ++ L', fun v hv => (List.mem_append.1 hv).elim (hL v) (hL' v), by simp⟩

lemma IsConcat.flatten {S : Set (List A)} {L : List (List A)} (h : ∀ v ∈ L, IsConcat S v) :
    IsConcat S L.flatten := by
  induction L with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons v L ih =>
    rw [List.flatten_cons]
    exact (h v (by simp)).append (ih fun w hw => h w (by simp [hw]))

end Lists

/-- A block system: nonempty finite sets of nonempty words such that every word of level `n + 1` is
a concatenation of at least three words of level `n`, and every word of level `n` is one of these
blocks. -/
structure BlockSystem (A : Type*) where
  /-- The words of each level. -/
  words : ℕ → Set (List A)
  finite : ∀ n, (words n).Finite
  nonempty : ∀ n, (words n).Nonempty
  ne_nil : ∀ n, ∀ w ∈ words n, w ≠ []
  blocks : ∀ n, ∀ w ∈ words (n + 1), ∃ L : List (List A), 3 ≤ L.length ∧ (∀ v ∈ L, v ∈ words n) ∧
    (∀ v ∈ words n, v ∈ L) ∧ L.flatten = w

namespace BlockSystem

variable {A : Type*} (B : BlockSystem A)

/-- For `m ≥ n` every word of level `m` is a concatenation of words of level `n`. -/
lemma isConcat {n m : ℕ} (h : n ≤ m) : ∀ w ∈ B.words m, IsConcat (B.words n) w := by
  induction m, h using Nat.le_induction with
  | base => exact fun w hw => .of_mem hw
  | succ m _ ih =>
    intro w hw
    obtain ⟨L, -, hL, -, rfl⟩ := B.blocks m w hw
    exact IsConcat.flatten fun v hv => ih v (hL v hv)

/-- For `m ≥ n` every word of level `n` occurs in a word of level `m`. -/
lemma exists_infix {n m : ℕ} (h : n ≤ m) : ∀ v ∈ B.words n, ∃ w ∈ B.words m, v <:+: w := by
  induction m, h using Nat.le_induction with
  | base => exact fun v hv => ⟨v, hv, List.infix_rfl⟩
  | succ m _ ih =>
    intro v hv
    obtain ⟨w, hw, hvw⟩ := ih v hv
    obtain ⟨u, hu⟩ := B.nonempty (m + 1)
    obtain ⟨L, -, -, hL, rfl⟩ := B.blocks m u hu
    exact ⟨_, hu, hvw.trans (List.infix_of_mem_flatten (hL w hw))⟩

/-- Every word stands inside a word two levels higher, away from both ends. -/
lemma exists_middle {n : ℕ} {β : List A} (hβ : β ∈ B.words n) :
    ∃ w ∈ B.words (n + 2), ∃ s t : List A, w = s ++ β ++ t ∧ s ≠ [] ∧ t ≠ [] := by
  obtain ⟨w, hw⟩ := B.nonempty (n + 2)
  obtain ⟨L, h3, hL, -, rfl⟩ := B.blocks (n + 1) w hw
  match L, h3 with
  | v₁ :: v₂ :: v₃ :: L, _ =>
    obtain ⟨L', -, -, hL', h2⟩ := B.blocks n v₂ (hL v₂ (by simp))
    obtain ⟨s, t, hst⟩ := List.infix_of_mem_flatten (hL' β hβ)
    rw [h2] at hst
    refine ⟨_, hw, v₁ ++ s, t ++ v₃ ++ L.flatten, by simp [← hst], ?_, ?_⟩
    · simp [B.ne_nil _ v₁ (hL v₁ (by simp))]
    · simp [B.ne_nil _ v₃ (hL v₃ (by simp))]

section Subshift

variable [TopologicalSpace A] [DiscreteTopology A]

/-- The subshift of a block system: the sequences all of whose finite words occur in words of the
block system. -/
def subshift : Subshift A ℤ where
  carrier := {x | ∀ (p : ℤ) (m : ℕ), ∃ n, ∃ w ∈ B.words n, window x p m <:+: w}
  isClosed := by
    have : {x | ∀ (p : ℤ) (m : ℕ), ∃ n, ∃ w ∈ B.words n, window x p m <:+: w} =
        ⋂ p : ℤ, ⋂ m : ℕ, (fun x : ℤ → A => fun i : Fin m => x (p + i)) ⁻¹'
          {c | ∃ n, ∃ w ∈ B.words n, List.ofFn c <:+: w} := by
      ext x; simp [window]
    rw [this]
    refine isClosed_iInter fun p => isClosed_iInter fun m => (isClosed_discrete _).preimage ?_
    exact continuous_pi fun i => continuous_apply _
  mapsTo g := by
    intro x hx p m
    obtain ⟨n, w, hw, h⟩ := hx (g + p) m
    refine ⟨n, w, hw, ?_⟩
    convert h using 1
    simp only [window]
    congr 1
    funext i
    change x (g + (p + i)) = _
    rw [add_assoc]

variable {B}

/-- The words of a point of the subshift occur in words of arbitrarily high level. -/
lemma exists_infix_of_mem {x : ℤ → A} (hx : x ∈ B.subshift.carrier) (N : ℕ) (p : ℤ) (m : ℕ) :
    ∃ n ≥ N, ∃ w ∈ B.words n, window x p m <:+: w := by
  obtain ⟨n, w, hw, h⟩ := hx p m
  obtain ⟨u, hu, hwu⟩ := B.exists_infix (le_max_left n N) w hw
  exact ⟨_, le_max_right n N, u, hu, h.trans hwu⟩

/-- The words of a point of the subshift occur in concatenations of words of any given level. -/
lemma exists_concat_of_mem {x : ℤ → A} (hx : x ∈ B.subshift.carrier) (N : ℕ) (p : ℤ) (m : ℕ) :
    ∃ L : List (List A), (∀ v ∈ L, v ∈ B.words N) ∧ ∃ s, window x p m <+: L.flatten.drop s := by
  obtain ⟨n, hn, w, hw, h⟩ := exists_infix_of_mem hx N p m
  obtain ⟨L, hL, rfl⟩ := B.isConcat hn w hw
  exact ⟨L, hL, infix_iff_exists_prefix_drop.1 h⟩

variable (B)

/-- The first part of Lemma 1: every word of a block system stands at the place `0` of a point of
the subshift. -/
theorem exists_mem_subshift {n : ℕ} {β : List A} (hβ : β ∈ B.words n) :
    ∃ x ∈ B.subshift.carrier, ∀ i (h : i < β.length), x (i : ℤ) = β[i] := by
  classical
  have : Inhabited A := ⟨β.head (B.ne_nil n β hβ)⟩
  choose next hnext s t hst hs ht using
    fun (i : ℕ) (w : B.words (n + 2 * i)) => B.exists_middle w.2
  let W : (i : ℕ) → B.words (n + 2 * i) := fun i =>
    Nat.rec ⟨β, hβ⟩ (fun i w => ⟨next i w, hnext i w⟩) i
  have hW0 : (W 0).1 = β := rfl
  have hW : ∀ i, (W (i + 1)).1 = s i (W i) ++ (W i).1 ++ t i (W i) := fun i => hst i (W i)
  let o : ℕ → ℕ := fun i => ∑ j ∈ Finset.range i, (s j (W j)).length
  have ho : ∀ i, o (i + 1) = o i + (s i (W i)).length := fun i => Finset.sum_range_succ _ _
  have ho' : ∀ i, i ≤ o i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      have := List.length_pos_iff.2 (hs i (W i))
      rw [ho]; omega
  have hlen : ∀ i, o i + i < (W i).1.length := by
    intro i
    induction i with
    | zero =>
      have := List.length_pos_iff.2 (B.ne_nil n β hβ)
      have h0 : o 0 = 0 := rfl
      rw [hW0]; omega
    | succ i ih =>
      have := List.length_pos_iff.2 (ht i (W i))
      rw [ho, hW, List.length_append, List.length_append]; omega
  have hcons : ∀ i d, ∃ e, o (i + d) = o i + e ∧
      ∀ q < (W i).1.length, (W (i + d)).1[q + e]? = (W i).1[q]? := by
    intro i d
    induction d with
    | zero => exact ⟨0, rfl, fun q _ => rfl⟩
    | succ d ih =>
      obtain ⟨e, he, h⟩ := ih
      refine ⟨e + (s (i + d) (W (i + d))).length, by rw [← add_assoc, ho, he]; omega,
        fun q hq => ?_⟩
      have h1 := h q hq
      have hlt : q + e < (W (i + d)).1.length := by
        by_contra hcon
        rw [List.getElem?_eq_none (not_lt.1 hcon), eq_comm, List.getElem?_eq_none_iff] at h1
        omega
      rw [← h1, ← add_assoc i d 1, hW, List.append_assoc,
        List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
      congr 1
      omega
  let x : ℤ → A := fun z => ((W z.natAbs).1[(z + o z.natAbs).toNat]?).getD default
  have hx : ∀ i (z : ℤ), z.natAbs ≤ i → (W i).1[(z + o i).toNat]? = some (x z) := by
    intro i z hz
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hz
    obtain ⟨e, he, h⟩ := hcons z.natAbs d
    have h1 := ho' z.natAbs
    have h2 := hlen z.natAbs
    have h3 : (z + o z.natAbs).toNat < (W z.natAbs).1.length := by omega
    have h4 : (z + o (z.natAbs + d)).toNat = (z + o z.natAbs).toNat + e := by omega
    rw [h4, h _ h3]
    simp only [x, List.getElem?_eq_getElem h3, Option.getD_some]
  refine ⟨x, fun p m => ?_, fun i hi => ?_⟩
  · have h1 := ho' (p.natAbs + m)
    refine ⟨_, _, (W (p.natAbs + m)).2, infix_iff_exists_prefix_drop.2
      ⟨(p + o (p.natAbs + m)).toNat, window_prefix_drop_iff.2 fun i hi => ?_⟩⟩
    rw [← hx (p.natAbs + m) (p + i) (by omega)]
    congr 1
    omega
  · obtain ⟨e, he, h⟩ := hcons 0 i
    have h1 := hx (0 + i) (i : ℤ) (by simp)
    have h2 : ((i : ℤ) + o (0 + i)).toNat = i + e := by
      have : o 0 = 0 := rfl
      omega
    rw [h2, h i hi, hW0, List.getElem?_eq_getElem hi] at h1
    exact (Option.some.inj h1).symm

/-- Every word that occurs in a word of a block system occurs in a point of the subshift. -/
theorem exists_window_eq {n : ℕ} {β v : List A} (hβ : β ∈ B.words n) (hv : v <:+: β) :
    ∃ x ∈ B.subshift.carrier, ∃ p, window x p v.length = v := by
  obtain ⟨x, hx, h⟩ := B.exists_mem_subshift hβ
  obtain ⟨s, hs⟩ := infix_iff_exists_prefix_drop.1 hv
  refine ⟨x, hx, s, List.ext_getElem (by simp) fun i h1 h2 => ?_⟩
  have h3 := prefix_drop_iff.1 hs i h2
  obtain ⟨h4, h5⟩ := List.getElem?_eq_some_iff.1 h3
  rw [← h5, ← h _ h4]
  simp [window]

/-- Every word of a point of the subshift occurs in every point, to the right of the origin. -/
lemma exists_return {x z : ℤ → A} (hx : x ∈ B.subshift.carrier) (hz : z ∈ B.subshift.carrier)
    (R : ℕ) : ∃ c : ℕ, ∀ n : ℤ, |n| ≤ R → x (c + n) = z n := by
  obtain ⟨n, β, hβ, hzβ⟩ := hz (-R) (2 * R + 1)
  obtain ⟨H, hH0, hH⟩ : ∃ H : ℕ, 0 < H ∧ ∀ w ∈ B.words (n + 1), w.length ≤ H := by
    obtain ⟨H, hH⟩ := ((B.finite (n + 1)).image List.length).bddAbove
    exact ⟨H + 1, by omega, fun w hw => (hH ⟨w, hw, rfl⟩).trans (by omega)⟩
  obtain ⟨L, hL, s, hs⟩ := exists_concat_of_mem hx (n + 1) 0 (2 * H)
  have hlen : s + 2 * H ≤ L.flatten.length := by
    have := hs.length_le
    simp only [length_window, List.length_drop] at this
    omega
  obtain ⟨v, hv, s', h1, h2, h3⟩ := exists_full_block hH0 L (fun v hv => hH v (hL v hv)) s hlen
  obtain ⟨L', -, -, hL', rfl⟩ := B.blocks n v (hL v hv)
  obtain ⟨g, hg⟩ := infix_iff_exists_prefix_drop.1
    (hzβ.trans (List.infix_of_mem_flatten (hL' β hβ)))
  have h4 := window_prefix_drop_iff.1 (prefix_drop_trans hg h3)
  have h5 : g + (2 * R + 1) ≤ L'.flatten.length := by
    have := hg.length_le
    simp only [length_window, List.length_drop] at this
    omega
  refine ⟨s' - s + g + R, fun m hm => ?_⟩
  rw [abs_le] at hm
  have h6 := h4 (m + R).toNat (by omega)
  have h7 := window_prefix_drop_iff.1 hs (s' - s + g + (m + R).toNat) (by omega)
  rw [show s + (s' - s + g + (m + R).toNat) = s' + g + (m + R).toNat by omega, h6] at h7
  have h8 := Option.some.inj h7
  rw [show -(R : ℤ) + ((m + R).toNat : ℕ) = m by omega,
    show (0 : ℤ) + ((s' - s + g + (m + R).toNat : ℕ) : ℤ) = ((s' - s + g + R : ℕ) : ℤ) + m by
      omega] at h8
  exact h8.symm

/-- The second part of Lemma 1: in the subshift of a block system every forward orbit is dense. -/
theorem dense_forward_orbit (x : B.subshift.carrier) :
    Dense (Set.range fun n : ℕ => (n : ℤ) +ᵥ x) := by
  intro z
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨R, hR⟩ := exists_window_subset_subtype hU
  obtain ⟨c, hc⟩ := B.exists_return x.2 z.2 R
  exact ⟨(c : ℤ) +ᵥ x, hR _ fun n hn => by rw [vadd_apply, hc n hn], c, rfl⟩

/-- The subshift of a block system is minimal. -/
theorem isMinimal : AddAction.IsMinimal ℤ B.subshift.carrier where
  dense_orbit x := (B.dense_forward_orbit x).mono (by
    rintro _ ⟨n, rfl⟩
    exact AddAction.mem_orbit _ _)

end Subshift

end BlockSystem

end UpeHigherMixing
