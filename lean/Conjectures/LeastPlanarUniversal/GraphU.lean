import Conjectures.LeastPlanarUniversal.Continue
import Conjectures.LeastPlanarUniversal.Split
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Set.Finite.List

/-!
# The graph `U`

Section 4 of the written proof. A chain is a list of snapshots. A snapshot is a finite set of natural
numbers together with a finite set of edges. The restrictions of a chain are the prefixes of the list, and the
order on chains is the prefix order `<+:`. The set `S_i` of the written proof is `lev C i`, with
`S_0 = ∅`, and the graph `H[S_i]` is `gr C i`. A chain of level `j` in the written proof is here a list
with `j + 1` entries. The empty list stands for the empty chain, and chains with a single entry carry no
vertices.

* `Commit`: condition (C2) of the written proof.
* `chainGraph g`: the graph `U(g)`.
* `inc_chainGraph_le`, `exists_chain`: Lemma 7.
* `commitment`, `exists_committed_word`: Lemma 8.

Lemma 6 is in the next file.
-/

namespace LeastPlanarUniversal

open SimpleGraph KrillMinorClass Finset

/-- The graph on `ℕ` with the edges `xy` for the pairs `(x, y)` in `E`. -/
def edgeGraph (E : Finset (ℕ × ℕ)) : SimpleGraph ℕ where
  Adj x y := x ≠ y ∧ ((x, y) ∈ E ∨ (y, x) ∈ E)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A finite set of vertices and a finite set of edges. -/
abbrev Snapshot : Type := Finset ℕ × Finset (ℕ × ℕ)

/-- The set `S_i` of a chain. -/
def lev (C : List Snapshot) : ℕ → Finset ℕ
  | 0 => ∅
  | i + 1 => (C.getD i (∅, ∅)).1

/-- The graph `H[S_i]` of a chain. -/
def gr (C : List Snapshot) : ℕ → SimpleGraph ℕ
  | 0 => ⊥
  | i + 1 => edgeGraph (C.getD i (∅, ∅)).2

lemma lev_eq {D C : List Snapshot} (h : D <+: C) {i : ℕ} (hi : i ≤ D.length) : lev D i = lev C i := by
  obtain ⟨t, rfl⟩ := h
  cases i with
  | zero => rfl
  | succ i => simp only [lev]; rw [List.getD_append _ _ _ _ hi]

lemma gr_eq {D C : List Snapshot} (h : D <+: C) {i : ℕ} (hi : i ≤ D.length) : gr D i = gr C i := by
  obtain ⟨t, rfl⟩ := h
  cases i with
  | zero => rfl
  | succ i => simp only [gr]; rw [List.getD_append _ _ _ _ hi]

variable (g : ℕ → ℕ)

/-- Condition (C2): if an embedding of `J(v)` in `H[S]` extends to an embedding of some `J(vy)` in `H`,
where `y` has length `g |v| + 2`, then it extends to such an embedding with values in `S'`. -/
def Commit (H : SimpleGraph ℕ) (S S' : Finset ℕ) : Prop :=
  ∀ (v y : List Bool) (φ : ℕ → ℕ), y.length = g v.length + 2 →
    Emb (pos (v ++ y)) (size (v ++ y)) H φ → (∀ x < size v, φ x ∈ S) →
      ∃ (y' : List Bool) (φ' : ℕ → ℕ), y'.length = g v.length + 2 ∧
        Emb (pos (v ++ y')) (size (v ++ y')) H φ' ∧ (∀ x < size v, φ' x = φ x) ∧
          ∀ x < size (v ++ y'), φ' x ∈ S'

/-- The conditions on a chain, for all of its restrictions at once. -/
def IsChain (C : List Snapshot) : Prop :=
  ∀ k ≤ C.length, MinorFree (gr C k) ∧
    (∀ x y, (gr C k).Adj x y → x ∈ lev C k ∧ y ∈ lev C k) ∧
      ∀ i < k, lev C i ⊆ lev C k ∧
        (∀ x ∈ lev C i, ∀ y ∈ lev C i, (gr C i).Adj x y ↔ (gr C k).Adj x y) ∧
          Strong (gr C k) (lev C i) ∧ Commit g (gr C k) (lev C i) (lev C (i + 1))

/-- The vertices of `U(g)`: pairs of a chain `C` and an element of its last set but one that is not in
the set before. -/
@[ext]
structure ChainVertex where
  /-- the number -/
  val : ℕ
  /-- the chain -/
  chain : List Snapshot
  isChain : IsChain g chain
  mem : val ∈ lev chain (chain.length - 1)
  notMem : val ∉ lev chain (chain.length - 2)

instance : Countable (ChainVertex g) :=
  Function.Injective.countable (f := fun p : ChainVertex g => (p.val, p.chain)) fun _ _ h =>
    ChainVertex.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- The graph `U(g)`. -/
def chainGraph : SimpleGraph (ChainVertex g) where
  Adj p q := (q.chain <+: p.chain ∧ (gr p.chain p.chain.length).Adj p.val q.val) ∨
    (p.chain <+: q.chain ∧ (gr q.chain q.chain.length).Adj p.val q.val)
  symm := ⟨fun _ _ h => by
    rcases h with h | h
    exacts [.inr ⟨h.1, h.2.symm⟩, .inl ⟨h.1, h.2.symm⟩]⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact h.2.ne rfl⟩

variable {g}

lemma IsChain.lev_mono {C : List Snapshot} (hC : IsChain g C) {i k : ℕ} (hik : i ≤ k)
    (hk : k ≤ C.length) : lev C i ⊆ lev C k := by
  rcases hik.eq_or_lt with rfl | h
  exacts [Subset.rfl, ((hC k hk).2.2 i h).1]

lemma IsChain.adj_iff {C : List Snapshot} (hC : IsChain g C) {i k : ℕ} (hik : i ≤ k)
    (hk : k ≤ C.length) {x y : ℕ} (hx : x ∈ lev C i) (hy : y ∈ lev C i) :
    (gr C i).Adj x y ↔ (gr C k).Adj x y := by
  rcases hik.eq_or_lt with rfl | h
  exacts [Iff.rfl, ((hC k hk).2.2 i h).2.1 x hx y hy]

lemma ChainVertex.two_le (p : ChainVertex g) : 2 ≤ p.chain.length := by
  by_contra h
  have := p.mem
  rw [show p.chain.length - 1 = 0 by omega] at this
  simp [lev] at this

/-- The number of a vertex lies in the last set but one of every larger chain. -/
lemma ChainVertex.val_mem (p : ChainVertex g) {C : List Snapshot} (hC : IsChain g C)
    (h : p.chain <+: C) {i : ℕ} (hi : p.chain.length - 1 ≤ i) (hi' : i ≤ C.length) :
    p.val ∈ lev C i := by
  have h1 := p.mem
  rw [lev_eq h (by omega)] at h1
  exact hC.lev_mono hi hi' h1

/-- Vertices whose chains are restrictions of `C` are determined by their numbers. -/
lemma ChainVertex.eq_of_val {p q : ChainVertex g} {C : List Snapshot} (hC : IsChain g C)
    (hp : p.chain <+: C) (hq : q.chain <+: C) (h : p.val = q.val) : p = q := by
  have key : ∀ p q : ChainVertex g, p.chain <+: C → q.chain <+: C → p.val = q.val →
      ¬ p.chain.length < q.chain.length := by
    intro p q hp hq h hlt
    refine q.notMem ?_
    rw [lev_eq hq (by omega), ← h]
    have := hq.length_le
    exact p.val_mem hC hp (by omega) (by omega)
  have hl : p.chain.length = q.chain.length :=
    le_antisymm (not_lt.1 (key q p hq hp h.symm)) (not_lt.1 (key p q hp hq h))
  exact ChainVertex.ext h ((List.prefix_of_prefix_length_le hp hq hl.le).eq_of_length hl)

/-- The projection of the vertices whose chains are restrictions of `C` sends edges to edges. -/
lemma adj_val {p q : ChainVertex g} {C : List Snapshot} (hC : IsChain g C)
    (hp : p.chain <+: C) (hq : q.chain <+: C) (h : (chainGraph g).Adj p q) :
    (gr C C.length).Adj p.val q.val := by
  have key : ∀ p q : ChainVertex g, p.chain <+: C → q.chain <+: p.chain →
      (gr p.chain p.chain.length).Adj p.val q.val → (gr C C.length).Adj p.val q.val := by
    intro p q hp hqp h
    rw [gr_eq hp le_rfl] at h
    have := hqp.length_le
    refine (hC.adj_iff hp.length_le le_rfl ?_ ?_).1 h
    · exact p.val_mem hC hp (by omega) hp.length_le
    · exact q.val_mem hC (hqp.trans hp) (by omega) hp.length_le
  rcases h with h | h
  · exact key p q hp h.1 h.2
  · exact (key q p hq h.1 h.2.symm).symm

/-! ## Lemma 7 -/

/-- **Lemma 7(1).** Let `X` be a finite set of vertices whose chains are not restrictions of `E`, and
`W` a finite set of vertices whose chains are restrictions of `E`. Then `e(X) + e(X, W) ≤ 3 |X|`. -/
theorem inc_chainGraph_le (E : List Snapshot) (n : ℕ) : ∀ X W : Finset (ChainVertex g), X.card = n →
    (∀ p ∈ X, ¬ p.chain <+: E) → (∀ p ∈ W, p.chain <+: E) →
      inc (chainGraph g) X X + 2 * inc (chainGraph g) X W ≤ 6 * X.card := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X W hn hX hW
    rcases X.eq_empty_or_nonempty with rfl | hne
    · simp [inc_empty_left]
    obtain ⟨p, hp, hmax⟩ := X.exists_max_image (fun p => p.chain.length) hne
    let C := p.chain
    have hC : IsChain g C := p.isChain
    let XC := X.filter fun q => q.chain = C
    let X' := X.filter fun q => q.chain ≠ C
    let N := (X' ∪ W).filter fun q => q.chain <+: C ∧ q.chain ≠ C
    have hXX : X = XC ∪ X' := (filter_union_filter_not_eq (fun q => q.chain = C) X).symm
    have hd : Disjoint XC X' := disjoint_filter_filter_not _ _ _
    have hdW : Disjoint X' W := by
      rw [Finset.disjoint_left]
      exact fun q hq hq' => hX q (mem_filter.1 hq).1 (hW q hq')
    have hpC : p ∈ XC := mem_filter.2 ⟨hp, rfl⟩
    have hlt : X'.card < n := by
      rw [← hn]
      refine card_lt_card ⟨filter_subset _ _, fun h => ?_⟩
      exact (mem_filter.1 (h hp)).2 rfl
    have h1 := ih _ hlt X' W rfl (fun q hq => hX q (mem_filter.1 hq).1) hW
    -- the neighbours of `XC` in the rest have smaller chains
    have h2 : inc (chainGraph g) XC (X' ∪ W) ≤ inc (chainGraph g) XC N := by
      refine sum_le_sum fun q hq => card_le_card fun r hr => ?_
      obtain ⟨hr, hqr⟩ := mem_filter.1 hr
      have hqC : q.chain = C := (mem_filter.1 hq).2
      refine mem_filter.2 ⟨mem_filter.2 ⟨hr, ?_⟩, hqr⟩
      have hrC : r.chain ≠ C := by
        rcases mem_union.1 hr with hr | hr
        · exact (mem_filter.1 hr).2
        · exact fun h => hX p hp (by have := hW r hr; rwa [h] at this)
      refine ⟨?_, hrC⟩
      rcases hqr with h | h
      · exact hqC ▸ h.1
      · have h' : C <+: r.chain := hqC ▸ h.1
        rcases mem_union.1 hr with hr | hr
        · have := hmax r (mem_filter.1 hr).1
          exact (h'.eq_of_length (le_antisymm h'.length_le this)) ▸ List.prefix_rfl
        · exact absurd (h'.trans (hW r hr)) (hX p hp)
    -- project to the graph of `C`
    have hinj : ∀ q r : ChainVertex g, q.chain <+: C → r.chain <+: C → q.val = r.val → q = r :=
      fun q r => ChainVertex.eq_of_val hC
    have pre1 : ∀ q ∈ XC, q.chain <+: C := fun q hq => (mem_filter.1 hq).2 ▸ List.prefix_rfl
    have pre2 : ∀ q ∈ N, q.chain <+: C := fun q hq => (mem_filter.1 hq).2.1
    let P := XC.image ChainVertex.val
    have hPc : P.card = XC.card := card_image_of_injOn fun q hq r hr h =>
      hinj q r (pre1 q hq) (pre1 r hr) h
    have h3 : inc (chainGraph g) XC XC ≤ inc (gr C C.length) P P :=
      inc_le_image (fun q hq r hr h => by
        rw [coe_union, Set.union_self] at hq hr
        exact hinj q r (pre1 q hq) (pre1 r hr) h)
        fun q hq r hr h => adj_val hC (pre1 q hq) (pre1 r hr) h
    have pre3 : ∀ q ∈ XC ∪ N, q.chain <+: C := fun q hq => (mem_union.1 hq).elim (pre1 q) (pre2 q)
    have h4 : inc (chainGraph g) XC N ≤ inc (gr C C.length) P (N.image ChainVertex.val) :=
      inc_le_image (fun q hq r hr h => hinj q r (pre3 q hq) (pre3 r hr) h)
        fun q hq r hr h => adj_val hC (pre1 q hq) (pre2 r hr) h
    have h2C : 2 ≤ C.length := p.two_le
    have h5 : N.image ChainVertex.val ⊆ lev C (C.length - 2) := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
      have h6 := (mem_filter.1 hq).2
      have h7 : q.chain.length < C.length := lt_of_le_of_ne h6.1.length_le fun h =>
        h6.2 (h6.1.eq_of_length h)
      exact q.val_mem hC h6.1 (by omega) (by omega)
    have h6 := inc_mono_right (G := gr C C.length) P h5
    have h7 := ((hC C.length le_rfl).2.2 (C.length - 2) (by omega)).2.2.1 P (by
      rw [Finset.disjoint_left]
      intro x hx
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
      have := q.notMem
      rwa [(mem_filter.1 hq).2] at this)
    have h8 : X.card = XC.card + X'.card := by rw [← card_union_of_disjoint hd, ← hXX]
    rw [h8, hXX, inc_union_self hd, inc_union_left hd]
    rw [inc_union_right _ hdW] at h2
    omega

/-- Two lists that are not prefixes of each other have a largest common prefix. -/
lemma exists_common_prefix {A B : List Snapshot} (h : ¬ A <+: B) :
    ∃ e < A.length, A.take e <+: B ∧ ¬ A.take (e + 1) <+: B := by
  classical
  have h1 : ∃ e, ¬ A.take (e + 1) <+: B := ⟨A.length, by rwa [List.take_of_length_le (by omega)]⟩
  refine ⟨Nat.find h1, ?_, ?_, Nat.find_spec h1⟩
  · by_contra h2
    rcases Nat.eq_zero_or_pos A.length with h3 | h3
    · exact h (List.length_eq_zero_iff.1 h3 ▸ List.nil_prefix)
    · refine Nat.find_min h1 (m := A.length - 1) (by omega) ?_
      rw [Nat.sub_add_cancel h3, List.take_length]
      exact h
  · rcases Nat.eq_zero_or_pos (Nat.find h1) with h3 | h3
    · rw [h3, List.take_zero]; exact List.nil_prefix
    · have := Nat.find_min h1 (m := Nat.find h1 - 1) (by omega)
      rw [Nat.sub_add_cancel h3] at this
      exact not_not.1 this

/-- **Lemma 7(2).** For `|v| ≥ 2` every embedding of `J(v)` in `U(g)` maps all vertices, except possibly
the last one, to vertices whose chains are restrictions of one chain. -/
theorem exists_chain {v : List Bool} (hv : 2 ≤ v.length) {φ : ℕ → ChainVertex g}
    (hφ : Emb (pos v) (size v) (chainGraph g) φ) :
    ∃ C, IsChain g C ∧ ∀ x, x + 1 < size v → (φ x).chain <+: C := by
  classical
  have hn : 2 ≤ numSteps v := hv.trans (length_le_numSteps v)
  have key : ∀ a b, a + 1 < size v → b + 1 < size v → ¬ (φ a).chain <+: (φ b).chain →
      ¬ (φ b).chain <+: (φ a).chain → False := by
    intro a b ha hb hab hba
    obtain ⟨e, he, h1, h2⟩ := exists_common_prefix hab
    set A := (φ a).chain
    set B := (φ b).chain
    let I := range (size v)
    let Z := I.filter fun x => (φ x).chain <+: A.take e
    let X₁ := I.filter fun x => A.take (e + 1) <+: (φ x).chain
    let X₂ := I.filter fun x => ¬ (φ x).chain <+: A.take e ∧ ¬ A.take (e + 1) <+: (φ x).chain
    have hle : (A.take e).length = e := by rw [List.length_take]; omega
    have hle' : (A.take (e + 1)).length = e + 1 := by rw [List.length_take]; omega
    have hnot : ∀ D : List Snapshot, A.take (e + 1) <+: D → ¬ D <+: A.take e := fun D h h' => by
      have := h.length_le.trans h'.length_le
      omega
    have ha1 : a ∈ X₁ := mem_filter.2 ⟨mem_range.2 (by omega), List.take_prefix _ _⟩
    have hb2 : b ∈ X₂ := mem_filter.2 ⟨mem_range.2 (by omega),
      fun h => hba (h.trans (List.take_prefix _ _)), h2⟩
    have hI : ∀ x ∈ I, x < size v := fun x hx => mem_range.1 hx
    -- the inequality for a set outside `Z`
    have tight : ∀ X ⊆ I, (∀ x ∈ X, ¬ (φ x).chain <+: A.take e) →
        inc (tube (pos v)) X X + 2 * inc (tube (pos v)) X Z ≤ 6 * X.card := by
      intro X hXI hX
      have hinj : ∀ S : Finset ℕ, S ⊆ I → Set.InjOn φ S := fun S hS x hx y hy h =>
        hφ.inj x y (hI x (hS hx)) (hI y (hS hy)) h
      have hZI : Z ⊆ I := filter_subset _ _
      have h3 := inc_chainGraph_le (A.take e) _ (X.image φ) (Z.image φ) rfl
        (fun p hp => by obtain ⟨x, hx, rfl⟩ := mem_image.1 hp; exact hX x hx)
        (fun p hp => by obtain ⟨x, hx, rfl⟩ := mem_image.1 hp; exact (mem_filter.1 hx).2)
      have h4 : inc (tube (pos v)) X X ≤ inc (chainGraph g) (X.image φ) (X.image φ) :=
        inc_le_image (hinj _ (union_subset hXI hXI)) fun x hx y hy h =>
          hφ.adj x y (hI x (hXI hx)) (hI y (hXI hy)) h
      have h5 : inc (tube (pos v)) X Z ≤ inc (chainGraph g) (X.image φ) (Z.image φ) :=
        inc_le_image (hinj _ (union_subset hXI hZI)) fun x hx y hy h =>
          hφ.adj x y (hI x (hXI hx)) (hI y (hZI hy)) h
      rw [card_image_of_injOn (hinj X hXI)] at h3
      omega
    have hs := split (rolls_pos v) hn (Z := Z) (X₁ := X₁) (X₂ := X₂) ⟨a, ha1⟩ ⟨b, hb2⟩
      (disjoint_filter.2 fun x _ h h' => hnot _ h' h)
      (disjoint_filter.2 fun x _ h h' => h'.1 h)
      (disjoint_filter.2 fun x _ h h' => h'.2 h)
      (by
        ext x
        simp only [Z, X₁, X₂, mem_union, mem_filter]
        change _ ↔ x ∈ I
        tauto)
      (by
        intro x hx y hy hxy
        obtain ⟨hx, hx'⟩ := mem_filter.1 hx
        obtain ⟨hy, hy1, hy2⟩ := mem_filter.1 hy
        rcases hφ.adj x y (hI x hx) (hI y hy) hxy with h | h
        · rcases Nat.lt_or_ge (φ y).chain.length (e + 1) with h3 | h3
          · have h4 := List.prefix_of_prefix_length_le h.1 hx' (by omega)
            exact hy1 (List.prefix_of_prefix_length_le h4
              (List.take_prefix_take_left (Nat.le_succ e)) (by omega))
          · exact hy2 (List.prefix_of_prefix_length_le hx' h.1 (by omega))
        · exact hy2 (hx'.trans h.1))
      (tight X₁ (filter_subset _ _) fun x hx => hnot _ (mem_filter.1 hx).2)
      (tight X₂ (filter_subset _ _) fun x hx => (mem_filter.1 hx).2.1)
    unfold size at ha hb
    rcases hs with h | h
    · rw [h, mem_singleton] at ha1; omega
    · rw [h, mem_singleton] at hb2; omega
  have hne : ((range (size v)).filter fun x => x + 1 < size v).Nonempty :=
    ⟨0, mem_filter.2 ⟨mem_range.2 (by unfold size; omega), by unfold size; omega⟩⟩
  obtain ⟨a, ha, hmax⟩ := exists_max_image _ (fun x => (φ x).chain.length) hne
  obtain ⟨-, ha⟩ := mem_filter.1 ha
  refine ⟨(φ a).chain, (φ a).isChain, fun x hx => ?_⟩
  have h1 := hmax x (mem_filter.2 ⟨mem_range.2 (by omega), hx⟩)
  by_contra h
  refine key x a hx ha h fun h' => h ?_
  rw [h'.eq_of_length (le_antisymm h'.length_le h1)]

/-! ## Lemma 8 -/

lemma size_append_singleton (v y : List Bool) (b : Bool) :
    size (v ++ y) + 1 ≤ size (v ++ (y ++ [b])) := by
  have := numSteps_append_le (v ++ y) [b]
  rw [List.append_assoc] at this
  unfold size
  simp only [List.length_singleton] at this
  omega

lemma size_le_append (v y : List Bool) : size v ≤ size (v ++ y) := by
  have := numSteps_append_le v y
  unfold size
  omega

/-- An embedding of a longer tube restricts to the shorter one. -/
lemma Emb.prefix {V : Type*} {G : SimpleGraph V} {v y : List Bool} {φ : ℕ → V}
    (h : Emb (pos (v ++ y)) (size (v ++ y)) G φ) : Emb (pos v) (size v) G φ :=
  (h.mono (size_le_append v y)).congr (fun _ hj => pos_append_left y hj) fun _ _ => rfl

/-- **Lemma 8.** If two embeddings of `J(vy₁)` and `J(vy₂)` in `U(g)` agree on `J(v)`, and `y₁`, `y₂` have
length `g |v| + 3`, then `y₁` and `y₂` agree in their first `g |v|` letters. So the embedding of `J(v)`
determines these letters. -/
theorem commitment {v y₁ y₂ : List Bool} {φ₁ φ₂ : ℕ → ChainVertex g}
    (hl₁ : y₁.length = g v.length + 3) (hl₂ : y₂.length = g v.length + 3)
    (h₁ : Emb (pos (v ++ y₁)) (size (v ++ y₁)) (chainGraph g) φ₁)
    (h₂ : Emb (pos (v ++ y₂)) (size (v ++ y₂)) (chainGraph g) φ₂)
    (hφ : ∀ x < size v, φ₁ x = φ₂ x) : y₁.take (g v.length) = y₂.take (g v.length) := by
  -- one tube, without its last letter, in one chain
  have one : ∀ (y : List Bool) (φ : ℕ → ChainVertex g), y.length = g v.length + 3 →
      Emb (pos (v ++ y)) (size (v ++ y)) (chainGraph g) φ →
      ∃ y' : List Bool, y'.length = g v.length + 2 ∧ y'.take (g v.length) = y.take (g v.length) ∧
        ∃ C, IsChain g C ∧ (∀ x < size (v ++ y'), (φ x).chain <+: C) ∧
          Emb (pos (v ++ y')) (size (v ++ y')) (gr C C.length) fun x => (φ x).val := by
    intro y φ hl h
    obtain ⟨C, hC, hx⟩ := exists_chain (by rw [List.length_append]; omega) h
    have hy : y = y.take (g v.length + 2) ++ [y[g v.length + 2]] := by
      rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
    set y' := y.take (g v.length + 2) with hy'
    have hs := size_append_singleton v y' y[g v.length + 2]
    rw [← hy] at hs
    have hx' : ∀ x < size (v ++ y'), (φ x).chain <+: C := fun x hxs => hx x (by omega)
    refine ⟨y', by rw [hy', List.length_take]; omega, by rw [hy', List.take_take]; congr 1; omega,
      C, hC, hx', ?_⟩
    have h' := h
    rw [hy, ← List.append_assoc] at h'
    have h' := h'.prefix
    exact ⟨fun a b ha hb hab => h'.inj a b ha hb (ChainVertex.eq_of_val hC (hx' a ha) (hx' b hb) hab),
      fun a b ha hb hab => adj_val hC (hx' a ha) (hx' b hb) (h'.adj a b ha hb hab)⟩
  obtain ⟨z₁, hz₁, ht₁, C₁, hC₁, hp₁, he₁⟩ := one y₁ φ₁ hl₁ h₁
  obtain ⟨z₂, hz₂, ht₂, C₂, hC₂, hp₂, he₂⟩ := one y₂ φ₂ hl₂ h₂
  have hs₁ := size_le_append v z₁
  have hs₂ := size_le_append v z₂
  -- the largest chain for `J(v)`
  obtain ⟨a, ha, hmax⟩ := exists_max_image (range (size v)) (fun x => (φ₁ x).chain.length)
    ⟨0, mem_range.2 (by unfold size; omega)⟩
  have ha := mem_range.1 ha
  set C := (φ₁ a).chain with hCdef
  have hC : IsChain g C := (φ₁ a).isChain
  have h2C : 2 ≤ C.length := (φ₁ a).two_le
  have hCC₁ : C <+: C₁ := hp₁ a (by omega)
  have hCC₂ : C <+: C₂ := by rw [hCdef, hφ a ha]; exact hp₂ a (by omega)
  have hvC : ∀ x < size v, (φ₁ x).val ∈ lev C (C.length - 1) := fun x hx => by
    have h1 := hmax x (mem_range.2 hx)
    exact (φ₁ x).val_mem hC (List.prefix_of_prefix_length_le (hp₁ x (by omega)) hCC₁ h1)
      (by omega) (by omega)
  -- a continuation inside the graph of `C`
  have two : ∀ (C' : List Snapshot) (z : List Bool) (ψ : ℕ → ℕ), IsChain g C' → C <+: C' →
      z.length = g v.length + 2 → Emb (pos (v ++ z)) (size (v ++ z)) (gr C' C'.length) ψ →
      (∀ x < size v, ψ x = (φ₁ x).val) → ∃ (y' : List Bool) (ψ' : ℕ → ℕ),
        y'.length = g v.length + 2 ∧ (∀ x < size v, ψ' x = (φ₁ x).val) ∧
        Emb (pos (v ++ y')) (size (v ++ y')) (gr C C.length) ψ' ∧
        z.take (g v.length) = y'.take (g v.length) := by
    intro C' z ψ hC' hCC' hz hψ hv
    have hle := hCC'.length_le
    have hcom := ((hC' C'.length le_rfl).2.2 (C.length - 1) (by omega)).2.2.2
    obtain ⟨y', ψ', hy', hψ', hv', hin⟩ := hcom v z ψ hz hψ fun x hx => by
      rw [hv x hx, ← lev_eq hCC' (by omega)]
      exact hvC x hx
    rw [Nat.sub_add_cancel (by omega)] at hin
    refine ⟨y', ψ', hy', fun x hx => by rw [hv' x hx, hv x hx], ⟨hψ'.inj, fun a b ha hb hab => ?_⟩, ?_⟩
    · rw [gr_eq hCC' le_rfl]
      exact (hC'.adj_iff hle le_rfl (hin a ha) (hin b hb)).2 (hψ'.adj a b ha hb hab)
    · have := take_eq_of_agree (hC' C'.length le_rfl).1 (hz.trans hy'.symm) hψ hψ' fun x hx =>
        (hv' x hx).symm
      rwa [hz, Nat.add_sub_cancel] at this
  obtain ⟨w₁, ψ₁, hw₁, hv₁, hψ₁, e₁⟩ := two C₁ z₁ _ hC₁ hCC₁ hz₁ he₁ fun _ _ => rfl
  obtain ⟨w₂, ψ₂, hw₂, hv₂, hψ₂, e₂⟩ := two C₂ z₂ _ hC₂ hCC₂ hz₂ he₂ fun x hx => by rw [hφ x hx]
  have e₃ := take_eq_of_agree (hC C.length le_rfl).1 (hw₁.trans hw₂.symm) hψ₁ hψ₂ fun x hx => by
    rw [hv₁ x hx, hv₂ x hx]
  rw [hw₁, Nat.add_sub_cancel] at e₃
  rw [← ht₁, ← ht₂, e₁, e₂, e₃]

/-- **Lemma 8**, with the word `c(φ)` of the written proof: an embedding `φ` of `J(v)` in `U(g)` determines
the first `g |v|` letters of every `y` of length `g |v| + 3` such that `φ` extends to `J(vy)`. -/
theorem exists_committed_word (v : List Bool) (φ : ℕ → ChainVertex g) :
    ∃ c : List Bool, c.length = g v.length ∧ ∀ (y : List Bool) (φ' : ℕ → ChainVertex g),
      y.length = g v.length + 3 → Emb (pos (v ++ y)) (size (v ++ y)) (chainGraph g) φ' →
        (∀ x < size v, φ' x = φ x) → c <+: y := by
  by_cases h : ∃ (y : List Bool) (φ' : ℕ → ChainVertex g), y.length = g v.length + 3 ∧
      Emb (pos (v ++ y)) (size (v ++ y)) (chainGraph g) φ' ∧ ∀ x < size v, φ' x = φ x
  · obtain ⟨y₀, φ₀, h1, h2, h3⟩ := h
    refine ⟨y₀.take (g v.length), by rw [List.length_take]; omega, fun y φ' hy hφ' hv => ?_⟩
    rw [commitment h1 hy h2 hφ' fun x hx => (h3 x hx).trans (hv x hx).symm]
    exact List.take_prefix _ _
  · exact ⟨List.replicate (g v.length) false, List.length_replicate,
      fun y φ' hy hφ' hv => absurd ⟨y, φ', hy, hφ', hv⟩ h⟩

end LeastPlanarUniversal
