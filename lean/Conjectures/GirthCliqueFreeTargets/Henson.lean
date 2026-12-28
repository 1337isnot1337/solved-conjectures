import Conjectures.GirthCliqueFreeTargets.Filtration
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.Finset

/-!
# Henson's countable universal triangle-free graph

`IsHenson R` says that `R` is countable, triangle-free and has the extension property for finite
sets. This property characterizes Henson's graph. `hensonGraph` is a concrete such graph on `ℕ`, and
`IsHenson.nonempty_embedding` shows that every countable triangle-free graph is an induced subgraph.
-/

namespace GirthCliqueFreeTargets

universe u v

/-- `R` is a copy of Henson's universal triangle-free graph: it is countable and triangle-free, and
for disjoint finite sets `A` and `B` of vertices with `A` independent there is a vertex outside
`A ∪ B` that is adjacent to all of `A` and to nothing in `B`. -/
structure IsHenson {W : Type u} (R : SimpleGraph W) : Prop where
  countable : Countable W
  cliqueFree : R.CliqueFree 3
  extension : ∀ A B : Finset W, Disjoint A B → (∀ a ∈ A, ∀ b ∈ A, ¬ R.Adj a b) →
    ∃ v, v ∉ A ∧ v ∉ B ∧ (∀ a ∈ A, R.Adj v a) ∧ ∀ b ∈ B, ¬ R.Adj v b

lemma not_triangle {V : Type u} {G : SimpleGraph V} (hG : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  exact hG {a, b, c} (SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)

/-- Every countable triangle-free graph is an induced subgraph of Henson's graph. -/
theorem IsHenson.nonempty_embedding {W : Type u} {R : SimpleGraph W} (hR : IsHenson R)
    {V : Type v} [Countable V] {G : SimpleGraph V} (hG : G.CliqueFree 3) : Nonempty (G ↪g R) := by
  classical
  obtain ⟨t, ht, hfin⟩ := exists_countable_order V
  obtain ⟨w₀, -⟩ := hR.extension ∅ ∅ (by simp) (by simp)
  let P : ∀ x, (∀ y, t y x → W) → W → Prop := fun x g v =>
    ∀ y (hy : t y x), v ≠ g y hy ∧ (R.Adj v (g y hy) ↔ G.Adj x y)
  let φ : V → W := ht.wf.fix fun x g => if h : ∃ v, P x g v then h.choose else w₀
  have hφ : ∀ x, (∃ v, P x (fun y _ => φ y) v) → P x (fun y _ => φ y) (φ x) := by
    intro x h
    have : φ x = if h : ∃ v, P x (fun y _ => φ y) v then h.choose else w₀ := ht.wf.fix_eq _ x
    rw [this, dite_eq_left h]
    exact h.choose_spec
  have main : ∀ x, P x (fun y _ => φ y) (φ x) := by
    intro x
    induction x using ht.wf.induction with
    | h x ih =>
      have key : ∀ y, t y x → ∀ z, t z x → y ≠ z → φ y ≠ φ z ∧ (R.Adj (φ y) (φ z) ↔ G.Adj y z) := by
        intro y hy z hz hyz
        rcases trichotomous_of t y z with h | h | h
        · have := ih z hz y h
          exact ⟨this.1.symm, by rw [R.adj_comm, G.adj_comm]; exact this.2⟩
        · exact absurd h hyz
        · exact ih y hy z h
      apply hφ
      let A := (hfin x).toFinset.filter fun y => G.Adj x y
      let B := (hfin x).toFinset.filter fun y => ¬ G.Adj x y
      have hA : ∀ y, y ∈ A ↔ t y x ∧ G.Adj x y := fun y => by simp [A]
      have hB : ∀ y, y ∈ B ↔ t y x ∧ ¬ G.Adj x y := fun y => by simp [B]
      have hdisj : Disjoint (A.image φ) (B.image φ) := by
        rw [Finset.disjoint_left]
        intro w hw hw'
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
        obtain ⟨z, hz, hyz⟩ := Finset.mem_image.1 hw'
        rw [hA] at hy
        rw [hB] at hz
        exact (key z hz.1 y hy.1 (by rintro rfl; exact hz.2 hy.2)).1 hyz
      have hind : ∀ a ∈ A.image φ, ∀ b ∈ A.image φ, ¬ R.Adj a b := by
        intro a ha b hb hab
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hb
        rw [hA] at hy hz
        have hyz : y ≠ z := by rintro rfl; exact R.irrefl hab
        exact not_triangle hG hy.2 hz.2 ((key y hy.1 z hz.1 hyz).2.1 hab)
      obtain ⟨v, h1, h2, h3, h4⟩ := hR.extension _ _ hdisj hind
      refine ⟨v, fun y hy => ?_⟩
      by_cases hxy : G.Adj x y
      · have hy' := Finset.mem_image_of_mem φ ((hA y).2 ⟨hy, hxy⟩)
        exact ⟨fun h => h1 (h ▸ hy'), by simp [hxy, h3 _ hy']⟩
      · have hy' := Finset.mem_image_of_mem φ ((hB y).2 ⟨hy, hxy⟩)
        exact ⟨fun h => h2 (h ▸ hy'), by simp [hxy, h4 _ hy']⟩
  have key : ∀ x y, x ≠ y → φ x ≠ φ y ∧ (R.Adj (φ x) (φ y) ↔ G.Adj x y) := by
    intro x y hxy
    rcases trichotomous_of t x y with h | h | h
    · have := main y x h
      exact ⟨this.1.symm, by rw [R.adj_comm, G.adj_comm]; exact this.2⟩
    · exact absurd h hxy
    · exact main x y h
  refine ⟨⟨⟨φ, fun x y h => by_contra fun hxy => (key x y hxy).1 h⟩, ?_⟩⟩
  intro x y
  by_cases hxy : x = y
  · subst hxy; simp
  · exact (key x y hxy).2

/-- The `n`-th finite set in an enumeration of the finite sets of natural numbers in which every set
occurs infinitely often, cut down to the elements less than `n`. -/
def code (n : ℕ) : Finset ℕ :=
  ((Encodable.decode (α := Finset ℕ) n.unpair.1).getD ∅).filter (· < n)

lemma lt_of_mem_code {n m : ℕ} (h : m ∈ code n) : m < n := (Finset.mem_filter.1 h).2

lemma exists_code (A : Finset ℕ) (N : ℕ) : ∃ n, N ≤ n ∧ (∀ a ∈ A, a < n) ∧ code n = A := by
  let k := max N (A.sup id + 1)
  have hk : k ≤ Nat.pair (Encodable.encode A) k := Nat.right_le_pair _ _
  have hA : ∀ a ∈ A, a < Nat.pair (Encodable.encode A) k := fun a ha =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) ((le_max_right _ _).trans hk)
  refine ⟨Nat.pair (Encodable.encode A) k, (le_max_left _ _).trans hk, hA, ?_⟩
  simp only [code, Nat.unpair_pair, Encodable.encodek, Option.getD_some]
  exact Finset.filter_eq_self.2 hA

open Classical in
/-- The neighbours of `n` below `n`: the set `code n` if it is independent so far. -/
noncomputable def lower (n : ℕ) : Finset ℕ :=
  if ∀ a ∈ code n, ∀ b : code n, a ∉ lower b.1 then code n else ∅
termination_by n
decreasing_by all_goals exact lt_of_mem_code (Subtype.property _)

lemma lower_subset (n : ℕ) : lower n ⊆ code n := by
  rw [lower]; split_ifs <;> simp

lemma lower_indep {n a b : ℕ} (ha : a ∈ lower n) (hb : b ∈ lower n) : a ∉ lower b := by
  rw [lower] at ha hb
  split_ifs at ha hb with h
  · exact h a ha ⟨b, hb⟩
  · simp at ha

/-- A concrete copy of Henson's graph on the natural numbers. -/
noncomputable def hensonGraph : SimpleGraph ℕ where
  Adj m n := m ∈ lower n ∨ n ∈ lower m
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun n h => by
    have := lt_of_mem_code (lower_subset n (h.elim id id)); omega⟩

lemma hensonGraph_adj {m n : ℕ} : hensonGraph.Adj m n ↔ m ∈ lower n ∨ n ∈ lower m := Iff.rfl

lemma hensonGraph_adj_of_lt {m n : ℕ} (h : m < n) : hensonGraph.Adj m n ↔ m ∈ lower n := by
  refine or_iff_left fun h' => ?_
  have := lt_of_mem_code (lower_subset _ h'); omega

theorem isHenson_hensonGraph : IsHenson hensonGraph where
  countable := inferInstance
  cliqueFree := by
    have key : ∀ a b c, a < b → b < c → hensonGraph.Adj a b → hensonGraph.Adj a c →
        hensonGraph.Adj b c → False := by
      intro a b c hab hbc h1 h2 h3
      rw [hensonGraph_adj_of_lt] at h1 h2 h3 <;> try omega
      exact lower_indep h2 h3 h1
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
    have h1 := hab.ne
    have h2 := hac.ne
    have h3 := hbc.ne
    rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
      rcases lt_or_gt_of_ne h3 with h3 | h3
    · exact key _ _ _ h1 h3 hab hac hbc
    · exact key _ _ _ h2 h3 hac hab hbc.symm
    · omega
    · exact key _ _ _ h2 h1 hac.symm hbc.symm hab
    · exact key _ _ _ h1 h2 hab.symm hbc hac
    · omega
    · exact key _ _ _ h3 h2 hbc hab.symm hac.symm
    · exact key _ _ _ h3 h1 hbc.symm hac.symm hab.symm
  extension := by
    intro A B hAB hA
    obtain ⟨n, hn, hlt, hcode⟩ := exists_code A (B.sup id + 1)
    have hB : ∀ b ∈ B, b < n := fun b hb =>
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hb)) hn
    have hlow : lower n = A := by
      rw [lower, ite_eq_left, hcode]
      rintro a ha ⟨b, hb⟩ hab
      rw [hcode] at ha hb
      exact hA a ha b hb (Or.inl hab)
    refine ⟨n, fun h => (hlt n h).false, fun h => (hB n h).false, fun a ha => ?_, fun b hb h => ?_⟩
    · exact Or.inr (hlow ▸ ha)
    · rw [hensonGraph.adj_comm, hensonGraph_adj_of_lt (hB b hb), hlow] at h
      exact Finset.disjoint_left.1 hAB h hb

end GirthCliqueFreeTargets
