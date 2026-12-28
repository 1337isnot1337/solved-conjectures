import Conjectures.KrillMinorClass.Basic
import Mathlib.Data.Sym.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The graphs `G` and `Γ`

The construction of Section 3 of the written proof and the two properties of `Γ`, for given label
graphs `J x`. The index type `I` has size `κ`, the set `P` is partitioned by `σ : P → I` into sets
of size `κ⁺`, and `N` is the common vertex type of the labels.
-/

universe u

open Cardinal Set

namespace KrillMinorClass

/-- The labelled vertices of the core: `P` together with the two-element subsets of `P`. -/
abbrev Lab (P : Type u) : Type u := P ⊕ {e : Sym2 P // ¬ e.IsDiag}

/-- The edges `p{p,q}` of the core. -/
def LabAdj {P : Type u} : Lab P → Lab P → Prop
  | Sum.inl p, Sum.inr e => p ∈ e.1
  | Sum.inr e, Sum.inl p => p ∈ e.1
  | _, _ => False

theorem LabAdj.symm {P : Type u} {x y : Lab P} (h : LabAdj x y) : LabAdj y x := by
  rcases x with p | e <;> rcases y with q | f <;> exact h

section

variable {I P N : Type u}

/-- Edges of `G` between vertices outside `{t_α}`: `(x, n)` is the vertex `n` of the label `J x`,
and `(x, r)` is the vertex `x` of the core. -/
def InnerAdj (J : Lab P → SimpleGraph N) (r : N) (a b : Lab P × N) : Prop :=
  (a.1 = b.1 ∧ (J a.1).Adj a.2 b.2) ∨ (a.2 = r ∧ b.2 = r ∧ LabAdj a.1 b.1)

theorem InnerAdj.symm {J : Lab P → SimpleGraph N} {r : N} {a b : Lab P × N}
    (h : InnerAdj J r a b) : InnerAdj J r b a := by
  rcases h with ⟨h, h'⟩ | ⟨h, h', h''⟩
  · exact Or.inl ⟨h.symm, h ▸ h'.symm⟩
  · exact Or.inr ⟨h', h, h''.symm⟩

theorem not_innerAdj_self {J : Lab P → SimpleGraph N} {r : N} (a : Lab P × N) :
    ¬ InnerAdj J r a a := by
  rintro (⟨-, h⟩ | ⟨-, -, h⟩)
  · exact h.ne rfl
  · rcases a with ⟨p | e, n⟩ <;> exact h

/-- The graph `G`; `Sum.inl α` is the vertex `t_α`, which is joined to the vertices `p` of the core
with `σ p = α`. -/
def graphG (J : Lab P → SimpleGraph N) (r : N) (σ : P → I) : SimpleGraph (I ⊕ Lab P × N) where
  Adj
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl α, Sum.inr a => a.2 = r ∧ ∃ p, a.1 = Sum.inl p ∧ σ p = α
    | Sum.inr a, Sum.inl α => a.2 = r ∧ ∃ p, a.1 = Sum.inl p ∧ σ p = α
    | Sum.inr a, Sum.inr b => InnerAdj J r a b
  symm := ⟨by
    rintro (α | a) (β | b) h
    exacts [h, h, h, InnerAdj.symm h]⟩
  loopless := ⟨by
    rintro (α | a) h
    exacts [h, not_innerAdj_self a h]⟩

variable [LinearOrder I]

open Classical in
/-- The vertex of `Γ` that represents `t_α` in the copy with index `i`. If `α = π {j, i}` with
`j < i`, then it is the vertex `(α, j)`, which also represents `t_α` in the copy `j`; otherwise it
is `(α, i)`. -/
noncomputable def glue (π : Sym2 I → I) (i α : I) : I × I :=
  if h : ∃ j, j < i ∧ π s(j, i) = α then (α, h.choose) else (α, i)

theorem glue_cases (π : Sym2 I → I) (i α : I) :
    glue π i α = (α, i) ∨ ∃ j < i, π s(j, i) = α ∧ glue π i α = (α, j) := by
  unfold glue
  split_ifs with h
  · exact Or.inr ⟨h.choose, h.choose_spec.1, h.choose_spec.2, rfl⟩
  · exact Or.inl rfl

theorem glue_fst (π : Sym2 I → I) (i α : I) : (glue π i α).1 = α := by
  rcases glue_cases π i α with h | ⟨j, -, -, h⟩ <;> rw [h]

/-- Any two copies share the vertex `t_α` with `α = π {i, k}`. -/
theorem glue_eq {π : Sym2 I → I} (hπ : Function.Injective π) {i k : I} (hik : i ≠ k) :
    glue π i (π s(i, k)) = glue π k (π s(i, k)) := by
  have key : ∀ i k : I, i < k → glue π i (π s(i, k)) = glue π k (π s(i, k)) := by
    intro i k h
    have h1 : glue π i (π s(i, k)) = (π s(i, k), i) := by
      rcases glue_cases π i (π s(i, k)) with h' | ⟨j, hj, hj', -⟩
      · exact h'
      · rcases Sym2.eq_iff.1 (hπ hj') with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact absurd h1 hj.ne
        · exact absurd (h1 ▸ hj) h.not_gt
    have h2 : glue π k (π s(i, k)) = (π s(i, k), i) := by
      unfold glue
      have hex : ∃ j, j < k ∧ π s(j, k) = π s(i, k) := ⟨i, h, rfl⟩
      rw [dite_eq_left hex]
      have h3 := hπ hex.choose_spec.2
      rcases Sym2.eq_iff.1 h3 with ⟨h4, -⟩ | ⟨h4, -⟩
      · rw [h4]
      · exact absurd h4 hex.choose_spec.1.ne
    rw [h1, h2]
  rcases lt_or_gt_of_ne hik with h | h
  · exact key i k h
  · have := key k i h
    rw [Sym2.eq_swap] at this
    exact this.symm

/-- The graph `Γ`: copies of `G`, one for each `i`, glued along the vertices `glue π i α`.
(Pairs that do not represent any `t_α` are isolated vertices.) -/
def graphΓ (J : Lab P → SimpleGraph N) (r : N) (σ : P → I) (π : Sym2 I → I) :
    SimpleGraph (I × I ⊕ I × Lab P × N) where
  Adj
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl c, Sum.inr a => a.2.2 = r ∧ ∃ p, a.2.1 = Sum.inl p ∧ glue π a.1 (σ p) = c
    | Sum.inr a, Sum.inl c => a.2.2 = r ∧ ∃ p, a.2.1 = Sum.inl p ∧ glue π a.1 (σ p) = c
    | Sum.inr a, Sum.inr b => a.1 = b.1 ∧ InnerAdj J r a.2 b.2
  symm := ⟨by
    rintro (α | a) (β | b) h
    exacts [h, h, h, ⟨h.1.symm, InnerAdj.symm h.2⟩]⟩
  loopless := ⟨by
    rintro (α | a) h
    exacts [h, not_innerAdj_self a.2 h.2]⟩

/-- The copy of `G` with index `i`. -/
noncomputable def copyMap (π : Sym2 I → I) (i : I) : I ⊕ Lab P × N → I × I ⊕ I × Lab P × N
  | Sum.inl α => Sum.inl (glue π i α)
  | Sum.inr a => Sum.inr (i, a)

theorem copyMap_injective (π : Sym2 I → I) (i : I) :
    Function.Injective (copyMap (P := P) (N := N) π i) := by
  rintro (α | a) (β | b) h
  · have h' : glue π i α = glue π i β := Sum.inl.inj h
    rw [← glue_fst π i α, ← glue_fst π i β, h']
  · cases h
  · cases h
  · exact congrArg Sum.inr (Prod.mk.inj (Sum.inr.inj h)).2

theorem copyMap_adj {J : Lab P → SimpleGraph N} {r : N} {σ : P → I} (π : Sym2 I → I) (i : I)
    {a b : I ⊕ Lab P × N} (h : (graphG J r σ).Adj a b) :
    (graphΓ J r σ π).Adj (copyMap π i a) (copyMap π i b) := by
  rcases a with α | a <;> rcases b with β | b
  · exact h
  · obtain ⟨h, p, hp, rfl⟩ := h
    exact ⟨h, p, hp, rfl⟩
  · obtain ⟨h, p, hp, rfl⟩ := h
    exact ⟨h, p, hp, rfl⟩
  · exact ⟨rfl, h⟩

/-- Property (1): after the deletion of fewer than `#I` vertices there is still a copy of `G`. -/
theorem copy_avoiding (hI : ℵ₀ ≤ #I) (J : Lab P → SimpleGraph N) (r : N) (σ : P → I)
    {π : Sym2 I → I} (hπ : Function.Injective π) (X : Set (I × I ⊕ I × Lab P × N)) (hX : #X < #I) :
    (graphG J r σ).IsContained ((graphΓ J r σ π).induce Xᶜ) := by
  classical
  have hex : ∃ i, ∀ a, copyMap π i a ∉ X := by
    by_contra! hc
    choose a ha using hc
    let own : I × I ⊕ I × Lab P × N → I := Sum.elim (fun c => c.2) fun c => c.1
    let F : I → X × ULift.{u} Bool := fun i => (⟨_, ha i⟩, ⟨decide (own (copyMap π i (a i)) = i)⟩)
    have hF : Function.Injective F := by
      intro i k h
      have h1 : copyMap π i (a i) = copyMap π k (a k) :=
        congrArg (fun z : X × ULift.{u} Bool => (z.1 : I × I ⊕ I × Lab P × N)) h
      have h2 : decide (own (copyMap π i (a i)) = i) = decide (own (copyMap π k (a k)) = k) :=
        congrArg (fun z : X × ULift.{u} Bool => z.2.down) h
      by_cases hi : own (copyMap π i (a i)) = i
      · have hk : own (copyMap π k (a k)) = k := by simpa [hi] using h2
        rw [← hi, ← hk, h1]
      · have hk : own (copyMap π k (a k)) ≠ k := by simpa [hi] using h2
        rcases hai : a i with α | b
        · rcases hak : a k with β | b'
          · rw [hai] at h1 hi
            rw [hak] at h1 hk
            have h3 : glue π i α = glue π k β := Sum.inl.inj h1
            have h4 : α = β := by rw [← glue_fst π i α, ← glue_fst π k β, h3]
            subst h4
            rcases glue_cases π i α with h5 | ⟨j, hj, hj', h5⟩
            · exact absurd (congrArg Prod.snd h5) hi
            rcases glue_cases π k α with h6 | ⟨j', hj2, hj2', h6⟩
            · exact absurd (congrArg Prod.snd h6) hk
            have h7 : j = j' := congrArg Prod.snd (h5.symm.trans (h3.trans h6))
            subst h7
            rcases Sym2.eq_iff.1 (hπ (hj'.trans hj2'.symm)) with ⟨-, h⟩ | ⟨h, h'⟩
            · exact h
            · exact h'.trans h
          · rw [hak] at hk
            exact absurd rfl hk
        · rw [hai] at hi
          exact absurd rfl hi
    have h1 := mk_le_of_injective hF
    rw [mk_prod, lift_id, lift_id] at h1
    refine h1.not_gt (mul_lt_of_lt hI hX (lt_of_lt_of_le ?_ hI))
    exact mk_lt_aleph0
  obtain ⟨i, hi⟩ := hex
  exact ⟨⟨⟨fun a => ⟨copyMap π i a, hi a⟩, fun {a b} h => copyMap_adj π i h⟩,
    fun a b h => copyMap_injective π i (congrArg Subtype.val h)⟩⟩

end

section Star

variable {I P N : Type u} [LinearOrder I]

/-- The vertices of the label `J x` in the copy `i`. -/
def block (i : I) (x : Lab P) : Set (I × I ⊕ I × Lab P × N) := {a | ∃ n, a = Sum.inr (i, x, n)}

omit [LinearOrder I] in
theorem block_eq {i j : I} {x y : Lab P} {a : I × I ⊕ I × Lab P × N} (h : a ∈ block i x)
    (h' : a ∈ block j y) : i = j ∧ x = y := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨m, h⟩ := h'
  have := Sum.inr.inj h
  exact ⟨congrArg (·.1) this, congrArg (·.2.1) this⟩

variable {J : Lab P → SimpleGraph N} {r : N} {σ : P → I} {π : Sym2 I → I}

/-- Edges of `Γ` at a vertex of a block other than the root stay in the block. -/
theorem adj_block {i : I} {x : Lab P} {n : N} {b : I × I ⊕ I × Lab P × N}
    (h : (graphΓ J r σ π).Adj (Sum.inr (i, x, n)) b) (hn : n ≠ r) :
    ∃ m, b = Sum.inr (i, x, m) ∧ (J x).Adj n m := by
  rcases b with c | ⟨k, y, m⟩
  · exact absurd h.1 hn
  · obtain ⟨h1, h2⟩ := h
    obtain rfl : i = k := h1
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, -⟩
    · obtain rfl : x = y := h2
      exact ⟨m, rfl, h3⟩
    · exact absurd h2 hn

/-- A connected set that meets a block and avoids its root lies in the block. -/
theorem subset_block {S : Set (I × I ⊕ I × Lab P × N)}
    (hS : ((graphΓ J r σ π).induce S).Connected) {i : I} {x : Lab P} (h : ∃ a ∈ S, a ∈ block i x)
    (hr : Sum.inr (i, x, r) ∉ S) : S ⊆ block i x := by
  refine subset_of_no_cut hS h ?_
  rintro _ ha ⟨n, rfl⟩ b hb hab
  obtain ⟨m, rfl, -⟩ := adj_block hab (fun hn => hr (hn ▸ ha))
  exact ⟨m, rfl⟩

theorem exists_two_neighbours (hP : ∀ p : P, ∃ q q' : P, q ≠ p ∧ q' ≠ p ∧ q ≠ q')
    (x : Lab P) : ∃ z z', z ≠ z' ∧ LabAdj x z ∧ LabAdj x z' := by
  rcases x with p | ⟨e, he⟩
  · obtain ⟨q, q', hq, hq', hqq⟩ := hP p
    refine ⟨Sum.inr ⟨s(p, q), by simpa using hq.symm⟩, Sum.inr ⟨s(p, q'), by simpa using hq'.symm⟩,
      ?_, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    intro h
    exact hqq (Sym2.congr_right.1 (congrArg Subtype.val (Sum.inr.inj h)))
  · induction e using Sym2.ind with
    | _ p q =>
      exact ⟨Sum.inl p, Sum.inl q, fun h => he (by simpa using Sum.inl.inj h),
        Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩

variable {B : I ⊕ Lab P × N → Set (I × I ⊕ I × Lab P × N)}

/-- Statement (a): the branch sets of `J x` all meet one copy of `J x`. -/
theorem exists_block (hcard : #(I × I) + #(I × Lab P) < #N)
    (hanti : ∀ x y, x ≠ y → ¬ IsMinor (J x) (J y))
    (hconn : ∀ x, ∀ D : Set N, D.Subsingleton → ((J x).induce Dᶜ).Connected)
    (hB : IsModel (graphG J r σ) (graphΓ J r σ π) B) (x : Lab P) :
    ∃ j, ∀ n, ∃ a ∈ B (Sum.inr (x, n)), a ∈ block j x := by
  classical
  have hdis : ∀ n m, n ≠ m → Disjoint (B (Sum.inr (x, n))) (B (Sum.inr (x, m))) := fun n m h =>
    hB.disjoint _ _ fun h' => h (congrArg Prod.snd (Sum.inr.inj h'))
  -- one of the branch sets avoids the copies of the core
  let c : (I × I) ⊕ (I × Lab P) → I × I ⊕ I × Lab P × N :=
    Sum.elim Sum.inl fun a => Sum.inr (a.1, a.2, r)
  have h0 : ∃ n₀, ∀ z, c z ∉ B (Sum.inr (x, n₀)) := by
    by_contra! hc
    choose z hz using hc
    have : Function.Injective z := by
      intro n m h
      by_contra hnm
      exact Set.disjoint_left.1 (hdis n m hnm) (hz n) (h ▸ hz m)
    have h1 := mk_le_of_injective this
    rw [mk_sum, lift_id, lift_id] at h1
    exact h1.not_gt hcard
  obtain ⟨n₀, hn₀⟩ := h0
  obtain ⟨a₀, ha₀⟩ := ((connected_iff_cut _ _).1 (hB.connected (Sum.inr (x, n₀)))).1
  obtain ⟨j, y, ha₀b⟩ : ∃ j y, a₀ ∈ block j y := by
    rcases a₀ with d | ⟨j, y, m⟩
    · exact absurd ha₀ (hn₀ (Sum.inl d))
    · exact ⟨j, y, m, rfl⟩
  let D : Set N := {n | Sum.inr (j, y, r) ∈ B (Sum.inr (x, n))}
  have hD : D.Subsingleton := by
    intro n hn m hm
    by_contra hnm
    exact Set.disjoint_left.1 (hdis n m hnm) hn hm
  have hedge : ∀ n m, (J x).Adj n m →
      ∃ a ∈ B (Sum.inr (x, n)), ∃ b ∈ B (Sum.inr (x, m)), (graphΓ J r σ π).Adj a b := fun n m h =>
    hB.edge _ _ (Or.inl ⟨rfl, h⟩)
  have hsub : ∀ n ∈ Dᶜ, B (Sum.inr (x, n)) ⊆ block j y := by
    refine subset_of_no_cut (A := {n | B (Sum.inr (x, n)) ⊆ block j y}) (hconn x D hD)
      ⟨n₀, hn₀ (Sum.inr (j, y)),
        subset_block (hB.connected _) ⟨a₀, ha₀, ha₀b⟩ (hn₀ (Sum.inr (j, y)))⟩ ?_
    intro n hn hnA m hm hnm
    obtain ⟨a, ha, b, hb, hab⟩ := hedge n m hnm
    obtain ⟨k, rfl⟩ := hnA ha
    obtain ⟨k', rfl, -⟩ := adj_block hab (fun h => hn (by rw [h] at ha; exact ha))
    exact subset_block (hB.connected _) ⟨_, hb, k', rfl⟩ hm
  have hmeet : ∀ n, ∃ m, Sum.inr (j, y, m) ∈ B (Sum.inr (x, n)) := by
    intro n
    by_cases hn : n ∈ D
    · exact ⟨r, hn⟩
    · obtain ⟨a, ha⟩ := ((connected_iff_cut _ _).1 (hB.connected (Sum.inr (x, n)))).1
      obtain ⟨m, rfl⟩ := hsub n hn ha
      exact ⟨m, ha⟩
  -- the traces on the block are branch sets of `J x` in `J y`
  have hminor : IsMinor (J x) (J y) := by
    refine ⟨fun n => {m | Sum.inr (j, y, m) ∈ B (Sum.inr (x, n))},
      ⟨fun n => ?_, fun n m hnm => ?_, fun n m hnm => ?_⟩⟩
    · rw [connected_iff_cut]
      refine ⟨hmeet n, ?_⟩
      -- cut off the side that does not contain the root
      have side : ∀ A : Set N, r ∉ A → (∃ a, Sum.inr (j, y, a) ∈ B (Sum.inr (x, n)) ∧ a ∈ A) →
          (∃ b, Sum.inr (j, y, b) ∈ B (Sum.inr (x, n)) ∧ b ∉ A) →
          ∃ a, Sum.inr (j, y, a) ∈ B (Sum.inr (x, n)) ∧ a ∈ A ∧
            ∃ b, Sum.inr (j, y, b) ∈ B (Sum.inr (x, n)) ∧ b ∉ A ∧ (J y).Adj a b := by
        rintro A hrA ⟨a, ha, haA⟩ ⟨b, hb, hbA⟩
        obtain ⟨_, hc, ⟨c, hcA, rfl⟩, d, hd, hdA, hcd⟩ :=
          ((connected_iff_cut _ _).1 (hB.connected (Sum.inr (x, n)))).2
            {z | ∃ m ∈ A, z = Sum.inr (j, y, m)} ⟨_, ha, a, haA, rfl⟩ ⟨_, hb, by
              rintro ⟨m, hm, h⟩
              have : b = m := congrArg (·.2.2) (Sum.inr.inj h)
              exact hbA (this ▸ hm)⟩
        obtain ⟨d', rfl, hcd'⟩ := adj_block hcd (fun h => hrA (h ▸ hcA))
        exact ⟨c, hc, hcA, d', hd, fun h => hdA ⟨d', h, rfl⟩, hcd'⟩
      rintro A ⟨a, ha, haA⟩ ⟨b, hb, hbA⟩
      by_cases hrA : r ∈ A
      · obtain ⟨c, hc, hcA, d, hd, hdA, hcd⟩ := side Aᶜ (fun h => h hrA) ⟨b, hb, hbA⟩
          ⟨a, ha, fun h => h haA⟩
        exact ⟨d, hd, not_not.1 hdA, c, hc, hcA, hcd.symm⟩
      · exact side A hrA ⟨a, ha, haA⟩ ⟨b, hb, hbA⟩
    · rw [Set.disjoint_left]
      exact fun a ha hb => Set.disjoint_left.1 (hdis n m hnm) ha hb
    · have key : ∀ n m, (J x).Adj n m → n ∉ D →
          ∃ a, Sum.inr (j, y, a) ∈ B (Sum.inr (x, n)) ∧
            ∃ b, Sum.inr (j, y, b) ∈ B (Sum.inr (x, m)) ∧ (J y).Adj a b := by
        intro n m hnm hn
        obtain ⟨a, ha, b, hb, hab⟩ := hedge n m hnm
        obtain ⟨k, rfl⟩ := hsub n hn ha
        obtain ⟨k', rfl, h⟩ := adj_block hab (fun h => hn (by rw [h] at ha; exact ha))
        exact ⟨k, ha, k', hb, h⟩
      by_cases hn : n ∈ D
      · obtain ⟨a, ha, b, hb, hab⟩ := key m n hnm.symm fun hm => hnm.ne (hD hn hm)
        exact ⟨b, hb, a, ha, hab.symm⟩
      · exact key n m hnm hn
  obtain rfl : x = y := by
    by_contra hxy
    exact hanti x y hxy hminor
  refine ⟨j, fun n => ?_⟩
  obtain ⟨m, hm⟩ := hmeet n
  exact ⟨_, hm, m, rfl⟩

/-- Claim 1: the branch set of a labelled vertex `x` contains a copy of `x`. -/
theorem exists_root (hP : ∀ p : P, ∃ q q' : P, q ≠ p ∧ q' ≠ p ∧ q ≠ q')
    (hcard : #(I × I) + #(I × Lab P) < #N)
    (hanti : ∀ x y, x ≠ y → ¬ IsMinor (J x) (J y))
    (hconn : ∀ x, ∀ D : Set N, D.Subsingleton → ((J x).induce Dᶜ).Connected)
    (hB : IsModel (graphG J r σ) (graphΓ J r σ π) B) (x : Lab P) :
    ∃ i, Sum.inr (i, x, r) ∈ B (Sum.inr (x, r)) := by
  obtain ⟨j, hj⟩ := exists_block hcard hanti hconn hB x
  refine ⟨j, ?_⟩
  by_contra hr
  have hsub := subset_block (hB.connected _) (hj r) hr
  have key : ∀ z, LabAdj x z → Sum.inr (j, x, r) ∈ B (Sum.inr (z, r)) := by
    intro z hz
    by_contra hrz
    obtain ⟨a, ha, b, hb, hab⟩ := hB.edge (Sum.inr (x, r)) (Sum.inr (z, r)) (Or.inr ⟨rfl, rfl, hz⟩)
    obtain ⟨n, rfl⟩ := hsub ha
    obtain ⟨m, rfl, -⟩ := adj_block hab (fun h => hr (h ▸ ha))
    have hz' := subset_block (hB.connected _) ⟨_, hb, m, rfl⟩ hrz
    obtain ⟨k, hk⟩ := exists_block hcard hanti hconn hB z
    obtain ⟨c, hc, hck⟩ := hk r
    have := (block_eq (hz' hc) hck).2
    subst this
    rcases x with p | e <;> exact hz
  obtain ⟨z, z', hzz, hz, hz'⟩ := exists_two_neighbours hP x
  exact Set.disjoint_left.1 (hB.disjoint (Sum.inr (z, r)) (Sum.inr (z', r))
    fun h => hzz (congrArg Prod.fst (Sum.inr.inj h))) (key z hz) (key z' hz')

/-- Statement (∗): the branch sets of a `G` minor in `Γ` contain all vertices `t_α` of one copy, each
in the branch set with the same name. -/
theorem exists_index (hI : ℵ₀ ≤ #I) (hσ : ∀ α, #I < #(σ ⁻¹' {α}))
    (hcard : #(I × I) + #(I × Lab P) < #N)
    (hanti : ∀ x y, x ≠ y → ¬ IsMinor (J x) (J y))
    (hconn : ∀ x, ∀ D : Set N, D.Subsingleton → ((J x).induce Dᶜ).Connected)
    (hB : IsModel (graphG J r σ) (graphΓ J r σ π) B) :
    ∃ i, ∀ α, Sum.inl (glue π i α) ∈ B (Sum.inl α) := by
  classical
  have hII : #(I × I) = #I := by rw [mk_prod, lift_id, mul_eq_self hI]
  have : Infinite I := infinite_iff.2 hI
  -- a set of size at most `κ` does not contain a fibre of `σ`; two points are left
  have htwo : ∀ (Q : Set P), #Q ≤ #I → ∀ α, ∃ p p', p ≠ p' ∧ p ∉ Q ∧ p' ∉ Q ∧ σ p = α ∧ σ p' = α := by
    intro Q hQ α
    have h1 : ∀ Q : Set P, #Q ≤ #I → ∃ p ∉ Q, σ p = α := by
      intro Q hQ
      by_contra! hc
      refine (hσ α).not_ge ((mk_le_mk_of_subset fun p hp => ?_).trans hQ)
      by_contra h
      exact hc p h hp
    obtain ⟨p, hp, hpα⟩ := h1 Q hQ
    obtain ⟨p', hp', hpα'⟩ := h1 (insert p Q) ((mk_insert_le).trans
      (add_le_of_le hI hQ (one_le_aleph0.trans hI)))
    exact ⟨p, p', fun h => hp' (Or.inl h.symm), hp, fun h => hp' (Or.inr h), hpα, hpα'⟩
  have hP : ∀ p : P, ∃ q q' : P, q ≠ p ∧ q' ≠ p ∧ q ≠ q' := by
    intro p
    obtain ⟨q, q', h, h1, h2, -⟩ := htwo {p} (by simpa using one_le_aleph0.trans hI)
      (Classical.arbitrary I)
    exact ⟨q, q', h1, h2, h⟩
  choose i hi using exists_root hP hcard hanti hconn hB
  have hUdis : ∀ x y, x ≠ y → Disjoint (B (Sum.inr (x, r))) (B (Sum.inr (y, r))) := fun x y h =>
    hB.disjoint _ _ fun h' => h (congrArg Prod.fst (Sum.inr.inj h'))
  -- the labelled vertices whose branch sets contain glued vertices
  let E : Set (Lab P) := {x | ∃ c, Sum.inl c ∈ B (Sum.inr (x, r))}
  have hE : #E ≤ #I := by
    rw [← hII]
    choose c hc using fun x : E => x.2
    refine mk_le_of_injective (f := c) fun x y h => Subtype.ext ?_
    by_contra hxy
    exact Set.disjoint_left.1 (hUdis _ _ hxy) (hc x) (h ▸ hc y)
  -- the other branch sets stay in one copy
  have hcopy : ∀ x, x ∉ E → B (Sum.inr (x, r)) ⊆ {a | ∃ b, a = Sum.inr (i x, b)} := by
    intro x hx
    refine subset_of_no_cut (hB.connected _) ⟨_, hi x, _, rfl⟩ ?_
    rintro _ ha ⟨a, rfl⟩ (c | ⟨k, b⟩) hb hab
    · exact absurd ⟨c, hb⟩ hx
    · obtain rfl : i x = k := hab.1
      exact ⟨b, rfl⟩
  have hsame : ∀ x y, x ∉ E → y ∉ E → LabAdj x y → i x = i y := by
    intro x y hx hy hxy
    obtain ⟨a, ha, b, hb, hab⟩ := hB.edge (Sum.inr (x, r)) (Sum.inr (y, r)) (Or.inr ⟨rfl, rfl, hxy⟩)
    obtain ⟨a, rfl⟩ := hcopy x hx ha
    obtain ⟨b, rfl⟩ := hcopy y hy hb
    exact hab.1
  -- the complement of `P'`
  let Q : Set P := {p | Sum.inl p ∈ E ∨ ∃ e, Sum.inr e ∈ E ∧ p ∈ e.1}
  have hQ : #Q ≤ #I := by
    let S : Lab P → Set P := fun x => {p | x = Sum.inl p ∨ ∃ e, x = Sum.inr e ∧ p ∈ e.1}
    have hS : ∀ x, #(S x) ≤ #I := by
      intro x
      refine le_trans (Set.Countable.le_aleph0 (Set.Finite.countable ?_)) hI
      rcases x with p | ⟨e, he⟩
      · refine (finite_singleton p).subset ?_
        rintro q (h | ⟨e, h, -⟩)
        · exact (Sum.inl.inj h).symm
        · cases h
      · induction e using Sym2.ind with
        | _ a b =>
          refine (Set.toFinite {a, b}).subset ?_
          rintro q (h | ⟨e, h, hq⟩)
          · cases h
          · rw [← Sum.inr.inj h] at hq
            exact Sym2.mem_iff.1 hq
    have hsub : Q ⊆ ⋃ x : E, S x := by
      rintro p (h | ⟨e, h, hp⟩)
      · exact mem_iUnion.2 ⟨⟨_, h⟩, Or.inl rfl⟩
      · exact mem_iUnion.2 ⟨⟨_, h⟩, Or.inr ⟨e, rfl, hp⟩⟩
    refine (mk_le_mk_of_subset hsub).trans ((mk_iUnion_le _).trans ?_)
    exact mul_le_of_le hI hE (ciSup_le' fun x => hS x)
  have hpq : ∀ p, p ∉ Q → ∀ e : {e : Sym2 P // ¬ e.IsDiag}, p ∈ e.1 →
      i (Sum.inr e) = i (Sum.inl p) := by
    intro p hp e hpe
    exact hsame _ _ (fun h => hp (Or.inr ⟨e, h, hpe⟩)) (fun h => hp (Or.inl h)) hpe
  obtain ⟨p₀, -, -, hp₀, -⟩ := htwo Q hQ (Classical.arbitrary I)
  have hi₀ : ∀ p, p ∉ Q → i (Sum.inl p) = i (Sum.inl p₀) := by
    intro p hp
    by_cases h : p = p₀
    · rw [h]
    · have he : ¬ (s(p, p₀)).IsDiag := by simpa using h
      rw [← hpq p hp ⟨_, he⟩ (Sym2.mem_mk_left _ _), ← hpq p₀ hp₀ ⟨_, he⟩ (Sym2.mem_mk_right _ _)]
  generalize i (Sum.inl p₀) = k at hi₀
  -- (1) of the written proof
  have hroot : ∀ p, p ∉ Q → Sum.inr (k, Sum.inl p, r) ∈ B (Sum.inr (Sum.inl p, r)) := by
    intro p hp
    have h := hi (Sum.inl p)
    rwa [hi₀ p hp] at h
  have hroot' : ∀ p, p ∉ Q → ∀ e : {e : Sym2 P // ¬ e.IsDiag}, p ∈ e.1 →
      Sum.inr (k, Sum.inr e, r) ∈ B (Sum.inr (Sum.inr e, r)) := by
    intro p hp e hpe
    have h := hi (Sum.inr e)
    rwa [hpq p hp e hpe, hi₀ p hp] at h
  -- the neighbours of the root outside its block
  have hnb : ∀ p n b, (graphΓ J r σ π).Adj (Sum.inr (k, Sum.inl p, n)) b →
      b ∈ block k (Sum.inl p) ∨ b = Sum.inl (glue π k (σ p)) ∨
        ∃ e : {e : Sym2 P // ¬ e.IsDiag}, p ∈ e.1 ∧ b = Sum.inr (k, Sum.inr e, r) := by
    rintro p n (c | ⟨k', y, m⟩) h
    · obtain ⟨-, q, hq, hc⟩ := h
      obtain rfl : p = q := Sum.inl.inj hq
      exact Or.inr (Or.inl (congrArg Sum.inl hc.symm))
    · obtain ⟨h1, h2⟩ := h
      obtain rfl : k = k' := h1
      rcases h2 with ⟨h2, -⟩ | ⟨-, h3, h4⟩
      · obtain rfl : Sum.inl p = y := h2
        exact Or.inl ⟨m, rfl⟩
      · obtain rfl : m = r := h3
        rcases y with q | e
        · exact h4.elim
        · exact Or.inr (Or.inr ⟨e, h4, rfl⟩)
  have hU : ∀ p, p ∉ Q → B (Sum.inr (Sum.inl p, r)) ⊆ block k (Sum.inl p) := by
    intro p hp
    refine subset_of_no_cut (hB.connected _) ⟨_, hroot p hp, r, rfl⟩ ?_
    rintro _ ha ⟨n, rfl⟩ b hb hab
    rcases hnb p n b hab with h | rfl | ⟨e, hpe, rfl⟩
    · exact h
    · exact absurd (Or.inl ⟨_, hb⟩) hp
    · exact absurd (hroot' p hp e hpe)
        (Set.disjoint_left.1 (hUdis (Sum.inl p) (Sum.inr e) (by simp)) hb)
  -- Claim 2
  refine ⟨k, fun α => ?_⟩
  obtain ⟨p, p', hpp, hp, hp', hpα, hpα'⟩ := htwo Q hQ α
  have htdis : ∀ x, Disjoint (B (Sum.inl α)) (B (Sum.inr (x, r))) := fun x =>
    hB.disjoint _ _ (by simp)
  have hedge : ∀ q, σ q = α → ∃ a ∈ B (Sum.inl α), ∃ b ∈ B (Sum.inr (Sum.inl q, r)),
      (graphΓ J r σ π).Adj a b := fun q hq =>
    hB.edge (Sum.inl α) (Sum.inr (Sum.inl q, r)) ⟨rfl, q, rfl, hq⟩
  have havoid : ∀ a ∈ B (Sum.inl α), a ∉ block k (Sum.inl p) := by
    intro a ha hab
    have hrt : Sum.inr (k, Sum.inl p, r) ∉ B (Sum.inl α) := fun h =>
      Set.disjoint_left.1 (htdis _) h (hroot p hp)
    have hsub := subset_block (hB.connected _) ⟨a, ha, hab⟩ hrt
    obtain ⟨c, hc, d, hd, hcd⟩ := hedge p' hpα'
    obtain ⟨n, rfl⟩ := hsub hc
    obtain ⟨m, rfl, -⟩ := adj_block hcd (fun h => hrt (h ▸ hc))
    exact hpp (Sum.inl.inj (block_eq ⟨m, rfl⟩ (hU p' hp' hd)).2)
  obtain ⟨a, ha, b, hb, hab⟩ := hedge p hpα
  obtain ⟨n, rfl⟩ := hU p hp hb
  rcases hnb p n a hab.symm with h | rfl | ⟨e, hpe, rfl⟩
  · exact absurd h (havoid a ha)
  · rwa [hpα] at ha
  · exact absurd (hroot' p hp e hpe) (Set.disjoint_left.1 (htdis _) ha)

/-- Property (2): two disjoint subgraphs of `Γ` do not both contain `G` as a minor. -/
theorem not_disjoint (hI : ℵ₀ ≤ #I) (hπ : Function.Injective π) (hσ : ∀ α, #I < #(σ ⁻¹' {α}))
    (hcard : #(I × I) + #(I × Lab P) < #N)
    (hanti : ∀ x y, x ≠ y → ¬ IsMinor (J x) (J y))
    (hconn : ∀ x, ∀ D : Set N, D.Subsingleton → ((J x).induce Dᶜ).Connected)
    (H H' : (graphΓ J r σ π).Subgraph) (h : IsMinor (graphG J r σ) H.coe)
    (h' : IsMinor (graphG J r σ) H'.coe) : ¬ Disjoint H.verts H'.verts := by
  have key : ∀ H : (graphΓ J r σ π).Subgraph, IsMinor (graphG J r σ) H.coe →
      ∃ i, ∀ α, Sum.inl (glue π i α) ∈ H.verts := by
    rintro H ⟨B, hB⟩
    obtain ⟨i, hi⟩ := exists_index hI hσ hcard hanti hconn (hB.image H.hom Subtype.val_injective)
    refine ⟨i, fun α => ?_⟩
    obtain ⟨a, -, ha⟩ := hi α
    exact ha ▸ a.2
  obtain ⟨i, hi⟩ := key H h
  obtain ⟨k, hk⟩ := key H' h'
  rw [Set.disjoint_left]
  intro hd
  by_cases hik : i = k
  · subst hik
    exact hd (hi i) (hk i)
  · have h1 := hk (π s(i, k))
    rw [← glue_eq hπ hik] at h1
    exact hd (hi _) h1

end Star

end KrillMinorClass
