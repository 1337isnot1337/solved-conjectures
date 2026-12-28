import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Filtrations of uncountable graphs

Section 1 of the written proof. `exists_filtration` cuts an uncountable set into smaller pieces
along sets that are closed under a countable-valued operation `S`. It is applied to
`shortPaths G n`, for which the closed sets are the `n`-convex sets, and to common neighbourhoods.

`exists_glue` joins well-orders of the pieces, and `exists_greedy` is the greedy colouring.
-/

open Set Cardinal

namespace GirthCliqueFreeTargets

universe u v

section Closure

variable {V : Type u} (S : V → V → Set V)

/-- `A` is closed under the set-valued binary operation `S`. -/
def Closed (A : Set V) : Prop := ∀ x ∈ A, ∀ y ∈ A, S x y ⊆ A

/-- The closure of a set under `S`. -/
inductive Cl (A : Set V) : V → Prop
  | base {x} : x ∈ A → Cl A x
  | step {x y z} : Cl A x → Cl A y → z ∈ S x y → Cl A z

variable {S}

lemma closed_cl (A : Set V) : Closed S {x | Cl S A x} := fun _ hx _ hy _ hz => Cl.step hx hy hz

lemma cl_mono {A B : Set V} (h : A ⊆ B) {x : V} (hx : Cl S A x) : Cl S B x := by
  induction hx with
  | base hx => exact .base (h hx)
  | step _ _ hz ih₁ ih₂ => exact .step ih₁ ih₂ hz

lemma mk_cl_le (hS : ∀ x y, (S x y).Countable) (A : Set V) :
    #{x | Cl S A x} ≤ max #A ℵ₀ := by
  let F : ℕ → Set V := fun n =>
    Nat.rec (motive := fun _ => Set V) A (fun _ B => B ∪ ⋃ p : B × B, S p.1 p.2) n
  have hF : ∀ n, #↥(F n) ≤ max #A ℵ₀ := by
    intro n
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      have hinf : ℵ₀ ≤ max #A ℵ₀ := le_max_right _ _
      refine (mk_union_le _ _).trans ((add_le_add ih ?_).trans (add_eq_self hinf).le)
      refine (mk_iUnion_le _).trans ?_
      refine (mul_le_mul' (?_ : _ ≤ max #A ℵ₀) (?_ : _ ≤ max #A ℵ₀)).trans (mul_eq_self hinf).le
      · rw [mk_prod]
        simp only [lift_id]
        exact (mul_le_mul' ih ih).trans (mul_eq_self hinf).le
      · exact ciSup_le' fun p => ((le_aleph0_iff_set_countable).2 (hS _ _)).trans hinf
  have hmono : Monotone F := monotone_nat_of_le_succ fun n => subset_union_left
  have hsub : {x | Cl S A x} ⊆ ⋃ n, F n := by
    intro x hx
    induction hx with
    | base hx => exact mem_iUnion.2 ⟨0, hx⟩
    | @step x y z _ _ hz ih₁ ih₂ =>
      obtain ⟨m, hm⟩ := mem_iUnion.1 ih₁
      obtain ⟨n, hn⟩ := mem_iUnion.1 ih₂
      refine mem_iUnion.2 ⟨max m n + 1, Or.inr (mem_iUnion.2 ⟨(⟨x, ?_⟩, ⟨y, ?_⟩), hz⟩)⟩
      · exact hmono (le_max_left _ _) hm
      · exact hmono (le_max_right _ _) hn
  have hinf : ℵ₀ ≤ max #A ℵ₀ := le_max_right _ _
  have h1 := mk_iUnion_le_lift.{u, 0} F
  rw [lift_uzero, mk_nat, lift_aleph0] at h1
  refine (mk_le_mk_of_subset hsub).trans (h1.trans ?_)
  refine (mul_le_mul' hinf (ciSup_le' fun n => ?_)).trans (mul_eq_self hinf).le
  rw [lift_uzero]
  exact hF n

/-- An uncountable set has a filtration by closed sets. The set `A_α` of the written proof is
`{v | r v < α}`, and the pieces are the fibres of `r`. -/
theorem exists_filtration (hS : ∀ x y, (S x y).Countable) (hV : ℵ₀ < #V) :
    ∃ (ι : Type u) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (r : V → ι),
      (∀ α, Closed S {v | r v < α}) ∧ (∀ α, Closed S {v | r v ≤ α}) ∧
        ∀ α, #{v // r v = α} < #V := by
  let ι := (#V).ord.ToType
  have hι : #ι = #V := mk_ord_toType _
  obtain ⟨e⟩ := Cardinal.eq.1 hι
  let B : ι → Set V := fun α => {x | Cl S (e '' Iic α) x}
  have hB : Monotone B := fun α β h x hx => cl_mono (image_mono (Iic_subset_Iic.2 h)) hx
  have hne : ∀ v, {α | v ∈ B α}.Nonempty := fun v => ⟨e.symm v, .base ⟨e.symm v, by simp⟩⟩
  let r : V → ι := fun v => wellFounded_lt.min {α | v ∈ B α} (hne v)
  have hr : ∀ v α, r v ≤ α ↔ v ∈ B α := fun v α =>
    ⟨fun h => hB h (wellFounded_lt.min_mem _ (hne v)),
      fun h => WellFoundedLT.min_le (s := {α | v ∈ B α}) h⟩
  refine ⟨ι, inferInstance, inferInstance, r, fun α x hx y hy z hz => ?_, fun α => ?_, fun α => ?_⟩
  · have h1 : x ∈ B (max (r x) (r y)) := (hr _ _).1 (le_max_left _ _)
    have h2 : y ∈ B (max (r x) (r y)) := (hr _ _).1 (le_max_right _ _)
    exact ((hr _ _).2 (closed_cl _ _ h1 _ h2 hz)).trans_lt (max_lt hx hy)
  · simp only [hr]
    exact closed_cl _
  · have h1 : #{v // r v = α} ≤ #↥(B α) := mk_le_mk_of_subset fun v hv => (hr v α).1 (le_of_eq hv)
    refine h1.trans_lt ((mk_cl_le hS _).trans_lt (max_lt ?_ hV))
    refine mk_image_le.trans_lt ?_
    have h2 : #(Iio α) < #V := by
      have := mk_Iio_lt α (by simp [ι])
      rwa [hι] at this
    have h3 : (Iic α) = Iio α ∪ {α} := by ext x; exact le_iff_lt_or_eq (a := x) (b := α)
    rw [h3]
    refine (mk_union_le _ _).trans_lt (add_lt_of_lt hV.le h2 ?_)
    rw [mk_singleton]
    exact one_lt_aleph0.trans hV

end Closure

/-- Well-orders of the fibres of `r` are put one after another. -/
lemma exists_glue {V : Type u} {ι : Type v} [LinearOrder ι] [WellFoundedLT ι] (r : V → ι)
    (s : ∀ α, {v // r v = α} → {v // r v = α} → Prop) (hs : ∀ α, IsWellOrder _ (s α)) :
    ∃ t : V → V → Prop, IsWellOrder V t ∧ (∀ x y, r x < r y → t x y) ∧
      (∀ x y, t x y → r x ≤ r y) ∧ ∀ α (x y : {v // r v = α}), t x y ↔ s α x y := by
  let t : V → V → Prop := fun x y => r x < r y ∨ ∃ h : r x = r y, s (r y) ⟨x, h⟩ ⟨y, rfl⟩
  have hfib : ∀ α (x y : {v // r v = α}), t x y ↔ s α x y := by
    rintro α ⟨x, hx⟩ ⟨y, rfl⟩
    simp [t, hx]
  refine ⟨t, { trichotomous := fun x y hxy hyx => ?_, wf := ?_ }, fun x y h => Or.inl h, ?_, hfib⟩
  · rcases lt_trichotomy (r x) (r y) with h | h | h
    · exact absurd (Or.inl h) hxy
    · have := (hs (r y)).trichotomous ⟨x, h⟩ ⟨y, rfl⟩
        (fun h' => hxy ((hfib _ _ _).2 h')) (fun h' => hyx ((hfib _ _ _).2 h'))
      exact congrArg Subtype.val this
    · exact absurd (Or.inl h) hyx
  · have key : ∀ α, ∀ x : {v // r v = α}, Acc t x := by
      intro α
      induction α using WellFoundedLT.induction with
      | ind α ih =>
        intro x
        induction x using (hs α).wf.induction with
        | h x ihx =>
          refine ⟨_, fun y hy => ?_⟩
          rcases id hy with h | ⟨h, _⟩
          · exact ih (r y) (x.2 ▸ h) ⟨y, rfl⟩
          · have hy' : r y = α := h.trans x.2
            exact ihx ⟨y, hy'⟩ ((hfib α ⟨y, hy'⟩ x).1 hy)
    exact ⟨fun x => key (r x) ⟨x, rfl⟩⟩
  · rintro x y (h | ⟨h, _⟩)
    exacts [h.le, h.le]

/-- A countable set has a well-order in which every element has finitely many predecessors. -/
lemma exists_countable_order (V : Type u) [Countable V] :
    ∃ t : V → V → Prop, IsWellOrder V t ∧ ∀ x, {y | t y x}.Finite := by
  obtain ⟨f, hf⟩ := exists_injective_nat V
  refine ⟨fun x y => f x < f y, { trichotomous := fun x y h h' => ?_, wf := ?_ }, fun x => ?_⟩
  · exact hf (le_antisymm (not_lt.1 h') (not_lt.1 h))
  · exact InvImage.wf f wellFounded_lt
  · exact (finite_Iio (f x)).preimage hf.injOn

/-- The greedy colouring: each `x` avoids the colours of a finite set of predecessors. -/
lemma exists_greedy {V : Type u} {t : V → V → Prop} (ht : WellFounded t) (F : V → Set V)
    (hF : ∀ x, (F x).Finite) (hlt : ∀ x, ∀ y ∈ F x, t y x) :
    ∃ c : V → ℕ, ∀ x, ∀ y ∈ F x, c x ≠ c y := by
  classical
  have hex : ∀ x (g : ∀ y, t y x → ℕ), ∃ n, ∀ y (hy : y ∈ F x), n ≠ g y (hlt x y hy) := by
    intro x g
    have := (hF x).to_subtype
    obtain ⟨n, hn⟩ := (finite_range fun y : F x => g y (hlt x y y.2)).exists_notMem
    exact ⟨n, fun y hy h => hn ⟨⟨y, hy⟩, h.symm⟩⟩
  refine ⟨ht.fix fun x g => (hex x g).choose, fun x y hy => ?_⟩
  rw [ht.fix_eq]
  exact (hex x fun y _ => ht.fix (fun x g => (hex x g).choose) y).choose_spec y hy

section ShortPaths

variable {V : Type u} (G : SimpleGraph V)

/-- The vertices of the paths of length at most `n` from `x` to `y`. -/
def shortPaths (n : ℕ) (x y : V) : Set V :=
  {z | ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ n ∧ z ∈ p.support}

/-- `A` is `n`-convex in `G`: every path of length at most `n` with both ends in `A` has all its
vertices in `A`. -/
abbrev Convex (n : ℕ) (A : Set V) : Prop := Closed (shortPaths G n) A

variable {G}

lemma Convex.support {n : ℕ} {A : Set V} (hA : Convex G n A) {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    {p : G.Walk x y} (hp : p.IsPath) (hn : p.length ≤ n) {z : V} (hz : z ∈ p.support) : z ∈ A :=
  hA x hx y hy ⟨p, hp, hn, hz⟩

/-- In a graph of girth greater than `2 n` two vertices are joined by at most one path of length at
most `n`. -/
lemma path_unique {n : ℕ} (hG : (2 * n + 1 : ℕ) ≤ G.egirth) {x y : V} {p q : G.Walk x y}
    (hp : p.IsPath) (hq : q.IsPath) (hpn : p.length ≤ n) (hqn : q.length ≤ n) : p = q := by
  by_contra h
  obtain ⟨w, -, -, c, hc, hcl⟩ := hp.exists_isCycle_length_le_add_of_ne hq h
  have := hG.trans hc.egirth_le_length
  rw [ENat.natCast_le_natCast] at this
  omega

lemma countable_shortPaths {n : ℕ} (hG : (2 * n + 1 : ℕ) ≤ G.egirth) (x y : V) :
    (shortPaths G n x y).Countable := by
  by_cases h : ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ n
  · obtain ⟨p, hp, hpn⟩ := h
    refine (p.support.finite_toSet).countable.mono ?_
    rintro z ⟨q, hq, hqn, hz⟩
    rwa [path_unique hG hq hp hqn hpn] at hz
  · refine countable_empty.mono ?_
    rintro z ⟨q, hq, hqn, -⟩
    exact h ⟨q, hq, hqn⟩

/-- Girth bounds pass to induced subgraphs. -/
lemma le_egirth_induce {n : ℕ∞} (hG : n ≤ G.egirth) (A : Set V) : n ≤ (G.induce A).egirth :=
  hG.trans (SimpleGraph.Embedding.induce A).isContained.egirth_le

end ShortPaths

end GirthCliqueFreeTargets
