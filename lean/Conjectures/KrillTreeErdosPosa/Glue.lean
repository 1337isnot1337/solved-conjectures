import Conjectures.KrillTreeErdosPosa.Defs
import Mathlib.Data.Sym.Sym2
import Mathlib.SetTheory.Cardinal.Finite

/-!
# From antichains to graphs without the `κ`-EPP

Lemma 4.1 of the written proof, for connected graphs instead of trees. The graph `joinGraph` joins
the members of a subgraph-antichain, with many leaves attached to each vertex, to a common vertex.
The graph `hostGraph` is glued from copies of `joinGraph` in which any two copies share one member
of the antichain.
-/

universe u

namespace KrillTreeErdosPosa

open Set Cardinal SimpleGraph

section Join

variable {ι : Type u} (V : ι → Type u) (K : Type u)

/-- The vertices of `joinGraph`. -/
inductive JV : Type u
  | r : JV
  | m (i : ι) : JV
  | t (i : ι) (x : V i) : JV
  | l (i : ι) (x : V i) (k : K) : JV

/-- The vertices of `hostGraph`. -/
inductive HV : Type u
  | r (j : ι) : HV
  | m (j i : ι) : HV
  | t (i c : ι) (x : V i) : HV
  | l (i c : ι) (x : V i) (k : K) : HV

variable {V K} (G : ∀ i, SimpleGraph (V i)) (t : ∀ i, V i) (q : ι → ι → ι)

/-- The edges of `joinGraph`, each in at least one direction. -/
inductive JE : JV V K → JV V K → Prop
  | rm (i : ι) : JE .r (.m i)
  | mt (i : ι) : JE (.m i) (.t i (t i))
  | tt (i : ι) (x y : V i) : (G i).Adj x y → JE (.t i x) (.t i y)
  | tl (i : ι) (x : V i) (k : K) : JE (.t i x) (.l i x k)

/-- The edges of `hostGraph`, each in at least one direction. -/
inductive HE : HV V K → HV V K → Prop
  | rm (j i : ι) : HE (.r j) (.m j i)
  | mt (j i : ι) : HE (.m j i) (.t i (q i j) (t i))
  | tt (i c : ι) (x y : V i) : (G i).Adj x y → HE (.t i c x) (.t i c y)
  | tl (i c : ι) (x : V i) (k : K) : HE (.t i c x) (.l i c x k)

variable (K)

/-- The graph `T` of Lemma 4.1: the disjoint union of the graphs `G i` with new leaves indexed by
`K` at each vertex, a new vertex `r`, and a path of length two from `r` to `t i` for each `i`. -/
def joinGraph : SimpleGraph (JV V K) where
  Adj a b := JE G t a b ∨ JE G t b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by
    have : ∀ a b, JE G t (K := K) a b → a ≠ b := by
      rintro _ _ (_ | _ | ⟨i, x, y, h⟩ | _) <;> intro e <;> cases e
      exact (G i).loopless.irrefl _ h
    rcases h with h | h <;> exact this _ _ h rfl⟩

/-- The host graph `Γ` of Lemma 4.1. The copies of `G i` are indexed by `c`, and the copy of
`joinGraph` with number `j` uses the copy of `G i` with number `q i j`. -/
def hostGraph : SimpleGraph (HV V K) where
  Adj a b := HE G t q a b ∨ HE G t q b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by
    have : ∀ a b, HE G t q (K := K) a b → a ≠ b := by
      rintro _ _ (_ | _ | ⟨i, c, x, y, h⟩ | _) <;> intro e <;> cases e
      exact (G i).loopless.irrefl _ h
    rcases h with h | h <;> exact this _ _ h rfl⟩

/-- The copy of `joinGraph` with number `j`. -/
def hostCopy (j : ι) : Copy (joinGraph K G t) (hostGraph K G t q) where
  toHom :=
    { toFun := fun
        | .r => .r j
        | .m i => .m j i
        | .t i x => .t i (q i j) x
        | .l i x k => .l i (q i j) x k
      map_rel' := by
        have : ∀ a b, JE G t (K := K) a b → HE G t q (K := K)
            (match a with
              | .r => .r j
              | .m i => .m j i
              | .t i x => .t i (q i j) x
              | .l i x k => .l i (q i j) x k)
            (match b with
              | .r => .r j
              | .m i => .m j i
              | .t i x => .t i (q i j) x
              | .l i x k => .l i (q i j) x k) := by
          rintro _ _ (_ | _ | ⟨i, x, y, h⟩ | _)
          exacts [.rm _ _, .mt _ _, .tt _ _ _ _ h, .tl _ _ _ _]
        intro a b h
        exact h.imp (this a b) (this b a) }
  injective' := by
    rintro (_ | _ | _ | _) (_ | _ | _ | _) h <;> cases h <;> rfl

variable {K G t q}

theorem host_infinite {a : HV V K} (h : ((hostGraph K G t q).neighborSet a).Infinite) :
    (∃ j, a = .r j) ∨ ∃ i c x, a = .t i c x := by
  rcases a with j | ⟨j, i⟩ | ⟨i, c, x⟩ | ⟨i, c, x, k⟩
  · exact Or.inl ⟨j, rfl⟩
  · refine absurd (Set.Finite.subset (toFinite {.r j, .t i (q i j) (t i)}) ?_) h
    rintro b (h | h) <;> cases h <;> simp
  · exact Or.inr ⟨i, c, x, rfl⟩
  · refine absurd (Set.Finite.subset (toFinite {.t i c x}) ?_) h
    rintro b (h | h) <;> cases h; simp

theorem join_infinite_t [Infinite K] (i : ι) (x : V i) :
    ((joinGraph K G t).neighborSet (.t i x)).Infinite := by
  refine (infinite_range_of_injective (f := fun k : K => (.l i x k : JV V K)) ?_).mono ?_
  · intro k k' h; cases h; rfl
  · rintro _ ⟨k, rfl⟩; exact Or.inl (.tl i x k)

theorem join_infinite_r [Infinite ι] : ((joinGraph K G t).neighborSet .r).Infinite := by
  refine (infinite_range_of_injective (f := fun i : ι => (.m i : JV V K)) ?_).mono ?_
  · intro k k' h; cases h; rfl
  · rintro _ ⟨k, rfl⟩; exact Or.inl (.rm k)

/-- Every copy of `joinGraph` in the host graph has the centre of one of the given copies, and the
same vertices `t i`. -/
theorem host_copy_eq [Infinite ι] [Infinite K] (hG : ∀ i, (G i).Connected) (hA : Antichain G)
    (f : Copy (joinGraph K G t) (hostGraph K G t q)) :
    ∃ j, f .r = .r j ∧ ∀ i, f (.t i (t i)) = .t i (q i j) (t i) := by
  have hadj : ∀ {a b}, (joinGraph K G t).Adj a b → (hostGraph K G t q).Adj (f a) (f b) :=
    fun h => f.toHom.map_adj h
  have hinf : ∀ i x, (∃ j, f (.t i x) = .r j) ∨ ∃ i' c x', f (.t i x) = .t i' c x' := fun i x =>
    host_infinite (Copy.infinite_neighbors f (join_infinite_t i x))
  -- the images of two adjacent vertices of `G i`
  have hedge : ∀ i x y, (G i).Adj x y → ∃ i' c x' y', f (.t i x) = .t i' c x' ∧
      f (.t i y) = .t i' c y' ∧ (G i').Adj x' y' := by
    intro i x y hxy
    have h := hadj (Or.inl (JE.tt (K := K) (t := t) i x y hxy))
    rcases hinf i x with ⟨j, h1⟩ | ⟨i', c, x', h1⟩ <;>
      rcases hinf i y with ⟨j', h2⟩ | ⟨i'', c', y', h2⟩ <;> rw [h1, h2] at h
    · rcases h with h | h <;> cases h
    · rcases h with h | h <;> cases h
    · rcases h with h | h <;> cases h
    · rcases h with h | h
      · cases h with | tt _ _ _ _ h => exact ⟨_, _, _, _, h1, h2, h⟩
      · cases h with | tt _ _ _ _ h => exact ⟨_, _, _, _, h1, h2, h.symm⟩
  have hnt : ∀ i, ∀ x : V i, ∃ y, (G i).Adj x y := by
    intro i x
    by_contra hcon
    push Not at hcon
    have hx : ∀ y, y = x := fun y => by
      obtain ⟨p⟩ := (hG i).preconnected x y
      cases p with
      | nil => rfl
      | cons h _ => exact absurd h (hcon _)
    obtain ⟨j, hj⟩ := exists_ne i
    refine hA i j hj.symm ⟨⟨⟨fun _ => t j, fun {a b} h => ?_⟩, fun a b _ => (hx a).trans (hx b).symm⟩⟩
    rw [hx a] at h
    exact absurd h (hcon b)
  -- the image of `G i` lies in a copy of `G i`
  have hpart : ∀ i, ∃ c, ∃ g : V i → V i, ∀ x, f (.t i x) = .t i c (g x) := by
    intro i
    obtain ⟨y₀, hy₀⟩ := hnt i (t i)
    obtain ⟨i', c, x₀, -, h0, -, -⟩ := hedge i _ _ hy₀
    have hall : ∀ x, ∃ x', f (.t i x) = .t i' c x' := by
      intro x
      obtain ⟨p⟩ := (hG i).preconnected (t i) x
      have : ∀ a b, (G i).Walk a b → (∃ x', f (.t i a) = .t i' c x') →
          ∃ x', f (.t i b) = .t i' c x' := by
        intro a b p
        induction p with
        | nil => exact id
        | @cons a b _ h _ ih =>
          rintro ⟨a', ha⟩
          obtain ⟨i₁, c₁, x₁, y₁, h1, h2, -⟩ := hedge i a b h
          rw [ha] at h1
          cases h1
          exact ih ⟨_, h2⟩
      exact this _ _ p ⟨_, h0⟩
    choose g hg using hall
    have hi : i = i' := by
      by_contra hne
      refine hA i i' hne ⟨⟨⟨g, fun {a b} h => ?_⟩, fun a b h => ?_⟩⟩
      · obtain ⟨i₁, c₁, x₁, y₁, h1, h2, h3⟩ := hedge i a b h
        rw [hg] at h1 h2
        cases h1; cases h2
        exact h3
      · have h' : f (.t i a) = f (.t i b) := by
          rw [hg, hg]; exact congrArg _ h
        have := f.injective h'
        cases this; rfl
    subst hi
    exact ⟨c, g, hg⟩
  choose c g hg using hpart
  have hrm : ∀ i, (hostGraph K G t q).Adj (f .r) (f (.m i)) := fun i => hadj (Or.inl (.rm i))
  have hmt : ∀ i, (hostGraph K G t q).Adj (f (.m i)) (.t i (c i) (g i (t i))) := fun i => by
    rw [← hg]; exact hadj (Or.inl (.mt i))
  have hr : ∃ j, f .r = .r j := by
    rcases host_infinite (Copy.infinite_neighbors f join_infinite_r) with h | ⟨i₀, c₀, x₀, h⟩
    · exact h
    exfalso
    obtain ⟨i, hi⟩ := exists_ne i₀
    have h1 := hrm i
    have h2 := hmt i
    rw [h] at h1
    generalize f (.m i) = z at h1 h2
    generalize c i = c', g i (t i) = y at h2
    rcases h1 with h1 | h1 <;> cases h1 <;> rcases h2 with h2 | h2 <;> cases h2 <;> exact hi rfl
  obtain ⟨j, hj⟩ := hr
  refine ⟨j, hj, fun i => ?_⟩
  have h1 := hrm i
  have h2 := hmt i
  rw [hg]
  rw [hj] at h1
  generalize f (.m i) = z at h1 h2
  rcases h1 with h1 | h1 <;> cases h1
  rcases h2 with h2 | h2
  · generalize c i = c' at h2 ⊢
    generalize g i (t i) = y at h2 ⊢
    cases h2; rfl
  · cases h2

/-- Indices for the gluing: any two copies share a member of the family, and each member is shared
by finitely many copies. -/
theorem exists_gluing (ι : Type u) [Infinite ι] :
    ∃ q : ι → ι → ι, (∀ i c, {j | q i j = c}.Finite) ∧ ∀ j j', ∃ i, q i j = q i j' := by
  classical
  obtain ⟨e⟩ : Nonempty (Sym2 ι ↪ ι) := by
    have h : #(Sym2 ι) ≤ #(ι × ι) := mk_le_of_surjective (f := fun p : ι × ι => s(p.1, p.2)) fun z =>
      z.inductionOn fun a b => ⟨(a, b), rfl⟩
    rw [mk_prod, lift_id, mul_eq_self (aleph0_le_mk ι)] at h
    exact h
  let q : ι → ι → ι := fun i j => if h : ∃ z, e z = i ∧ j ∈ z then (Quot.out h.choose).1 else j
  have hq : ∀ z j, j ∈ z → q (e z) j = (Quot.out z).1 := by
    intro z j hj
    have h : ∃ z', e z' = e z ∧ j ∈ z' := ⟨z, rfl, hj⟩
    have h1 : h.choose = z := e.injective h.choose_spec.1
    simp only [q, h, ↓reduceDIte, h1]
  refine ⟨q, fun i c => ?_, fun j j' => ⟨e s(j, j'), ?_⟩⟩
  · by_cases hi : ∃ z, e z = i
    · obtain ⟨z, rfl⟩ := hi
      have hz : {j | j ∈ z}.Finite := by
        induction z using Sym2.inductionOn with
        | _ a b =>
          refine (toFinite {a, b}).subset fun j hj => ?_
          simpa using hj
      refine (hz.union (finite_singleton c)).subset fun j hj => ?_
      by_cases hjz : j ∈ z
      · exact Or.inl hjz
      · refine Or.inr ?_
        have h : ¬ ∃ z', e z' = e z ∧ j ∈ z' := by
          rintro ⟨z', h1, h2⟩
          exact hjz (e.injective h1 ▸ h2)
        have hj' : q (e z) j = c := hj
        simp only [q, h, ↓reduceDIte] at hj'
        exact hj'
    · refine (finite_singleton c).subset fun j hj => ?_
      have h : ¬ ∃ z', e z' = i ∧ j ∈ z' := fun ⟨z', h1, _⟩ => hi ⟨z', h1⟩
      simpa [q, h] using hj
  · rw [hq _ _ (Sym2.mem_mk_left _ _), hq _ _ (Sym2.mem_mk_right _ _)]

/-- **Lemma 4.1**, for connected graphs. There is a host graph in which any two copies of
`joinGraph` meet, and in which no set of fewer than `#ι` vertices meets all copies. -/
theorem exists_host [Infinite ι] [Infinite K] (hG : ∀ i, (G i).Connected) (hA : Antichain G) :
    ∃ Γ : SimpleGraph (HV V K), (∀ f g : Copy (joinGraph K G t) Γ, ∃ v w, f v = g w) ∧
      ∀ X : Set (HV V K), #X < #ι → ∃ f : Copy (joinGraph K G t) Γ, ∀ v, f v ∉ X := by
  obtain ⟨q, hq, hq'⟩ := exists_gluing ι
  refine ⟨hostGraph K G t q, fun f g => ?_, fun X hX => ?_⟩
  · obtain ⟨j, -, hj⟩ := host_copy_eq hG hA f
    obtain ⟨j', -, hj'⟩ := host_copy_eq hG hA g
    obtain ⟨i, hi⟩ := hq' j j'
    exact ⟨_, _, (hj i).trans (by rw [hi, hj' i])⟩
  · by_contra hcon
    push Not at hcon
    have hfin : ∀ x : HV V K, {j | ∃ v, hostCopy K G t q j v = x}.Finite := by
      rintro (j | ⟨j, i⟩ | ⟨i, c, x⟩ | ⟨i, c, x, k⟩)
      · refine (finite_singleton j).subset ?_
        rintro j' ⟨_ | _ | _ | _, h⟩ <;> cases h; rfl
      · refine (finite_singleton j).subset ?_
        rintro j' ⟨_ | _ | _ | _, h⟩ <;> cases h; rfl
      · refine (hq i c).subset ?_
        rintro j' ⟨_ | _ | _ | _, h⟩ <;> cases h; rfl
      · refine (hq i c).subset ?_
        rintro j' ⟨_ | _ | _ | _, h⟩ <;> cases h; rfl
    have hcov : (univ : Set ι) ⊆ ⋃ x : X, {j | ∃ v, hostCopy K G t q j v = x} := fun j _ => by
      obtain ⟨v, hv⟩ := hcon (hostCopy K G t q j)
      exact mem_iUnion.2 ⟨⟨_, hv⟩, v, rfl⟩
    have h1 : #ι ≤ #X * ℵ₀ := by
      rw [← mk_univ]
      refine (mk_le_mk_of_subset hcov).trans ((mk_iUnion_le _).trans ?_)
      exact mul_le_mul' le_rfl (ciSup_le' fun x => (hfin x).lt_aleph0.le)
    by_cases hX0 : #X < ℵ₀
    · have : Finite X := lt_aleph0_iff_finite.1 hX0
      have h2 := finite_univ_iff.1 ((finite_iUnion fun x : X => hfin x).subset hcov)
      exact not_finite ι
    · rw [mul_aleph0_eq (not_lt.1 hX0)] at h1
      exact hX.not_ge h1

/-- **Lemma 4.1**, second form: `joinGraph` has neither the `#ι`-EPP nor the EPP. -/
theorem join_not_epp [Infinite ι] [Infinite K] (hG : ∀ i, (G i).Connected) (hA : Antichain G) :
    ¬ KappaEPP #ι (joinGraph K G t) ∧ ¬ EPP (joinGraph K G t) := by
  obtain ⟨Γ, h1, h2⟩ := exists_host (K := K) (t := t) hG hA
  exact not_epp_of_host (aleph0_le_mk ι) h1 h2

end Join

end KrillTreeErdosPosa
