import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.Group

/-!
# The tree and the groups `W` and `G`

The local data (Remark 8(2) of the written proof), the groups `G`, `W`, `S`, `H`, Lemma 4, and the
elements of Section 4 of the written proof other than those of Thompson's group.
-/

namespace StickySubgroups

open Filter Topology

/-- The local data used in Sections 3 to 6 of the written proof: a topological group `A` acting on
an infinite countable set `B` with open stabilisers, a point `o` whose stabiliser `P` is compact
with finite orbits, and a continuous homomorphism `κ : A → ℤ_p` with parts (a), (b) and (c) of Lemma
3 and `P ∩ ker κ ≠ 1`. The element `μ` of `P` is any one with `κ μ = 1`; it exists by `P_surj`. Part
(d) of Lemma 3 is not part of the data, and it is not assumed that `A` is a second countable
t.d.l.c. group. -/
structure Data (p : ℕ) [Fact p.Prime] where
  A : Type
  [grp : Group A]
  [top : TopologicalSpace A]
  [tg : IsTopologicalGroup A]
  B : Type
  [act : MulAction A B]
  [countableB : Countable B]
  [infiniteB : Infinite B]
  o : B
  κ : A →* Multiplicative ℤ_[p]
  κ_cont : Continuous κ
  stab_open : ∀ b : B, IsOpen (MulAction.stabilizer A b : Set A)
  P_compact : IsCompact (MulAction.stabilizer A o : Set A)
  P_surj : ∀ a, ∃ q ∈ MulAction.stabilizer A o, κ q = a
  trans : ∀ b b' : B, ∃ q, κ q = 1 ∧ q • b = b'
  orbit_fin : ∀ b : B, (MulAction.orbit (MulAction.stabilizer A o) b).Finite
  rigid : ∀ g : A, {b : B | g • b ≠ b}.Finite → g = 1
  gen_fin : ∃ F : Finset A,
    κ.ker = Subgroup.closure (((MulAction.stabilizer A o ⊓ κ.ker : Subgroup A) : Set A) ∪ F)
  gen_conj : Subgroup.normalClosure
    (((MulAction.stabilizer A o).subgroupOf κ.ker : Subgroup κ.ker) : Set κ.ker) = ⊤
  P0_ne : MulAction.stabilizer A o ⊓ κ.ker ≠ ⊥
  μ : A
  μ_mem : μ ∈ MulAction.stabilizer A o
  κ_μ : κ μ = Multiplicative.ofAdd 1

attribute [instance] Data.grp Data.top Data.tg Data.act Data.countableB Data.infiniteB

variable {p : ℕ} [Fact p.Prime] (D : Data p)

namespace Data

/-- The stabiliser `P` of the point `o`. -/
abbrev P : Subgroup D.A := MulAction.stabilizer D.A D.o

/-- `P₀ = P ∩ ker κ`. -/
noncomputable abbrev P0 : Subgroup D.A := D.P ⊓ D.κ.ker

/-- `κ`, written additively. -/
noncomputable def c (a : D.A) : ℤ_[p] := (D.κ a).toAdd

@[simp] theorem c_one : D.c 1 = 0 := by simp [c]
@[simp] theorem c_mul (a b : D.A) : D.c (a * b) = D.c a + D.c b := by simp [c]
@[simp] theorem c_inv (a : D.A) : D.c a⁻¹ = -D.c a := by simp [c]
theorem c_eq_zero {a : D.A} : D.c a = 0 ↔ D.κ a = 1 := by
  simp [c]

/-- The letters `I = B ⊔ ℕ`. -/
abbrev Letter : Type := D.B ⊕ ℕ

/-- The words in the alphabet `I`: the vertices of the tree. -/
abbrev Word : Type := List D.Letter

/-- The action of `A` on the letters, trivial on `ℕ`. -/
def lt : D.A →* Equiv.Perm D.Letter :=
  { toFun := fun a => Equiv.sumCongr (MulAction.toPerm a) (Equiv.refl ℕ)
    map_one' := by
      refine Equiv.ext fun i => ?_
      cases i with
      | inl b => exact congrArg Sum.inl (one_smul D.A b)
      | inr j => rfl
    map_mul' := fun a b => by
      refine Equiv.ext fun i => ?_
      cases i with
      | inl x => exact congrArg Sum.inl (mul_smul a b x)
      | inr j => rfl }

@[simp] theorem lt_inl (a : D.A) (b : D.B) : D.lt a (.inl b) = .inl (a • b) := rfl
@[simp] theorem lt_inr (a : D.A) (j : ℕ) : D.lt a (.inr j) = .inr j := rfl

@[simp] theorem lt_inv_lt (a : D.A) (i : D.Letter) : D.lt a⁻¹ (D.lt a i) = i := by
  rw [map_inv]; exact (D.lt a).symm_apply_apply i
@[simp] theorem lt_lt_inv (a : D.A) (i : D.Letter) : D.lt a (D.lt a⁻¹ i) = i := by
  rw [map_inv]; exact (D.lt a).apply_symm_apply i

/-- The partial map `λ` of the letters given by the label `a` and the shift `n`. -/
def Lam (a : D.A) (n : ℤ) : D.Letter → D.Letter → Prop
  | .inl b, i' => i' = .inl (a • b)
  | .inr j, i' => ∃ k : ℕ, (k : ℤ) = j + n ∧ i' = .inr k

theorem Lam.comp {a a' : D.A} {n n' : ℤ} {i i' i'' : D.Letter} (h : D.Lam a n i i')
    (h' : D.Lam a' n' i' i'') : D.Lam (a' * a) (n' + n) i i'' := by
  cases i with
  | inl b =>
    change i' = _ at h
    subst h
    change i'' = _ at h' ⊢
    rw [h', mul_smul]
  | inr j =>
    obtain ⟨k, hk, rfl⟩ := h
    obtain ⟨k', hk', rfl⟩ := h'
    exact ⟨k', by omega, rfl⟩

theorem Lam.inj {a : D.A} {n : ℤ} {i j i' : D.Letter} (h : D.Lam a n i i') (h' : D.Lam a n j i') :
    i = j := by
  cases i with
  | inl b =>
    change i' = _ at h
    subst h
    cases j with
    | inl b' =>
      change (Sum.inl _ : D.Letter) = _ at h'
      rw [MulAction.injective a (Sum.inl_injective h')]
    | inr j =>
      obtain ⟨k, _, e⟩ := h'
      exact nomatch (e : (Sum.inl (a • b) : D.Letter) = .inr k)
  | inr m =>
    obtain ⟨k, hk, rfl⟩ := h
    cases j with
    | inl b' => exact nomatch (h' : (Sum.inr k : D.Letter) = .inl (a • b'))
    | inr j =>
      obtain ⟨k', hk', e⟩ := h'
      cases e
      congr 1
      omega

/-- The pair `(x, i)` is not exceptional for `g` with labels `m` and shifts `n`. -/
def Good (g : Equiv.Perm D.Word) (m : D.Word → D.A) (n : D.Word → ℤ) (x : D.Word)
    (i : D.Letter) : Prop :=
  D.c (m (x ++ [i])) = D.c (m x) ∧ ∃ i', D.Lam (m x) (n x) i i' ∧ g (x ++ [i]) = g x ++ [i']

/-- `g` has the labels `m` and the shifts `n`: conditions (G1), (G2), (G3). -/
structure Lab (g : Equiv.Perm D.Word) (m : D.Word → D.A) (n : D.Word → ℤ) : Prop where
  exc : {q : D.Word × D.Letter | ¬D.Good g m n q.1 q.2}.Finite
  sup : {x | m x ∉ D.P ∨ n x ≠ 0}.Finite
  int : ∀ x y, ∃ k : ℤ, D.c (m x) - D.c (m y) = k

theorem lab_one : D.Lab 1 1 0 := by
  have h : ∀ x i, D.Good 1 1 0 x i := by
    intro x i
    refine ⟨rfl, i, ?_, rfl⟩
    cases i with
    | inl b => exact (by simp [Lam] : D.Lam 1 0 (.inl b) (.inl b))
    | inr j => exact ⟨j, by simp, rfl⟩
  refine ⟨?_, ?_, fun x y => ⟨0, by simp⟩⟩
  · refine Set.finite_empty.subset fun q hq => (hq (h _ _)).elim
  · refine Set.finite_empty.subset fun x hx => ?_
    simp at hx

/-- The words `g (x i)` of the exceptional pairs. -/
def bad (g : Equiv.Perm D.Word) (m : D.Word → D.A) (n : D.Word → ℤ) : Set D.Word :=
  (fun q : D.Word × D.Letter => q.1 ++ [q.2]) '' {q | ¬D.Good g m n q.1 q.2}

theorem concat_injective :
    Function.Injective fun q : D.Word × D.Letter => q.1 ++ [q.2] := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  obtain ⟨rfl, h'⟩ := List.append_inj' h rfl
  simp_all

theorem good_of_not_mem_bad {g : Equiv.Perm D.Word} {m n} {x : D.Word} {i : D.Letter}
    (h : x ++ [i] ∉ D.bad g m n) : D.Good g m n x i := by
  by_contra h'
  exact h ⟨(x, i), h', rfl⟩

theorem finite_bad {g : Equiv.Perm D.Word} {m n}
    (h : {q : D.Word × D.Letter | ¬D.Good g m n q.1 q.2}.Finite) : (D.bad g m n).Finite :=
  h.image _

/-- Lemma 4, the formulas (1) for a product. -/
theorem Lab.mul {g h : Equiv.Perm D.Word} {m n m' n'} (hg : D.Lab g m n) (hh : D.Lab h m' n') :
    D.Lab (g * h) (fun x => m (h x) * m' x) (fun x => n (h x) + n' x) := by
  refine ⟨?_, ?_, fun x y => ?_⟩
  · have h2 : {q : D.Word × D.Letter | h (q.1 ++ [q.2]) ∈ D.bad g m n}.Finite :=
      Set.Finite.preimage (f := fun q : D.Word × D.Letter => h (q.1 ++ [q.2]))
        (h.injective.comp D.concat_injective).injOn (D.finite_bad hg.exc)
    refine (hh.exc.union h2).subset fun q hq => ?_
    obtain ⟨x, i⟩ := q
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    obtain ⟨⟨c1, i', l1, e1⟩, c2⟩ := hc
    rw [e1] at c2
    obtain ⟨c3, i'', l2, e2⟩ := D.good_of_not_mem_bad c2
    refine hq ⟨?_, i'', l1.comp D l2, ?_⟩
    · simp only [D.c_mul, e1, c3, c1]
    · simp only [Equiv.Perm.mul_apply, e1, e2]
  · refine (hh.sup.union (Set.Finite.preimage h.injective.injOn hg.sup)).subset fun x hx => ?_
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_not] at hc
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc
    rcases hx with hx | hx
    · exact hx (mul_mem h3 h1)
    · exact hx (by rw [h4, h2, add_zero])
  · obtain ⟨k, hk⟩ := hg.int (h x) (h y)
    obtain ⟨l, hl⟩ := hh.int x y
    refine ⟨k + l, ?_⟩
    simp only [D.c_mul]
    push_cast
    rw [← hk, ← hl]; ring

/-- The pairs `(y, k)` that are not the image of a non-exceptional pair: the set `R`. -/
def Rset (g : Equiv.Perm D.Word) (m : D.Word → D.A) (n : D.Word → ℤ) :
    Set (D.Word × D.Letter) :=
  {q | ¬∃ x i, D.Good g m n x i ∧ g x = q.1 ∧ g (x ++ [i]) = q.1 ++ [q.2]}

theorem Rset_finite {g : Equiv.Perm D.Word} {m n} (hg : D.Lab g m n) : (D.Rset g m n).Finite := by
  have h : {q : D.Word × D.Letter | g.symm (q.1 ++ [q.2]) ∈ insert [] (D.bad g m n)}.Finite :=
    Set.Finite.preimage (f := fun q : D.Word × D.Letter => g.symm (q.1 ++ [q.2]))
      (g.symm.injective.comp D.concat_injective).injOn ((D.finite_bad hg.exc).insert _)
  refine h.subset fun q hq => ?_
  by_contra hc
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, not_or] at hc
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨x, i, e⟩ : ∃ x i, g.symm (q.1 ++ [q.2]) = x ++ [i] :=
    ⟨_, _, (List.dropLast_concat_getLast h1).symm⟩
  rw [e] at h2
  have good := D.good_of_not_mem_bad h2
  obtain ⟨_, i', _, e'⟩ := good
  have e2 : g (x ++ [i]) = q.1 ++ [q.2] := by rw [← e]; simp
  have := D.concat_injective (a₁ := (g x, i')) (a₂ := q) (e'.symm.trans e2)
  subst this
  exact hq ⟨x, i, D.good_of_not_mem_bad h2, rfl, e2⟩

/-- Lemma 4, the formulas for an inverse. -/
theorem Lab.inv {g : Equiv.Perm D.Word} {m n} (hg : D.Lab g m n) :
    D.Lab g⁻¹ (fun y => (m (g⁻¹ y))⁻¹) (fun y => -n (g⁻¹ y)) := by
  refine ⟨?_, ?_, fun x y => ?_⟩
  · refine (D.Rset_finite hg).subset fun q hq hn => hq ?_
    obtain ⟨y, k⟩ := q
    obtain ⟨x, i, ⟨c1, i', l, e⟩, ex, ei⟩ := hn
    subst ex
    have hk : i' = k := by
      have := D.concat_injective (a₁ := (g x, i')) (a₂ := (g x, k)) (e.symm.trans ei)
      exact (Prod.ext_iff.1 this).2
    subst hk
    have e1 : g⁻¹ (g x) = x := by simp
    have e2 : g⁻¹ (g x ++ [i']) = x ++ [i] := by rw [← ei]; simp
    refine ⟨?_, i, ?_, ?_⟩
    · simp only [e1, e2, D.c_inv, c1]
    · simp only [e1]
      cases i with
      | inl b =>
        change i' = _ at l
        subst l
        change (Sum.inl b : D.Letter) = _
        simp
      | inr j =>
        obtain ⟨k, hk, rfl⟩ := l
        exact ⟨j, by omega, rfl⟩
    · rw [e2, e1]
  · refine (hg.sup.image g).subset fun y hy => ⟨g⁻¹ y, ?_, by simp⟩
    rcases hy with hy | hy
    · exact .inl fun h => hy (inv_mem h)
    · refine .inr fun h => hy ?_
      rw [h, neg_zero]
  · obtain ⟨k, hk⟩ := hg.int (g⁻¹ x) (g⁻¹ y)
    refine ⟨-k, ?_⟩
    simp only [D.c_inv]
    push_cast
    rw [← hk]; ring

/-- The group `G`. -/
def G : Subgroup (Equiv.Perm D.Word) where
  carrier := {g | ∃ m n, D.Lab g m n}
  one_mem' := ⟨_, _, D.lab_one⟩
  mul_mem' := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, h.mul D h'⟩
  inv_mem' := fun ⟨_, _, h⟩ => ⟨_, _, h.inv D⟩

theorem finite_exc_at {g : Equiv.Perm D.Word} {m n} (hg : D.Lab g m n) (x : D.Word) :
    {i | ¬D.Good g m n x i}.Finite :=
  Set.Finite.preimage (f := fun i => (x, i)) (fun _ _ _ _ h => (Prod.ext_iff.1 h).2) hg.exc

/-- By (G1) and Lemma 3(b), `g` determines its labels and shifts. -/
theorem Lab.unique {g : Equiv.Perm D.Word} {m n m' n'} (h : D.Lab g m n) (h' : D.Lab g m' n') :
    m = m' ∧ n = n' := by
  have key : ∀ x i i1 i2, D.Good g m n x i → D.Good g m' n' x i →
      D.Lam (m x) (n x) i i1 → g (x ++ [i]) = g x ++ [i1] →
      D.Lam (m' x) (n' x) i i2 → g (x ++ [i]) = g x ++ [i2] → i1 = i2 := by
    intro x i i1 i2 _ _ _ e1 _ e2
    have := D.concat_injective (a₁ := (g x, i1)) (a₂ := (g x, i2)) (e1.symm.trans e2)
    exact (Prod.ext_iff.1 this).2
  have fin : ∀ x, {i | ¬(D.Good g m n x i ∧ D.Good g m' n' x i)}.Finite := fun x =>
    ((D.finite_exc_at h x).union (D.finite_exc_at h' x)).subset fun i hi => by
      simpa only [Set.mem_union, Set.mem_ofPred_eq, not_and_or] using hi
  constructor
  · funext x
    have : (m x)⁻¹ * m' x = 1 := by
      refine D.rigid _ ?_
      refine (Set.Finite.preimage (f := fun b : D.B => (Sum.inl b : D.Letter))
        Sum.inl_injective.injOn (fin x)).subset fun b hb hg => hb ?_
      obtain ⟨g1, g2⟩ := hg
      obtain ⟨-, i1, l1, e1⟩ := id g1
      obtain ⟨-, i2, l2, e2⟩ := id g2
      have := key x _ _ _ g1 g2 l1 e1 l2 e2
      subst this
      have : (Sum.inl (m x • b) : D.Letter) = .inl (m' x • b) := l1.symm.trans l2
      rw [mul_smul, ← Sum.inl_injective this, inv_smul_smul]
    exact inv_mul_eq_one.1 this
  · funext x
    obtain ⟨j, hj⟩ := (Set.Finite.preimage (f := fun j : ℕ => (Sum.inr j : D.Letter))
      Sum.inr_injective.injOn (fin x)).exists_notMem
    obtain ⟨g1, g2⟩ := not_not.1 hj
    obtain ⟨-, i1, l1, e1⟩ := id g1
    obtain ⟨-, i2, l2, e2⟩ := id g2
    have := key x _ _ _ g1 g2 l1 e1 l2 e2
    subst this
    obtain ⟨k, hk, rfl⟩ := l1
    obtain ⟨k', hk', e⟩ := l2
    cases e
    omega

open Classical in
/-- The label `m_g`. -/
noncomputable def lm (g : Equiv.Perm D.Word) : D.Word → D.A :=
  if h : ∃ m n, D.Lab g m n then h.choose else 1

open Classical in
/-- The shift `n_g`. -/
noncomputable def ln (g : Equiv.Perm D.Word) : D.Word → ℤ :=
  if h : ∃ m n, D.Lab g m n then h.choose_spec.choose else 0

/-- `c_g`. -/
noncomputable def cg (g : Equiv.Perm D.Word) (x : D.Word) : ℤ_[p] := D.c (D.lm g x)

theorem lab_of_mem {g : Equiv.Perm D.Word} (hg : g ∈ D.G) : D.Lab g (D.lm g) (D.ln g) := by
  have h : ∃ m n, D.Lab g m n := hg
  rw [lm, ln, dite_eq_left h, dite_eq_left h]
  exact h.choose_spec.choose_spec

theorem lm_eq {g : Equiv.Perm D.Word} {m n} (h : D.Lab g m n) : D.lm g = m ∧ D.ln g = n :=
  (D.lab_of_mem ⟨m, n, h⟩).unique D h

theorem cg_eq {g : Equiv.Perm D.Word} {m n} (h : D.Lab g m n) (x : D.Word) :
    D.cg g x = D.c (m x) := by rw [cg, (D.lm_eq h).1]

theorem cg_one (x : D.Word) : D.cg 1 x = 0 := by rw [D.cg_eq D.lab_one]; simp

/-- Formula (1) for `c`. -/
theorem cg_mul {g h : Equiv.Perm D.Word} (hg : g ∈ D.G) (hh : h ∈ D.G) (x : D.Word) :
    D.cg (g * h) x = D.cg g (h x) + D.cg h x := by
  rw [D.cg_eq ((D.lab_of_mem hg).mul D (D.lab_of_mem hh))]; simp [cg]

theorem cg_inv {g : Equiv.Perm D.Word} (hg : g ∈ D.G) (x : D.Word) :
    D.cg g⁻¹ x = -D.cg g (g⁻¹ x) := by
  rw [D.cg_eq ((D.lab_of_mem hg).inv D)]; simp [cg]

theorem cg_int {g : Equiv.Perm D.Word} (hg : g ∈ D.G) (x y : D.Word) :
    ∃ k : ℤ, D.cg g x - D.cg g y = k := (D.lab_of_mem hg).int x y

/-! ### The subgroups `S`, `H`, `W`, `W₀` -/

/-- `S`: the elements all of whose numbers `c_g(x)` are integers. -/
def S : Subgroup (Equiv.Perm D.Word) where
  carrier := {g | g ∈ D.G ∧ ∀ x, ∃ k : ℤ, D.cg g x = k}
  one_mem' := ⟨one_mem _, fun x => ⟨0, by simp [D.cg_one]⟩⟩
  mul_mem' := fun {g h} hg hh => ⟨mul_mem hg.1 hh.1, fun x => by
    obtain ⟨k, hk⟩ := hg.2 (h x)
    obtain ⟨l, hl⟩ := hh.2 x
    exact ⟨k + l, by rw [D.cg_mul hg.1 hh.1, hk, hl]; push_cast; rfl⟩⟩
  inv_mem' := fun {g} hg => ⟨inv_mem hg.1, fun x => by
    obtain ⟨k, hk⟩ := hg.2 (g⁻¹ x)
    exact ⟨-k, by rw [D.cg_inv hg.1, hk]; push_cast; rfl⟩⟩

/-- `H`: the elements with `c_g = 0`. -/
def H : Subgroup (Equiv.Perm D.Word) where
  carrier := {g | g ∈ D.G ∧ ∀ x, D.cg g x = 0}
  one_mem' := ⟨one_mem _, D.cg_one⟩
  mul_mem' := fun hg hh => ⟨mul_mem hg.1 hh.1, fun x => by
    rw [D.cg_mul hg.1 hh.1, hg.2, hh.2, add_zero]⟩
  inv_mem' := fun hg => ⟨inv_mem hg.1, fun x => by rw [D.cg_inv hg.1, hg.2, neg_zero]⟩

theorem H_le_S : D.H ≤ D.S := fun _ h => ⟨h.1, fun x => ⟨0, by rw [h.2]; simp⟩⟩
theorem S_le_G : D.S ≤ D.G := fun _ h => h.1
theorem H_le_G : D.H ≤ D.G := fun _ h => h.1

/-- The elements of `W`: they fix the root, have no exceptional pairs, only labels in `P`, the
same number at all vertices, and no shifts. -/
structure IsW (g : Equiv.Perm D.Word) (m : D.Word → D.A) : Prop where
  root : g [] = []
  mem : ∀ x, m x ∈ D.P
  const : ∀ x, D.c (m x) = D.c (m [])
  eq : ∀ x i, g (x ++ [i]) = g x ++ [D.lt (m x) i]

theorem IsW.good {g : Equiv.Perm D.Word} {m} (h : D.IsW g m) (x : D.Word) (i : D.Letter) :
    D.Good g m 0 x i := by
  refine ⟨by rw [h.const, h.const x], D.lt (m x) i, ?_, h.eq x i⟩
  cases i with
  | inl b => exact (rfl : D.lt (m x) (.inl b) = .inl (m x • b))
  | inr j => exact ⟨j, by simp, rfl⟩

theorem IsW.lab {g : Equiv.Perm D.Word} {m} (h : D.IsW g m) : D.Lab g m 0 := by
  refine ⟨Set.finite_empty.subset fun q hq => (hq (h.good D _ _)).elim,
    Set.finite_empty.subset fun x hx => ?_, fun x y => ⟨0, ?_⟩⟩
  · rcases hx with hx | hx
    · exact (hx (h.mem x)).elim
    · exact (hx rfl).elim
  · rw [h.const x, h.const y]; simp

theorem IsW.length {g : Equiv.Perm D.Word} {m} (h : D.IsW g m) (x : D.Word) :
    (g x).length = x.length := by
  induction x using List.reverseRecOn with
  | nil => simp [h.root]
  | append_singleton x i ih => simp [h.eq, ih]

theorem IsW.prefix {g : Equiv.Perm D.Word} {m} (h : D.IsW g m) {x y : D.Word} (hxy : x <+: y) :
    g x <+: g y := by
  obtain ⟨r, rfl⟩ := hxy
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r i ih =>
    rw [← List.append_assoc, h.eq]
    exact ih.trans (List.prefix_append _ _)

/-- Apply the labels `m` along a word. -/
def walk : (D.Word → D.A) → D.Word → D.Word
  | _, [] => []
  | m, i :: w => D.lt (m []) i :: walk (fun v => m (i :: v)) w

/-- The inverse of `walk m`. -/
def iwalk : (D.Word → D.A) → D.Word → D.Word
  | _, [] => []
  | m, i :: w => D.lt (m [])⁻¹ i :: iwalk (fun v => m (D.lt (m [])⁻¹ i :: v)) w

theorem iwalk_walk (m : D.Word → D.A) (w : D.Word) : D.iwalk m (D.walk m w) = w := by
  induction w generalizing m with
  | nil => rfl
  | cons i w ih => simp [walk, iwalk, ih]

theorem walk_iwalk (m : D.Word → D.A) (w : D.Word) : D.walk m (D.iwalk m w) = w := by
  induction w generalizing m with
  | nil => rfl
  | cons i w ih => simp [walk, iwalk, ih]

theorem walk_concat (m : D.Word → D.A) (x : D.Word) (i : D.Letter) :
    D.walk m (x ++ [i]) = D.walk m x ++ [D.lt (m x) i] := by
  induction x generalizing m with
  | nil => rfl
  | cons j x ih => simp [walk, ih]

/-- The permutation with the labels `m`. -/
def wp (m : D.Word → D.A) : Equiv.Perm D.Word :=
  ⟨D.walk m, D.iwalk m, D.iwalk_walk m, D.walk_iwalk m⟩

theorem wp_apply (m : D.Word → D.A) (w : D.Word) : D.wp m w = D.walk m w := rfl

theorem isW_wp {m : D.Word → D.A} (hP : ∀ x, m x ∈ D.P) (hc : ∀ x, D.c (m x) = D.c (m [])) :
    D.IsW (D.wp m) m :=
  ⟨rfl, hP, hc, D.walk_concat m⟩

/-- There is only one element with given labels that fixes the root. -/
theorem IsW.eq_wp {g : Equiv.Perm D.Word} {m} (h : D.IsW g m) : g = D.wp m := by
  refine Equiv.ext fun x => ?_
  induction x using List.reverseRecOn with
  | nil => exact h.root
  | append_singleton x i ih => rw [h.eq, D.wp_apply, D.walk_concat, ih]; rfl

/-- The group `W`. -/
def W : Subgroup (Equiv.Perm D.Word) where
  carrier := {g | ∃ m, D.IsW g m}
  one_mem' := ⟨1, rfl, fun _ => one_mem _, fun _ => rfl, fun x i => by simp⟩
  mul_mem' := fun {g h} ⟨m, hg⟩ ⟨m', hh⟩ => by
    refine ⟨fun x => m (h x) * m' x, by simp [hh.root, hg.root],
      fun x => mul_mem (hg.mem _) (hh.mem x), fun x => ?_, fun x i => ?_⟩
    · simp only [D.c_mul, hg.const (h x), hh.const x, hg.const (h [])]
    · simp [hh.eq, hg.eq, map_mul]
  inv_mem' := fun {g} ⟨m, hg⟩ => by
    have e : g⁻¹ [] = [] := by rw [Equiv.Perm.inv_eq_iff_eq, hg.root]
    refine ⟨fun x => (m (g⁻¹ x))⁻¹, e, fun x => inv_mem (hg.mem _), fun x => ?_, fun x i => ?_⟩
    · simp only [D.c_inv, hg.const (g⁻¹ x), hg.const (g⁻¹ [])]
    · rw [Equiv.Perm.inv_eq_iff_eq, hg.eq]; simp

theorem W_le_G : D.W ≤ D.G := fun _ ⟨_, h⟩ => ⟨_, _, h.lab D⟩

/-- `W₀`: the elements of `W` with number `0`. -/
def W0 : Subgroup (Equiv.Perm D.Word) := D.W ⊓ D.H

theorem W0_le_W : D.W0 ≤ D.W := inf_le_left
theorem W0_le_H : D.W0 ≤ D.H := inf_le_right

theorem isW_of_mem {g : Equiv.Perm D.Word} (hg : g ∈ D.W) : D.IsW g (D.lm g) := by
  obtain ⟨m, h⟩ := hg
  rw [(D.lm_eq (h.lab D)).1]; exact h

theorem cg_const {g : Equiv.Perm D.Word} (hg : g ∈ D.W) (x : D.Word) : D.cg g x = D.cg g [] :=
  (D.isW_of_mem hg).const x

theorem mem_W0 {g : Equiv.Perm D.Word} (hg : g ∈ D.W) : g ∈ D.W0 ↔ D.cg g [] = 0 :=
  ⟨fun h => h.2.2 _, fun h => ⟨hg, D.W_le_G hg, fun x => by rw [D.cg_const hg, h]⟩⟩

theorem wp_mem_W0 {m : D.Word → D.A} (hm : ∀ x, m x ∈ D.P0) : D.wp m ∈ D.W0 := by
  have h := D.isW_wp (fun x => (hm x).1) (fun x => by
    rw [(D.c_eq_zero).2 (hm x).2, (D.c_eq_zero).2 (hm []).2])
  refine (D.mem_W0 ⟨_, h⟩).2 ?_
  rw [D.cg_eq (h.lab D)]; exact D.c_eq_zero.2 (hm []).2

/-! ### Copies, single labels, class 1 and swaps -/

open Classical in
/-- The action of `h` inside the subtree `T_x`. -/
noncomputable def copyFun (x : D.Word) (h : Equiv.Perm D.Word) (v : D.Word) : D.Word :=
  if x <+: v then x ++ h (v.drop x.length) else v

theorem copyFun_append (x w : D.Word) (h : Equiv.Perm D.Word) :
    D.copyFun x h (x ++ w) = x ++ h w := by
  rw [copyFun, ite_eq_left (List.prefix_append _ _), List.drop_left]

theorem copyFun_off {x v : D.Word} (hv : ¬x <+: v) (h : Equiv.Perm D.Word) :
    D.copyFun x h v = v := ite_eq_right hv

theorem copyFun_copyFun (x v : D.Word) (g h : Equiv.Perm D.Word) :
    D.copyFun x g (D.copyFun x h v) = D.copyFun x (g * h) v := by
  by_cases hv : x <+: v
  · obtain ⟨r, rfl⟩ := hv
    simp [copyFun_append]
  · simp [D.copyFun_off hv]

theorem copyFun_one (x v : D.Word) : D.copyFun x 1 v = v := by
  by_cases hv : x <+: v
  · obtain ⟨r, rfl⟩ := hv
    simp [copyFun_append]
  · simp [D.copyFun_off hv]

/-- The copy `h ^ x`. -/
noncomputable def copy (x : D.Word) : Equiv.Perm D.Word →* Equiv.Perm D.Word where
  toFun h := ⟨D.copyFun x h, D.copyFun x h⁻¹,
    fun v => by rw [copyFun_copyFun, inv_mul_cancel, copyFun_one],
    fun v => by rw [copyFun_copyFun, mul_inv_cancel, copyFun_one]⟩
  map_one' := Equiv.ext (D.copyFun_one x)
  map_mul' g h := Equiv.ext fun v => (D.copyFun_copyFun x v g h).symm

@[simp] theorem copy_append (x w : D.Word) (h : Equiv.Perm D.Word) :
    D.copy x h (x ++ w) = x ++ h w := D.copyFun_append x w h

theorem copy_off {x v : D.Word} (hv : ¬x <+: v) (h : Equiv.Perm D.Word) : D.copy x h v = v :=
  D.copyFun_off hv h

theorem copy_self (x : D.Word) {h : Equiv.Perm D.Word} (hh : h [] = []) : D.copy x h x = x := by
  have := D.copy_append x [] h
  rwa [List.append_nil, hh, List.append_nil] at this

theorem copy_injective (x : D.Word) : Function.Injective (D.copy x) := fun g h e => by
  refine Equiv.ext fun w => ?_
  have := congrArg (fun k : Equiv.Perm D.Word => k (x ++ w)) e
  simpa using this

theorem copy_copy (x y : D.Word) (h : Equiv.Perm D.Word) :
    D.copy x (D.copy y h) = D.copy (x ++ y) h := by
  refine Equiv.ext fun v => ?_
  by_cases hv : x <+: v
  · obtain ⟨r, rfl⟩ := hv
    by_cases hr : y <+: r
    · obtain ⟨s, rfl⟩ := hr
      rw [D.copy_append, D.copy_append, ← List.append_assoc x y s, D.copy_append, List.append_assoc]
    · rw [D.copy_append, D.copy_off hr, D.copy_off]
      rwa [List.prefix_append_right_inj]
  · rw [D.copy_off hv, D.copy_off]
    exact fun h' => hv ((List.prefix_append _ _).trans h')

theorem cg_prefix_off {x v : D.Word} {i : D.Letter} (hv : ¬x <+: v ++ [i]) : ¬x <+: v := fun h =>
  hv (h.trans (List.prefix_append _ _))

open Classical in
/-- The labels of a copy. -/
noncomputable def copyM (x : D.Word) (m : D.Word → D.A) (v : D.Word) : D.A :=
  if x <+: v then m (v.drop x.length) else 1

open Classical in
/-- The shifts of a copy. -/
noncomputable def copyN (x : D.Word) (n : D.Word → ℤ) (v : D.Word) : ℤ :=
  if x <+: v then n (v.drop x.length) else 0

theorem copyM_append (x u : D.Word) (m : D.Word → D.A) : D.copyM x m (x ++ u) = m u := by
  rw [copyM, ite_eq_left (List.prefix_append _ _), List.drop_left]

theorem copyN_append (x u : D.Word) (n : D.Word → ℤ) : D.copyN x n (x ++ u) = n u := by
  rw [copyN, ite_eq_left (List.prefix_append _ _), List.drop_left]

theorem lab_copy {h : Equiv.Perm D.Word} {m n} (hh : D.Lab h m n)
    (hint : ∀ u, ∃ k : ℤ, D.c (m u) = k) (x : D.Word) :
    D.Lab (D.copy x h) (D.copyM x m) (D.copyN x n) := by
  refine ⟨?_, ?_, fun a b => ?_⟩
  · refine ((hh.exc.image fun q => (x ++ q.1, q.2)).union
      (Set.Finite.preimage (f := fun q : D.Word × D.Letter => q.1 ++ [q.2])
        D.concat_injective.injOn (Set.finite_singleton x))).subset fun q hq => ?_
    obtain ⟨v, i⟩ := q
    by_cases hv : x <+: v
    · obtain ⟨u, rfl⟩ := hv
      refine .inl ⟨(u, i), fun good => hq ?_, rfl⟩
      obtain ⟨c1, i', l, e⟩ := good
      refine ⟨?_, i', ?_, ?_⟩
      · change D.c (D.copyM x m ((x ++ u) ++ [i])) = D.c (D.copyM x m (x ++ u))
        rw [List.append_assoc, copyM_append, copyM_append]; exact c1
      · change D.Lam (D.copyM x m (x ++ u)) (D.copyN x n (x ++ u)) i i'
        rwa [copyM_append, copyN_append]
      · change D.copy x h ((x ++ u) ++ [i]) = D.copy x h (x ++ u) ++ [i']
        rw [List.append_assoc, copy_append, copy_append, e, List.append_assoc]
    · by_cases hvi : x <+: v ++ [i]
      · refine .inr ?_
        exact ((List.prefix_concat_iff.1 hvi).resolve_right hv).symm
      · refine absurd ?_ hq
        refine ⟨?_, i, ?_, ?_⟩
        · simp [copyM, hv, hvi]
        · simp only [copyM, copyN, hv, ite_false]
          cases i with
          | inl b => exact (by simp [Lam] : D.Lam 1 0 (.inl b) (.inl b))
          | inr j => exact ⟨j, by simp, rfl⟩
        · change D.copy x h (v ++ [i]) = D.copy x h v ++ [i]
          rw [D.copy_off hv, D.copy_off hvi]
  · refine (hh.sup.image (x ++ ·)).subset fun v hv => ?_
    by_cases h' : x <+: v
    · obtain ⟨u, rfl⟩ := h'
      refine ⟨u, ?_, rfl⟩
      simpa only [Set.mem_ofPred_eq, copyM_append, copyN_append] using hv
    · simp [copyM, copyN, h'] at hv
  · have : ∀ v, ∃ k : ℤ, D.c (D.copyM x m v) = k := fun v => by
      by_cases h' : x <+: v
      · simpa only [copyM, h', ite_true] using hint _
      · exact ⟨0, by simp [copyM, h']⟩
    obtain ⟨k, hk⟩ := this a
    obtain ⟨l, hl⟩ := this b
    exact ⟨k - l, by rw [hk, hl]; push_cast; rfl⟩

theorem copy_mem_S {h : Equiv.Perm D.Word} (hh : h ∈ D.S) (x : D.Word) : D.copy x h ∈ D.S := by
  have L := D.lab_copy (D.lab_of_mem hh.1) hh.2 x
  refine ⟨⟨_, _, L⟩, fun v => ?_⟩
  rw [D.cg_eq L]
  by_cases h' : x <+: v
  · simp only [copyM, h', ite_true]; exact hh.2 _
  · exact ⟨0, by simp [copyM, h']⟩

theorem cg_copy_append {h : Equiv.Perm D.Word} (hh : h ∈ D.S) (x u : D.Word) :
    D.cg (D.copy x h) (x ++ u) = D.cg h u := by
  rw [D.cg_eq (D.lab_copy (D.lab_of_mem hh.1) hh.2 x), copyM_append]; rfl

theorem cg_copy_off {h : Equiv.Perm D.Word} (hh : h ∈ D.S) {x v : D.Word} (hv : ¬x <+: v) :
    D.cg (D.copy x h) v = 0 := by
  rw [D.cg_eq (D.lab_copy (D.lab_of_mem hh.1) hh.2 x)]; simp [copyM, hv]

theorem copy_mem_H {h : Equiv.Perm D.Word} (hh : h ∈ D.H) (x : D.Word) : D.copy x h ∈ D.H := by
  have hS := D.H_le_S hh
  refine ⟨(D.copy_mem_S hS x).1, fun v => ?_⟩
  by_cases h' : x <+: v
  · obtain ⟨u, rfl⟩ := h'
    rw [D.cg_copy_append hS, hh.2]
  · exact D.cg_copy_off hS h'

/-- The labels of the permutation that acts on the first letter by `a`. -/
def rootM (a : D.A) : D.Word → D.A
  | [] => a
  | _ => 1

/-- The permutation that acts on the first letter of a word by `a`. -/
def lp (a : D.A) : Equiv.Perm D.Word := D.wp (D.rootM a)

theorem walk_const_one (w : D.Word) : D.walk (fun _ => 1) w = w := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [walk, ih]

theorem lp_nil (a : D.A) : D.lp a [] = [] := rfl

theorem lp_cons (a : D.A) (i : D.Letter) (w : D.Word) : D.lp a (i :: w) = D.lt a i :: w :=
  congrArg (D.lt a i :: ·) (D.walk_const_one w)

theorem lp_mul (a b : D.A) : D.lp (a * b) = D.lp a * D.lp b := by
  refine Equiv.ext fun w => ?_
  cases w <;> simp [lp_nil, lp_cons, map_mul]

theorem lab_lp {a : D.A} (ha : D.c a = 0) : D.Lab (D.lp a) (D.rootM a) 0 := by
  have hc : ∀ v, D.c (D.rootM a v) = 0 := fun v => by cases v <;> simp [rootM, ha]
  have good : ∀ v i, D.Good (D.lp a) (D.rootM a) 0 v i := by
    intro v i
    refine ⟨by rw [hc, hc], D.lt (D.rootM a v) i, ?_, D.walk_concat _ _ _⟩
    cases i with
    | inl b => exact (rfl : D.lt _ (.inl b) = .inl _)
    | inr j => exact ⟨j, by simp, rfl⟩
  refine ⟨Set.finite_empty.subset fun q hq => (hq (good _ _)).elim,
    (Set.finite_singleton []).subset fun v hv => ?_, fun x y => ⟨0, by simp [hc]⟩⟩
  cases v with
  | nil => rfl
  | cons i v => simp [rootM] at hv

theorem lp_mem_H {a : D.A} (ha : D.c a = 0) : D.lp a ∈ D.H :=
  ⟨⟨_, _, D.lab_lp ha⟩, fun v => by
    rw [D.cg_eq (D.lab_lp ha)]; cases v <;> simp [rootM, ha]⟩

/-- The single label `q_[x]`. -/
noncomputable def qx (x : D.Word) : D.A →* Equiv.Perm D.Word where
  toFun a := D.copy x (D.lp a)
  map_one' := by
    have : D.lp 1 = 1 := by
      refine Equiv.ext fun w => ?_
      cases w <;> simp [lp_nil, lp_cons]
    rw [this, map_one]
  map_mul' a b := by rw [D.lp_mul, map_mul]

theorem qx_apply (x : D.Word) (a : D.A) : D.qx x a = D.copy x (D.lp a) := rfl

theorem qx_append (x w : D.Word) (a : D.A) (i : D.Letter) :
    D.qx x a (x ++ i :: w) = x ++ D.lt a i :: w := by
  rw [qx_apply, copy_append, lp_cons]

theorem qx_self (x : D.Word) (a : D.A) : D.qx x a x = x := D.copy_self x (D.lp_nil a)

theorem qx_off {x v : D.Word} (hv : ¬x <+: v) (a : D.A) : D.qx x a v = v := D.copy_off hv _

theorem qx_mem_H {a : D.A} (ha : D.c a = 0) (x : D.Word) : D.qx x a ∈ D.H :=
  D.copy_mem_H (D.lp_mem_H ha) x

/-- The element `z_∅`: the label `a` at every vertex. -/
def zr (a : D.A) : Equiv.Perm D.Word := D.wp fun _ => a

theorem isW_zr {a : D.A} (ha : a ∈ D.P) : D.IsW (D.zr a) fun _ => a :=
  D.isW_wp (fun _ => ha) fun _ => rfl

/-- `z_∅`, with the label `μ` at every vertex. -/
def zroot : Equiv.Perm D.Word := D.zr D.μ

theorem c_μ : D.c D.μ = 1 := by rw [c, D.κ_μ]; rfl

theorem zroot_mem_W : D.zroot ∈ D.W := ⟨_, D.isW_zr D.μ_mem⟩

theorem cg_zroot (x : D.Word) : D.cg D.zroot x = 1 := by
  rw [zroot, D.cg_eq ((D.isW_zr D.μ_mem).lab D)]; exact D.c_μ

theorem zroot_mem_S : D.zroot ∈ D.S :=
  ⟨D.W_le_G D.zroot_mem_W, fun x => ⟨1, by rw [D.cg_zroot]; simp⟩⟩

/-- The element `z_x`. -/
noncomputable def z (x : D.Word) : Equiv.Perm D.Word := D.copy x D.zroot

theorem z_mem_S (x : D.Word) : D.z x ∈ D.S := D.copy_mem_S D.zroot_mem_S x

theorem cg_z_append (x u : D.Word) : D.cg (D.z x) (x ++ u) = 1 := by
  rw [z, D.cg_copy_append D.zroot_mem_S, D.cg_zroot]

theorem cg_z_off {x v : D.Word} (hv : ¬x <+: v) : D.cg (D.z x) v = 0 :=
  D.cg_copy_off D.zroot_mem_S hv

open Classical in
/-- The exchange of the subtrees `T_x` and `T_y`. -/
noncomputable def tauFun (x y v : D.Word) : D.Word :=
  if x <+: v then y ++ v.drop x.length else if y <+: v then x ++ v.drop y.length else v

/-- Two words are incomparable. -/
def Inc (x y : D.Word) : Prop := ¬x <+: y ∧ ¬y <+: x

theorem Inc.not_prefix_append {x y : D.Word} (h : D.Inc x y) (w : D.Word) : ¬x <+: y ++ w :=
  fun h' => (List.prefix_or_prefix_of_prefix h' (List.prefix_append y w)).elim h.1 h.2

theorem Inc.symm {x y : D.Word} (h : D.Inc x y) : D.Inc y x := And.symm h

theorem tauFun_left {x y : D.Word} (w : D.Word) : D.tauFun x y (x ++ w) = y ++ w := by
  rw [tauFun, ite_eq_left (List.prefix_append _ _), List.drop_left]

theorem tauFun_right {x y : D.Word} (h : D.Inc x y) (w : D.Word) :
    D.tauFun x y (y ++ w) = x ++ w := by
  rw [tauFun, ite_eq_right (h.not_prefix_append D w), ite_eq_left (List.prefix_append _ _),
    List.drop_left]

theorem tauFun_off {x y v : D.Word} (hx : ¬x <+: v) (hy : ¬y <+: v) : D.tauFun x y v = v := by
  rw [tauFun, ite_eq_right hx, ite_eq_right hy]

theorem tauFun_invol {x y : D.Word} (h : D.Inc x y) : Function.Involutive (D.tauFun x y) := by
  intro v
  by_cases hx : x <+: v
  · obtain ⟨w, rfl⟩ := hx
    rw [tauFun_left, D.tauFun_right h]
  by_cases hy : y <+: v
  · obtain ⟨w, rfl⟩ := hy
    rw [D.tauFun_right h, tauFun_left]
  rw [D.tauFun_off hx hy, D.tauFun_off hx hy]

open Classical in
/-- The swap `τ_{x,y}` (the identity if the words are comparable). -/
noncomputable def tau (x y : D.Word) : Equiv.Perm D.Word :=
  if h : D.Inc x y then (D.tauFun_invol h).toPerm _ else 1

theorem tau_apply {x y : D.Word} (h : D.Inc x y) (v : D.Word) : D.tau x y v = D.tauFun x y v := by
  rw [tau, dite_eq_left h]; rfl

theorem tau_left {x y : D.Word} (h : D.Inc x y) (w : D.Word) : D.tau x y (x ++ w) = y ++ w := by
  rw [D.tau_apply h, tauFun_left]

theorem tau_right {x y : D.Word} (h : D.Inc x y) (w : D.Word) : D.tau x y (y ++ w) = x ++ w := by
  rw [D.tau_apply h, D.tauFun_right h]

theorem tau_off {x y v : D.Word} (h : D.Inc x y) (hx : ¬x <+: v) (hy : ¬y <+: v) :
    D.tau x y v = v := by rw [D.tau_apply h, D.tauFun_off hx hy]

/-- A swap moves children with their parent, except into `x` and `y` themselves. -/
theorem tau_concat {x y v : D.Word} (h : D.Inc x y) {k : D.Letter} (hx : v ++ [k] ≠ x)
    (hy : v ++ [k] ≠ y) : D.tau x y (v ++ [k]) = D.tau x y v ++ [k] := by
  by_cases h1 : x <+: v
  · obtain ⟨w, rfl⟩ := h1
    rw [List.append_assoc, D.tau_left h, D.tau_left h, List.append_assoc]
  by_cases h2 : y <+: v
  · obtain ⟨w, rfl⟩ := h2
    rw [List.append_assoc, D.tau_right h, D.tau_right h, List.append_assoc]
  rw [D.tau_off h h1 h2, D.tau_off h]
  · exact fun h' => (List.prefix_concat_iff.1 h').elim (fun e => hx e.symm) h1
  · exact fun h' => (List.prefix_concat_iff.1 h').elim (fun e => hy e.symm) h2

theorem lam_one (i : D.Letter) : D.Lam 1 0 i i := by
  cases i with
  | inl b => exact (by simp [Lam] : D.Lam 1 0 (.inl b) (.inl b))
  | inr j => exact ⟨j, by simp, rfl⟩

theorem lab_tau {x y : D.Word} (h : D.Inc x y) : D.Lab (D.tau x y) 1 0 := by
  refine ⟨?_, Set.finite_empty.subset fun v hv => by simp at hv, fun a b => ⟨0, by simp⟩⟩
  refine ((Set.Finite.preimage (f := fun q : D.Word × D.Letter => q.1 ++ [q.2])
    D.concat_injective.injOn (Set.toFinite {x, y}))).subset fun q hq => ?_
  by_contra hc
  simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
  exact hq ⟨rfl, q.2, D.lam_one _, D.tau_concat h hc.1 hc.2⟩

theorem tau_mem_H {x y : D.Word} (h : D.Inc x y) : D.tau x y ∈ D.H :=
  ⟨⟨_, _, D.lab_tau h⟩, fun v => by rw [D.cg_eq (D.lab_tau h)]; simp⟩

theorem tau_mem_H' (x y : D.Word) : D.tau x y ∈ D.H := by
  by_cases h : D.Inc x y
  · exact D.tau_mem_H h
  · rw [tau, dite_eq_right h]; exact one_mem _

/-! ### The formulas (2) -/

/-- Formula (2) for copies. -/
theorem conj_copy {h : Equiv.Perm D.Word} {x y : D.Word} (hxy : ∀ w, h (x ++ w) = y ++ w)
    (g : Equiv.Perm D.Word) : h * D.copy x g * h⁻¹ = D.copy y g := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Equiv.ext fun v => ?_
  simp only [Equiv.Perm.mul_apply]
  by_cases hv : x <+: v
  · obtain ⟨w, rfl⟩ := hv
    rw [copy_append, hxy, hxy, copy_append]
  · rw [D.copy_off hv, D.copy_off]
    rintro ⟨w, hw⟩
    rw [← hxy] at hw
    exact hv ⟨w, h.injective hw⟩

theorem conj_qx {h : Equiv.Perm D.Word} {x y : D.Word} (hxy : ∀ w, h (x ++ w) = y ++ w)
    (a : D.A) : h * D.qx x a * h⁻¹ = D.qx y a := D.conj_copy hxy _

theorem conj_z {h : Equiv.Perm D.Word} {x y : D.Word} (hxy : ∀ w, h (x ++ w) = y ++ w) :
    h * D.z x * h⁻¹ = D.z y := D.conj_copy hxy _

end Data

end StickySubgroups
