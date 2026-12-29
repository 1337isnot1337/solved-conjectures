import Conjectures.JustInfiniteCommensuratorTypes.Wreath
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Separation.Hausdorff

/-!
# Towers and their limit groups

`Tower` is the data of Section 2 of the written proof.  The group `𝒯.M` is the union of the inverse
limits `M_i`.  We construct it as the group of all sequences `(x_j)` with `x_j ∈ P_j` that are
compatible from some index on, up to equality from some index on.  `𝒯.Val g i a` says that `g` lies
in `M_i` and that its projection to `P_i` is `a`; so `𝒯.level i` is `M_i` and `𝒯.B i` is the kernel
`B_i` of the projection.
-/

namespace JustInfiniteCommensuratorTypes

open SemidirectProduct Topology

/-- A tower: finite groups `P_j ≠ 1`, finite nonabelian simple groups `S_j`, finite faithful
`P_j`-sets `Y_j`, and injective homomorphisms `ι_j : S_j ^ Y_j ⋊ P_j → P_{j+1}` such that no factor
of `S_j ^ Y_j` has a fixed point in `Y_{j+1}`. -/
structure Tower where
  P : ℕ → Type
  S : ℕ → Type
  Y : ℕ → Type
  [groupP : ∀ j, Group (P j)]
  [finiteP : ∀ j, Finite (P j)]
  [nontrivialP : ∀ j, Nontrivial (P j)]
  [groupS : ∀ j, Group (S j)]
  [finiteS : ∀ j, Finite (S j)]
  [simpleS : ∀ j, IsSimpleGroup (S j)]
  [finiteY : ∀ j, Finite (Y j)]
  [actY : ∀ j, MulAction (P j) (Y j)]
  [faithfulY : ∀ j, FaithfulSMul (P j) (Y j)]
  nonabelian : ∀ j, ∃ a b : S j, a * b ≠ b * a
  ι : ∀ j, Wr (Y j) (S j) (P j) →* P (j + 1)
  ι_injective : ∀ j, Function.Injective (ι j)
  /-- Condition (A). -/
  condA : ∀ j (y : Y j) (y' : Y (j + 1)), ∃ u : Y j → S j, Supp y u ∧ ι j (inl u) • y' ≠ y'

namespace Tower

attribute [instance] groupP finiteP nontrivialP groupS finiteS simpleS finiteY actY faithfulY

variable (𝒯 : Tower)

/-- The group `E_j = S_j ^ Y_j ⋊ P_j`. -/
abbrev E (j : ℕ) : Type := Wr (𝒯.Y j) (𝒯.S j) (𝒯.P j)

/-- `b ∈ P_{j+1}` lies in the image of `E_j` and is mapped to `a ∈ P_j`. -/
def Link (j : ℕ) (a : 𝒯.P j) (b : 𝒯.P (j + 1)) : Prop := ∃ e : 𝒯.E j, e.right = a ∧ 𝒯.ι j e = b

variable {𝒯}

theorem Link.one (j : ℕ) : 𝒯.Link j 1 1 := ⟨1, rfl, map_one _⟩

theorem Link.mul {j : ℕ} {a a' : 𝒯.P j} {b b' : 𝒯.P (j + 1)} (h : 𝒯.Link j a b)
    (h' : 𝒯.Link j a' b') : 𝒯.Link j (a * a') (b * b') := by
  obtain ⟨e, rfl, rfl⟩ := h
  obtain ⟨e', rfl, rfl⟩ := h'
  exact ⟨e * e', rfl, map_mul _ _ _⟩

theorem Link.inv {j : ℕ} {a : 𝒯.P j} {b : 𝒯.P (j + 1)} (h : 𝒯.Link j a b) :
    𝒯.Link j a⁻¹ b⁻¹ := by
  obtain ⟨e, rfl, rfl⟩ := h
  exact ⟨e⁻¹, rfl, map_inv _ _⟩

theorem Link.unique {j : ℕ} {a a' : 𝒯.P j} {b : 𝒯.P (j + 1)} (h : 𝒯.Link j a b)
    (h' : 𝒯.Link j a' b) : a = a' := by
  obtain ⟨e, rfl, rfl⟩ := h
  obtain ⟨e', rfl, h⟩ := h'
  rw [𝒯.ι_injective j h]

theorem link_descend {x y : ∀ j, 𝒯.P j} {i k : ℕ} (hik : i ≤ k)
    (hx : ∀ j ≥ i, 𝒯.Link j (x j) (x (j + 1))) (hy : ∀ j ≥ i, 𝒯.Link j (y j) (y (j + 1)))
    (h : x k = y k) : x i = y i := by
  induction k, hik using Nat.le_induction with
  | base => exact h
  | succ k hk ih => exact ih ((hx k hk).unique (h ▸ hy k hk))

variable (𝒯)

/-- The sequences that are compatible from some index on. -/
def seqs : Subgroup (∀ j, 𝒯.P j) where
  carrier := {x | ∃ i, ∀ j ≥ i, 𝒯.Link j (x j) (x (j + 1))}
  one_mem' := ⟨0, fun j _ => Link.one j⟩
  mul_mem' := by
    rintro x y ⟨i, hx⟩ ⟨k, hy⟩
    exact ⟨max i k, fun j hj => (hx j (le_of_max_le_left hj)).mul (hy j (le_of_max_le_right hj))⟩
  inv_mem' := by
    rintro x ⟨i, hx⟩
    exact ⟨i, fun j hj => (hx j hj).inv⟩

/-- The sequences that are trivial from some index on. -/
def tails : Subgroup 𝒯.seqs where
  carrier := {x | ∃ i, ∀ j ≥ i, x.1 j = 1}
  one_mem' := ⟨0, fun _ _ => rfl⟩
  mul_mem' := by
    rintro x y ⟨i, hx⟩ ⟨k, hy⟩
    refine ⟨max i k, fun j hj => ?_⟩
    change x.1 j * y.1 j = 1
    rw [hx j (le_of_max_le_left hj), hy j (le_of_max_le_right hj), one_mul]
  inv_mem' := by
    rintro x ⟨i, hx⟩
    exact ⟨i, fun j hj => inv_eq_one.2 (hx j hj)⟩

instance : 𝒯.tails.Normal := ⟨by
  rintro x ⟨i, hx⟩ g
  refine ⟨i, fun j hj => ?_⟩
  change g.1 j * x.1 j * (g.1 j)⁻¹ = 1
  rw [hx j hj, mul_one, mul_inv_cancel]⟩

/-- The group `M`, the union of the groups `M_i`. -/
def M : Type := 𝒯.seqs ⧸ 𝒯.tails

instance : Group 𝒯.M := inferInstanceAs (Group (𝒯.seqs ⧸ 𝒯.tails))

/-- The class of a sequence. -/
def cls : 𝒯.seqs →* 𝒯.M := QuotientGroup.mk' 𝒯.tails

theorem cls_surjective : Function.Surjective 𝒯.cls := QuotientGroup.mk'_surjective _

theorem cls_eq_one {x : 𝒯.seqs} : 𝒯.cls x = 1 ↔ ∃ i, ∀ j ≥ i, x.1 j = 1 :=
  QuotientGroup.eq_one_iff x

theorem cls_eq {x y : 𝒯.seqs} : 𝒯.cls x = 𝒯.cls y ↔ ∃ i, ∀ j ≥ i, x.1 j = y.1 j := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, cls_eq_one]
  exact exists_congr fun i => forall₂_congr fun j _ => mul_inv_eq_one (a := x.1 j) (b := y.1 j)

/-- `g` lies in `M_i` and its projection to `P_i` is `a`. -/
def Val (g : 𝒯.M) (i : ℕ) (a : 𝒯.P i) : Prop :=
  ∃ x : 𝒯.seqs, 𝒯.cls x = g ∧ (∀ j ≥ i, 𝒯.Link j (x.1 j) (x.1 (j + 1))) ∧ x.1 i = a

variable {𝒯}

theorem Val.unique {g : 𝒯.M} {i : ℕ} {a b : 𝒯.P i} (h : 𝒯.Val g i a) (h' : 𝒯.Val g i b) :
    a = b := by
  obtain ⟨x, rfl, hx, rfl⟩ := h
  obtain ⟨y, hxy, hy, rfl⟩ := h'
  obtain ⟨k, hk⟩ := 𝒯.cls_eq.1 hxy
  exact (link_descend (le_max_left i k) hy hx (hk _ (le_max_right i k))).symm

theorem Val.one (i : ℕ) : 𝒯.Val 1 i 1 := ⟨1, map_one _, fun j _ => Link.one j, rfl⟩

theorem Val.mul {g h : 𝒯.M} {i : ℕ} {a b : 𝒯.P i} (hg : 𝒯.Val g i a) (hh : 𝒯.Val h i b) :
    𝒯.Val (g * h) i (a * b) := by
  obtain ⟨x, rfl, hx, rfl⟩ := hg
  obtain ⟨y, rfl, hy, rfl⟩ := hh
  exact ⟨x * y, map_mul _ _ _, fun j hj => (hx j hj).mul (hy j hj), rfl⟩

theorem Val.inv {g : 𝒯.M} {i : ℕ} {a : 𝒯.P i} (hg : 𝒯.Val g i a) : 𝒯.Val g⁻¹ i a⁻¹ := by
  obtain ⟨x, rfl, hx, rfl⟩ := hg
  exact ⟨x⁻¹, map_inv _ _, fun j hj => (hx j hj).inv, rfl⟩

theorem Val.conj {g h : 𝒯.M} {i : ℕ} {a b : 𝒯.P i} (hg : 𝒯.Val g i a) (hh : 𝒯.Val h i b) :
    𝒯.Val (g * h * g⁻¹) i (a * b * a⁻¹) := (hg.mul hh).mul hg.inv

theorem Val.of_seq (x : 𝒯.seqs) {i : ℕ} (hx : ∀ j ≥ i, 𝒯.Link j (x.1 j) (x.1 (j + 1))) {j : ℕ}
    (hj : j ≥ i) : 𝒯.Val (𝒯.cls x) j (x.1 j) := ⟨x, rfl, fun k hk => hx k (hj.trans hk), rfl⟩

theorem Val.succ {g : 𝒯.M} {i : ℕ} {a : 𝒯.P i} (h : 𝒯.Val g i a) :
    ∃ e : 𝒯.E i, e.right = a ∧ 𝒯.Val g (i + 1) (𝒯.ι i e) := by
  obtain ⟨x, rfl, hx, rfl⟩ := h
  obtain ⟨e, he, he'⟩ := hx i le_rfl
  exact ⟨e, he, he' ▸ Val.of_seq x hx (Nat.le_succ i)⟩

theorem Val.pred {g : 𝒯.M} {i : ℕ} {e : 𝒯.E i} (h : 𝒯.Val g (i + 1) (𝒯.ι i e)) :
    𝒯.Val g i e.right := by
  classical
  obtain ⟨x, rfl, hx, hxe⟩ := h
  let y : ∀ j, 𝒯.P j := Function.update x.1 i e.right
  have hyi : y i = e.right := Function.update_self ..
  have hy1 : ∀ j ≥ i + 1, y j = x.1 j := fun j hj => Function.update_of_ne (by omega) _ _
  have hy : ∀ j ≥ i, 𝒯.Link j (y j) (y (j + 1)) := by
    intro j hj
    rcases hj.eq_or_lt with rfl | hj
    · rw [hyi, hy1 _ le_rfl, hxe]
      exact ⟨e, rfl, rfl⟩
    · rw [hy1 j hj, hy1 _ (by omega)]
      exact hx j hj
  exact ⟨⟨y, i, hy⟩, 𝒯.cls_eq.2 ⟨i + 1, hy1⟩, hy, hyi⟩

theorem Val.mono {g : 𝒯.M} {i : ℕ} {a : 𝒯.P i} (h : 𝒯.Val g i a) {j : ℕ} (hij : i ≤ j) :
    ∃ b, 𝒯.Val g j b := by
  obtain ⟨x, rfl, hx, rfl⟩ := h
  exact ⟨_, Val.of_seq x hx hij⟩

theorem exists_val (g : 𝒯.M) : ∃ i a, 𝒯.Val g i a := by
  obtain ⟨x, rfl⟩ := 𝒯.cls_surjective g
  obtain ⟨i, hi⟩ := x.2
  exact ⟨i, _, Val.of_seq x hi le_rfl⟩

/-- The projection `M_i → P_i` is surjective. -/
theorem val_surjective (i : ℕ) (a : 𝒯.P i) : ∃ g, 𝒯.Val g i a := by
  classical
  let x : ∀ j, 𝒯.P j := fun j => Nat.rec (motive := fun j => 𝒯.P j)
    (if h : i = 0 then cast (congrArg 𝒯.P h) a else 1)
    (fun j xj => if h : i = j + 1 then cast (congrArg 𝒯.P h) a else 𝒯.ι j (inr xj)) j
  have hxi : x i = a := by
    cases i with
    | zero => rfl
    | succ i => exact dite_eq_left rfl
  have hx : ∀ j ≥ i, 𝒯.Link j (x j) (x (j + 1)) := fun j hj =>
    ⟨inr (x j), rfl, by symm; change dite _ _ _ = _; exact dite_eq_right (by omega)⟩
  exact ⟨𝒯.cls ⟨x, i, hx⟩, _, rfl, hx, hxi⟩

theorem eq_one_of_val {g : 𝒯.M} {m : ℕ} (h : ∀ i ≥ m, 𝒯.Val g i 1) : g = 1 := by
  obtain ⟨x, rfl, hx, -⟩ := h m le_rfl
  exact 𝒯.cls_eq_one.2 ⟨m, fun j hj => (Val.of_seq x hx hj).unique (h j hj)⟩

theorem Val.eq_of {g : 𝒯.M} {i : ℕ} {a b : 𝒯.P i} (h : 𝒯.Val g i a) (hab : a = b) :
    𝒯.Val g i b := hab ▸ h

variable (𝒯)

/-- The subgroup `M_i`. -/
def level (i : ℕ) : Subgroup 𝒯.M where
  carrier := {g | ∃ a, 𝒯.Val g i a}
  one_mem' := ⟨1, Val.one i⟩
  mul_mem' := by rintro g h ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨_, ha.mul hb⟩
  inv_mem' := by rintro g ⟨a, ha⟩; exact ⟨_, ha.inv⟩

/-- The subgroup `B_i`, the kernel of the projection `M_i → P_i`. -/
def B (i : ℕ) : Subgroup 𝒯.M where
  carrier := {g | 𝒯.Val g i 1}
  one_mem' := Val.one i
  mul_mem' := fun hg hh => (hg.mul hh).eq_of (one_mul 1)
  inv_mem' := fun hg => hg.inv.eq_of inv_one

variable {𝒯}

theorem mem_B {i : ℕ} {g : 𝒯.M} : g ∈ 𝒯.B i ↔ 𝒯.Val g i 1 := Iff.rfl

theorem level_mono {i j : ℕ} (h : i ≤ j) : 𝒯.level i ≤ 𝒯.level j := fun _ ⟨_, ha⟩ => ha.mono h

theorem B_le_level (i : ℕ) : 𝒯.B i ≤ 𝒯.level i := fun _ h => ⟨1, h⟩

theorem B_succ_le (i : ℕ) : 𝒯.B (i + 1) ≤ 𝒯.B i := fun g hg => by
  have : 𝒯.Val g (i + 1) (𝒯.ι i 1) := (mem_B.1 hg).eq_of (map_one _).symm
  exact this.pred

theorem B_anti {i j : ℕ} (h : i ≤ j) : 𝒯.B j ≤ 𝒯.B i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (B_succ_le j).trans ih

theorem B_conj {i : ℕ} {g : 𝒯.M} (hg : g ∈ 𝒯.level i) {b : 𝒯.M} (hb : b ∈ 𝒯.B i) :
    g * b * g⁻¹ ∈ 𝒯.B i := by
  obtain ⟨a, ha⟩ := hg
  exact (ha.conj hb).eq_of (by group)

/-- Elements with the same projection to `P_i` differ by an element of `B_i`. -/
theorem Val.inv_mul_mem {g h : 𝒯.M} {i : ℕ} {a : 𝒯.P i} (hg : 𝒯.Val g i a) (hh : 𝒯.Val h i a) :
    g⁻¹ * h ∈ 𝒯.B i := (hg.inv.mul hh).eq_of (inv_mul_cancel a)

/-- An element of `B_j` has a coordinate vector in `T_j = S_j ^ Y_j`, its image in
`B_j / B_{j+1}`. -/
theorem exists_vec {j : ℕ} {b : 𝒯.M} (hb : b ∈ 𝒯.B j) :
    ∃ u : 𝒯.Y j → 𝒯.S j, 𝒯.Val b (j + 1) (𝒯.ι j (inl u)) := by
  obtain ⟨e, he, h⟩ := (mem_B.1 hb).succ
  exact ⟨e.left, Wr.eq_inl he ▸ h⟩

theorem mem_B_of_vec {j : ℕ} {b : 𝒯.M} {u : 𝒯.Y j → 𝒯.S j}
    (h : 𝒯.Val b (j + 1) (𝒯.ι j (inl u))) : b ∈ 𝒯.B j := h.pred

/-! ### The topology -/

variable (𝒯) in
/-- The groups `B_i` are a basis of neighbourhoods of 1. -/
@[instance_reducible] def basis : GroupFilterBasis 𝒯.M where
  sets := {s | ∃ i, s = 𝒯.B i}
  nonempty := ⟨_, 0, rfl⟩
  inter_sets := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨_, ⟨max i j, rfl⟩, Set.subset_inter (B_anti (le_max_left i j))
      (B_anti (le_max_right i j))⟩
  one' := by
    rintro _ ⟨i, rfl⟩
    exact (𝒯.B i).one_mem
  mul' := by
    rintro _ ⟨i, rfl⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (𝒯.B i).mul_mem ha hb
  inv' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, fun a ha => (𝒯.B i).inv_mem ha⟩
  conj' := by
    rintro g _ ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := exists_val g
    exact ⟨_, ⟨max i k, rfl⟩, fun b hb => B_anti (le_max_left i k)
      (B_conj (level_mono (le_max_right i k) hk) hb)⟩

instance : TopologicalSpace 𝒯.M := 𝒯.basis.topology

instance : IsTopologicalGroup 𝒯.M := 𝒯.basis.isTopologicalGroup

variable (𝒯) in
theorem hasBasis_nhds_one : (𝓝 (1 : 𝒯.M)).HasBasis (fun _ : ℕ => True)
    fun i => (𝒯.B i : Set 𝒯.M) := by
  refine ⟨fun t => 𝒯.basis.nhds_one_hasBasis.mem_iff.trans ?_⟩
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    exact ⟨i, trivial, h⟩
  · rintro ⟨i, -, h⟩
    exact ⟨_, ⟨i, rfl⟩, h⟩

variable (𝒯) in
theorem isOpen_B (i : ℕ) : IsOpen (𝒯.B i : Set 𝒯.M) :=
  Subgroup.isOpen_of_mem_nhds _ (g := 1) (𝒯.hasBasis_nhds_one.mem_of_mem trivial)

variable (𝒯) in
theorem isOpen_level (i : ℕ) : IsOpen (𝒯.level i : Set 𝒯.M) :=
  Subgroup.isOpen_mono (B_le_level i) (𝒯.isOpen_B i)

/-- An open subgroup contains some `B_i`. -/
theorem exists_B_le {O : Subgroup 𝒯.M} (hO : IsOpen (O : Set 𝒯.M)) : ∃ i, 𝒯.B i ≤ O := by
  obtain ⟨i, -, h⟩ := 𝒯.hasBasis_nhds_one.mem_iff.1 (hO.mem_nhds O.one_mem)
  exact ⟨i, h⟩

/-- A closed set contains every element that it approximates. -/
theorem mem_of_approx {N : Set 𝒯.M} (hN : IsClosed N) {x : 𝒯.M}
    (h : ∀ k, ∃ n ∈ N, x⁻¹ * n ∈ 𝒯.B k) : x ∈ N := by
  rw [← hN.closure_eq, mem_closure_iff_nhds]
  intro t ht
  have h1 : (x * ·) ⁻¹' t ∈ 𝓝 (1 : 𝒯.M) :=
    (continuous_const_mul x).continuousAt (by simpa using ht)
  obtain ⟨k, -, hk⟩ := 𝒯.hasBasis_nhds_one.mem_iff.1 h1
  obtain ⟨n, hn, hnk⟩ := h k
  exact ⟨n, by simpa using hk hnk, hn⟩

instance : T2Space 𝒯.M := by
  refine IsTopologicalGroup.t2Space_of_one_sep fun g hg => ?_
  by_contra! h
  obtain ⟨m, a, ha⟩ := exists_val g
  exact hg (eq_one_of_val (m := 0) fun i _ => h _ (𝒯.hasBasis_nhds_one.mem_of_mem (i := i) trivial))

variable (𝒯) in
/-- The groups `M_i` are compact. -/
theorem isCompact_level (i : ℕ) : IsCompact (𝒯.level i : Set 𝒯.M) := by
  let : ∀ j, TopologicalSpace (𝒯.P j) := fun _ => ⊥
  have : ∀ j, DiscreteTopology (𝒯.P j) := fun _ => ⟨rfl⟩
  let X : Set (∀ j, 𝒯.P j) := {x | ∀ j ≥ i, 𝒯.Link j (x j) (x (j + 1))}
  have hX : IsClosed X := by
    have : X = ⋂ j, ⋂ (_ : j ≥ i), (fun x : ∀ j, 𝒯.P j => (x j, x (j + 1))) ⁻¹'
        {q | 𝒯.Link j q.1 q.2} := by
      ext x; simp [X]
    rw [this]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      (isClosed_discrete _).preimage (by fun_prop)
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX.isCompact
  let f : X → 𝒯.M := fun x => 𝒯.cls ⟨x.1, i, x.2⟩
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    intro t ht
    have h1 : (f x * ·) ⁻¹' t ∈ 𝓝 (1 : 𝒯.M) :=
      (continuous_const_mul (f x)).continuousAt (by simpa using ht)
    obtain ⟨m, -, hm⟩ := 𝒯.hasBasis_nhds_one.mem_iff.1 h1
    let k := max i m
    have h2 : IsOpen {y : X | y.1 k = x.1 k} :=
      (isOpen_discrete {x.1 k}).preimage ((continuous_apply k).comp continuous_subtype_val)
    refine Filter.mem_map.2 (Filter.mem_of_superset (h2.mem_nhds rfl) fun y hy => ?_)
    have h3 : (f x)⁻¹ * f y ∈ 𝒯.B k :=
      (Val.of_seq ⟨x.1, i, x.2⟩ x.2 (le_max_left i m)).inv_mul_mem
        ((Val.of_seq ⟨y.1, i, y.2⟩ y.2 (le_max_left i m)).eq_of hy)
    have h4 : f x * ((f x)⁻¹ * f y) ∈ t := hm (B_anti (le_max_right i m) h3)
    rwa [mul_inv_cancel_left] at h4
  convert isCompact_range hf using 1
  ext g
  constructor
  · rintro ⟨a, x, rfl, hx, rfl⟩
    exact ⟨⟨x.1, hx⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, Val.of_seq ⟨x.1, i, x.2⟩ x.2 le_rfl⟩

variable (𝒯) in
theorem isCompact_B (i : ℕ) : IsCompact (𝒯.B i : Set 𝒯.M) :=
  (𝒯.isCompact_level i).of_isClosed_subset ((𝒯.B i).isClosed_of_isOpen (𝒯.isOpen_B i))
    (B_le_level i)

end Tower

end JustInfiniteCommensuratorTypes
