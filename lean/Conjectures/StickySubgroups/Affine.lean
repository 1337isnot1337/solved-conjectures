import Conjectures.StickySubgroups.Laurent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.Group.Basic

/-!
# The affine group `A` and the boxes

Section 2 of the written proof, up to Lemma 3: the group `A` of all maps `v ↦ u ^ a π v + b` of
`K³`, its topology, its homomorphism `κ` to `ℤ_p`, and its action on the set of all boxes.
-/

namespace StickySubgroups

open Filter Topology WithZero Matrix

variable (p : ℕ) [Fact p.Prime]

/-- The space `K³`. -/
abbrev K3 : Type := Fin 3 → KK p

variable {p}

/-- The group `Π` of the monomial matrices whose nonzero entries are powers `t ^ k i` with
`k 0 + k 1 + k 2 = 0`, as a set: the entry `t ^ k i` is at the place `(i, σ⁻¹ i)`. -/
@[ext] structure Mon where
  σ : Equiv.Perm (Fin 3)
  k : Fin 3 → ℤ
  sum_k : k 0 + k 1 + k 2 = 0

instance : TopologicalSpace Mon := ⊥

instance : DiscreteTopology Mon := ⟨rfl⟩

/-- The matrix that belongs to an element of `Π`. -/
noncomputable def Mon.mat (π : Mon) : Matrix (Fin 3) (Fin 3) (KK p) :=
  Matrix.of fun i j => if π.σ⁻¹ i = j then tt (π.k i) else 0

theorem sum_perm (σ : Equiv.Perm (Fin 3)) (k : Fin 3 → ℤ) :
    k (σ 0) + k (σ 1) + k (σ 2) = k 0 + k 1 + k 2 := by
  rw [← Fin.sum_univ_three, ← Fin.sum_univ_three (fun i => k (σ i))]
  exact Equiv.sum_comp σ k

/-- The elements of `A`: the triple `(a, π, b)` stands for the map `v ↦ u ^ a π v + b`. -/
@[ext] structure AA (p : ℕ) [Fact p.Prime] where
  a : ℤ_[p]
  π : Mon
  b : K3 p

namespace AA

/-- The map `v ↦ u ^ a π v + b`, in coordinates. -/
noncomputable def act (g : AA p) (v : K3 p) : K3 p :=
  fun i => uu g.a * tt (g.π.k i) * v (g.π.σ⁻¹ i) + g.b i

/-- The map `v ↦ u ^ a π v + b`, with the matrix `π`. -/
theorem act_eq (g : AA p) (v : K3 p) : g.act v = uu g.a • (g.π.mat *ᵥ v) + g.b := by
  funext i
  simp [act, Mon.mat, Matrix.mulVec, dotProduct, mul_assoc]

noncomputable instance : One (AA p) := ⟨⟨0, ⟨1, 0, rfl⟩, 0⟩⟩

/-- The product in `Π`. -/
def _root_.StickySubgroups.Mon.mul (x y : Mon) : Mon :=
  ⟨x.σ * y.σ, fun i => x.k i + y.k (x.σ⁻¹ i), by
    have h1 := sum_perm x.σ⁻¹ y.k
    have h2 := x.sum_k
    have h3 := y.sum_k
    omega⟩

/-- The inverse in `Π`. -/
def _root_.StickySubgroups.Mon.inv (x : Mon) : Mon :=
  ⟨x.σ⁻¹, fun i => -x.k (x.σ i), by
    have h1 := sum_perm x.σ x.k
    have h2 := x.sum_k
    omega⟩

noncomputable instance : Mul (AA p) := ⟨fun g h => ⟨g.a + h.a, g.π.mul h.π, g.act h.b⟩⟩

noncomputable instance : Inv (AA p) := ⟨fun g =>
  ⟨-g.a, g.π.inv, fun i => -(uu (-g.a) * tt (-g.π.k (g.π.σ i)) * g.b (g.π.σ i))⟩⟩

@[simp] theorem one_a : (1 : AA p).a = 0 := rfl
@[simp] theorem one_σ : (1 : AA p).π.σ = 1 := rfl
@[simp] theorem one_k : (1 : AA p).π.k = 0 := rfl
@[simp] theorem one_b : (1 : AA p).b = 0 := rfl
@[simp] theorem mul_a (g h : AA p) : (g * h).a = g.a + h.a := rfl
@[simp] theorem mul_σ (g h : AA p) : (g * h).π.σ = g.π.σ * h.π.σ := rfl
@[simp] theorem mul_k (g h : AA p) (i : Fin 3) :
    (g * h).π.k i = g.π.k i + h.π.k (g.π.σ⁻¹ i) := rfl
@[simp] theorem mul_b (g h : AA p) : (g * h).b = g.act h.b := rfl
@[simp] theorem inv_a (g : AA p) : g⁻¹.a = -g.a := rfl
@[simp] theorem inv_σ (g : AA p) : g⁻¹.π.σ = g.π.σ⁻¹ := rfl
@[simp] theorem inv_k (g : AA p) (i : Fin 3) : g⁻¹.π.k i = -g.π.k (g.π.σ i) := rfl
theorem inv_b (g : AA p) (i : Fin 3) :
    g⁻¹.b i = -(uu (-g.a) * tt (-g.π.k (g.π.σ i)) * g.b (g.π.σ i)) := rfl

theorem ext4 {g h : AA p} (h1 : g.a = h.a) (h2 : g.π.σ = h.π.σ) (h3 : ∀ i, g.π.k i = h.π.k i)
    (h4 : ∀ i, g.b i = h.b i) : g = h :=
  AA.ext h1 (Mon.ext h2 (funext h3)) (funext h4)

theorem act_one (v : K3 p) : (1 : AA p).act v = v := by
  funext i
  simp [act, uu_zero, tt_zero]

theorem act_mul (g h : AA p) (v : K3 p) : (g * h).act v = g.act (h.act v) := by
  funext i
  simp only [act, mul_a, mul_k, mul_σ, mul_b, uu_add, tt_add, _root_.mul_inv_rev,
    Equiv.Perm.mul_apply]
  ring

noncomputable instance : Group (AA p) :=
  Group.ofLeftAxioms
    (fun g h l => ext4 (add_assoc _ _ _) (mul_assoc _ _ _)
      (fun i => by simp only [mul_k, mul_σ, _root_.mul_inv_rev, Equiv.Perm.mul_apply, add_assoc])
      (fun i => congrFun (act_mul g h l.b) i))
    (fun g => ext4 (zero_add _) (one_mul _) (fun i => by simp)
      (fun i => congrFun (act_one g.b) i))
    (fun g => ext4 (neg_add_cancel _) (inv_mul_cancel _) (fun i => by simp)
      (fun i => by simp [act, inv_b]))

/-- `A` acts on `K³`. -/
noncomputable instance : MulAction (AA p) (K3 p) where
  smul := act
  one_smul := act_one
  mul_smul := act_mul

theorem smul_apply (g : AA p) (v : K3 p) (i : Fin 3) :
    (g • v) i = uu g.a * tt (g.π.k i) * v (g.π.σ⁻¹ i) + g.b i := rfl

/-- The action of `A` on `K³` is faithful, so `A` is a group of maps of `K³`.  In particular, the
map determines the number `a`. -/
instance : FaithfulSMul (AA p) (K3 p) := ⟨fun {g h} H => by
  have hb : ∀ i, g.b i = h.b i := fun i => by
    have := congrFun (H 0) i
    simpa [smul_apply] using this
  have h1 : ∀ (v : K3 p) i, tt (g.π.k i) * uu g.a * v (g.π.σ⁻¹ i) =
      tt (h.π.k i) * uu h.a * v (h.π.σ⁻¹ i) := fun v i => by
    have := congrFun (H v) i
    rw [smul_apply, smul_apply, hb i] at this
    linear_combination add_right_cancel this
  have h2 : ∀ i, tt (g.π.k i) * uu g.a = tt (h.π.k i) * uu h.a := fun i => by
    simpa using h1 1 i
  have h3 : ∀ i, g.π.k i = h.π.k i := fun i => by
    have e : ∀ q : AA p, vv (tt (q.π.k i) * uu q.a) = exp (-q.π.k i) := fun q => by
      rw [mul_comm, vv_uu_mul, vv_tt]
    have := e g
    rw [h2 i, e h, exp_inj] at this
    exact (neg_injective this).symm
  have h4 : uu g.a = uu h.a := by
    have := h2 0
    rw [h3 0] at this
    exact mul_left_cancel₀ (tt_ne_zero _) this
  refine ext4 (uu_injective h4) (inv_injective (Equiv.ext fun i => ?_)) h3 hb
  by_contra hne
  have := h1 (Pi.single (g.π.σ⁻¹ i) 1) i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne), mul_one, mul_zero] at this
  exact mul_ne_zero (tt_ne_zero _) (uu_ne_zero _) this⟩

/-! ### The topology -/

/-- `A` as the set `ℤ_p × Π × K³`. -/
def toProd : AA p ≃ ℤ_[p] × Mon × K3 p where
  toFun g := (g.a, g.π, g.b)
  invFun q := ⟨q.1, q.2.1, q.2.2⟩

/-- The topology of `ℤ_p × Π × K³`, where `Π` is discrete. -/
noncomputable instance : TopologicalSpace (AA p) := TopologicalSpace.induced toProd inferInstance

/-- `A` is homeomorphic to `ℤ_p × Π × K³`. -/
noncomputable def homeo : AA p ≃ₜ ℤ_[p] × Mon × K3 p := toProd.toHomeomorphOfIsInducing ⟨rfl⟩

theorem continuous_a : Continuous (AA.a : AA p → ℤ_[p]) := continuous_fst.comp homeo.continuous
theorem continuous_π : Continuous (AA.π : AA p → Mon) :=
  (continuous_fst.comp continuous_snd).comp homeo.continuous
theorem continuous_b : Continuous (AA.b : AA p → K3 p) :=
  (continuous_snd.comp continuous_snd).comp homeo.continuous

theorem continuous_mk {X : Type*} [TopologicalSpace X] {f : X → AA p}
    (h1 : Continuous fun x => (f x).a) (h2 : Continuous fun x => (f x).π)
    (h3 : Continuous fun x => (f x).b) : Continuous f :=
  continuous_induced_rng.2 (h1.prodMk (h2.prodMk h3))

theorem continuous_perm (f : Mon → Fin 3) : Continuous fun q : Mon × K3 p => q.2 (f q.1) :=
  continuous_prod_of_discrete_left.2 fun π => continuous_apply (f π)

theorem continuous_act_uncurry : Continuous fun x : AA p × K3 p => x.1.act x.2 := by
  refine continuous_pi fun i => ?_
  have h1 : Continuous fun x : AA p × K3 p => uu x.1.a :=
    continuous_uu.comp (continuous_a.comp continuous_fst)
  have h2 : Continuous fun x : AA p × K3 p => (tt (x.1.π.k i) : KK p) :=
    (continuous_of_discreteTopology (f := fun π : Mon => (tt (π.k i) : KK p))).comp
      (continuous_π.comp continuous_fst)
  have h3 : Continuous fun x : AA p × K3 p => x.2 (x.1.π.σ⁻¹ i) :=
    (continuous_perm fun π => π.σ⁻¹ i).comp
      ((continuous_π.comp continuous_fst).prodMk continuous_snd)
  exact ((h1.mul h2).mul h3).add ((continuous_apply i).comp (continuous_b.comp continuous_fst))

theorem continuous_mul_a : Continuous fun x : AA p × AA p => x.1.a + x.2.a :=
  (continuous_a.comp continuous_fst).add (continuous_a.comp continuous_snd)

theorem continuous_mul_π : Continuous fun x : AA p × AA p => x.1.π.mul x.2.π :=
  (continuous_of_discreteTopology (f := fun q : Mon × Mon => q.1.mul q.2)).comp
    ((continuous_π.comp continuous_fst).prodMk (continuous_π.comp continuous_snd))

theorem continuous_mul_b : Continuous fun x : AA p × AA p => x.1.act x.2.b := by
  have h : Continuous fun x : AA p × AA p => (x.1, x.2.b) :=
    continuous_fst.prodMk (continuous_b.comp continuous_snd)
  have h' : Continuous ((fun x : AA p × K3 p => x.1.act x.2) ∘
      fun x : AA p × AA p => (x.1, x.2.b)) :=
    Continuous.comp continuous_act_uncurry h
  exact h'

theorem continuous_inv_a : Continuous fun g : AA p => -g.a := continuous_a.neg

theorem continuous_inv_π : Continuous fun g : AA p => g.π.inv :=
  (continuous_of_discreteTopology (f := Mon.inv)).comp continuous_π

theorem continuous_inv_b (i : Fin 3) :
    Continuous fun g : AA p => -(uu (-g.a) * tt (-g.π.k (g.π.σ i)) * g.b (g.π.σ i)) := by
  have h1 : Continuous fun g : AA p => uu (-g.a) := continuous_uu.comp continuous_inv_a
  have h2 : Continuous fun g : AA p => (tt (-g.π.k (g.π.σ i)) : KK p) :=
    (continuous_of_discreteTopology (f := fun π : Mon => (tt (-π.k (π.σ i)) : KK p))).comp
      continuous_π
  have h3 : Continuous fun g : AA p => g.b (g.π.σ i) :=
    (continuous_perm fun π => π.σ i).comp (continuous_π.prodMk continuous_b)
  exact ((h1.mul h2).mul h3).neg

instance : IsTopologicalGroup (AA p) where
  continuous_mul := continuous_mk continuous_mul_a continuous_mul_π continuous_mul_b
  continuous_inv := continuous_mk continuous_inv_a continuous_inv_π
    (continuous_pi continuous_inv_b)

/-- The homomorphism `κ : A → ℤ_p` that sends `v ↦ u ^ a π v + b` to `a`. -/
noncomputable def kap : AA p →* Multiplicative ℤ_[p] where
  toFun g := Multiplicative.ofAdd g.a
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_kap : Continuous (kap : AA p → Multiplicative ℤ_[p]) :=
  continuous_ofAdd.comp continuous_a

theorem mem_ker_kap {g : AA p} : g ∈ (kap : AA p →* _).ker ↔ g.a = 0 :=
  MonoidHom.mem_ker.trans ofAdd_eq_one

/-! ### The boxes -/

/-- The set of all `v` with `v i - b i ∈ t ^ k i 𝔽_p[[t]]` for all `i`. -/
def box (k : Fin 3 → ℤ) (b : K3 p) : Set (K3 p) := {v | ∀ i, vv (v i - b i) ≤ exp (-k i)}

open Pointwise

theorem smul_box (g : AA p) (k : Fin 3 → ℤ) (b : K3 p) :
    g • box k b = box (fun i => g.π.k i + k (g.π.σ⁻¹ i)) (g • b) := by
  have h : ∀ v, g • v ∈ box (fun i => g.π.k i + k (g.π.σ⁻¹ i)) (g • b) ↔ v ∈ box k b := by
    intro v
    have e : ∀ i, vv ((g • v) i - (g • b) i) ≤ exp (-(g.π.k i + k (g.π.σ⁻¹ i))) ↔
        vv (v (g.π.σ⁻¹ i) - b (g.π.σ⁻¹ i)) ≤ exp (-k (g.π.σ⁻¹ i)) := fun i => by
      rw [show (g • v) i - (g • b) i =
          uu g.a * (tt (g.π.k i) * (v (g.π.σ⁻¹ i) - b (g.π.σ⁻¹ i))) by
        rw [smul_apply, smul_apply]; ring, vv_uu_mul, vv_tt_mul, add_sub_cancel_left]
    exact (forall_congr' e).trans
      (g.π.σ⁻¹.forall_congr_left (p := fun i => vv (v (g.π.σ⁻¹ i) - b (g.π.σ⁻¹ i)) ≤
        exp (-k (g.π.σ⁻¹ i))) |>.trans (by simp [box]))
  ext w
  rw [Set.mem_smul_set_iff_inv_smul_mem, ← h, smul_inv_smul]

theorem mem_box_self (k : Fin 3 → ℤ) (b : K3 p) : b ∈ box k b := fun i => by simp

theorem le_of_box {k l : Fin 3 → ℤ} {b c : K3 p} (h : box k b = box l c) (i : Fin 3) :
    l i ≤ k i := by
  have h1 : vv (b i - c i) ≤ exp (-l i) := (h ▸ mem_box_self k b : b ∈ box l c) i
  have h2 : b + Pi.single i (tt (k i)) ∈ box k b := fun j => by
    by_cases hj : j = i
    · subst hj; simp [vv_tt]
    · simp [Pi.single_eq_of_ne hj]
  have h3 : vv ((b + Pi.single i (tt (k i)) : K3 p) i - c i) ≤ exp (-l i) := (h ▸ h2) i
  have h4 : vv (((b + Pi.single i (tt (k i)) : K3 p) i - c i) - (b i - c i)) ≤ exp (-l i) :=
    (Valuation.map_sub _ _ _).trans (max_le h3 h1)
  rw [Pi.add_apply, Pi.single_eq_same, show b i + tt (k i) - c i - (b i - c i) = tt (k i) by ring,
    vv_tt, exp_le_exp] at h4
  omega

theorem box_eq_iff {k l : Fin 3 → ℤ} {b c : K3 p} :
    box k b = box l c ↔ k = l ∧ ∀ i, vv (b i - c i) ≤ exp (-k i) := by
  constructor
  · intro h
    have e : k = l := funext fun i => le_antisymm (le_of_box h.symm i) (le_of_box h i)
    exact ⟨e, e ▸ (h ▸ mem_box_self k b : b ∈ box l c)⟩
  · rintro ⟨rfl, h⟩
    ext v
    refine forall_congr' fun i => ⟨fun h1 => ?_, fun h1 => ?_⟩
    · rw [← sub_add_sub_cancel (v i) (b i) (c i)]
      exact (Valuation.map_add _ _ _).trans (max_le h1 (h i))
    · rw [← sub_sub_sub_cancel_right (v i) (b i) (c i)]
      exact (Valuation.map_sub _ _ _).trans (max_le h1 (h i))

/-- The subset `o = 𝔽_p[[t]]³` of `K³`. -/
def o3 : Set (K3 p) := {v | ∀ i, vv (v i) ≤ 1}

theorem o3_eq : (o3 : Set (K3 p)) = box 0 0 := by ext v; simp [o3, box]

/-- The element `v ↦ diag(t ^ k) v + b` of `A`. -/
noncomputable def da (k : Fin 3 → ℤ) (hk : k 0 + k 1 + k 2 = 0) (b : K3 p) : AA p :=
  ⟨0, ⟨1, k, hk⟩, b⟩

theorem da_smul_o3 (k : Fin 3 → ℤ) (hk : k 0 + k 1 + k 2 = 0) (b : K3 p) :
    da k hk b • o3 = box k b := by
  rw [o3_eq, smul_box]
  congr 1
  · funext i; simp [da]
  · funext i; rw [smul_apply]; simp [da]

/-- The set `𝓑` of all boxes `π o + b` with `π ∈ Π` and `b ∈ K³`. -/
def Box (p : ℕ) [Fact p.Prime] : Type :=
  {s : Set (K3 p) // ∃ (π : Mon) (b : K3 p), s = (fun v => π.mat *ᵥ v + b) '' o3}

theorem exists_image_iff {p : ℕ} [Fact p.Prime] {s : Set (K3 p)} :
    (∃ (π : Mon) (b : K3 p), s = (fun v => π.mat *ᵥ v + b) '' o3) ↔
      ∃ (k : Fin 3 → ℤ) (b : K3 p), k 0 + k 1 + k 2 = 0 ∧ s = box k b := by
  have e : ∀ (π : Mon) (b : K3 p), (fun v => π.mat *ᵥ v + b) '' o3 = box π.k b := fun π b => by
    have h1 : (fun v => π.mat *ᵥ v + b) = fun v => (⟨0, π, b⟩ : AA p) • v := funext fun v => by
      change _ = act _ v
      rw [act_eq, uu_zero, one_smul]
    rw [h1, Set.image_smul, o3_eq, smul_box]
    congr 1
    · funext i; simp
    · funext i; rw [smul_apply]; simp
  constructor
  · rintro ⟨π, b, rfl⟩
    exact ⟨π.k, b, π.sum_k, e π b⟩
  · rintro ⟨k, b, hk, rfl⟩
    exact ⟨⟨1, k, hk⟩, b, (e ⟨1, k, hk⟩ b).symm⟩

/-- The box with given `k` and `b`, as an element of `𝓑`. -/
def bx (k : Fin 3 → ℤ) (hk : k 0 + k 1 + k 2 = 0) (b : K3 p) : Box p :=
  ⟨box k b, exists_image_iff.2 ⟨k, b, hk, rfl⟩⟩

theorem exists_bx (s : Box p) : ∃ k hk b, s = bx k hk b := by
  obtain ⟨k, b, hk, h⟩ := exists_image_iff.1 s.2
  exact ⟨k, hk, b, Subtype.ext h⟩

/-- `A` acts on `𝓑`. -/
noncomputable instance : MulAction (AA p) (Box p) where
  smul g s := ⟨g • s.1, by
    obtain ⟨k, hk, b, rfl⟩ := exists_bx s
    refine exists_image_iff.2 ⟨_, _, ?_, smul_box g k b⟩
    have h1 := sum_perm g.π.σ⁻¹ k
    have h2 := g.π.sum_k
    omega⟩
  one_smul s := Subtype.ext (one_smul _ s.1)
  mul_smul g h s := Subtype.ext (mul_smul g h s.1)

theorem smul_bx_eq_iff (g : AA p) (k : Fin 3 → ℤ) (hk : k 0 + k 1 + k 2 = 0) (b : K3 p) :
    g • bx k hk b = bx k hk b ↔ (∀ i, g.π.k i + k (g.π.σ⁻¹ i) = k i) ∧
      ∀ i, vv ((g • b) i - b i) ≤ exp (-k i) := by
  have h : g • bx k hk b = bx k hk b ↔ g • box k b = box k b := Subtype.ext_iff
  rw [h, smul_box, box_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => congrFun h1 i, fun i => by rw [← congrFun h1 i]; exact h2 i⟩
  · rintro ⟨h1, h2⟩
    exact ⟨funext h1, fun i => by rw [h1 i]; exact h2 i⟩

/-- The box `o`. -/
noncomputable def o : Box p := bx 0 rfl 0

theorem o_val : (o : Box p).1 = o3 := o3_eq.symm

theorem da_smul_o (k : Fin 3 → ℤ) (hk : k 0 + k 1 + k 2 = 0) (b : K3 p) :
    da k hk b • (o : Box p) = bx k hk b :=
  Subtype.ext ((congrArg (da k hk b • ·) o_val).trans (da_smul_o3 k hk b))

/-- The stabiliser `P` of `o` consists of the maps `v ↦ u ^ a σ v + b` with `b ∈ o`. -/
theorem mem_P {g : AA p} :
    g ∈ MulAction.stabilizer (AA p) (o : Box p) ↔ g.π.k = 0 ∧ g.b ∈ o3 := by
  rw [MulAction.mem_stabilizer_iff, o, smul_bx_eq_iff]
  refine and_congr ⟨fun h => funext fun i => by simpa using h i, fun h i => by simp [h]⟩
    (forall_congr' fun i => by rw [smul_apply]; simp)

end AA

end StickySubgroups
