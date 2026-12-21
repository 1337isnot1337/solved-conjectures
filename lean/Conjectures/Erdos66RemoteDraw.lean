module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteDraw.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteKernel
public import Conjectures.Erdos66RemoteIncidence
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Data.Fintype.OfMap

/-! Simultaneous choice of a nonsingular map for every old weight.
For the uniform law on all linear maps a single and a double independent
difference have exact prefix probabilities. Singularity costs at most 1/4. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

def height (p : ℝ) := 1 + log p

def multiplier (p : ℝ) := 16 * (height p)^6

def depths : Finset (Fin 17) := {7,8,9,11,13}

theorem depths_card : depths.card = 5 := by decide

theorem height_one {p : ℝ} (hp : 1 ≤ p) : 1 ≤ height p :=
  le_add_of_nonneg_right (log_nonneg hp)

theorem multiplier_pos {p : ℝ} (hp : 1 ≤ p) : 0 < multiplier p := by
  have h := zero_lt_one.trans_le (height_one hp)
  unfold multiplier
  positivity

variable {F J : Type*} [Field F] [Fintype F] {C : ℝ}

structure WeightBound (w : Planes F → ℝ) (C : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  point : ∀ x, w x ≤ C
  total : (∑ x, w x) ≤ C * (Fintype.card F : ℝ)^16

def varianceLimit (C p : ℝ) := multiplier p * (C^2 * p^16)

def tripleLimit (C p : ℝ) (l : ℕ) := multiplier p * ((C*p^16)^3 / p^(4*l))

def GoodMap (w : Planes F → ℝ) (C : ℝ) (U : Endo F) : Prop :=
  variance w (project (l := 4) (by decide) U) ≤ varianceLimit C (Fintype.card F) ∧
  ∀ i ∈ depths, triples w (project (Nat.le_of_lt_succ i.isLt) U) ≤
    tripleLimit C (Fintype.card F) i.val

variable {w : Planes F → ℝ}

omit [Field F] in
theorem WeightBound.squares (h : WeightBound w C) (hc : 0 ≤ C) :
    (∑ x, w x ^ 2) ≤ C^2 * (Fintype.card F : ℝ)^16 := by
  calc
    _ ≤ ∑ x, C * w x := sum_le_sum fun x _ ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (h.point x) (h.nonneg x)
    _ ≤ _ := by
      rw [← mul_sum,sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left h.total hc

section
variable [Fintype (Endo F)]

theorem bad_variance (h : WeightBound w C) (hc : 0 < C) :
    eventMass univ (uniform (Endo F)) (fun U ↦ ¬ variance w (project (l := 4) (by decide) U) ≤
      varianceLimit C (Fintype.card F)) ≤ 1 / multiplier (Fintype.card F) := by
  have hm := multiplier_pos (p := (Fintype.card F : ℝ))
    (by exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F)))
  refine uniform_markov (f := fun U ↦ variance w (project (l := 4) (by decide) U))
    (x := varianceLimit C (Fintype.card F)) (fun U ↦ variance_nonneg _ _)
    (by unfold varianceLimit; positivity) (fun _ h ↦ (lt_of_not_ge h).le) ?_
  rw [varianceLimit,← mul_assoc,one_div,inv_mul_cancel₀ hm.ne',one_mul]
  exact (variance_mean _ w).trans (h.squares hc.le)

theorem bad_triples (h : WeightBound w C) (hc : 0 < C) (i : Fin 17) :
    eventMass univ (uniform (Endo F)) (fun U ↦ ¬ triples w (project (Nat.le_of_lt_succ i.isLt) U) ≤
      tripleLimit C (Fintype.card F) i.val) ≤ 1 / multiplier (Fintype.card F) := by
  have hm := multiplier_pos (p := (Fintype.card F : ℝ))
    (by exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F)))
  refine uniform_markov (f := fun U ↦ triples w (project (Nat.le_of_lt_succ i.isLt) U))
    (x := tripleLimit C (Fintype.card F) i.val) (fun _ ↦ triples_nonneg h.nonneg _)
    (by unfold tripleLimit; positivity) (fun _ h ↦ (lt_of_not_ge h).le) ?_
  rw [tripleLimit,← mul_assoc,one_div,inv_mul_cancel₀ hm.ne',one_mul]
  exact (triples_mean _ h.nonneg).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun x _ ↦ h.nonneg x) h.total _) (by positivity))

theorem bad_map (h : WeightBound w C) (hc : 0 < C) :
    eventMass univ (uniform (Endo F)) (fun U ↦ ¬GoodMap w C U) ≤
      6 / multiplier (Fintype.card F) := by
  let E := fun U : Endo F ↦ ¬ variance w (project (l := 4) (by decide) U) ≤
    varianceLimit C (Fintype.card F)
  let L := fun (i : Fin 17) (U : Endo F) ↦ ¬ triples w (project (Nat.le_of_lt_succ i.isLt) U) ≤
    tripleLimit C (Fintype.card F) i.val
  let W := uniform (Endo F)
  have hw : ∀ U ∈ univ, 0 ≤ W U := fun U _ ↦ uniform_nonneg U
  calc
    _ ≤ eventMass univ W (fun U ↦ E U ∨ ∃ i ∈ depths, L i U) := by
      refine eventMass_mono hw fun U _ hu ↦ ?_
      by_cases he : E U
      · exact Or.inl he
      · right
        by_contra! h'
        exact hu ⟨not_not.mp he, fun i hi ↦ not_not.mp (h' i hi)⟩
    _ ≤ eventMass univ W E + ∑ i ∈ depths, eventMass univ W (L i) :=
      (eventMass_or hw E _).trans (add_le_add le_rfl (eventMass_union_bound hw depths L))
    _ ≤ 1 / multiplier (Fintype.card F) + ∑ _i ∈ depths, 1 / multiplier (Fintype.card F) :=
      add_le_add (bad_variance h hc) (sum_le_sum fun i _ ↦ bad_triples h hc i)
    _ = _ := by rw [sum_const,depths_card,nsmul_eq_mul,Nat.cast_ofNat]; ring

end

theorem map_union {S : Finset J} {p : ℝ} (hp : 1 ≤ p) (hs : (S.card : ℝ) ≤ (log p)^6) :
    1/4 + S.card * (6 / multiplier p) < 1 := by
  have ht : 0 < height p := zero_lt_one.trans_le (height_one hp)
  have hs' := hs.trans (pow_le_pow_left₀ (log_nonneg hp)
    (show log p ≤ height p by unfold height; linarith) 6)
  have h : (S.card : ℝ) * (6 / multiplier p) ≤ 6 / 16 := by
    unfold multiplier
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hs']
  linarith

theorem choose_linear (hp : 5 ≤ Fintype.card F) (hc : 1 ≤ C)
    {S : Finset J} {W : J → Planes F → ℝ} (hs : (S.card : ℝ) ≤ (log (Fintype.card F))^6)
    (hw : ∀ j ∈ S, WeightBound (W j) C) :
    ∃ U : Planes F ≃ₗ[F] Planes F, ∀ j ∈ S, GoodMap (W j) C U.toLinearMap := by
  let : Fintype (Endo F) := Fintype.ofInjective (fun U : Endo F ↦ (U : Planes F → Planes F))
    (fun _ _ h ↦ LinearMap.ext fun x ↦ congrFun h x)
  let E := fun U : Endo F ↦ ¬ Function.Injective U
  let L := fun j (U : Endo F) ↦ ¬GoodMap (W j) C U
  let u := uniform (Endo F)
  have hu : ∀ U ∈ univ, 0 ≤ u U := fun U _ ↦ uniform_nonneg U
  have hb : eventMass univ u (fun U ↦ E U ∨ ∃ j ∈ S, L j U) < 1 := by
    refine lt_of_le_of_lt (eventMass_or hu E _) ?_
    refine lt_of_le_of_lt (add_le_add (singular_probability hp)
      ((eventMass_union_bound hu S L).trans
        (sum_le_sum fun j hj ↦ bad_map (hw j hj) (zero_lt_one.trans_le hc)))) ?_
    rw [sum_const,nsmul_eq_mul]
    exact map_union (by exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F))) hs
  obtain ⟨U,hU⟩ := uniform_exists hb
  have h : Function.Injective U := not_not.mp fun h ↦ hU (Or.inl h)
  exact ⟨LinearEquiv.ofBijective U ⟨h,Finite.injective_iff_surjective.mp h⟩,
    fun j hj ↦ not_not.mp fun hj' ↦ hU (Or.inr ⟨j,hj,hj'⟩)⟩

end Erdos66.Remote
