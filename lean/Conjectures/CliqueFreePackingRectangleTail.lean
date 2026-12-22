import Conjectures.CliqueFreePackingInfluence

/-!
# The upper tail on an old rectangle

On a fixed board, matching gives at most one conflict test affected by
each proposal. For an adjustment flag the corresponding count comes
from its support bound. The raw statistic omits all resource indicators,
so further deletions can only decrease the sum under test.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {I A : Type} {p : A → ℝ} {w q : I → ℝ} {R : Finset I}
    {J : I → Finset A} {N : I → Finset I} {M : I → (A → Bool) → ℝ}
    {U P μ D E h : ℝ}

def conflictFactor (q : I → ℝ) (S : Finset I) (ω : I → Bool) :=
  clear S ω / idleMass q S

theorem factor_range (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i < 1) {S : Finset I}
    (hs : ∑ i ∈ S, q i ≤ 1/2) (ω : I → Bool) :
    0 ≤ conflictFactor q S ω ∧ conflictFactor q S ω ≤ 2 := by
  have hp := idle_pos hq' S
  have hl := (idle_bounds hq (fun a => (hq' a).le) S).1
  unfold conflictFactor
  rw [div_le_iff₀ hp]
  have hc : 0 ≤ clear S ω ∧ clear S ω ≤ 1 := by unfold clear; split <;> norm_num
  exact ⟨div_nonneg hc.1 hp.le,by linarith only [hl,hs,hc.2]⟩

theorem factor_reads {ω ω' : I → Bool} {S : Finset I} (q : I → ℝ)
    (agree : ∀ i ∈ S, ω i = ω' i) :
    conflictFactor q S ω = conflictFactor q S ω' := by
  have eq : quiet S ω ↔ quiet S ω' :=
    forall_congr' fun i => forall_congr' fun hi => by rw [agree i hi]
  unfold conflictFactor clear
  rw [eq]

def updateTerm (N : I → Finset I) (w q : I → ℝ) (M : I → (A → Bool) → ℝ)
    (i : I) (z : A → Bool) (ω : I → Bool) :=
  w i * (M i z * conflictFactor q (N i) ω)

def updateSum (N : I → Finset I) (w q : I → ℝ) (M : I → (A → Bool) → ℝ)
    (R : Finset I) (z : A → Bool) (ω : I → Bool) :=
  ∑ i ∈ R, updateTerm N w q M i z ω

/-- The bounds on the multiplier and the flags that affect each
term of the rectangle. D is a bound on their probability sum. -/
structure UpdateBounds (R : Finset I) (N : I → Finset I) (J : I → Finset A)
    (w q : I → ℝ) (p : A → ℝ) (M : I → (A → Bool) → ℝ) (U μ D : ℝ) : Prop where
  weight : ∀ i ∈ R, 0 ≤ w i ∧ w i ≤ μ
  q_nonneg : ∀ i, 0 ≤ q i
  q_lt : ∀ i, q i < 1
  p_nonneg : ∀ a, 0 ≤ p a
  p_le : ∀ a, p a ≤ 1
  bounded : ∀ i ∈ R, ∀ z, 0 ≤ M i z ∧ M i z ≤ 2*U
  reads : ∀ i ∈ R, ∀ z z', (∀ a ∈ J i, z a = z' a) → M i z = M i z'
  small : ∀ i ∈ R, ∑ a ∈ N i, q a ≤ 1/2
  rate : ∀ i ∈ R, (∑ a ∈ J i, p a) + (∑ j ∈ N i, q j) ≤ D

theorem UpdateBounds.local_tests (b : UpdateBounds R N J w q p M U μ D) :
    LocalTests R (fun i => (J i).disjSum (N i)) (fun i => 4*U*w i)
      (fun i => together (updateTerm N w q M i)) := by
  have bound (i) (hi : i ∈ R) (s : A ⊕ I → Bool) :
      0 ≤ together (updateTerm N w q M i) s ∧ together (updateTerm N w q M i) s ≤ 4*U*w i := by
    obtain ⟨h₁,h₂⟩ := b.bounded i hi (fun a => s (.inl a))
    obtain ⟨h₃,h₄⟩ := factor_range b.q_nonneg b.q_lt (b.small i hi) (fun a => s (.inr a))
    have hw := (b.weight i hi).1
    refine ⟨mul_nonneg hw (mul_nonneg h₁ h₃),?_⟩
    have le := mul_le_mul h₂ h₄ h₃ (h₁.trans h₂)
    exact (mul_le_mul_of_nonneg_left le hw).trans (le_of_eq (by ring))
  constructor
  · intro i hi s t
    obtain ⟨hs,hs'⟩ := bound i hi s
    obtain ⟨ht,ht'⟩ := bound i hi t
    rw [abs_le]
    constructor <;> linarith
  intro i hi s t hag
  have hm := b.reads i hi (fun a => s (.inl a)) (fun a => t (.inl a))
    (fun a ha => hag _ (inl_mem_disjSum.mpr ha))
  have hc := factor_reads (ω:=fun j => s (.inr j)) (ω':=fun j => t (.inr j)) (S:=N i) q
    (fun j hj => hag _ (inr_mem_disjSum.mpr hj))
  unfold together updateTerm
  rw [hm,hc]


def readsCount (R : Finset I) (J : I → Finset A) (a : A) : ℝ :=
  (R.filter (fun i => a ∈ J i)).card


theorem readsCount_mono {X Y : Finset I} (J : I → Finset A) (a : A) (sub : X ⊆ Y) :
    readsCount X J a ≤ readsCount Y J a :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))

private theorem affected_cap {L : Type} {Z : I → Finset L} {w : I → ℝ} {C : ℝ}
    (hw : ∀ i ∈ R, w i ≤ C) (hC : 0 ≤ C) (a : L) (h : readsCount R Z a ≤ P) :
    affected R Z w a ≤ P*C := by
  unfold affected
  refine (sum_le_sum (fun i hi => hw i (mem_filter.mp hi).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h hC

private theorem touches_count {P : ℝ} (hJ : ∀ a, readsCount R J a ≤ P)
    (hN : ∀ j, readsCount R N j ≤ P) (a : A ⊕ I) :
    readsCount R (fun i => (J i).disjSum (N i)) a ≤ P := by
  cases a with
  | inl a => simpa only [readsCount,inl_mem_disjSum] using hJ a
  | inr j => simpa only [readsCount,inr_mem_disjSum] using hN j

private theorem readsCount_le_one {a : A} (hu : ∀ i ∈ R, ∀ j ∈ R, a ∈ J i → a ∈ J j → i = j) :
    readsCount R J a ≤ 1 := by
  unfold readsCount
  have h : (R.filter (fun i => a ∈ J i)).card ≤ 1 := by
    refine card_le_one.mpr fun i hi i' hi' => ?_
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    obtain ⟨h₃,h₄⟩ := mem_filter.mp hi'
    exact hu i h₁ i' h₃ h₂ h₄
  exact_mod_cast h

variable [Fintype I] [DecidableEq I]

theorem factor_mean (hq : ∀ i, q i < 1) (S : Finset I) :
    mean (law q) (conflictFactor q S) = 1 := by
  have eq : resourceTest q 0 S ∅ = conflictFactor q S := by
    funext ω
    have hc : clear ∅ ω = 1 := ite_eq_left (by simp [quiet])
    simp [resourceTest,conflictFactor,hc]
  rw [← eq,resource_identity hq _ (by simp)]
  simp [idleMass]

variable [Fintype A] [DecidableEq A]

theorem update_mean (b : UpdateBounds R N J w q p M U μ D)
    (hm : ∀ i ∈ R, mean (law p) (M i) ≤ 1) :
    mean (law (Sum.elim p q)) (together (updateSum N w q M R)) ≤ ∑ i ∈ R, w i := by
  rw [together_mean]
  have eq : jointMean (law p) (law q) (updateSum N w q M R) =
      ∑ i ∈ R, w i * jointMean (law p) (law q) (fun z ω => M i z * conflictFactor q (N i) ω) := by
    unfold updateSum updateTerm
    simpa only [one_mul] using joint_weighted (law p) (law q) 1 w R
      (fun i z ω => M i z * conflictFactor q (N i) ω)
  rw [eq]
  refine sum_le_sum fun i hi => ?_
  rw [joint_factor,factor_mean b.q_lt,mul_one]
  exact mul_le_of_le_one_right (b.weight i hi).1 (hm i hi)

/-- Upper tail for any post-deletion statistic bounded by the raw sum.
For a rectangle h is the length of its longer side. -/
theorem update_tail (b : UpdateBounds R N J w q p M U μ D)
    (hm : ∀ i ∈ R, mean (law p) (M i) ≤ 1)
    (hJ : ∀ a, readsCount R J a ≤ P) (hN : ∀ j, readsCount R N j ≤ P)
    (hP : 0 < P) (hU : 0 < U) (hμ : 0 < μ) (hD : 0 ≤ D)
    (hE : 0 < E) (hh : 0 < h) (hw : ∑ i ∈ R, w i ≤ 2*h)
    {post : (A ⊕ I → Bool) → ℝ} (drop : ∀ ω, post ω ≤ together (updateSum N w q M R) ω) :
    ∑ ω ∈ univ.filter (fun ω => (∑ i ∈ R, w i) + E*h < post ω), law (Sum.elim p q) ω ≤
      2 * exp (-(h * E^2 / (16*P*U*μ*(8*U*D+E)))) := by
  let Z := fun i => (J i).disjSum (N i)
  let a := fun i => 4*U*w i
  let probability := Sum.elim p q
  let g := together (updateSum N w q M R)
  have hp : ∀ i, 0 ≤ probability i := Sum.rec b.p_nonneg b.q_nonneg
  have hp' : ∀ i, probability i ≤ 1 := Sum.rec b.p_le (fun j => (b.q_lt j).le)
  have high (i) (hi : i ∈ R) : a i ≤ 4*U*μ :=
    mul_le_mul_of_nonneg_left (b.weight i hi).2 (by positivity)
  have hc (s) : affected R Z a s ≤ P*(4*U*μ) :=
    affected_cap high (by positivity) s (touches_count hJ hN s)
  have rate (i) (hi : i ∈ R) : ∑ s ∈ Z i, probability s ≤ D := by
    unfold Z
    rw [sum_disjSum]
    exact b.rate i hi
  have hs : ∑ s, probability s * affected R Z a s ≤ 8*U*D*h := by
    refine (b.local_tests.total rate).trans ?_
    rw [← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hw (mul_nonneg hU.le hD)]
  have ho : Oscillation (affected R Z a) g := b.local_tests.oscillation
  have sub : univ.filter (fun ω => (∑ i ∈ R, w i) + E*h < post ω) ⊆
      univ.filter (fun ω => E*h < |g ω - mean (law probability) g|) := by
    intro ω hω
    have hmean : mean (law probability) g ≤ ∑ i ∈ R, w i := update_mean b hm
    have hpost : post ω ≤ g ω := drop ω
    refine mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le ?_ (le_abs_self _)⟩
    linarith only [hmean,hpost,(mem_filter.mp hω).2]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun ω _ _ => law_nonneg hp hp' ω)).trans ?_
  refine (sparse_tail hp hp' ho (by positivity) (mul_pos hE hh) hc hs).trans ?_
  have eq : (E*h)^2 / (4*(P*(4*U*μ))*(8*U*D*h+E*h)) =
      h * E^2 / (16*P*U*μ*(8*U*D+E)) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [eq]

section Board
variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {boards : B → Board k V} {t : B}

theorem proposal_reads {X : Finset (Cell B k V)} (matching : CoverMatching G boards)
    (sub : X ⊆ support boards t) (j : Cell B k V) :
    readsCount X (boardNeighbors G boards) j ≤ 1 := by
  exact readsCount_le_one fun i hi i' hi' hj hj' =>
    matching.unique (closed G boards) t i (sub hi) i' (sub hi') j hj hj'


variable [DecidableEq B] [DecidableEq V]

/-- All hypotheses specific to the choice of cells are inherited
from their board, apart from the old mass bound and the comparison
to the raw update. This applies in particular to every old rectangle. -/
theorem board_update_tail {X : Finset (Cell B k V)}
    {S : Cell B k V → Finset A} {w q : Cell B k V → ℝ} {M : Cell B k V → (A → Bool) → ℝ}
    (matching : CoverMatching G boards) (sub : X ⊆ support boards t)
    (b : UpdateBounds (support boards t) (boardNeighbors G boards) S w q p M U μ D)
    (hm : ∀ i ∈ support boards t, mean (law p) (M i) ≤ 1)
    (count : ∀ a, readsCount (support boards t) S a ≤ P)
    (hP : 1 ≤ P) (hU : 0 < U) (hμ : 0 < μ) (hD : 0 ≤ D)
    (hE : 0 < E) (hh : 0 < h) (hw : ∑ i ∈ X, w i ≤ 2*h)
    {post : (A ⊕ Cell B k V → Bool) → ℝ}
    (drop : ∀ ω, post ω ≤ together (updateSum (boardNeighbors G boards) w q M X) ω) :
    ∑ ω ∈ univ.filter (fun ω => (∑ i ∈ X, w i) + E*h < post ω), law (Sum.elim p q) ω ≤
      2 * exp (-(h * E^2 / (16*P*U*μ*(8*U*D+E)))) := by
  have b' : UpdateBounds X (boardNeighbors G boards) S w q p M U μ D :=
    ⟨fun i hi => b.weight i (sub hi),b.q_nonneg,b.q_lt,b.p_nonneg,b.p_le,
      fun i hi => b.bounded i (sub hi),fun i hi => b.reads i (sub hi),
      fun i hi => b.small i (sub hi),fun i hi => b.rate i (sub hi)⟩
  exact update_tail b' (fun i hi => hm i (sub hi))
    (fun a => (readsCount_mono S a sub).trans (count a))
    (fun j => (proposal_reads matching sub j).trans hP)
    (zero_lt_one.trans_le hP) hU hμ hD hE hh hw drop

end Board

end
end CliqueFreePacking.Drift
