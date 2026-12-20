import Conjectures.CliqueFreePackingAccepted
import Conjectures.CliqueFreePackingInfluence

/-!
# The order of a residual board

Each provisional row indicator reads just the flags in that row.
Every additional row actually retained contains a rejected proposal.
These two observations control the normalized order by a bounded
differences estimate and the rejection tail.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {t : B} {ω : Cell B k V → Bool}
    {p θ τ r s E : ℝ} {q x : Cell B k V → ℝ}

def provisionalRows (D : B → Board k V) (t : B) (ω : Cell B k V → Bool) :=
  (D t).rows.filter fun i => quiet (resource (support D t) row i) ω

def rowCount (D : B → Board k V) (t : B) (ω : Cell B k V → Bool) : ℝ :=
  (provisionalRows D t ω).card

private theorem rowCount_eq (D : B → Board k V) (t : B) :
    rowCount D t = fun ω => ∑ i ∈ (D t).rows, clear (resource (support D t) row i) ω := by
  funext ω
  simp only [clear,rowCount,provisionalRows,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

private theorem in_row {I J : Type} {S : Finset I} {u : I → J} {i : I} {j : J} :
    i ∈ resource S u j ↔ i ∈ S ∧ u i = j := mem_filter

theorem provisional_subset (G : SimpleGraph V) (D : B → Board k V)
    (t : B) (ω : Cell B k V → Bool) :
    provisionalRows D t ω ⊆ leftRows G D ω t := by
  intro i hi
  obtain ⟨hr,hq⟩ := mem_filter.mp hi
  refine mem_sdiff.mpr ⟨hr,fun h => ?_⟩
  obtain ⟨a,ha,he⟩ := mem_image.mp h
  have hmem := (mem_filter.mp ha).1
  have hfalse := hq a (in_row.mpr ⟨hmem,he⟩)
  exact Bool.false_ne_true (hfalse.symm.trans (mem_chosen.mp ha).2.2.1)

def boardCharge (D : B → Board k V) (t : B) (i : Cell B k V) : ℝ :=
  if i ∈ support D t then 1 else 0

private theorem rejected_card (G : SimpleGraph V) (D : B → Board k V)
    (t : B) (ω : Cell B k V → Bool) :
    rejectedCost (rivals G D) (boardCharge D t) ω =
      (((support D t).filter (rejected (rivals G D) ω)).card : ℝ) := by
  rw [rejectedCost,← sum_filter]
  simp only [boardCharge,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have he : (univ.filter (rejected (rivals G D) ω)).filter (fun i => i ∈ support D t) =
      (support D t).filter (rejected (rivals G D) ω) := by
    ext a
    simp only [mem_filter,mem_univ,true_and,and_comm]
  rw [he]

theorem restored_rows (G : SimpleGraph V) (D : B → Board k V)
    (t : B) (ω : Cell B k V → Bool) :
    ((leftRows G D ω t).card : ℝ) ≤ rowCount D t ω +
      rejectedCost (rivals G D) (boardCharge D t) ω := by
  let Z := (support D t).filter (rejected (rivals G D) ω)
  have sub : leftRows G D ω t ⊆ provisionalRows D t ω ∪ Z.image row := by
    intro i hi
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
    by_cases hq : quiet (resource (support D t) row i) ω
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,hq⟩)
    unfold quiet at hq
    push Not at hq
    obtain ⟨a,ha,hω⟩ := hq
    obtain ⟨hs,he⟩ := in_row.mp ha
    have ht : a.1 = t := (mem_filter.mp hs).2.1
    have hno : ¬accepted G D ω a := fun h =>
      hn (mem_image.mpr ⟨a,mem_chosen.mpr ⟨ht,h⟩,he⟩)
    have htrue : ω a = true := by simpa using hω
    have hr := rejected_of_not_accepted (i:=a) (by rw [ht]; exact hs) htrue hno
    exact mem_union_right _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨hs,hr⟩,he⟩)
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl card_image_le))
  rw [rowCount,rejected_card]
  exact_mod_cast h

private theorem row_influence {I J : Type} (R : Finset J) (S : Finset I)
    (f : I → J) (a : I) :
    affected R (resource S f) (fun _ => 1) a ≤ 1 := by
  have h : (R.filter (fun j => a ∈ resource S f j)).card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    exact (in_row.mp (mem_filter.mp hi).2).2.symm.trans (in_row.mp (mem_filter.mp hj).2).2
  unfold affected
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast h

private theorem row_tests (D : B → Board k V) (t : B) :
    LocalTests (D t).rows (resource (support D t) row) (fun _ => 1)
      (fun i => clear (resource (support D t) row i)) := by
  constructor
  · intro i _ ω ω'
    unfold clear
    split_ifs <;> norm_num
  intro i _ ω ω' hag
  have eq : quiet (resource (support D t) row i) ω ↔
      quiet (resource (support D t) row i) ω' :=
    forall_congr' fun a => forall_congr' fun ha => by rw [hag a ha]
  unfold clear
  rw [eq]

variable [DecidableEq B] [DecidableEq V]

theorem rowCount_mean (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (row_mass : ∀ i ∈ (D t).rows, ∑ a ∈ resource (support D t) row i, q a = θ) :
    let m : ℝ := (D t).rows.card
    m*(1-θ) ≤ mean (law q) (rowCount D t) ∧
    mean (law q) (rowCount D t) ≤ m*(1-θ) + m*θ^2 := by
  intro m
  let Z := resource (support D t) row
  have eq : mean (law q) (rowCount D t) = ∑ i ∈ (D t).rows, idleMass q (Z i) := by
    rw [rowCount_eq]
    simp only [mean,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [clear,mul_ite,mul_one,mul_zero,← sum_filter]
    have he : (univ.filter fun ω => quiet (Z i) ω) =
        (univ.filter fun ω : Cell B k V → Bool => ∀ a ∈ Z i, ω a = false) := by
      ext ω
      simp [quiet]
    rw [he]
    exact empty_exact q (Z i)
  have h (i) (hi : i ∈ (D t).rows) :
      1-θ ≤ idleMass q (Z i) ∧ idleMass q (Z i) ≤ 1-θ+θ^2 := by
    obtain ⟨lo,up,_⟩ := idle_bounds hq hq' (Z i)
    rw [← row_mass i hi]
    exact ⟨lo,up⟩
  rw [eq]
  have lo := sum_le_sum fun i hi => (h i hi).1
  have up := sum_le_sum fun i hi => (h i hi).2
  rw [sum_const,nsmul_eq_mul] at lo up
  rw [mul_add] at up
  exact ⟨lo,up⟩

theorem rowCount_tail (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (row_mass : ∀ i ∈ (D t).rows, ∑ a ∈ resource (support D t) row i, q a = θ)
    (hr : 0 < r) :
    prob (law q) (univ.filter fun ω => r < |rowCount D t ω - mean (law q) (rowCount D t)|) ≤
      2 * exp (-(r^2 / (4*(θ*(D t).rows.card + r)))) := by
  have bound := (row_tests D t).tail hq hq' zero_lt_one hr (row_influence _ _ _)
    (fun i hi => (row_mass i hi).le)
  rw [rowCount_eq]
  simpa only [sum_const,nsmul_eq_mul,mul_one] using bound

theorem order_estimate (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (row_mass : ∀ i ∈ (D t).rows, ∑ a ∈ resource (support D t) row i, q a = θ)
    (hk : 0 < k) (hp : 0 < p) (ht : θ < 1) (hs : 0 ≤ s)
    (dev : |rowCount D t ω - mean (law q) (rowCount D t)| ≤ r)
    (restore : rejectedCost (rivals G D) (boardCharge D t) ω ≤ s)
    (budget : (D t).rows.card*θ^2 + r + s ≤ E*(k*(p*(1-θ)))) :
    |(leftRows G D ω t).card / (k*(p*(1-θ))) - (D t).rows.card / (k*p)| ≤ E := by
  have h₀ := sub_pos.mpr ht
  have hd : 0 < k*(p*(1-θ)) := by positivity
  have low : rowCount D t ω ≤ (leftRows G D ω t).card :=
    Nat.cast_le.mpr (card_le_card (provisional_subset G D t ω))
  have high := restored_rows G D t ω
  obtain ⟨lo,up⟩ := rowCount_mean hq hq' row_mass
  obtain ⟨dl,du⟩ := abs_le.mp dev
  have old : ((D t).rows.card:ℝ) / (k*p) =
      (D t).rows.card*(1-θ)/(k*(p*(1-θ))) := by
    rw [← mul_assoc (k:ℝ),mul_div_mul_right _ _ h₀.ne']
  rw [old,← sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd,abs_le]
  have hn : 0 ≤ ((D t).rows.card:ℝ)*θ^2 := by positivity
  constructor <;> linarith only [low,high,lo,up,dl,du,hs,restore,budget,hn]

end
end CliqueFreePacking.Drift
