import Conjectures.CliqueFreePacking
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A finite local lemma for the final sampling round. Success on a
board means that the retained cells meet every critical rectangle.
The local lemma needs independence only from the joint success
of distant boards. -/

namespace CliqueFreePacking
namespace Sampling

open Finset
open scoped Classical
noncomputable section

variable {B Ω V : Type*} [Fintype Ω] {p : Ω → ℝ} {ok : B → Ω → Prop}

def avoid (ok : B → Ω → Prop) (S : Finset B) : Finset Ω :=
  univ.filter fun ω => ∀ i ∈ S, ok i ω

def bad (ok : B → Ω → Prop) (i : B) : Finset Ω :=
  univ.filter fun ω => ¬ok i ω

abbrev prob (p : Ω → ℝ) (A : Finset Ω) := ∑ ω ∈ A, p ω

variable {x : ℝ} {S : Finset B}

private theorem extend (hx : x ≤ 1)
    (step : ∀ T ⊂ S, ∀ i ∈ S, i ∉ T →
      (1-x) * prob p (avoid ok T) ≤ prob p (avoid ok (insert i T)))
    (A T : Finset B) (hd : Disjoint A T) (hs : A ∪ T ⊆ S) :
    (1-x)^A.card * prob p (avoid ok T) ≤ prob p (avoid ok (A ∪ T)) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    obtain ⟨hat,haT⟩ := Finset.disjoint_insert_left.mp hd
    rw [Finset.insert_union] at hs ⊢
    obtain ⟨has,hsub⟩ := Finset.insert_subset_iff.mp hs
    have han : a ∉ A ∪ T := by simp [ha,hat]
    have hlt : A ∪ T ⊂ S := ⟨hsub,fun h => han (h has)⟩
    rw [card_insert_of_notMem ha, pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih haT hsub) (sub_nonneg.mpr hx)).trans
      (step _ hlt _ has han)

/-- A one-sided local lemma. Even after all the indicated distant
boards have succeeded, board i has failure probability at most
x(1-x)^d. The hypothesis is stated without conditional quotients. -/
theorem local_step (hp : ∀ ω, 0 ≤ p ω) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (N : B → Finset B) (d : ℕ) (degree : ∀ i, (N i).card ≤ d)
    (rare : ∀ i T, i ∉ T → Disjoint T (N i) →
      prob p (bad ok i ∩ avoid ok T) ≤ x * (1-x)^d * prob p (avoid ok T))
    (S : Finset B) (i : B) (hi : i ∉ S) :
    (1-x) * prob p (avoid ok S) ≤ prob p (avoid ok (insert i S)) := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    let T := S \ N i
    let A := S ∩ N i
    have ht : T ⊆ S := sdiff_subset
    have he : A ∪ T = S := by
      ext j
      simp only [A,T,mem_union,mem_inter,mem_sdiff]
      tauto
    have hd : Disjoint A T := Finset.disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp h').2 (mem_inter.mp h).2
    have step : ∀ U ⊂ S, ∀ j ∈ S, j ∉ U →
        (1-x) * prob p (avoid ok U) ≤ prob p (avoid ok (insert j U)) :=
      fun U hu j _ hj => ih U hu j hj
    have lower := extend hx' step A T hd he.subset
    rw [he] at lower
    have hpow : (1-x)^d ≤ (1-x)^A.card :=
      pow_le_pow_of_le_one (sub_nonneg.mpr hx') (by linarith)
        ((card_le_card (show A ⊆ N i from inter_subset_right)).trans (degree i))
    have hpos : 0 ≤ prob p (avoid ok T) := sum_nonneg fun ω _ => hp ω
    have hdist : Disjoint T (N i) :=
      Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
    have sub : bad ok i ∩ avoid ok S ⊆ bad ok i ∩ avoid ok T := by
      intro ω h
      obtain ⟨hb,hg⟩ := mem_inter.mp h
      exact mem_inter.mpr ⟨hb,mem_filter.mpr ⟨mem_univ _,fun j hj => (mem_filter.mp hg).2 j (ht hj)⟩⟩
    have hbad : prob p (bad ok i ∩ avoid ok S) ≤ x * prob p (avoid ok S) := by
      calc
        _ ≤ prob p (bad ok i ∩ avoid ok T) :=
          sum_le_sum_of_subset_of_nonneg sub (fun ω _ _ => hp ω)
        _ ≤ x * (1-x)^d * prob p (avoid ok T) := rare i T (fun h => hi (ht h)) hdist
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hpow hpos).trans lower) hx
    have diff : avoid ok S \ (bad ok i ∩ avoid ok S) = avoid ok (insert i S) := by
      ext ω
      simp only [avoid,bad,mem_sdiff,mem_inter,mem_filter,mem_univ,true_and,forall_mem_insert]
      tauto
    have hsum := sum_sdiff (show bad ok i ∩ avoid ok S ⊆ avoid ok S from inter_subset_right)
      (f := p)
    rw [diff] at hsum
    unfold prob at *
    linarith

theorem mem_avoid {ω : Ω} : ω ∈ avoid ok S ↔ ∀ i ∈ S, ok i ω := by
  simp only [avoid,mem_filter,mem_univ,true_and]

theorem simultaneous [Fintype B] (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    (hx : 0 ≤ x) (hx' : x < 1) (N : B → Finset B) (d : ℕ) (degree : ∀ i, (N i).card ≤ d)
    (rare : ∀ i T, i ∉ T → Disjoint T (N i) →
      prob p (bad ok i ∩ avoid ok T) ≤ x * (1-x)^d * prob p (avoid ok T)) :
    ∃ ω, ∀ i, ok i ω := by
  have h := extend (p:=p) (ok:=ok) (S:=univ) hx'.le
    (fun U _ i _ hi => local_step hp hx hx'.le N d degree rare U i hi)
    univ ∅ (by simp) (subset_univ _)
  rw [union_empty,show avoid ok ∅ = univ by simp [avoid], show prob p univ = 1 from ht, mul_one] at h
  have hpos := (pow_pos (sub_pos.mpr hx') _).trans_le h
  have hn : (avoid ok univ).Nonempty := by
    by_contra he
    simp [prob,not_nonempty_iff_eq_empty.mp he] at hpos
  obtain ⟨ω,hω⟩ := hn
  exact ⟨ω,fun i => (mem_avoid.mp hω) i (mem_univ i)⟩

theorem symmetric [Fintype B] (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    (N : B → Finset B) (d : ℕ) (degree : ∀ i, (N i).card ≤ d)
    (ind : ∀ i T, i ∉ T → Disjoint T (N i) →
      prob p (bad ok i ∩ avoid ok T) = prob p (bad ok i) * prob p (avoid ok T))
    (rare : ∀ i, 4 * ((d:ℝ)+1) * prob p (bad ok i) ≤ 1) :
    ∃ ω, ∀ i, ok i ω := by
  let x : ℝ := 1 / (2 * (d+1:ℝ))
  have hx : 0 ≤ x := by unfold x; positivity
  have ht' : 2 * ((d:ℝ)+1) * x = 1 := by unfold x; field_simp
  have hn : 0 ≤ (d:ℝ) * x := by positivity
  have hx' : x < 1 := by linarith
  apply simultaneous hp ht hx hx' N d degree
  intro i T hi hd
  rw [ind i T hi hd]
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ prob p (avoid ok T) from sum_nonneg fun ω _ => hp ω)
  have hl : prob p (bad ok i) ≤ x * (1/2) := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * ((d:ℝ)+1) by positivity)
    linarith [rare i]
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -x by linarith) d
  rw [sub_eq_add_neg]
  exact hl.trans (mul_le_mul_of_nonneg_left (by linarith) hx)

variable {k : ℕ}

/-- Only the set of retained cells changes with the sample. -/
def sampled (D : Board k V) (keep : Fin k → V → Prop) : Board k V :=
  { D with retained := keep }

def successful (D : B → Board k V) (keep : Ω → B → Fin k → V → Prop) (i : B) (ω : Ω) :=
  (sampled (D i) (keep ω i)).Hits

/-- Local probability estimates suffice even for arbitrarily many boards.
The resulting independent transversals extend the old partial choices. -/
theorem completion [Fintype B] (G : SimpleGraph V) (D : B → Board k V)
    (parts : ∀ v, ∃! b, v ∈ (D b).part)
    (keep : Ω → B → Fin k → V → Prop) (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    (N : B → Finset B) (d : ℕ) (degree : ∀ i, (N i).card ≤ d)
    (ind : ∀ i T, i ∉ T → Disjoint T (N i) →
      prob p (bad (successful D keep) i ∩ avoid (successful D keep) T) =
        prob p (bad (successful D keep) i) * prob p (avoid (successful D keep) T))
    (rare : ∀ i, 4 * ((d:ℝ)+1) * prob p (bad (successful D keep) i) ≤ 1)
    (compatible : ∀ ω b c, b ≠ c → ∀ i v u,
      (sampled (D b) (keep ω b)).Allowed i v →
      (sampled (D c) (keep ω c)).Allowed i u → ¬ G.Adj v u) :
    ∃ T : Fin k → Set V, (∀ v, ∃! i, v ∈ T i) ∧
      (∀ i b, ∃! v, v ∈ T i ∧ v ∈ (D b).part) ∧
      (∀ i, (T i).Pairwise fun v u => ¬ G.Adj v u) ∧
      ∀ b i, (D b).old i ∈ T i.val := by
  obtain ⟨ω,hω⟩ := symmetric hp ht N d degree ind rare
  exact independent_transversals G (fun b => sampled (D b) (keep ω b)) parts hω (compatible ω)

end
end Sampling
end CliqueFreePacking
