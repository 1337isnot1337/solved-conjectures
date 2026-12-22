import Conjectures.CliqueFreePackingSharpConcentration
import Conjectures.CliqueFreePackingLocal

/-! Events on disjoint collections of group and flag coordinates are
independent. The local lemma needs independence from the intersection
of arbitrarily many distant board successes. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

abbrev Trial (A I S : Type) := (A → S) × (I → Bool)

variable {A I S B : Type} [DecidableEq A] [DecidableEq I]

private def keep {K E : Type} [DecidableEq K] (X : Finset K) (u v : K → E) :=
  fun i => if i ∈ X then u i else v i

private def splice (X : Finset A) (Y : Finset I) (u v : Trial A I S) : Trial A I S :=
  (keep X u.1 v.1,keep Y u.2 v.2)

private theorem stitch (X : Finset A) (Y : Finset I) (u v : Trial A I S) :
    splice X Y (splice X Y u v) (splice X Y v u) = u := by
  apply Prod.ext <;> funext i
  · by_cases hi : i ∈ X <;> simp [splice,keep,hi]
  by_cases hi : i ∈ Y <;> simp [splice,keep,hi]

variable [Fintype A] [Fintype I] [Fintype S] {p : S → ℝ} {q : I → ℝ}

omit [Fintype S] in
private theorem splice_weight (X : Finset A) (Y : Finset I) (u v : Trial A I S) :
    trialLaw p q (splice X Y u v) * trialLaw p q (splice X Y v u) =
      trialLaw p q u * trialLaw p q v := by
  simp only [trialLaw,splice]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (groupLaw p u.1)]
  congr 1
  · rw [groupLaw,groupLaw,groupLaw,groupLaw,← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    by_cases ha : a ∈ X <;> simp [keep,ha,mul_comm]
  rw [law,law,law,law,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ Y <;> simp [keep,hi,mul_comm]

theorem trial_independent (hs : ∑ s, p s = 1) (q : I → ℝ) (X : Finset A) (Y : Finset I)
    (U V : Finset (Trial A I S))
    (hu : ∀ u v : Trial A I S, (∀ a ∈ X, u.1 a = v.1 a) → (∀ i ∈ Y, u.2 i = v.2 i) → u ∈ U → v ∈ U)
    (hv : ∀ u v : Trial A I S, (∀ a ∉ X, u.1 a = v.1 a) → (∀ i ∉ Y, u.2 i = v.2 i) → u ∈ V → v ∈ V) :
    prob (trialLaw p q) (U ∩ V) = prob (trialLaw p q) U * prob (trialLaw p q) V := by
  let w := trialLaw (A:=A) p q
  let swap (z : Trial A I S × Trial A I S) := (splice X Y z.1 z.2,splice X Y z.2 z.1)
  have inv (z) : swap (swap z) = z := Prod.ext (stitch _ _ _ _) (stitch _ _ _ _)
  have mul (E F : Finset (Trial A I S)) :
      prob w E * prob w F = ∑ z ∈ E ×ˢ F, w z.1 * w z.2 := by
    rw [sum_product,sum_mul_sum]
  rw [← mul_one (prob w (U ∩ V)),← trialLaw_sum (A:=A) hs q,mul,mul]
  refine sum_bij' (fun z _ => swap z) (fun z _ => swap z) ?_ ?_ (fun z _ => inv z)
    (fun z _ => inv z) (fun z _ => (splice_weight _ _ _ _).symm)
  · intro z hz
    obtain ⟨a,b⟩ := mem_inter.mp (mem_product.mp hz).1
    refine mem_product.mpr ⟨hu _ _ ?_ ?_ a,hv _ _ ?_ ?_ b⟩ <;>
      intro i hi <;> simp [swap,splice,keep,hi]
  intro z hz
  obtain ⟨a,b⟩ := mem_product.mp hz
  refine mem_product.mpr ⟨mem_inter.mpr ⟨hu _ _ ?_ ?_ a,hv _ _ ?_ ?_ b⟩,mem_univ _⟩ <;>
    intro i hi <;> simp [swap,splice,keep,hi]

theorem joint [Fintype B] (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (test : B → Trial A I S → Prop) (groups : B → Finset A) (flags : B → Finset I)
    (near : B → Finset B) (degree : ℕ) (count : ∀ t, (near t).card ≤ degree)
    (sep : ∀ t s, s ∉ near t → Disjoint (groups t) (groups s) ∧ Disjoint (flags t) (flags s))
    (reads : ∀ t (u v : Trial A I S), (∀ a ∈ groups t, u.1 a = v.1 a) → (∀ i ∈ flags t, u.2 i = v.2 i) →
      test t u → test t v)
    (rare : ∀ t, 4*((degree:ℝ)+1)*prob (trialLaw p q) (bad test t) ≤ 1) :
    ∃ u, ∀ t, test t u := by
  refine Sampling.symmetric (trialLaw_nonneg hp hq hq') (trialLaw_sum hs q)
    near degree count ?_ rare
  intro t T _ hd
  have ind := trial_independent hs q (groups t) (flags t) (bad test t) (avoid test T)
  suffices eq : prob (trialLaw p q) (bad test t ∩ avoid test T) =
      prob (trialLaw p q) (bad test t) * prob (trialLaw p q) (avoid test T) by
    convert eq using 1
    congr 1
    ext ω
    simp only [mem_inter]
  apply ind
  · intro u v ga fa hu
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact fun ht => (mem_filter.mp hu).2 (reads t v u (fun i hi => (ga i hi).symm)
      (fun i hi => (fa i hi).symm) ht)
  intro u v ga fa hu
  refine mem_avoid.mpr fun s hs' => ?_
  obtain ⟨a,b⟩ := sep t s (fun he => disjoint_left.mp hd hs' he)
  exact reads s u v (fun i hi => ga _ (fun he => disjoint_left.mp a he hi))
    (fun i hi => fa _ (fun he => disjoint_left.mp b he hi)) (mem_avoid.mp hu _ hs')

end
end CliqueFreePacking.Sharp
