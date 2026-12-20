import Conjectures.CliqueFreePackingLayerCake

/-!
# Simultaneous labeling by finite threshold cuts

Given one probability row per site, the unary costs of a labeling
can be bounded together with weighted disagreement costs. Each
pair pays at most its weight times the L¹ distance of its two
rows, in aggregate. We only need one such labeling.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Coupling

variable {I B : Type} {S T : Finset I} {p c : I → B → ℝ} {d : I → I → ℝ}

def gap (a : ℝ) (u v : B) := if u = v then 0 else a

def bill (S : Finset I) (c : I → B → ℝ) (d : I → I → ℝ) (f : I → B) :=
  ∑ i ∈ S, (c i (f i) + ∑ j ∈ S, gap (d i j) (f i) (f j))

def assign (T : Finset I) (b : B) (f : I → B) (i : I) :=
  if i ∈ T then b else f i

private theorem assign_le (hd : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ d i j)
    (T : Finset I) (b : B) (f : I → B) (c : I → B → ℝ) :
    bill S c d (assign T b f) ≤ score S (fun i => c i b) d (incident T) +
      bill (S \ T) c d f := by
  have sub : S \ T = S.filter fun i => i ∉ T := by ext; simp
  rw [bill,score,bill,sub,sum_filter (fun i => i ∉ T),← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases ti : i ∈ T
  · simp only [ti,not_true_eq_false,ite_false,add_zero,incident,ite_true,one_mul,assign]
    refine add_le_add_right (sum_le_sum fun j hj => ?_) _
    by_cases tj : j ∈ T
    · simp [gap,tj]
    simp only [ite_eq_right tj,sub_zero,abs_one,mul_one,gap]
    split
    · exact hd i hi j hj
    exact le_rfl
  simp only [assign,incident,ite_false,ti,not_false_eq_true,ite_true,zero_mul,zero_add]
  rw [sum_filter,← add_assoc,add_comm _ (c i (f i)),add_assoc,← sum_add_distrib]
  refine add_le_add_right (sum_le_sum fun j hj => ?_) _
  by_cases tj : j ∈ T
  · simp only [tj,ite_true,not_true_eq_false,ite_false,add_zero,zero_sub,abs_neg,abs_one,
      mul_one,gap]
    split
    · exact hd i hi j hj
    exact le_rfl
  simp [tj]

variable [Fintype B]

def chargeAt (S : Finset I) (p c : I → B → ℝ) (d : I → I → ℝ) (i : I) :=
  ∑ b, (p i b*c i b + ∑ j ∈ S, d i j*|p i b-p j b|)

theorem charge_subset (hd : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ d i j)
    (sub : T ⊆ S) (p c : I → B → ℝ) {i : I} (hi : i ∈ T) :
    chargeAt T p c d i ≤ chargeAt S p c d i := by
  refine sum_le_sum fun _ _ => add_le_add_right (sum_le_sum_of_subset_of_nonneg sub ?_) _
  exact fun j hj _ => mul_nonneg (hd i (sub hi) j hj) (abs_nonneg _)

private theorem affordable (ne : S.Nonempty)
    (hp : ∀ i ∈ S, ∀ b, 0 ≤ p i b) (unit : ∀ i ∈ S, ∑ b, p i b = 1)
    (small : ∀ i ∈ S, chargeAt S p c d i ≤ 0) :
    ∃ b : B, ∃ T ⊆ S, T.Nonempty ∧ score S (fun i => c i b) d (incident T) ≤ 0 := by
  by_contra! expensive
  have h (b : B) := threshold (fun i hi => hp i hi b) (expensive b)
  obtain ⟨i,hi⟩ := ne
  have ne : ∃ b, 0 < p i b := by
    by_contra! none
    have n := sum_nonpos (s:=univ) fun b _ => none b
    rw [unit i hi] at n
    norm_num at n
  obtain ⟨b,hb⟩ := ne
  have pos := (h b).2 ⟨i,mem_filter.mpr ⟨hi,hb⟩⟩
  have sum := sum_pos' (s:=univ) (fun b _ => (h b).1) ⟨b,mem_univ _,pos⟩
  unfold score at sum
  rw [sum_comm] at sum
  exact (not_lt_of_ge (sum_nonpos small)) sum

variable [Nonempty B]

private theorem nonpos (hp : ∀ i ∈ S, ∀ b, 0 ≤ p i b) (unit : ∀ i ∈ S, ∑ b, p i b = 1)
    (hd : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ d i j) (small : ∀ i ∈ S, chargeAt S p c d i ≤ 0) :
    ∃ f : I → B, bill S c d f ≤ 0 := by
  induction S using Finset.strongInductionOn with
  | _ S rec =>
    by_cases ne : S.Nonempty
    · obtain ⟨b,T,sub,nt,cost⟩ := affordable ne hp unit small
      have sub' : S \ T ⊆ S := sdiff_subset
      obtain ⟨f,hf⟩ := rec _ (sdiff_ssubset sub nt) (fun i hi => hp i (sub' hi))
        (fun i hi => unit i (sub' hi)) (fun i hi j hj => hd i (sub' hi) j (sub' hj))
        (fun i hi => (charge_subset hd sub' p c hi).trans (small i (sub' hi)))
      exact ⟨assign T b f,(assign_le hd T b f c).trans (add_nonpos cost hf)⟩
    exact ⟨fun _ => Classical.arbitrary B,by simp [bill,not_nonempty_iff_eq_empty.mp ne]⟩

def distance (p : I → B → ℝ) (i j : I) := ∑ b, |p i b-p j b|

theorem label (hp : ∀ i ∈ S, ∀ b, 0 ≤ p i b) (unit : ∀ i ∈ S, ∑ b, p i b = 1)
    (hd : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ d i j) (c : I → B → ℝ) :
    ∃ f : I → B, bill S c d f ≤
      ∑ i ∈ S, ((∑ b, p i b*c i b) + ∑ j ∈ S, d i j*distance p i j) := by
  let m := chargeAt S p c d
  let c' i b := c i b - m i
  have small (i : I) (hi : i ∈ S) : chargeAt S p c' d i ≤ 0 := by
    have e : chargeAt S p c' d i = chargeAt S p c d i - (∑ b, p i b)*m i := by
      rw [chargeAt,chargeAt,sum_mul,← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by unfold c'; ring
    rw [e,unit i hi,one_mul]
    exact sub_nonpos.mpr le_rfl
  obtain ⟨f,hf⟩ := nonpos hp unit hd small
  have eq : bill S c' d f = bill S c d f - ∑ i ∈ S, m i := by
    rw [bill,bill,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold c'; ring
  rw [eq] at hf
  refine ⟨f,(sub_nonpos.mp hf).trans (le_of_eq ?_)⟩
  refine sum_congr rfl fun i _ => ?_
  simp only [m,chargeAt,distance,sum_add_distrib,mul_sum]
  exact congrArg (_ + ·) sum_comm

end Coupling

end
end CliqueFreePacking.Drift
