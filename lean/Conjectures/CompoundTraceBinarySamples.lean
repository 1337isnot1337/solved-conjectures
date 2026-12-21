import Conjectures.CompoundTraceBinaryReduction
import Conjectures.CompoundTraceBinaryMedian

/-! Drop the sampler's sign bit before rescaling. Every good answer is
already nonnegative, and this ensures even an unsuccessful trial can use
the same unsigned fraction format. Keep the rescaled trials in a vector
so each sampler call is made only once per grid point. -/

namespace CompoundTrace.RandomTape.Binary
open Finset Encoding Amplification IntegerQuery

private theorem parts (q : ℚ) : |q|.num.natAbs = q.num.natAbs ∧ |q|.den = q.den := by
  rcases le_total 0 q with h|h
  · simp [abs_of_nonneg h]
  simp [abs_of_nonpos h]

private def unsigned {L : ℕ} (y : Sample L) : Sample L :=
  let q := y.reply.value
  ⟨⟨|q|,by rw [(parts q).1,(parts q).2]; exact y.reply.width⟩,y.charge,y.bound⟩

variable {A d : ℕ} (S : Sampler A d)

def magnitudes : Sampler A d where
  draw n bs ω := unsigned (S.draw n bs ω)
  correct n b bs hl hd := by
    classical
    apply (S.correct n b bs hl hd).trans
    unfold chance
    apply sum_le_sum
    intro x _
    let q := (S.draw (packet n b) bs x).reply.value
    change (if Good (decoded n bs) q then fair x else 0) ≤
      (if Good (decoded n bs) |q| then fair x else 0)
    by_cases h : Good (decoded n bs) q
    · rw [abs_of_nonneg (le_trans (by positivity) h.1)]
    rw [ite_eq_right h]
    split
    · exact fair_law.nn _
    exact le_rfl

theorem of_rat {x : ℚ} {w b : ℕ} (h : x.num.natAbs.size ≤ b ∧ x.den.size ≤ b)
    (hw : b ≤ w) : Rep w b (words w x.num.natAbs x.den) |x| := by
  refine ⟨hw,x.num.natAbs,x.den,x.den_pos,h.1,h.2,?_,rfl⟩
  have hn := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (abs_nonneg x))
  rw [(parts x).1] at hn
  rw [← Int.cast_natCast,hn,← (parts x).2,Rat.num_div_den]

variable {I : Type} [Fintype I] [LinearOrder I] (e : I ≃ Fin (Fintype.card I))
  (Q : I → I → ℚ) (ε δ : ℚ) (ω : Tape A d Q ε δ)

omit [LinearOrder I] in
def trialBits (A d : ℕ) := block A d Q ε + (order Q ε * width Q ε + 1)

def trial (w : ℕ) (j : Calls Q ε δ) : Calc :=
  let u := index e Q ε j.2
  let D := closed (request Q ε j.2)
  let b := width Q ε
  let n := order Q ε
  let f := build u D b
  let y := S.draw (packet n b) f.bits (ω j.1)
  let z := divisor u D (n*b+1)
  let q := y.reply.value
  let r := divide (words w q.num.natAbs q.den) (words w (readWord z.bits) 1)
  ⟨r.out,f.work + z.work + (n*b+1+1) + y.charge + (4*(w+1)+r.work)⟩

theorem trial_spec {w : ℕ} (hw : trialBits Q ε A d ≤ w) (hQ : ∀ i j, 0 ≤ Q i j)
    (j : Calls Q ε δ) :
    Rep w (trialBits Q ε A d) (trial S e Q ε δ ω w j).out
      (raw (magnitudes S).oracle e Q ε (ω j.1) j.2 / scale (closed (request Q ε j.2))) ∧
    (trial S e Q ε δ ω w j).work = (job S e Q ε δ ω j).2 + (4*(w+1)+multCost w) := by
  let n := order Q ε
  let b := width Q ε
  let D := closed (request Q ε j.2)
  let u := index e Q ε j.2
  let y := S.draw (packet n b) (encode n b (matrix e Q ε j.2)).bits (ω j.1)
  have hb : n*digits D+1 ≤ b :=
    Nat.succ_le_succ (Nat.mul_le_mul_left _ (request_digits hQ ε j.2))
  have hz := Nat.succ_le_succ (Nat.mul_le_mul_left n hb)
  have hf := (Products.overall_fits u D).1.trans hz
  rw [Products.overall_eq] at hf
  have h1 : (1:ℕ).size ≤ n*b+1 := by
    rw [show (1:ℕ).size = 1 by decide]
    omega
  have hd : Rep w (n*b+1) (words w (scale D) 1) (scale D) :=
    ⟨(Nat.le_add_left _ (block A d Q ε)).trans hw,_,_,by decide,hf,h1,by simp,rfl⟩
  have ha := of_rat y.reply.width ((Nat.le_add_right _ (n*b+1)).trans hw)
  obtain ⟨hr,hc⟩ := ha.div hd (by exact_mod_cast scale_pos D) hw
  dsimp only [trial,job]
  rw [build_eq u D hb,divisor_read u D hz]
  exact ⟨hr,congrArg₂ Nat.add rfl (congrArg₂ Nat.add rfl hc)⟩

def atPoint (w : ℕ) (i : Schedule Q ε) : Calc :=
  let a := Vector.ofFn fun j : Trials Q ε δ => trial S e Q ε δ ω w (j,i)
  let r := middle fun j : Trials Q ε δ => a[j.val].out
  ⟨r.out,r.work + ∑ j : Trials Q ε δ, (a[j.val].work + 2)⟩

theorem point_spec {w : ℕ} (hQ : ∀ i j, 0 ≤ Q i j)
    (hw : trialBits Q ε A d + trialBits Q ε A d ≤ w) (i : Schedule Q ε) :
    Rep w (trialBits Q ε A d) (atPoint S e Q ε δ ω w i).out
      (answers (magnitudes S).oracle e Q ε δ ω i) ∧
    (atPoint S e Q ε δ ω w i).work ≤
      medianCost w (3 * rounds (Fintype.card (Schedule Q ε)) δ) +
      ∑ j : Trials Q ε δ, ((job S e Q ε δ ω (j,i)).2 + (4*(w+1)+multCost w) + 2) := by
  have h := trial_spec S e Q ε δ ω (show trialBits Q ε A d ≤ w by omega) hQ
  obtain ⟨ht,hc⟩ := middle_spec (fun j : Trials Q ε δ => (h (j,i)).1) hw
  simp only [atPoint,Vector.getElem_ofFn]
  refine ⟨ht,Nat.add_le_add hc (sum_le_sum fun j _ => ?_)⟩
  exact Nat.add_le_add_right (h (j,i)).2.le _

end CompoundTrace.RandomTape.Binary
