import Conjectures.CompoundTraceOraclePackets

/-!
# Removing zero entries before sampling a permanent

Multiply all entries by a power of two and replace remaining zeros by one.
The aggregate contribution of permutations that used a zero is bounded by
1/32 after rescaling. A threshold at 1/2 handles the zero permanent.
-/

namespace CompoundTrace.RandomTape.JSV
open Finset IntegerQuery Encoding

abbrev Input (n : ℕ) := Fin n → Fin n → ℕ

def shift (n b : ℕ) := 5 + n*(n+b)
def factor (n b : ℕ) : ℕ := 2 ^ shift n b
def height (n b : ℕ) := shift n b + b

variable {n b : ℕ} {M : Input n}

def positive (b : ℕ) (M : Input n) (i j : Fin n) := max 1 (factor n b * M i j)

theorem factor_pos (n b : ℕ) : 0 < factor n b := by unfold factor; positivity

theorem positive_bounds (hm : ∀ i j, (M i j).size ≤ b) (i j : Fin n) :
    1 ≤ positive b M i j ∧ positive b M i j ≤ 2 ^ height n b := by
  unfold positive height
  rw [pow_add]
  exact ⟨le_max_left _ _,max_le (Nat.mul_pos (by positivity) (by positivity))
    (Nat.mul_le_mul_left _ (Nat.size_le.mp (hm i j)).le)⟩

private theorem read_size (bs : List Bool) : (readWord bs).size ≤ bs.length := by
  rw [Nat.size_le]
  induction bs with
  | nil => simp [readWord]
  | cons a bs ih =>
    rw [List.length_cons,pow_succ,readWord]
    split <;> omega

theorem decoded_size {bs : List Bool} (hb : dimensions bs = (n,b)) (i j : Fin n) :
    (decoded n bs i j).size ≤ b := by
  have h : (readHeader (readHeader bs).2).1 = b := congrArg Prod.snd hb
  unfold decoded decode
  dsimp only
  rw [h]
  exact (read_size _).trans (List.length_take_le _ _)

private theorem factor_large (n b : ℕ) :
    32 * Fintype.card (Equiv.Perm (Fin n)) * (2^b)^n ≤ factor n b := by
  have count : Fintype.card (Equiv.Perm (Fin n)) ≤ (2^n)^n := by
    have h := Fintype.card_le_of_injective (fun σ : Equiv.Perm (Fin n) => ⇑σ)
      (fun _ _ eq => Equiv.ext (congrFun eq))
    rw [Fintype.card_fun,Fintype.card_fin] at h
    exact h.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 count)).trans ?_
  rw [mul_assoc,← mul_pow,← pow_add,← pow_mul,mul_comm (n+b)]
  unfold factor shift
  rw [pow_add]
  exact le_rfl

private theorem term (hm : ∀ i j, (M i j).size ≤ b) (σ : Equiv.Perm (Fin n)) :
    let C := factor n b
    let p := ∏ j, M (σ j) j
    let r := ∏ j, positive b M (σ j) j
    C^n * p ≤ r ∧ C*r ≤ C*(C^n*p) + (C*2^b)^n := by
  dsimp only
  have eq : factor n b ^ n * ∏ j, M (σ j) j =
      ∏ j, factor n b * M (σ j) j := by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [eq]
  refine ⟨prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun _ _ => le_max_right _ _),?_⟩
  by_cases h : ∀ j, 0 < M (σ j) j
  · have p : ∀ j, positive b M (σ j) j = factor n b * M (σ j) j :=
      fun j => max_eq_right (Nat.mul_pos (factor_pos _ _) (h j))
    simp only [p]
    exact Nat.le_add_right _ _
  push Not at h
  obtain ⟨j,hj⟩ := h
  refine le_add_left ?_
  let N := fun i => positive b M (σ i) i
  have j0 : N j = 1 := by simp [N,positive,Nat.eq_zero_of_le_zero hj]
  calc
    factor n b * ∏ i, N i = ∏ i, if i = j then factor n b else N i := by
      rw [← mul_prod_erase univ N (mem_univ j),j0,one_mul,
        ← mul_prod_erase univ (fun i => if i = j then factor n b else N i) (mem_univ j),
        ite_eq_left rfl]
      congr 1
      exact prod_congr rfl fun i hi => (ite_eq_right (mem_erase.mp hi).1).symm
    _ ≤ ∏ _ : Fin n, factor n b * 2^b := by
      refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => ?_
      split
      · exact Nat.le_mul_of_pos_right _ (by positivity)
      simpa only [height,pow_add,factor] using (positive_bounds hm (σ i) i).2
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]

theorem permanent_bounds (hm : ∀ i j, (M i j).size ≤ b) :
    let C := factor n b
    let p := (Matrix.of M).permanent
    let r := (Matrix.of (positive b M)).permanent
    C^n*p ≤ r ∧ 32*r ≤ (32*p+1)*C^n := by
  let C := factor n b
  let p := (Matrix.of M).permanent
  let r := (Matrix.of (positive b M)).permanent
  constructor
  · simp only [Matrix.permanent,Matrix.of_apply,mul_sum]
    exact sum_le_sum fun σ _ => (term hm σ).1
  have summed : C*r ≤ C*(C^n*p) + Fintype.card (Equiv.Perm (Fin n)) * (C*2^b)^n := by
    have h := sum_le_sum (s:=univ) (fun σ _ => (term hm σ).2)
    simpa only [r,p,C,Matrix.permanent,Matrix.of_apply,sum_add_distrib,← mul_sum,sum_const,
      card_univ,smul_eq_mul] using h
  change 32*r ≤ (32*p+1)*C^n
  apply le_of_mul_le_mul_left _ (factor_pos n b)
  calc
    C * (32*r) = 32 * (C*r) := by ring
    _ ≤ 32 * _ := Nat.mul_le_mul_left 32 summed
    _ = C*(32*p*C^n) + (32*Fintype.card (Equiv.Perm (Fin n))*(2^b)^n)*C^n := by ring
    _ ≤ C*(32*p*C^n) + C*C^n :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (factor_large n b)) _
    _ = _ := by ring

def recover (n b : ℕ) (z : ℚ) :=
  let y := z / (factor n b : ℚ)^n
  if y < 1/2 then 0 else y

def Accurate (M : Input n) (z : ℚ) :=
  7/8 * ((Matrix.of M).permanent : ℚ) ≤ z ∧ z ≤ 9/8 * ((Matrix.of M).permanent : ℚ)

theorem recover_good (hm : ∀ i j, (M i j).size ≤ b) {z : ℚ}
    (hz : Accurate (positive b M) z) : Good M (recover n b z) := by
  let C := (factor n b : ℚ)^n
  let p := ((Matrix.of M).permanent : ℚ)
  let r := ((Matrix.of (positive b M)).permanent : ℚ)
  have hc : 0 < C := pow_pos (by exact_mod_cast factor_pos n b) _
  have lo : C*p ≤ r := by unfold C p r; exact_mod_cast (permanent_bounds hm).1
  have hi : 32*r ≤ (32*p+1)*C := by unfold C p r; exact_mod_cast (permanent_bounds hm).2
  change 7/8*r ≤ z ∧ z ≤ 9/8*r at hz
  have zl : 7/8*p ≤ z/C := (le_div_iff₀ hc).mpr (by linarith)
  have zh : z/C ≤ 9/8*(p+1/32) := (div_le_iff₀ hc).mpr (by linarith)
  change 3/4*p ≤ (if z/C < 1/2 then 0 else z/C) ∧
    (if z/C < 1/2 then 0 else z/C) ≤ 5/4*p
  rcases Nat.eq_zero_or_pos (Matrix.of M).permanent with e|e
  · have eq : p = 0 := by simp [p,e]
    rw [ite_eq_left (by linarith : z/C < 1/2),eq]
    norm_num
  have ge : 1 ≤ p := by unfold p; exact_mod_cast (show 1 ≤ _ from e)
  rw [ite_eq_right (by linarith : ¬z/C < 1/2)]
  constructor <;> linarith

end CompoundTrace.RandomTape.JSV
