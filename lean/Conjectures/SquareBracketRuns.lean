import Conjectures.SquareBracketExtend
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Counting runs of equal ranks. The 2-adic order reads an arbitrary address from a bounded interval. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

def runs : Bool → List Bool → ℕ
  | _, [] => 0
  | c, d :: L => (if !c && d then 1 else 0) + runs d L

def Ready (L : List Bool) (n : ℕ) : Prop :=
  ∀ W : List Bool, runs false (L ++ W) = n + runs false W

lemma runs_flat {L : List Bool} (h : ∀ x ∈ L, x = true) (W : List Bool) :
    runs true (L ++ W) = runs true W := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [h _ List.mem_cons_self]
    simpa only [List.cons_append,runs,Bool.not_true,Bool.false_and,Bool.false_eq_true,
      ite_false,zero_add] using ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma runs_flat' {L : List Bool} (h : ∀ x ∈ L, x = false) (W : List Bool) :
    runs false (L ++ W) = runs false W := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [h _ List.mem_cons_self]
    simpa [runs] using ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma pair_ready {L R : List Bool} (hl : L ≠ []) (hr : R ≠ [])
    (le : ∀ x ∈ L, x = true) (re : ∀ x ∈ R, x = false) :
    Ready (L ++ R) 1 := by
  intro W
  cases L with
  | nil => contradiction
  | cons a t =>
    cases R with
    | nil => contradiction
    | cons b u =>
      have h₁ := runs_flat (L := t) (fun x hx => le _ (List.mem_cons_of_mem _ hx))
      have h₂ := runs_flat' (L := u) (fun x hx => re _ (List.mem_cons_of_mem _ hx))
      rw [le _ List.mem_cons_self,re _ List.mem_cons_self,List.append_assoc,List.cons_append,runs,h₁]
      simp [runs,h₂]

lemma Ready.plus {l r : List Bool} {n m : ℕ} (h : Ready l n) (h' : Ready r m) :
    Ready (l ++ r) (n+m) := fun W => by rw [List.append_assoc,h,h',add_assoc]

def addr (n : ℕ) : ℕ := n.factorization 2

lemma addr_eq (l j : ℕ) : addr (2^l * (2*j+1)) = l := by
  have h : ¬2 ∣ (2*j+1) := by omega
  unfold addr
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h,add_zero,Nat.Prime.factorization_pow Nat.prime_two]
  simp

lemma address (l n : ℕ) : ∃ j ≤ 2^l * 3, addr (1+j+n) = l := by
  let q := n/(2^l*2)
  have hh : n < q*(2^l*2)+2^l*2 := by
    have h := Nat.mod_add_div n (2^l*2)
    have h' := Nat.mod_lt n (show 0 < 2^l*2 by positivity)
    rw [mul_comm q]
    unfold q
    omega
  have hu : q*(2^l*2) ≤ n := Nat.div_mul_le_self _ _
  have he : 2^l*(2*(q+1)+1) = q*(2^l*2)+2^l*3 := by ring
  refine ⟨2^l*(2*(q+1)+1)-n-1,by omega,?_⟩
  rw [show 1+(2^l*(2*(q+1)+1)-n-1)+n = 2^l*(2*(q+1)+1) by omega]
  exact addr_eq _ _

lemma picked [OrderBot K] {S : Set K} {l : ℕ} {L : List K} (h : Target S l L) :
    L[l]?.getD ⊥ ∈ S := by
  obtain ⟨u,v,z,rfl,rfl,hz⟩ := h
  simpa using hz

end
end SquareBracket
