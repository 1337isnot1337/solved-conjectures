import HookProduct
import HookLimits

/-!
# Unimodality of the unshifted tableau counts and the finite sign test

Derive the degree, padding and normalized product identity from the
diagram. No product, symmetry, degree or magnitude hypothesis is needed.
-/

noncomputable section
namespace HookAudit.Formula
open Polynomial Sporadic Rows Cells

variable {a : Shape}

def degreeOf (a : Shape) := (numbers a.sum).sum - (hooks a).sum

private theorem total (l : List ℕ) (pos : ∀ i ∈ l, 0 < i) :
    blocks l ≠ 0 ∧ (blocks l).natDegree = l.sum := by
  induction l with
  | nil => simp [blocks]
  | cons i l ih =>
    obtain ⟨nz,e⟩ := ih fun j hj => pos j (List.mem_cons_of_mem _ hj)
    have hi := pos i List.mem_cons_self
    have h : (z i).natDegree = i := by
      rw [z,q, natDegree_sub_eq_right_of_natDegree_lt, natDegree_X_pow]
      simpa only [natDegree_one,natDegree_X_pow] using hi
    rw [blocks]
    refine ⟨mul_ne_zero nz (z_ne hi),?_⟩
    rw [natDegree_mul nz (z_ne hi),e,h,List.sum_cons,add_comm]

theorem degree_exact (h : Antitone (width a)) :
    (numbers a.sum).sum = degreeOf a + (hooks a).sum ∧
    (g a.sum a 0).natDegree = degreeOf a + shift a ∧
    degreeOf a + shift a ≤ limit a := by
  obtain ⟨nzH,vH⟩ := total _ (hooks_pos a)
  obtain ⟨nzN,vN⟩ := total _ (numbers_pos a.sum)
  have nzQ : q^(shift a) ≠ 0 := pow_ne_zero _ X_ne_zero
  have nzG : g a.sum a 0 ≠ 0 := by
    intro e
    have h' := product_formula h
    rw [e,mul_zero] at h'
    exact mul_ne_zero nzQ nzN h'.symm
  have deg := congrArg Polynomial.natDegree (product_formula h)
  rw [natDegree_mul nzH nzG, vH, natDegree_mul nzQ nzN,vN,q,natDegree_X_pow] at deg
  have small : shift a ≤ (g a.sum a 0).natDegree := by
    by_contra! bad
    have c := (normalized h).1 _ bad
    rw [← generating,coeff_natDegree,leadingCoeff_eq_zero] at c
    contradiction
  have large : (g a.sum a 0).natDegree ≤ limit a := by
    rw [natDegree_le_iff_coeff_eq_zero,generating]
    exact beyond a
  unfold degreeOf
  omega

private theorem padding (h : Antitone (width a)) :
    Unimodal (limit a) (coefficients a) ↔ Unimodal (degreeOf a) (shifted a (shift a)) := by
  obtain ⟨_,size,bound⟩ := degree_exact h
  constructor
  · intro good
    by_contra bad
    exact full bound bad good
  rintro ⟨t,ht,up,down⟩
  have pos (i : ℕ) : 0 ≤ coefficients a i := Int.natCast_nonneg _
  refine ⟨t + shift a,by omega,?_,?_⟩
  · intro k hk le
    by_cases first : k ≤ shift a
    · rw [(normalized h).1 _ (show k-1 < shift a by omega)]
      exact pos k
    have e := up (k-shift a) (by omega) (by omega)
    unfold shifted at e
    rwa [show k-shift a-1+shift a = k-1 by omega,
      Nat.sub_add_cancel (by omega : shift a ≤ k)] at e
  · intro k gt _
    by_cases last : k ≤ degreeOf a + shift a
    · have e := down (k-shift a) (by omega) (by omega)
      unfold shifted at e
      rwa [show k-shift a-1+shift a = k-1 by omega,
        Nat.sub_add_cancel (by omega : shift a ≤ k)] at e
    have z : coefficients a k = 0 := by
      rw [← generating]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [z]
    exact pos _

/-- A decision procedure in the four finite ranges. The right side
only uses the list of row lengths, with one factor per cell and one
per integer from 1 to n. -/
theorem check (p : a.Pairwise (· ≥ ·)) {e : ℕ} (kind : Limits.Range a e) :
    Unimodal (limit a) (distribution (diagram a)) ↔
    dips (2^e) (degreeOf a) (Limits.schedule (numbers a.sum) (hooks a) (degreeOf a / 2)) = [] := by
  have h := decreasing p
  rw [original p,padding h]
  exact Limits.audit p kind _ _ _ _ (normalized h).2 (numbers_pos a.sum)
    (hooks_pos a) (by simp [hooks_length,numbers]) (degree_exact h).1

theorem example_two_rows :
    ¬Unimodal (limit [4,4]) (distribution (diagram [4,4])) := by
  rw [check (a := [4,4]) (by decide) (Limits.Range.small (by decide))]
  decide +kernel

theorem example_good :
    Unimodal (limit [4,2,1]) (distribution (diagram [4,2,1])) := by
  rw [check (a := [4,2,1]) (by decide) (Limits.Range.small (by decide))]
  decide +kernel


theorem shorten (L : ℕ) (t : Shape) (p : (L :: t).Pairwise (· ≥ ·))
    (size : t.sum = t.length) (pos : ∀ h ∈ numer L t, 0 < h) :
    factors (hooks t) (shifted (L :: t) (shift (L :: t))) = factors (numer L t) start ∧
    (numer L t).sum = degreeOf (L :: t) + (hooks t).sum := by
  let a := L :: t
  have h := decreasing p
  obtain ⟨H,dH⟩ := total _ (hooks_pos a)
  obtain ⟨N,dN⟩ := total _ (numbers_pos a.sum)
  obtain ⟨ht,dt⟩ := total _ (hooks_pos t)
  obtain ⟨nh,dn⟩ := total _ pos
  have iden := first_row L t p size
  have eq : blocks (hooks t) * g a.sum a 0 = q^(shift a) * blocks (numer L t) := by
    apply mul_left_cancel₀ H
    calc
      _ = blocks (hooks t) * (blocks (hooks a) * g a.sum a 0) := by ring
      _ = q^(shift a) * (blocks (numbers a.sum) * blocks (hooks t)) := by
        rw [product_formula h]
        ring
      _ = _ := by rw [← iden]; ring
  have E := congrArg (fun r : R => (r.coeff : Seq)) eq
  rw [liftFactors,generating,q] at E
  have before : ∀ i < shift a, factors (hooks t) (coefficients a) i = 0 := by
    intro i hi
    rw [E,coeff_X_pow_mul',ite_eq_right (by omega)]
  constructor
  · unfold shifted
    rw [(slice _ _ _ (hooks_pos t) before).2,E]
    have init : (1 : R).coeff = start := by
      funext i
      simp [coeff_one,start]
    rw [← init,← liftFactors,mul_one]
    exact funext fun i => coeff_X_pow_mul _ _ _
  have deg := congrArg Polynomial.natDegree iden
  rw [natDegree_mul H nh,natDegree_mul N ht,dH,dn,dN,dt] at deg
  have hd := (degree_exact h).1
  try dsimp only [a] at deg
  omega

theorem pass {t : Shape} {L D : ℕ} {N H : List ℕ}
    (p : (L :: t).Pairwise (· ≥ ·)) (size : t.sum = t.length)
    (num : numer L t = N) (den : (hooks t).Perm H)
    (pos : ∀ h ∈ N, 0 < h) (degree : N.sum = D + H.sum)
    (valid : ∀ f, factors H f = factors N start → Families.Polynomial f → Unimodal D f) :
    Unimodal (limit (L :: t)) (distribution (diagram (L :: t))) := by
  obtain ⟨eq,deg⟩ := shorten L t p size (by rw [num]; exact pos)
  rw [num,factors_perm den] at eq
  rw [num,den.sum_eq,degree] at deg
  rw [original p,padding (decreasing p),← Nat.add_right_cancel deg]
  exact valid _ eq ⟨limit (L::t),fun i h => beyond (L::t) _ (by omega : limit (L::t) < i+shift (L::t))⟩

end HookAudit.Formula
