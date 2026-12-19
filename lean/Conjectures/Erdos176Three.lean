import Conjectures.Erdos176Gap

/-!
The second difference of the quadratic observations. Multiplying by
the smaller positive position again keeps the entire calculation
integral modulo one, even when the three positions are unevenly spaced.
-/
namespace E176.Grid
open Finset
noncomputable section

variable {B D : ℕ} (g : Grid B D)

theorem quadratic (hb : 10 ≤ B) {a : ℤ} {d p q : ℕ} (hpos : 0 < p)
    (hpB : p ≤ B) (hqB : q ≤ B)
    (hp : g.mark (pt a d p) = g.mark a)
    (hq : g.mark (pt a d q) = g.mark a)
    (j : Fin D) (E : ℕ) (hj : j.val ≤ E)
    (hs : (B:ℝ)^6 * ((B:ℝ)^(E+j.val) * g.energy a d p) < B) :
    (p:ℝ)^2 * g.F a d j.val E q - (p:ℝ)*q * g.F a d j.val E p =
      (q:ℝ)*(q-p)*((B:ℝ)^(E+j.val)*g.energy a d p) := by
  unfold F square energy
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  have ht := g.both_small hb hpos hpB hqB hp hq j (Nat.add_le_add_right hj j.val) hs r
  have hi := identity (g.lift a j.val r)
    (g.lift (pt a d p) j.val r)
    (g.lift (pt a d q) j.val r) _ _ _ _ _
    (g.proportional hb hpB hqB hp hq r) (g.lifted hb hp j r ht.1) (g.lifted hb hq j r ht.2)
  have he : (B:ℝ)^(E+j.val) = (B:ℝ)^(E-j.val) * ((B:ℝ)^j.val)^2 := by
    rw [← pow_mul, ← pow_add, show E-j.val+j.val*2 = E+j.val by omega]
  rw [he]
  linear_combination (B:ℝ)^(E-j.val) * hi

theorem near (hb : 10 ≤ B) {a : ℤ} {d t : ℕ}
    (hp : g.mark (pt a d t) = g.mark a)
    (j : Fin D) (e : Scale D) (hj : j.val ≤ level e) (k : ℕ) (hk : k ≤ B^2) :
    ∃ x : ℝ, Rel ((k:ℝ)*g.F a d j.val (level e) t) x ∧
      |x| < 1/4 ∧ (B:ℝ)^6 * |x| < 1/4 := by
  obtain ⟨x,hx,hh⟩ := g.close_square hp j e hj
  exact ⟨_, hx.nmul k, less hb hh (Nat.cast_nonneg k) (by exact_mod_cast hk)⟩

theorem distinct (hb : 10 ≤ B) (hd : 0 < D) (hdb : D ≤ B) {a : ℤ} {d p q : ℕ}
    (hpos : 0 < p) (hpq : p < q) (hqB : q ≤ B)
    (hp : g.mark (pt a d p) = g.mark a)
    (hq : g.mark (pt a d q) = g.mark a)
    (hdp : g.A ≤ d) (hstep : 2*(B*d) < g.A * (Q B D)^D) : False := by
  have hpB := hpq.le.trans hqB
  have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right d hpB)) hstep
  obtain ⟨s,hs,hl,hu⟩ := g.energy_at hb hd hdb hp (hdp.trans (Nat.le_mul_of_pos_left _ hpos)) h
  obtain ⟨j,e,hj,he⟩ := pair hd hs
  subst s
  obtain ⟨x,hx,hx1,hx2⟩ := g.near hb hq j e hj (p^2) (Nat.pow_le_pow_left hpB 2)
  obtain ⟨y,hy,hy1,hy2⟩ := g.near hb hp j e hj (p*q) (by rw [sq]; exact Nat.mul_le_mul hpB hqB)
  have hrel := hx.sub hy
  rw [Nat.cast_pow, Nat.cast_mul, g.quadratic hb hpos hpB hqB hp hq j _ hj hu] at hrel
  obtain ⟨hlo,hhi⟩ := detect hb hpos hpq hqB hl hu
  have hsmall := abs_sub x y
  have heq := hrel.eq (lt_of_le_of_lt (abs_sub _ _) (by linarith))
  rw [heq, mul_sub] at hlo
  have hnon : 0 ≤ (B:ℝ)^6 := by positivity
  linarith [mul_le_mul_of_nonneg_left (le_abs_self x) hnon,
    mul_le_mul_of_nonneg_left (neg_le_abs y) hnon]

theorem sparse_word
    (a : ℤ) (d : ℕ) (hdp : g.A ≤ d) (hstep : 2*(B*d) < g.A * (Q B D)^D) :
    Sparse (fun i : Fin B => g.mark (pt a d i.val)) := by
  intro i j k hij hjk hj hk
  change i.val < j.val at hij
  change j.val < k.val at hjk
  apply g.distinct g.hb (by have := g.hd; omega) g.hdb (a:=pt a d i.val) (d:=d) (p:=j.val-i.val) (q:=k.val-i.val)
    (by omega) (by omega) (by omega) _ _ hdp hstep
  · rw [rebase a d _ _ hij.le]
    exact hj
  rw [rebase a d _ _ (hij.trans hjk).le]
  exact hk

end
end E176.Grid
