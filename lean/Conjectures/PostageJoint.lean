import Conjectures.PostageDuo
import Conjectures.PostageZero

namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

variable {W : Cols h T} {M : Moduli (Fin h)} {p D H : ℕ}

theorem three (hp : Pattern h s) (hm : 3 ≤ s.card) : Possible h s := by
  intro Q
  obtain ⟨W,he,hw⟩ := columns hp hm
  obtain ⟨D,H,hs⟩ := guard hw
  obtain ⟨p,hp',hd,hb,hv⟩ :=
    capacity Q h (h*D) H D (4*Fintype.card (Place s)) hs.1
  have hp₁ : 0 < p := Nat.zero_lt_of_lt hp'
  have hf : (Fintype.card (Fin h)).factorial ∣ D := hs.2.2.1
  let M := grid (Fin h) p D hp₁ hd hf
  let n := p-H
  have hn : 0 < n := Nat.sub_pos_of_lt hp'
  have hc : Cluster M p D := clustered hp₁ hd (fun i => (idx_lt _ i).le) (fun _ => rfl)
  have hz := grid_size (Fin h) hp₁ hd hf
  simp only [Fintype.card_fin] at hz
  have ht : n^h ≤ M.volume := (Nat.pow_le_pow_left (Nat.sub_le p H) _).trans hz.1
  let A := linear hs hc hn (Nat.sub_add_cancel hp'.le).le ht
  obtain ⟨c,hh⟩ := weight_eq he M
  refine ⟨_,_,A,?_,zeroes s n,zeroes_rep hp hh (fun v i => rfl),?_⟩
  · change Q*M.volume ≤ (Q+1)*(univ : Finset (Fin h → Fin n)).card
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ hz.2).trans hv
  have hle := zeroes_bound (s:=s) (n:=n)
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    _ ≤ 4 * (Fintype.card (Place s) * Fintype.card (Words s (Fin n))) :=
      by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hle
    _ ≤ n * Fintype.card (Words s (Fin n)) := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ hb
    _ ≤ 3 * Fintype.card (Words s (Fin n)) * n := by
      rw [mul_comm n, mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by decide)

/-- Near-perfect decoding and simultaneous difference savings for every
disjoint family of outside labels, with all parameters fixed in advance. -/
theorem joint (hd : Dirichlet) (hh : 0 < h) (T : Type) [Fintype T] [DecidableEq T]
    (Q R : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (A : Code h T X),
      A.Dense Q ∧ ∀ s : Finset (Finset T), Pattern h s → Shrink s A R := by
  classical
  let H := univ.filter (Pattern (T:=T) h)
  have he (s : Finset (Finset T)) (hs : s ∈ H) : Possible h s := by
    have hp := (mem_filter.mp hs).2
    rcases (hp.many.eq_or_lt) with e|e
    · exact two hd hh hp e.symm
    exact three hp e
  obtain ⟨X,fx,A,ha,hb⟩ := combine H he Q R
  exact ⟨X,fx,A,ha,fun s h => hb s (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

end
end Postage.Joint
