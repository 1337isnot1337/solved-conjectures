import Conjectures.FourierCircuitBasic

namespace FourierDim
open Finset
open scoped Classical
noncomputable section

namespace Circuits
open ABSS
variable {G : Type} [Fintype G] [DecidableEq G]

def coin (p : ℝ) (_ : G) (u : Bool) : ℝ := if u then p else 1-p

def draw (p : ℝ) : (G → Bool) → ℝ := law (coin p)

def sample (H : Finset G) (ω : G → Bool) := H.filter fun x => ω x = true

def hit (T : Finset G) (ω : G → Bool) := ∀ x ∈ T, ω x = true

variable {p : ℝ}

omit [Fintype G] [DecidableEq G] in
theorem coin_sum (p : ℝ) (x : G) : ∑ u, coin p x u = 1 := by simp [coin]

omit [DecidableEq G] in
theorem draw_nn (hp : 0 ≤ p) (hu : p ≤ 1) : ∀ ω : G → Bool, 0 ≤ draw p ω :=
  law_nonneg (fun _ u => by cases u <;> simp [coin,hp,hu])

theorem draw_sum (p : ℝ) : ∑ ω : G → Bool, draw p ω = 1 :=
  law_sum (coin_sum p)

theorem sample_mean (H : Finset G) (p : ℝ) :
    avg (draw p) (fun ω => ((sample H ω).card:ℝ)) = H.card*p := by
  have e (ω : G → Bool) : ((sample H ω).card:ℝ) =
      ∑ x ∈ H, if ω x = true then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have m (x : G) : avg (draw p) (fun ω : G → Bool => if ω x = true then (1:ℝ) else 0) = p := by
    rw [draw,law_at (coin_sum p) x (fun u => if u = true then 1 else 0)]
    simp [avg,coin]
  simp only [e,avg_sum (draw p) H (fun x ω => if ω x = true then 1 else 0),m,
    sum_const,nsmul_eq_mul]

theorem hit_prob (T : Finset G) (p : ℝ) : chance (draw p) (hit T) = p^T.card := by
  induction T using Finset.induction_on with
  | empty =>
    simp [chance_eq,avg,hit,draw_sum]
  | @insert x T out ih =>
    let E := fun ω : G → Bool => ω x = true
    have eq : hit (insert x T) = fun ω => E ω ∧ hit T ω := by
      ext ω
      simp [hit,E]
    have f : chance (draw p) E = p := by
      rw [draw,show E = fun ω => ω x = true from rfl,
        law_coord (coin_sum p) x (fun u => u = true)]
      simp [chance_eq,avg,coin]
    rw [eq,draw,law_independent (coin_sum p) {x} E (hit T)]
    · rw [← show draw p = law (coin (G:=G) p) from rfl,f,ih,card_insert_of_notMem out,
        pow_succ']
    · exact fun _ _ a => by simp [E,a x (mem_singleton_self _)]
    · intro u v a
      have same (z) (m : z ∈ T) : u z = v z := a z fun l => out (mem_singleton.mp l ▸ m)
      exact ⟨fun h z m => (same z m).symm.trans (h z m),fun h z m => (same z m).trans (h z m)⟩


end Circuits
end
end FourierDim
