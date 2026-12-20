import Conjectures.CliqueFreePackingLocalStep

/-!
# Conditional packing theorem at the prescribed order

There are two inputs. LocalAdjustments asks for operations on the
positive cells with bounded support and local cost. ScalarBounds
contains only inequalities of real numbers and natural numbers.
The packing conclusion involves neither intermediate boards nor
a bound on the number of parts.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling Iteration Filter
open scoped Classical
noncomputable section

def NoClique {V : Type} (G : SimpleGraph V) (r : ℕ) :=
  ∀ S : Finset V, S.card = r → ¬(↑S : Set V).Pairwise (fun i j => G.Adj i j)

def radius (Λ : ℝ) := ⌈4*log (8*Λ)⌉₊ + 10

def upper (A Λ : ℝ) := exp (A*(log (8*Λ))^2)

def supportCap (Λ : ℝ) := (⌈exp (40*(log (8*Λ))^2)⌉₊ : ℝ)

def orderAt (g d : ℝ) := ⌈1000*exp (2*(g+1))*d/log d⌉₊

def LocalAdjustments (r : ℕ) (A g Λ : ℝ) :=
  ∀ {B V : Type} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V]
    {k : ℕ} (G : SimpleGraph V) (D : B → Board k V) (x : Cell B k V → ℝ),
    NoClique G r → CoverMatching G D →
    (∀ v, ∃! t, v ∈ (D t).part) →
    (∀ i, 0 ≤ x i ∧ x i ≤ 1 ∧ (i ∈ support D i.1 ↔ 0 < x i)) →
    (∀ i ∈ support D i.1, load (boardNeighbors G D) x i ≤ Λ) →
    ∃ (I : Type) (fi : Fintype I),
      letI := fi
      ∃ (d : Adjustment (Cell B k V) I)
        (J : Cell B k V → Finset I) (center : I → B),
        Operations G D x d J Λ g (Λ^4) (upper A Λ) (supportCap Λ) ∧
        Located G D center (radius Λ) J

def ScalarBounds (A g d : ℝ) :=
  let Λ := log d
  let θ := d ^ (-(1/40) : ℝ)
  let E := θ ^ (3/2 : ℝ)
  let μ := 1/d^(3/4:ℝ)
  let k := orderAt g d
  1/(k:ℝ) ≤ μ ∧ μ ≤ 1 ∧
  ∀ p : ℝ, 1/Λ^4 < p → p ≤ 1 →
    ∃ H r u α m n β, NumericalStep k (radius Λ) ⌈1+d^3⌉₊ θ p Λ μ
      (upper A Λ) (Λ^4) (supportCap Λ) H r u α E m n β

variable {A g d : ℝ} {r : ℕ}

def Packing (r : ℕ) (C d : ℝ) :=
  let k := ⌈C*d/log d⌉₊
  ∀ {B V : Type} [Fintype B] [Fintype V] (G : SimpleGraph V) (parts : B → Finset V),
    NoClique G r → (∀ v, ∃! b, v ∈ parts b) → (∀ b, (parts b).card = k) →
    Degree G d →
    (∀ b t, b ≠ t → ∀ u ∈ parts t, ∀ v ∈ parts b, ∀ w ∈ parts b,
      G.Adj v u → G.Adj w u → v = w) →
    ∃ P : Fin k → Set V, (∀ v, ∃! i, v ∈ P i) ∧
      (∀ i b, ∃! v, v ∈ P i ∧ v ∈ parts b) ∧
      (∀ i, (P i).Pairwise fun v u => ¬ G.Adj v u)

private theorem extensions {B V : Type} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V]
    (G : SimpleGraph V) (parts : B → Finset V) (free : NoClique G r)
    (unique : ∀ v, ∃! b, v ∈ parts b) (deg : Degree G d)
    (matching : ∀ b t, b ≠ t → ∀ u ∈ parts t, ∀ v ∈ parts b, ∀ w ∈ parts b,
      G.Adj v u → G.Adj w u → v = w)
    (hd : 0 < d) (hk : (orderAt g d:ℝ) ≤ d^2)
    (adjust : LocalAdjustments r A g (log d)) (scalar : ScalarBounds A g d)
    {T : ℕ} (stop : FirstStop (log d) (d ^ (-(1/40) : ℝ)) T)
    (params : Parameters (2*(g+1)) (log d) (d ^ (-(1/40) : ℝ))
      ((d ^ (-(1/40) : ℝ)) ^ (3/2:ℝ)) T) :
    Extends G parts (orderAt g d) (d ^ (-(1/40) : ℝ)) (log d) (1/d^(3/4:ℝ)) g
      ((d ^ (-(1/40) : ℝ)) ^ (3/2:ℝ)) T := by
  intro n hn D x s
  have hp : ∀ v, ∃! b, v ∈ (D b).part := by simpa only [s.parts_eq] using unique
  have hm : CoverMatching G D := by simpa only [CoverMatching,s.parts_eq] using matching
  have cap (t) : (closed G D t).card ≤ ⌈1+d^3⌉₊ := by
    refine (Nat.cast_le (α:=ℝ)).mp ((closed_card hp deg t).trans (le_trans ?_ (Nat.le_ceil _)))
    rw [pow_succ]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hk hd.le) _
  have hx (i) : 0 ≤ x i ∧ x i ≤ 1 ∧ (i ∈ support D i.1 ↔ 0 < x i) :=
    ⟨(s.cells i).1,(s.weight_cap (by positivity) i).trans scalar.2.1,(s.cells i).2.1⟩
  obtain ⟨I,fi,op,J,c,o,hc⟩ := adjust G D x free hm hp hx s.exposure
  let _ := fi
  obtain ⟨H,r',u,α,m,n',β,num⟩ := scalar.2.2 _ (stop.2 n hn) (params.survival_le n)
  exact local_step s (params.restrict hn.le) hm o hc cap num

theorem conditional_packing (hg : 1 ≤ g)
    (adjust : ∀ᶠ Λ : ℝ in atTop, LocalAdjustments r A g Λ)
    (scalar : ∀ᶠ d : ℝ in atTop, ScalarBounds A g d) :
    ∀ᶠ d : ℝ in atTop, Packing r (1000*exp (2*(g+1))) d := by
  have ha : 0 ≤ 2*(g+1) := by linarith
  have hC : 0 < 1000*exp (2*(g+1)) := by positivity
  filter_upwards [reduction _ ha,order_size hC,tendsto_log_atTop.eventually adjust,scalar,
    eventually_gt_atTop (0:ℝ)] with d red size adj arith hd
  obtain ⟨T,stop,params,hk,scale,finish⟩ := red
  unfold Packing
  intro k B V _ _ G parts free unique cards deg matching
  have hΛ : d/(k:ℝ) ≤ log d := by
    rw [div_le_iff₀ (by exact_mod_cast hk),mul_comm]
    refine le_trans ?_ scale
    exact le_mul_of_one_le_left hd.le (by linarith only [one_le_exp_iff.mpr ha])
  refine finish G parts unique deg matching ?_
  exact exists_finished unique deg hk cards scale params.small arith.1 hΛ hd.le
    (by rw [mul_one_div,div_self (by positivity)])
    (extensions G parts free unique deg matching hd size.2.1 adj arith stop params)

end
end CliqueFreePacking.Drift
