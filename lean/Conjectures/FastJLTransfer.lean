import Conjectures.FastJLGrid

/-!
Reduction to a family of finite random orthogonal circuits on a fixed grid.
All choices (including all circuit coefficients) precede the choice of data.
-/
namespace FastJL
open Real
noncomputable section

def Grid (B : ℕ) (C D : ℝ) : Prop :=
  ∀ p : ℕ, 0 < p → ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (Z : A → Rotation (Fin (B^p))),
    Proxy Z (C/(↑(B^p : ℕ))) ∧ ∀ a, (Z a).cost ≤ D*↑(B^p : ℕ)*log (2*↑(B^p : ℕ))

def SmallFailure (K : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ L ε : ℝ, 1 ≤ L → 0 < ε → ε ≤ 1 →
    ∃ (k : ℕ) (F : Draw d k), 0 < k ∧ (k:ℝ) ≤ K * min (d:ℝ) (L/ε^2) ∧
      F.cost (K*d*log (2*k)) ∧ F.pointwise ε (2 * exp (-(5*L)))

theorem transfer {B : ℕ} {C D : ℝ} (hb : 1 < B) (hC : 0 < C) (hD : 0 ≤ D)
    (grid : Grid B C D) : ∃ K : ℝ, 1 ≤ K ∧ SmallFailure K := by
  let K : ℝ := B*(160*C+2)+(2*D+4)
  have hK : 1 ≤ K := by unfold K; nlinarith [show 0 ≤ (B:ℝ)*(160*C+2) by positivity]
  have hK₁ : B*(160*C+2) ≤ K := by unfold K; linarith
  have hK₂ : 2*D+4 ≤ K := by unfold K; linarith [show 0 ≤ (B:ℝ)*(160*C+2) by positivity]
  refine ⟨K,hK,?_⟩
  intro d hd L ε hL he he₁
  have hL₀ : 0 < L := by linarith
  obtain ⟨p,hp,h₁,h₂⟩ := grid_target hb hC hL he he₁
  have hb₀ : 0 < B := by omega
  have hk : 0 < B^p := by positivity
  have hm := cap_dimension (d:=d) h₂ hK hK₁ (by positivity)
  rcases le_total d (B^p) with hd'|hd'
  · rw [min_eq_left hd'] at hm
    have h₃ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have hl : 0 ≤ log (2*d) := log_nonneg (by linarith)
    have hpK : 0 < K := by linarith
    exact ⟨d,Draw.ident d,hd,hm,Draw.identity _ he.le (by positivity) (by positivity)⟩
  rw [min_eq_right hd'] at hm
  obtain ⟨A,f,hA,Z,hZ,hc⟩ := grid p hp
  obtain ⟨F,hF,hf⟩ := Draw.fromProxy hZ (by positivity) he he₁ hk hd' hD hc
  refine ⟨B^p,F,hk,hm,fun a => (hF a).mono ?_,fun x => (hf x).trans ?_⟩
  · have h₃ : 1 ≤ (↑(B^p : ℕ):ℝ) := by exact_mod_cast hk
    have hl : 0 ≤ log (2*↑(B^p : ℕ)) := log_nonneg (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₂ (by positivity)) hl
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg h₁)) (by norm_num)

def Embeddings (K : ℝ) : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ (k : ℕ) (F : Draw d k), 1 ≤ k ∧ (k:ℝ) ≤ K * min (d:ℝ) (log n / ε^2) ∧
      F.cost (K*d*log (2*k)) ∧
      ∀ x : Fin n → V (Fin d), 5/6 ≤ avg (fun a => hit (∀ i j,
        let z := x i - x j
        let y := F.map a (x i) - F.map a (x j)
        Preserves ε z y ∧ (1-ε)*len z ≤ len y ∧ len y ≤ (1+ε)*len z))

theorem close_pairs {K : ℝ} (hK : 1 ≤ K) (h : SmallFailure K) : Embeddings (2*K) := by
  intro n d hn hd ε he he₁
  have hn₁ : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hL : 1 ≤ 2*log n := by linarith [log_half hn₁]
  obtain ⟨k,F,hk,h₁,h₂,h₃⟩ := h d hd (2*log n) ε hL he he₁.le
  refine ⟨k,F,hk,h₁.trans ?_,fun a => (h₂ a).mono ?_,fun x => Draw.pairs h₃ he he₁ x ?_⟩
  · rw [mul_comm (2:ℝ) K,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact le_min ((min_le_left _ _).trans (by linarith [Nat.cast_nonneg (α:=ℝ) d]))
      ((min_le_right _ _).trans_eq (by ring))
  · have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (log_nonneg (by linarith))
  apply exp_slack hL
  rw [two_mul,exp_add,exp_log hn₀,sq]

end
end FastJL
