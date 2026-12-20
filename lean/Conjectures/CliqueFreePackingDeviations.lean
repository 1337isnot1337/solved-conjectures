import Conjectures.CliqueFreePackingSensitivity

/-!
# Sensitivity of the provisional mass and penalized score

The two independent families of flags are indexed by a disjoint sum.
A first endpoint reads just its other resource. A second endpoint
reads both. Their conflict and adjustment tests are the same.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {I A : Type} {q x : I → ℝ} {M : I → (A → Bool) → ℝ}
    {J : I → Finset A} {N : I → Finset I} {p θ L : ℝ}

private theorem pair_range (hp : 0 ≤ p) (ht : θ ≤ 1/2) (hq : ∀ i, 0 ≤ q i)
    (hq' : ∀ i, q i < 1) (hm : ∀ i z, 0 ≤ M i z ∧ M i z ≤ 2*L)
    (z : A → Bool) (ω : I → Bool) {i j : I} (hx : 0 ≤ x i) (hy : 0 ≤ x j)
    (hn : ∑ b ∈ N i, q b ≤ 1/2) (hn' : ∑ b ∈ N j, q b ≤ 1/2) :
    0 ≤ pairCoefficient N q x M θ p z ω i j ∧
    pairCoefficient N q x M θ p z ω i j ≤ 128*L^2*p*x i*x j := by
  have eq : pairCoefficient N q x M θ p z ω i j =
      massCoefficient N q x M θ p z ω i * massCoefficient N q x M θ 1 z ω j / (1-θ) := by
    unfold pairCoefficient massCoefficient
    simp only [div_eq_mul_inv,← inv_pow]
    ring
  rw [eq]
  obtain ⟨a,b⟩ := mass_range hp ht hq hq' hm z ω hx hn
  obtain ⟨c,d⟩ := mass_range zero_le_one ht hq hq' hm z ω hy hn'
  have hθ : 0 < 1-θ := by linarith
  refine ⟨div_nonneg (mul_nonneg a c) hθ.le, (div_le_iff₀ hθ).mpr ?_⟩
  refine (mul_le_mul b d c (a.trans b)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 128*L^2*p*x i*x j by positivity)]

private theorem keep {a b : ℝ} (h : 0 ≤ a ∧ a ≤ b) (S : Finset I) (ω : I → Bool) :
    0 ≤ a * clear S ω ∧ a * clear S ω ≤ b := by
  unfold clear
  split
  · simpa only [mul_one] using h
  rw [mul_zero]
  exact ⟨le_rfl,h.1.trans h.2⟩

variable [DecidableEq I]

def endpoint (J : I → Finset A) (N T : I → Finset I) (i : I) :=
  (J i).disjSum (N i ∪ T i)

private theorem read_endpoint {T : I → Finset I} {i : I}
    (reads : ∀ z z', (∀ a ∈ J i, z a = z' a) → M i z = M i z')
    {s t : A ⊕ I → Bool} (agree : ∀ a ∈ endpoint J N T i, s a = t a) :
    let z := fun a => s (.inl a)
    let z' := fun a => t (.inl a)
    let ω := fun b => s (.inr b)
    let ω' := fun b => t (.inr b)
    M i z = M i z' ∧ (quiet (N i) ω ↔ quiet (N i) ω') ∧
      ∀ S ⊆ T i, clear S ω = clear S ω' := by
  intro z z' ω ω'
  have fixed (S) (sub : S ⊆ N i ∪ T i) : quiet S ω ↔ quiet S ω' :=
    forall_congr' fun b => forall_congr' fun hb => by
      have h : ω b = ω' b := agree _ (inr_mem_disjSum.mpr (sub hb))
      rw [h]
  refine ⟨reads z z' (fun a ha => agree _ (inl_mem_disjSum.mpr ha)),
    fixed _ subset_union_left,?_⟩
  intro S hs
  unfold clear
  rw [fixed _ (hs.trans subset_union_right)]

variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V}
    {q x : Cell B k V → ℝ} {M : Cell B k V → (A → Bool) → ℝ}
    {J : Cell B k V → Finset A} {R : Finset (Cell B k V)}
    {T : Cell B k V → Finset (Cell B k V)} {τ μ Λ H K : ℝ}

def scoreFactor (L Λ H : ℝ) := 128*L^2*(Λ+1)+16*L*H+Λ/8*(8*L)

def scoreTest (G : SimpleGraph V) (D : B → Board k V)
    (T : Cell B k V → Finset (Cell B k V)) (q x : Cell B k V → ℝ)
    (M : Cell B k V → (A → Bool) → ℝ) (K θ p Λ : ℝ) (R : Finset (Cell B k V))
    (z : A → Bool) (ω : Cell B k V → Bool) :=
  let N := boardNeighbors G D
  pairTest G D T q x M θ p R z ω + entropyTest N T q x M K θ p R z ω +
    Λ/8*(0-massTest N T q x M θ p R z ω)

theorem provisional_oscillation (h : ProposalBounds G D x q θ τ) (ht : Other D q θ R T)
    (hm : ∀ i z, 0 ≤ M i z ∧ M i z ≤ 2*L) (hp : 0 ≤ p)
    (hK : 0 < K) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hH : 0 ≤ H)
    (hlog : log (K*(16*L*μ)) ≤ H) (hx : ∀ i, 0 ≤ x i) (cap : ∀ i ∈ R, x i ≤ μ)
    (light : ∀ i ∈ R, load (boardNeighbors G D) x i ≤ Λ)
    (reads : ∀ i ∈ support D i.1, ∀ z z', (∀ a ∈ J i, z a = z' a) → M i z = M i z') :
    let N := boardNeighbors G D
    let c := influence R N (endpoint J N T) (endpoint J N (both D)) x p
    Oscillation (fun a => 8*L*c a) (together (massTest N T q x M θ p R)) ∧
    Oscillation (fun a => scoreFactor L Λ H*c a) (together (scoreTest G D T q x M K θ p Λ R)) := by
  intro N c
  have active (i) (hi : i ∈ R) : i ∈ support D i.1 := (ht i hi).2.1 (ht i hi).1
  have hθ : θ ≤ 1/2 := by linarith only [h.small]
  have mass : Oscillation (fun a => 8*L*c a) (together (massTest N T q x M θ p R)) := by
    unfold together
    simp only [mass_test_eq,firstTotal]
    refine first_oscillation (F:=endpoint J N T) N (endpoint J N (both D)) hp (by positivity) hx ?_ ?_
    · intro i hi s
      exact keep (mass_range hp hθ h.q_nonneg h.q_lt hm _ _ (hx i)
        (light_proposals h (active i hi))) _ _
    intro i hi s t e
    obtain ⟨u,v,w⟩ := read_endpoint (reads i (active i hi)) e
    unfold massCoefficient conflictFactor
    rw [u,w _ (Subset.refl _)]
    unfold clear
    rw [v]
  refine ⟨mass,?_⟩
  have fee : Oscillation (fun a => 16*L*H*c a)
      (together (entropyTest N T q x M K θ p R)) := by
    unfold together
    simp only [entropy_test_eq,firstTotal]
    refine first_oscillation (F:=endpoint J N T) N (endpoint J N (both D)) hp (by positivity) hx ?_ ?_
    · intro i hi s
      exact keep (fee_range hK hp h.theta hθ hH hlog h.q_nonneg h.q_lt hm _ _
        (hx i) (cap i hi) (light_proposals h (active i hi))) _ _
    intro i hi s t e
    obtain ⟨u,v,w⟩ := read_endpoint (reads i (active i hi)) e
    unfold feeCoefficient
    rw [u,v,w _ (Subset.refl _)]
  have pair : Oscillation (fun a => 128*L^2*(Λ+1)*c a) (together (pairTest G D T q x M θ p R)) := by
    unfold together
    simp only [pair_test_eq,pairTotal]
    refine pair_oscillation (F:=endpoint J N T) (S:=endpoint J N (both D)) hp (by positivity) hΛ hx light ?_ ?_
    · intro i hi j hj s
      exact keep (keep (keep (pair_range hp hθ h.q_nonneg h.q_lt hm _ _ (hx i) (hx j)
        (light_proposals h (active i hi)) (light_proposals h (neighbor_mem hj))) _ _) _ _) _ _
    intro i hi j hj s t e
    obtain ⟨u,v,w⟩ := read_endpoint (N:=N) (T:=T) (s:=s) (t:=t)
      (reads i (active i hi)) (fun a ha => e a (mem_union_left _ ha))
    obtain ⟨u',v',w'⟩ := read_endpoint (N:=N) (T:=both D) (s:=s) (t:=t)
      (reads j (neighbor_mem hj)) (fun a ha => e a (mem_union_right _ ha))
    unfold pairCoefficient conflictFactor
    rw [u,u',w _ (Subset.refl _),w' _ subset_union_left,w' _ subset_union_right]
    unfold clear
    rw [v,v']
  exact penalized_oscillation (w:=0) (β:=Λ/8) (by positivity) mass fee pair

end
end CliqueFreePacking.Drift
