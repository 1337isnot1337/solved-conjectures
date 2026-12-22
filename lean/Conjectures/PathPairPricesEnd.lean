import Conjectures.PathPairPriceBound

namespace PathPair.Price
open Finset Real PCF
open scoped Classical
noncomputable section

variable {V P X Y I : Type} [Fintype V] [Fintype P] [Fintype X] [Fintype Y]
    [Fintype I] [DecidableEq I] {r M B : ℕ} [NeZero r] {S : Finset P} {a b : P → V}
    {L : V → Fin r → X} {K : V → Fin r → Y} {R : X → Y → Finset I} {C : I → ℕ}
    {t κ ρ δ : ℝ}

/-- Integral assignment with spare capacity. The choice of lists is
independent of the matching. No rounding of a fractional solution is needed. -/
theorem select (ht : 0 < t) (hk : 0 < κ) (hd : 0 < δ) (he : ρ * exp t ≤ 1 - κ)
    (limits : ∀ i, B ≤ C i ∧ C i ≤ M) (h : Good R C M t δ L K)
    (ha : Set.InjOn a ↑S) (hb : Set.InjOn b ↑S)
    (uniform : ∀ i, S.card * prob (fun p : X × Y => i ∈ R p.1 p.2) ≤ ρ * C i) :
    ∃ T ⊆ S, ∃ u v : P → Fin r,
      (S.card:ℝ) - T.card ≤
        6*δ*Fintype.card V + 2*(∑ i, (C i:ℝ))*exp (-(t*κ)*B) ∧
      ∀ i, (T.filter fun p => i ∈ R (L (a p) (u p)) (K (b p) (v p))).card ≤ C i := by
  classical
  let J (p : P) (ij : Fin r × Fin r) := R (L (a p) ij.1) (K (b p) ij.2)
  obtain ⟨f,hf⟩ := stable_exists ht C J S
  obtain ⟨l,hl⟩ := lookup J S f
  refine ⟨active S f,filter_subset _ _,fun p => (l p).1,fun p => (l p).2,?_,
    fun i => (hl i).le.trans (hf.capacity ht i)⟩
  let z (i : I) : Fin (M+1) :=
    ⟨load J S f i,Nat.lt_succ_of_le ((hf.capacity ht i).trans (limits i).2)⟩
  let H (p : X × Y) := test R t C z p.1 p.2
  have hp : 0 ≤ avg H := sum_nonneg fun p _ =>
    mul_nonneg (uni_nonneg _) (le_min zero_le_one
      (sum_nonneg fun _ _ => (toll_pos _ _ _).le))
  have e := expected_cost (Nat.cast_nonneg _) uniform (prices t C z)
    (fun _ => (toll_pos _ _ _).le)
  change S.card * avg H ≤ ∑ i, ρ * C i * toll t (C i) (load J S f i) at e
  obtain ⟨U,W,hu,hw,bound⟩ := h z
  have h₁ : ∑ p ∈ S, gain t C J S f p ≤
      S.card * (avg H + 3*δ) + U.card + W.card := by
    refine exception_sum ha hb (by positivity) _ (fun _ => hf.le_one) ?_
    intro p hs h₁ h₂
    refine le_trans (le_of_eq (avg_const (S := Fin r × Fin r) _).symm) ?_
    exact (avg_mono (fun ij => hf.clipped hs ij)).trans (bound (a p) h₁ (b p) h₂)
  have h₂ : (S.card:ℝ) ≤ Fintype.card V := by
    exact_mod_cast (card_le_card_of_injOn a (t := univ) (fun _ _ => mem_univ _) ha).trans_eq card_univ
  apply skip_bound ht hk he (fun i => (limits i).1)
  linarith only [e,hu,hw,h₁,mul_le_mul_of_nonneg_left h₂ hd.le]

end
end PathPair.Price
