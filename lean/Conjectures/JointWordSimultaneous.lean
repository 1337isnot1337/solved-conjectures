import Conjectures.JointWordVector

/-! One simultaneous update, with all the ranked outputs tested before
averaging the generators. Independent labels are used at every position
of every circuit in the reference model. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

namespace Circuits

variable {I A C : Type*} [Fintype I] [Fintype C]
    {c : Circuits I A} {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a) (b : {a // target a = true})
    {N : ℕ} (g : {a // target a = true} → Perm (Fin (N+1)))
    {B : ℕ} {ρ M : ℝ}

def jointCut (len : I → ℕ) (S : Finset I) (G : I → RankTest) :=
  pairMean fun u v => ∏ i ∈ S, atRank (G i) N (walk ht (change g b u v) i (len i))

def jointFresh (len : I → ℕ) (S : Finset I) (r : I → ℕ) (G : I → RankTest) :=
  ∏ i ∈ S, (oneCut^[r i] (atRank (G i) N)) (walk ht g i (len i))

private theorem pair_irrel {X : Type*} {p q : Fintype X} (F : X → X → ℝ) :
    @pairMean X p F = @pairMean X q F := by rw [Subsingleton.elim p q]

theorem Roots.joint_good (h : c.Roots len) [∀ i, NeZero (len i)]
    (S : Finset I) (hs : ∀ i ∈ S, s.base i = i)
    (G : I → RankTest) (hM : 1 ≤ M) (hp : 0 ≤ ρ) (hG : ∀ i, ‖G i‖ ≤ M)
    (hc : ∀ i, CutCover C (c.mask (n := len i) b i) true B ρ ρ (atRank (G i) N)
      (walk ht g i (len i))) (hx : ¬ exceptionalRow ht g C B ρ) :
    |jointCut ht b g len S G - jointFresh ht g len S (h.times b) G| ≤
      blockCost S (fun i => Fin (len i)) M * ρ := by
  let P (i : I) := walk ht g i (len i)
  choose d E hE hd hthin hstable using hc
  have ha : Allowed ht g len s (fun _ => 1) d B := fun j =>
    ⟨E _,hE _,hd _⟩
  obtain ⟨e,he,hdis,hsw⟩ := h.align_all ht b g s S hs
  let p := paint (fun j => d (s.base j))
  let a := lifted ht b g s
  let R (i : I) (x y : Fin (len i) → Fin (N+1)) :=
    atRank (G i) N (P i * switches (c.mask b i) true x y (len i))
  have hb (i : I) (x y) : |R i x y| ≤ M := by
    refine le_trans ?_ (hG i)
    unfold R atRank
    rw [← Real.norm_eq_abs]
    exact (G i).norm_coe_le_norm _
  have hdec : (fun u v : Fin (N+1) => Classical.propDecidable (u = v)) =
      (inferInstance : DecidableEq (Fin (N+1))) := Subsingleton.elim _ _
  have hc' (i : I) (_ : i ∈ S) : Thin (d i) ρ ∧ ColorStable (d i) (R i) ρ := by
    refine ⟨hthin i,?_⟩
    intro x y z t hz ht' hi
    have hu := hstable i x y z t hz ht' hi
    unfold cutChange at hu
    rw [sub_sub_sub_cancel_right,hdec] at hu
    exact hu
  have hm (i : I) (hi : i ∈ S) (x) : p x ∘ e i = d i ∘ (x ∘ e i) := by
    funext k
    simp [p,paint,he i hi]
  have hh := blocks_compare S e hdis R d p a hm hM hp (fun j _ => hb j) hc'
    (h.all_colors ht b g d ha hx (pow_nonneg (zero_le_one.trans hM) _))
  have h₁ : jointCut ht b g len S G =
      pairMean (fun u v => ∏ j ∈ S, R j (a u ∘ e j) (a v ∘ e j)) := by
    apply congrArg pairMean
    funext u v
    refine prod_congr rfl ?_
    intro i hi
    have hs' := hsw i hi u v
    rw [hdec] at hs'
    rw [hs']
  have h₂ (i : I) : pairMean (R i) =
      (oneCut^[(h.times b) i] (atRank (G i) N)) (P i) :=
    iterate_cut (c.mask (n := len i) b i) true (atRank (G i) N) (P i) le_rfl
  let Q (j : I) : Fintype (Fin (len j) → Fin (N+1)) :=
    let _ : DecidableEq (Fin (len j)) := fun u v => Classical.propDecidable (u = v)
    inferInstance
  have h₃ : jointFresh ht g len S (h.times b) G = ∏ j ∈ S, @pairMean _ (Q j) (R j) := by
    unfold jointFresh
    refine prod_congr rfl fun j _ => ?_
    exact (h₂ j).symm.trans (pair_irrel (R j))
  rw [h₁,h₃]
  exact hh

end Circuits

end
end FerayNonpower.Joint
