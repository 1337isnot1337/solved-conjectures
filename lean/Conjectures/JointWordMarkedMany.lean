import Conjectures.JointWordMarkedCover

/-! Joint comparison for a product of marked samples. All circuits
use the same alphabet. The exceptional event is uniform over all
permissible choices of the individual colorings. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

namespace Circuits

variable {I A J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {c : Circuits I A} {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a) (b : {a // target a = true})
    {N : ℕ} (g : {a // target a = true} → Perm (Fin (N+1)))
    {q m : ℕ} [NeZero m] {ρ M : ℝ}

def markedCut (len : I → ℕ) (S : Finset I) (H : I → Reading J m → ℝ) :=
  pairMean fun u v => ∏ i ∈ S, markedSample (H i) (walk ht (change g b u v) i (len i))

def markedFresh (len : I → ℕ) (S : Finset I) (r : I → ℕ) (H : I → Reading J m → ℝ) :=
  ∏ i ∈ S, (oneCut^[r i] (markedSample (H i))) (walk ht g i (len i))

def twistRows (len : I → ℕ) (s : c.Starts) (q m : ℕ) :=
  c.shiftedTwist b (wrap len s (fun _ => inkTwist (Fin q) m))

def offTwist (len : I → ℕ) (s : c.Starts) (q m : ℕ) [NeZero m] (ρ : ℝ) : Prop :=
  ∃ x : Fin (N+1) → I → Ink (Fin q) m,
    Follows ht g (twistRows b len s q m) x (q+q) ∧ ρ ≤ distance (empirical x)

theorem Roots.marked_good (h : c.Roots len) [∀ i, NeZero (len i)]
    (S : Finset I) (hs : ∀ i ∈ S, s.base i = i)
    (H : I → Reading J m → ℝ) (hM : 1 ≤ M) (hp : 0 ≤ ρ) (hH : ∀ i r, |H i r| ≤ M)
    (hc : ∀ i, MarkedCover q (c.mask (n := len i) b i) ρ (H i) (walk ht g i (len i)))
    (hx : ¬ offTwist ht b g len s q m ρ) :
    |markedCut ht b g len S H - markedFresh ht g len S (h.times b) H| ≤
      blockCost S (fun i => Fin (len i)) M * ρ := by
  let P (i : I) := walk ht g i (len i)
  choose coarse d E hE hd hthin hstable using hc
  have ha : Allowed ht g len s (fun _ => inkTwist (Fin q) m) d q := fun j =>
    ⟨E _,hE _,hd _⟩
  have near : error ht b g s d < ρ := lt_of_not_ge fun hfar =>
    hx ⟨_,(ha.steps h).shifted b,hfar⟩
  obtain ⟨e,he,hdis,hsw⟩ := h.align_all ht b g s S hs
  let p := paint (fun j => d (s.base j))
  let a := lifted ht b g s
  let R (i : I) (x y : Fin (len i) → Fin (N+1)) :=
    markedSample (H i) (P i * switches (c.mask b i) true x y (len i))
  have hb (i : I) (x y) : |R i x y| ≤ M := marked_bound (hH i) _
  have hdec : (fun u v : Fin (N+1) => Classical.propDecidable (u = v)) =
      (inferInstance : DecidableEq (Fin (N+1))) := Subsingleton.elim _ _
  have hm (i : I) (hi : i ∈ S) (x) : p x ∘ e i = d i ∘ (x ∘ e i) := by
    funext k
    simp [p,paint,he i hi]
  have hh := blocks_refined S e hdis R d coarse p a hm hM hp (fun j _ => hb j)
    (fun j _ => ⟨hthin j,hstable j⟩)
    (near_colors ht b g d near (pow_nonneg (zero_le_one.trans hM) _))
  have h₁ : markedCut ht b g len S H =
      pairMean (fun u v => ∏ j ∈ S, R j (a u ∘ e j) (a v ∘ e j)) := by
    apply congrArg pairMean
    funext u v
    refine prod_congr rfl ?_
    intro i hi
    have hs' := hsw i hi u v
    rw [hdec] at hs'
    rw [hs']
  have h₂ (i : I) : pairMean (R i) =
      (oneCut^[(h.times b) i] (markedSample (H i))) (P i) :=
    iterate_cut (c.mask (n := len i) b i) true (markedSample (H i)) (P i) le_rfl
  let Q (j : I) : Fintype (Fin (len j) → Fin (N+1)) :=
    let _ : DecidableEq (Fin (len j)) := fun u v => Classical.propDecidable (u = v)
    inferInstance
  have h₃ : markedFresh ht g len S (h.times b) H = ∏ j ∈ S, @pairMean _ (Q j) (R j) := by
    unfold markedFresh
    refine prod_congr rfl fun j _ => ?_
    exact (h₂ j).symm.trans (congrArg (fun ft => @pairMean _ ft (R j))
      (Subsingleton.elim _ _))
  rw [h₁,h₃]
  exact hh

end Circuits

end
end FerayNonpower.Joint
