module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsEstimate.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsTileBounds
public import Conjectures.Erdos66DigitsDiagonal

/-! The same finite convolution, evaluated at vertex probabilities or at
the indicator of a sample. The self term keeps both orientations. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

def lifted {V : Type*} {q : ℕ} (A : Tile q) (f : ℕ → Fin q → V) (p : V → ℝ) (x : ℕ) :=
  p (f (x/q) (A.τ (x%q)))

theorem lifted_pack {V : Type*} {q : ℕ} (A : Tile q) (f : ℕ → Fin q → V)
    (p : V → ℝ) {x : ℕ} (hx : x < q) (a : ℕ) :
    lifted A f p (x+q*a) = p (f a (A.τ x)) := by
  rw [lifted, pack_mod hx, pack_div hx]

theorem masked_ext {q : ℕ} (_hq : 0 < q) {D L : Finset ℕ} {f g : ℕ → ℝ}
    (he : ∀ a ∈ L, ∀ x ∈ D, f (x+q*a) = g (x+q*a)) :
    masked q D L f = masked q D L g := by
  funext x
  unfold masked
  split_ifs with h
  · have H := he _ h.2 _ h.1
    rwa [Nat.mod_add_div] at H
  · rfl

theorem conv_cut_zero {f g : ℕ → ℝ} {a b i j n : ℕ} (hn : b+j ≤ n) :
    conv (cut f a b) (cut g i j) n = 0 := by
  refine sum_eq_zero fun p hp ↦ ?_
  have h := mem_antidiagonal.mp hp
  unfold cut
  split_ifs <;> first | omega | simp

namespace NearData
variable {V : Type*} {q : ℕ} {S : Finset V} {p : V → ℝ}
    {ε η c P W L : ℝ} {z r κ D : ℕ}
variable (N : NearData V q)

def width := q*N.b + q*N.j

def targets := range N.width

def tests (e : Bool) (n : ℕ) :=
  N.map.test (N.A.table N.B) (Ico N.a N.b) (Ico N.i N.j) e n

def ordered (p : V → ℝ) (n : ℕ) :=
  ∑ e, (N.tests e n).productMean p (N.tests e n).weight

def diagMass (p : V → ℝ) (n : ℕ) (j : Bool × ℕ) :=
  mass (p ∘ N.map.left j.2) (p ∘ N.map.left j.2)
    ((N.A.table N.B).entry (n%q) false j.1)

def diagonal (p : V → ℝ) (n : ℕ) :=
  ∑ j ∈ selfIndices (Ico N.a N.b) (n/q), N.diagMass p n j

def estimate (p : V → ℝ) (n : ℕ) :=
  conv (masked q N.A.D (Ico N.a N.b) (lifted N.A N.map.left p))
    (masked q N.B.D (Ico N.i N.j) (lifted N.B N.map.right p)) n

def ideal (c : ℝ) (n : ℕ) :=
  conv (cut (weight c) (q*N.a) (q*N.b)) (cut (weight c) (q*N.i) (q*N.j)) n

theorem error_eq (c : ℝ) (C : Finset V) (n : ℕ) :
    N.error c C n = |N.estimate (ColumnMaps.selected C) n - N.ideal c n| := by
  rw [estimate, masked_Ico N.A.pos, masked_Ico N.B.pos]
  rfl

theorem error_of_not_mem {n : ℕ} (hn : n ∉ N.targets) (c : ℝ) (C : Finset V) :
    N.error c C n = 0 := by
  have h : q*N.b + q*N.j ≤ n := not_lt.mp (mt mem_range.mpr hn)
  rw [error, left, right, conv_cut_zero h, conv_cut_zero h, sub_self, abs_zero]

theorem lifted_encodes (p : V → ℝ) :
    N.map.Encodes (N.A.table N.B) (Ico N.a N.b) (Ico N.i N.j) p
      (lifted N.A N.map.left p) (lifted N.B N.map.right p) :=
  ⟨fun _ _ _ hx ↦ (lifted_pack N.A _ _ (N.A.lt _ hx) _).symm,
    fun _ _ _ hy ↦ (lifted_pack N.B _ _ (N.B.lt _ hy) _).symm⟩

variable {N}

theorem estimate_cross (h : N.b ≤ N.i) (p : V → ℝ) (n : ℕ) :
    N.estimate p n = N.ordered p n := by
  exact (N.lifted_encodes p).cross (fun _ ha _ hb ↦
    ((mem_Ico.mp ha).2.trans_le h).trans_le (mem_Ico.mp hb).1) n

theorem Self.estimate (h : N.Self P) (p : V → ℝ) (n : ℕ) :
    N.estimate p n = 2 * N.ordered p n + N.diagonal p n := by
  obtain ⟨hA,_,ha,hb,hm,_⟩ := h
  have H := N.lifted_encodes p
  rw [← ha, ← hb, ← hm, ← hA] at H
  have he := H.self rfl n
  unfold NearData.estimate ordered tests diagonal diagMass
  rw [← ha, ← hb, ← hm, ← hA]
  refine he.trans ?_
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := (mem_selfIndices.mp hj).1
  have hc := H.component hj' hj' (n%q) j.1
  rw [← hm] at hc
  exact hc.symm

theorem Sampling.estimate (h : N.Sampling c S p) (n : ℕ) :
    N.estimate p n =
    conv (masked q N.A.D (Ico N.a N.b) (sample c N.d N.A.density))
      (masked q N.B.D (Ico N.i N.j) (sample c N.e N.B.density)) n := by
  have H := N.lifted_encodes p
  unfold NearData.estimate
  rw [masked_ext N.A.pos (f := lifted N.A N.map.left p)
    (g := sample c N.d N.A.density) (D := N.A.D) (L := Ico N.a N.b)
    (fun _ ha _ hx ↦ (H.1 _ ha _ hx).symm.trans (h.encodes.1 _ ha _ hx))]
  rw [masked_ext N.B.pos (f := lifted N.B N.map.right p)
    (g := sample c N.e N.B.density) (D := N.B.D) (L := Ico N.i N.j)
    (fun _ hb _ hy ↦ (H.2 _ hb _ hy).symm.trans (h.encodes.2 _ hb _ hy))]

theorem estimate_error (hs : N.Sampling c S p) (hd : N.Sized D L P ε W z r κ)
    (hc : 0 < c) (hε : ε ≤ 1) (hk : 2 ≤ κ) (hη : 0 ≤ η) (he : 2 ≤ η*κ) (n : ℕ) :
    |N.estimate p n - N.ideal c n| ≤
      (relError ((1-ε)^z) ((1+ε)^z) η + 2*(1+ε)^z/κ) * (c * log ((n:ℝ)+2)) := by
  have hA := hd.data.profile.flatBlock hd.tol_nonneg hε (Tile.density_pos hd.data.left)
    (Tile.density_pos hd.data.right) (N.A.mean_eq N.B)
  rw [hs.estimate, masked_Ico N.A.pos, masked_Ico N.B.pos]
  exact hA.cut_error (b := N.b) (j := N.j) hc hk hη he hd.left hd.right
    hs.left_dvd hs.right_dvd n

end NearData
end Erdos66.Digit
