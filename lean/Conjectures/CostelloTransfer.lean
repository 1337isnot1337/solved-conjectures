import Conjectures.CostelloParameters
import Conjectures.CostelloSpectrum

namespace Costello
open Finset
noncomputable section

open Filter
variable {D : ℕ} {I : Type} [Fintype I] [DecidableEq I] {a : I → ℤ}

def Ready (a : I → ℤ) (D : ℕ) := ∀ n, InvertibleAt a (modulus D n)

/-- Along any sequence of source lengths there is a term whose coloring
weights can be copied, to arbitrary accuracy, to every sufficiently large
length on an arithmetic progression. -/
theorem transfer (ha : Rich a) (hD : 0 < D) (hu : Ready a D)
    (P : ∀ n : ℕ, Palette D (modulus D n))
    {s : ℕ → ℕ} (hs : StrictMono s) {τ : ℝ} (ht : 0 < τ) :
    ∃ i j : ℕ, i < j ∧ ∀ᶠ t : ℕ in atTop,
      ∃ Q : Palette D (modulus D (nextN (s i) (s j) t)),
      |Q.both a - (P (s i)).both a| ≤ τ ∧
      |mono a (mask (q:=modulus D (nextN (s i) (s j) t)) D) -
        mono a (mask (q:=modulus D (s i)) D)| ≤ τ := by
  obtain ⟨δ,ε,c,N,hd,he,hc,hap,hbound⟩ := parameters ht (Fintype.card I)
  obtain ⟨M,hm⟩ := cutoff (width ε) he
  let b : ℕ → ℕ := fun i => s (i+N)
  have hb : StrictMono b := fun _ _ h => hs (Nat.add_lt_add_right h N)
  choose α h1 hα using fun i =>
    cover he (P (b i)).red_unit (P (b i)).blue_unit (mask_unit D)
  obtain ⟨i,j,hij,h⟩ := extrapolate hD hb α (tests (h:=width ε) (m:=M) a)
  obtain ⟨u,hsu,hsub,hdense⟩ := dense_cube (α i) he hm
  have hlarge : N ≤ modulus D (b i) := by
    have hl : i + N ≤ s (i+N) := hs.id_le (i+N)
    have hmul := Nat.le_mul_of_pos_left (b i) hD
    show _ ≤ D*b i + 1
    exact (Nat.le_add_left _ _).trans (hl.trans (hmul.trans (Nat.le_succ _)))
  have he' : 1-ε ≤ corr u 1 := by
    obtain ⟨k,hk⟩ := h1 i
    exact hk ▸ hdense k
  refine ⟨i+N,j+N,Nat.add_lt_add_right hij _,h.mono ?_⟩
  rintro t ⟨β,hβ⟩
  obtain ⟨F,hF⟩ := preserves_of_tests a hβ hsub
  have hh := palette_bound (P (b i)) ha (hu _) (hu _) hsu hF he he' hd hc hap
    (fun z hz => by obtain ⟨k,rfl⟩ := hα i z hz;exact hdense k)
  have hτ := hbound _ hlarge
  exact ⟨(P (b i)).move F hsu,hh.1.trans hτ,hh.2.trans (by linarith)⟩

end
end Costello
