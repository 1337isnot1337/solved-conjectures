import Conjectures.LogBasisFinite

/-!
Simultaneous compactness for a countable chain. The same ultrafilter yields
every member. The stage conditions depend on finite prefixes only.
-/

namespace LogBasis
open Finset Erdos66 Erdos66.Grid Filter Real
open scoped Classical Topology
noncomputable section

def pairs (A : Set ℕ) (n : ℕ) :=
  (antidiagonal n).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)

def ratio (A : Set ℕ) (n : ℕ) : ℝ := ((pairs A n).card : ℝ) / log n

theorem nested {up : Bool} {d : ℝ} (c : ℕ → ℝ)
    (hc : ∀ k, 0 < c k) (hb : ∀ k, c k ≤ d)
    (hm : ∀ k, Along up (c k) (c (k+1))) :
    ∃ M : ℕ → Set ℕ, (∀ k, ∀ x ∈ M k, 0 < x) ∧
      (∀ k, Tendsto (ratio (M k)) atTop (𝓝 (c k))) ∧
      ∀ k, Along up (M k) (M (k+1)) := by
  obtain ⟨B, A, ht, hA⟩ := grids d
  obtain ⟨e, J, he, h⟩ := finite c hc hm (fun k => slower (hb k) ht) hA
  choose T hp hg hs using h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let M := fun k => {x | ∀ᶠ N in u, x ∈ T N k}
  have hlarge (j : ℕ) : ∀ᶠ N in u, j < N :=
    (eventually_gt_atTop j).filter_mono (Ultrafilter.of_le _)
  have sub {i j : ℕ} (hij : ∀ᶠ N in u, T N i ⊆ T N j) : M i ⊆ M j := by
    intro x hx
    exact ((show ∀ᶠ N in u, x ∈ T N i from hx).and hij).mono fun _ h => h.2 h.1
  refine ⟨M, ?_, ?_, ?_⟩
  · intro k x hx
    obtain ⟨N, hn⟩ := (show ∀ᶠ N in u, x ∈ T N k from hx).exists
    exact hp N k x hn
  · intro k
    apply ordered_limit_of_stage_estimates (hc k) (strict_X B) (gap_X B)
    intro ε hε
    filter_upwards [(he k).eventually (gt_mem_nhds hε), eventually_ge_atTop (J k)]
      with j he' hj
    have hmem : ∀ᶠ N in u, ∀ x ∈ range (X B (j+2)), x ∈ T N k ↔ x ∈ M k := by
      apply (eventually_all_finset _).2
      intro x _
      by_cases hx : x ∈ M k
      · exact (show ∀ᶠ N in u, x ∈ T N k from hx).mono fun _ hn => iff_of_true hn hx
      · have hx' : ∀ᶠ N in u, x ∉ T N k := Ultrafilter.eventually_not.mpr hx
        exact hx'.mono fun _ hn => iff_of_false hn hx
    obtain ⟨N, hN, hk, hlt⟩ := (hmem.and ((hlarge k).and (hlarge j))).exists
    have hgood := (stageGood_local (strict_X B) (j := j)
      (fun x hx => hN x (mem_range.mpr hx))).mp (hg N k hk.le j (mem_Ico.mpr ⟨hj, hlt⟩))
    exact stageGood_mono hgood (le_of_lt he') (X_pos B _)
  intro k
  cases up <;> exact sub ((hlarge k).mono fun N hn => hs N k hn)

end
end LogBasis
