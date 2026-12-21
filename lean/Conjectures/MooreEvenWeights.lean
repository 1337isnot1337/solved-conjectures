import Conjectures.MooreEvenTrace

/-! A separating linear functional would detect a bias in a single
irreducible factor. This contradicts uniformity for large factors and
the squared-trace constraint for bounded factors. -/

namespace MooreGap.Even
open Finset Filter Real Topology Roots Limit
open scoped Classical
noncomputable section

variable {k : ℕ} {u : Ultrafilter ℕ} {T : ℕ → Multiset (Finset ℝ)}
  {R : ℕ → Multiset ℝ} {b : ℕ → ℝ → Fin k} {z : ℕ → ℕ} {δ ε L : ℕ → ℝ}

theorem membership (hk : 0 < k)
    (small : Tendsto δ (u : Filter ℕ) (𝓝 0)) (err : Tendsto ε (u : Filter ℕ) (𝓝 0))
    (lim : ∀ i, Tendsto (fun n => proportion (R n) (b n) i) (u : Filter ℕ) (𝓝 (weight i)))
    (h : ∀ᶠ n in u, R n = ((T n).map Finset.val).sum ∧ ∀ S ∈ T n,
      Factor.Valid S ∧ Clustered S (b n) (L n) (ε n) ∧
      (∃ a : ℤ, ∑ x ∈ S, x^2 = (a:ℝ)) ∧
      ∀ x ∈ S, (z n:ℝ) * |x^2 - (z n:ℝ) * alpha (b n x) ^ 2| ≤ δ n) :
    weight ∈ Submodule.span ℝ ((fun v : Fin k → ℚ => fun i => (v i:ℝ)) ''
      observed (u : Filter ℕ) z k) := by
  by_contra notin
  obtain ⟨f,ne,ker⟩ := Submodule.exists_le_ker_of_notMem notin
  have zero (v) (hv : v ∈ observed (u : Filter ℕ) z k) :
      f (fun i => (v i:ℝ)) = 0 :=
    LinearMap.mem_ker.mp (ker (Submodule.subset_span ⟨v,hv,rfl⟩))
  have one : f 1 = 0 := by
    change f (fun _ => 1) = 0
    simpa using zero 1 (ones hk)
  have conv : Tendsto (fun n => proportion (R n) (b n)) (u : Filter ℕ) (𝓝 weight) :=
    tendsto_pi_nhds.mpr lim
  have pos : 0 < |f weight|/2 := half_pos (abs_pos.mpr ne)
  have big := (tendsto_order.mp ((f.continuous_of_finiteDimensional.tendsto _).comp
    conv).abs).1 _ (half_lt_self (abs_pos.mpr ne))
  obtain ⟨S,pick⟩ := Filter.skolem.mp
    ((h.and big).mono fun n hn => witness f (b n) _ pos (T n) (R n) hn.1.1 hn.2)
  have facts := (h.and pick).mono (fun n hn => hn.1.2 (S n) hn.2.1)
  obtain ⟨v,fixed⟩ := constant (S:=S) (bin:=b) (L:=L) pos one err
    ((facts.and pick).mono fun _ hn => ⟨hn.1.1,hn.1.2.1,hn.2.2⟩)
  have hv : v ∈ observed (u : Filter ℕ) z k := observe (S:=S) (b:=b) small
    ((facts.and fixed).mono fun _ hn => ⟨hn.1.2.2.1,hn.2,hn.1.2.2.2⟩)
  obtain ⟨n,hn,eq⟩ := (pick.and fixed).exists
  have z := zero v hv
  rw [← eq,cast_vector] at z
  have abs := hn.2
  rw [z,abs_zero] at abs
  exact abs.not_ge (mul_nonneg (Nat.cast_nonneg _) pos.le)

end
end MooreGap.Even
