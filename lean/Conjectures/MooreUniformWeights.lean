import Conjectures.MooreUniformTrace

/-! A separating linear functional would detect a bias in a single
irreducible factor. This contradicts uniformity for large factors and
the higher-order trace constraint for bounded factors. -/

namespace MooreGap.Uniform
open Finset Filter Real Topology Roots Limit MooreGap.Lattice
open scoped Classical
noncomputable section

variable {k : ℕ} {u : Ultrafilter ℕ} {T : ℕ → Multiset (Finset ℝ)}
  {R : ℕ → Multiset ℝ} {b : ℕ → ℝ → Fin k} {c : Fin k → ℝ} {g : ℕ → Fin k → ℝ} {t δ ε L : ℕ → ℝ}

theorem membership (ones : Good (u : Filter ℕ) t g 1)
    (small : Tendsto δ (u : Filter ℕ) (𝓝 0)) (err : Tendsto ε (u : Filter ℕ) (𝓝 0))
    (lim : ∀ i, Tendsto (fun n => proportion (R n) (b n) i) (u : Filter ℕ) (𝓝 (c i)))
    (h : ∀ᶠ n in u, R n = ((T n).map Finset.val).sum ∧ ∀ S ∈ T n,
      Factor.Valid S ∧ Clustered S (b n) (L n) (ε n) ∧
      ∀ x ∈ S, t n ^ 2 * |x - g n (b n x)| ≤ δ n) :
    c ∈ Submodule.span ℝ ((fun v : Fin k → ℚ => fun i => (v i:ℝ)) ''
      {v | Good (u : Filter ℕ) t g v}) := by
  by_contra notin
  obtain ⟨f,ne,ker⟩ := Submodule.exists_le_ker_of_notMem notin
  have zero (v) (hv : v ∈ {v | Good (u : Filter ℕ) t g v}) :
      f (fun i => (v i:ℝ)) = 0 :=
    LinearMap.mem_ker.mp (ker (Submodule.subset_span ⟨v,hv,rfl⟩))
  have one : f 1 = 0 := by
    change f (fun _ => 1) = 0
    simpa using zero 1 ones
  have conv : Tendsto (fun n => proportion (R n) (b n)) (u : Filter ℕ) (𝓝 c) :=
    tendsto_pi_nhds.mpr lim
  have pos : 0 < |f c|/2 := half_pos (abs_pos.mpr ne)
  have big := (tendsto_order.mp ((f.continuous_of_finiteDimensional.tendsto _).comp
    conv).abs).1 _ (half_lt_self (abs_pos.mpr ne))
  obtain ⟨S,pick⟩ := Filter.skolem.mp
    ((h.and big).mono fun n hn => witness f (b n) _ pos (T n) (R n) hn.1.1 hn.2)
  have facts := (h.and pick).mono (fun n hn => hn.1.2 (S n) hn.2.1)
  obtain ⟨v,fixed⟩ := constant (S:=S) (bin:=b) (L:=L) pos one err
    ((facts.and pick).mono fun _ hn => ⟨hn.1.1,hn.1.2.1,hn.2.2⟩)
  have hv : v ∈ {v | Good (u : Filter ℕ) t g v} := Uniform.observe (S:=S) (b:=b) small
    ((facts.and fixed).mono fun _ hn => ⟨hn.1.1,hn.2,hn.1.2.2⟩)
  obtain ⟨n,hn,eq⟩ := (pick.and fixed).exists
  have z := zero v hv
  rw [← eq,cast_vector] at z
  have abs := hn.2
  rw [z,abs_zero] at abs
  exact abs.not_ge (mul_nonneg (Nat.cast_nonneg _) pos.le)

end
end MooreGap.Uniform
