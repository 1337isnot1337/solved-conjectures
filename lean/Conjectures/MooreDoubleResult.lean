import Conjectures.MooreDoublePair

/-! The bounded factor constraints yield simultaneous approximations
of all the spectral values. Their quadratic identities alone then give
the contradiction for every h = k+1 ≥ 7. -/

namespace MooreGap.Double
open Filter
open scoped Topology
noncomputable section

variable {k : ℕ} {u : Filter ℕ} {z : ℕ → ℕ}

theorem impossible (hk : 6 ≤ k) [u.NeBot] (grow : Tendsto z u atTop)
    (approx : ∀ i : Fin k, ∃ (D : ℕ) (_ : 0 < D) (a : ℕ → ℤ),
      Tendsto (fun n => (z n:ℝ)*((a n:ℝ) - (D:ℝ)*z n*beta i)) u (𝓝 0)) : False := by
  have all (i : Option (Fin k)) :
      ∃ D : ℕ, 0 < D ∧ ∃ a : ℕ → ℤ, Quality u z (values i) (entry z D a) := by
    rcases i with _|i
    · refine ⟨1,zero_lt_one,fun n => 2*(z n:ℤ),quality grow zero_lt_one ?_⟩
      simp [values,mul_comm]
    obtain ⟨D,pos,a,lim⟩ := approx i
    exact ⟨D,pos,a,quality grow pos lim⟩
  choose D pos a ok using all
  let q (n : ℕ) (i : Option (Fin k)) := entry z (D i) (a i) n
  have law : ∀ᶠ n in u, ∀ i, ∃ j, q n j = (q n i)^2 - 2 := by
    apply eventually_all.mpr
    intro i
    obtain ⟨j,eq⟩ := closed i
    have hj := ok j
    rw [eq] at hj
    exact (lock grow (pos i) (pos j) (ok i) hj).mono fun n e => ⟨j,e⟩
  let i : Option (Fin k) := some ⟨0,by omega⟩
  have lim := (ok i).limit grow
  obtain ⟨n,hn,lo,hi⟩ := (law.and (((tendsto_order.mp lim).1 1 (between hk).1).and
    ((tendsto_order.mp lim).2 2 (between hk).2))).exists
  exact forbidden (q n) hn i lo hi

end
end MooreGap.Double
