import Conjectures.PCFBound

/-! If every sampled test succeeds, the kept colors are proper
and the maximal disjoint erasures yield the partial coloring. -/

namespace PCF

variable {V C W : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype W] {N : V → Finset V} {A : V → Finset C}
    {T B : Finset (Finset V)} {Q R r J : ℕ} {α ε : ℝ} {draw : V → W → Option C}

theorem FirstLaw.success (law : FirstLaw A Q α draw) (sn : Simple N)
    (u : V → Bundle V C W R)
    (ok : ∀ S ∈ T, ¬ badTest N A B draw r J ε S u) : ∃ f, Good N A T B ε f := by
  have valid : Proper N A (resultColor N A draw r u) :=
    proper_stage sn (keep_proper (fun x c e => law.valid x (u x).1 c e)) _ _ r
  exact good_of_adequate valid (P := uniformMask A draw R J) (u := u)
    (fun S hs => Classical.byContradiction (ok S hs))

open Real

theorem incidence_constant {ε : ℝ} (hp : 0 < ε) (J : ℕ) :
    ∃ ξ : ℝ, 0 < ξ ∧ 8*ξ*((J+1:ℕ):ℝ)^4 ≤ ε*log 2 := by
  have pos : 0 < log 2 := log_pos (by norm_num)
  let b := ((J+1:ℕ):ℝ)^4
  have h : 0 < b := by unfold b; positivity
  refine ⟨ε*log 2/(8*b),by positivity,?_⟩
  change 8*(ε*log 2/(8*b))*b ≤ _
  exact le_of_eq (by field_simp)

theorem block_threshold {a : ℝ} (ha : 0 < a) (Q₀ : ℕ) :
    ∃ d : ℕ, ∀ Q : ℕ, d ≤ Q → Q₀ ≤ Q ∧ 0 < Q ∧ 1 ≤ a^2*Q := by
  obtain ⟨n,hn⟩ := exists_nat_ge (1/a^2)
  refine ⟨max Q₀ (n+1),fun Q hQ => ⟨by omega,by omega,?_⟩⟩
  rw [mul_comm,← div_le_iff₀ (by positivity)]
  exact hn.trans (Nat.cast_le.mpr (by omega))

end PCF
