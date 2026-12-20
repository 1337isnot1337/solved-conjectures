import Conjectures.PCFScaleSmall
import Conjectures.PCFScaleBlocks
import Conjectures.PCFScaleMesh

/-! A single parameter choice works for the whole process.
We take ε equal to the 1024th power of α, and the common denominator
of the times also bounds the length of the inspected tape. -/

namespace PCF

theorem parameters :
    ∃ a : ℝ, ∃ k R q m r J : ℕ, ∃ ε : ℝ, Scale a (k:ℝ)⁻¹ ε R q m r J ∧ 0 < k := by
  obtain ⟨a,ha,hs,ht⟩ := Parameters.small
  obtain ⟨k,hk,hsize,hα⟩ := Parameters.choose ha
  let α := (k:ℝ)⁻¹
  let ε := α^1024
  let R := 10000*k^4096
  have hR : 0 < R := by unfold R; positivity
  have ha1 : α ≤ 1 := hsize.small.trans (by norm_num)
  have he : 0 < ε := pow_pos hsize.pos _
  have hle : ε ≤ α := pow_le_of_le_one hsize.pos.le ha1 (by decide : 1024 ≠ 0)
  obtain ⟨q,m,r,rr,hq,hm,hr⟩ := Parameters.slots (k := k) hR dvd_rfl
  obtain ⟨qr,mr⟩ := Parameters.order hsize.pos hsize.small hR hq hm hr
  obtain ⟨mesh,tape⟩ := Parameters.tape he (hle.trans ha1) hR (Parameters.mesh hk R rfl)
  exact ⟨a,k,R,q,m,r,R,ε,⟨ha,hs,ht,hα,he,hle,mesh,tape,hR,qr,mr,rr,hq,hm,hr,
    hsize.blocks_end rfl,hsize.flex_end rfl⟩,hk⟩

end PCF
