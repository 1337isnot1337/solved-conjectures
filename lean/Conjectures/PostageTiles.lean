import Conjectures.PostageTile

namespace Postage.Low
open Finset
noncomputable section

open Joint

variable {h n B H D p : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  {W : Cols h T} {M : Moduli (Fin h)} {a : Fin h ↪ T} {i j : Fin h}

theorem tiles (T : Type) [Fintype T] [DecidableEq T] (h B Q R : ℕ) :
    ∃ (n : ℕ) (A : Tile h T n B), R ≤ n ∧ Q*A.q ≤ (Q+1)*n^h := by
  obtain ⟨W,D,H,hs,hr⟩ := prepared h T
  obtain ⟨K,hK⟩ := vectors hs hr
  obtain ⟨p,hp,hd,hb,hv⟩ := capacity Q h (h*D) (B*K+H) D R hs.1
  have hp₁ : 0 < p := by omega
  have hf : (Fintype.card (Fin h)).factorial ∣ D := hs.2.2.1
  let M := grid (Fin h) p D hp₁ hd hf
  let n := p-(B*K+H)
  have hn : 0 < n := Nat.sub_pos_of_lt hp
  have hc : Cluster M p D := clustered hp₁ hd (fun i => (idx_lt _ i).le) (fun _ => rfl)
  have hz := grid_size (Fin h) hp₁ hd hf
  simp only [Fintype.card_fin] at hz
  have ht : n^h ≤ M.volume := (Nat.pow_le_pow_left (Nat.sub_le p _) _).trans hz.1
  obtain ⟨u,hu⟩ := dilation hc
  refine ⟨n,⟨M.volume,fun v i => u * (weight M W v * i.val),hn,ht,?_⟩,
    hb,(Nat.mul_le_mul_left _ hz.2).trans hv⟩
  intro a x y δ hδ he hh
  obtain ⟨z,hz,ha,hk⟩ := hK a
  rw [← mul_sum,← mul_sum,← mul_sub] at he
  exact apart hs hc (by dsimp [n];omega : n+B*K+H ≤ p) hz ha hk hδ (hu _ _ he) hh

end
end Postage.Low
