import Conjectures.PostageExact

namespace SumCurve.Lifting
open Postage Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Row h E)} {pos : Bool} {u b : ℕ}

variable {n l : ℕ} {z : Row h E → ℤ} {x : Fin h → ℕ}

/-- Record the property of the selected team even after lifting. -/
def GoodOn (G : Board h V E) (s : ℕ) (R : (Fin h → V) → Prop) (m : ℕ) :=
  ∃ a, ∀ z : ℤ, (m:ℤ) - h - h < z → z ≤ (m:ℤ) - h →
    ∀ l : ℕ, l < s^h → ∃ e, Fits G a e ∧ (∀ i, G.slot a (e i) = l) ∧
      (∑ i, G.mark (e i)) = z ∧ R e

theorem hit {R : (Fin h → V) → Prop} (hh : 2 ≤ h) (hl : Prepared G o L D H)
    (hm : Room M s p q D) (hs : Suitable G pos s) (hp : charge h E D ≤ p)
    (hg : GoodOn G s R (n/M.volume)) :
    ∃ (e : Fin h → V) (x : Fin h → ℕ) (X : Col h E → ℤ),
      R e ∧ (∀ i, x i < q) ∧ (∀ j, Window p (width h E D H) (X j)) ∧
      (∑ i, value G o L M q (e i) (x i) (block X i)) = n := by
  obtain ⟨z,hz,hv⟩ := M.represent (n:ℤ)
  obtain ⟨a,ha⟩ := hg
  obtain ⟨hu,hw⟩ := carry hh (show Bounded M z from hz) n a o
  obtain ⟨hn,ht⟩ := hz (port a o)
  have hj := hm.slots (port a o)
  have hk : (z (port a o)).toNat < (s*q)^h := by omega
  obtain ⟨l,x,hll,hx,heq⟩ := decode_slot hm.base hk
  obtain ⟨e,he,hes,het,hr⟩ := ha _ hu hw l hll
  have hslot (j : Fin h) :
      net G o q e x (port a j) = if j = o then z (port a o) else 0 := by
    rw [port_net he hes,heq,Int.toNat_of_nonneg hn]
  obtain ⟨U,d,hi,hd,hD⟩ := hl.solve a e he
  obtain ⟨t,h0,hb,hsum⟩ := hl.adjusted he hm hs hx hz hv hslot hi
  have hm' (r : Row h E) : (d:ℤ) ∣ (M.m r:ℤ)-1 :=
    dvd_trans (by exact_mod_cast hd : (d:ℤ) ∣ D) (hm.div r)
  obtain ⟨X,hX⟩ := hi.lift hm' (z - net G o q e x) t
  refine ⟨e,x,X,hr,hx,fun j => ?_,finish hl.toLayout he h0 hX ?_⟩
  · apply (hi.windows hm.pos hp hm.near hX hb j).weaken
    rw [span_drift,width]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hD) _
  rwa [het]

end
end SumCurve.Lifting
