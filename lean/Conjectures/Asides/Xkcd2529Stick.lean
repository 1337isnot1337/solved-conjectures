import Conjectures.Asides.Xkcd2529Bend

/-! # The two turns of the stickbreak construction -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

def stick (a b c : Path) := join (bend a b) c

variable {a b c u v w : Path} {n m : ℕ}

theorem stick_arch (ha : Gem a) (hb : Gem b) (hc : Gem c)
    (h₁ : 2*(len b:ℤ) < (tip a).2) (h₂ : 2*(len b:ℤ) < (tip c).2) :
    Arch (stick a b c) := by
  have h := ha.ramp.join hb.rotate
  have hv := hb.rotate.1.walk
  have hl := len_map cw b
  have hq := hv.diamond _ hv.has_tip
  have e : (tip (bend a b)).2 = (tip a).2 + (tip (b.map cw)).2 := by
    rw [bend,join_tip _ hv,Prod.snd_add]
  have endpt : (tip (stick a b c)).2 = (tip (bend a b)).2 + (tip c).2 := by
    rw [stick,join_tip _ hc.arch.1.walk,Prod.snd_add]
  refine ⟨(h.join hc.ramp).1,?_,?_⟩
  · intro p hp ne
    rcases mem_join (bend a b) hc.arch.1.walk hp with h'|⟨q,hq',he,rfl⟩
    · rcases mem_join a hv h' with h'|⟨q,hq',_,rfl⟩
      · exact ha.arch.2.1 _ h' ne
      · have := hv.diamond q hq'
        rw [Prod.snd_add]
        omega
    · have := hc.arch.2.1 _ hq' he
      rw [Prod.snd_add]
      omega
  · intro p hp
    rw [endpt]
    rcases mem_join (bend a b) hc.arch.1.walk hp with h'|⟨q,hq',_,rfl⟩
    · rcases mem_join a hv h' with h'|⟨q,hq',_,rfl⟩
      · have := ha.arch.2.2 _ h'
        omega
      · have := hv.diamond q hq'
        rw [Prod.snd_add]
        omega
    · rw [Prod.snd_add]
      exact add_le_add le_rfl (hc.arch.2.2 _ hq')

theorem len_stick (ha : Gem a) (hb : Gem b) (hc : Gem c) :
    len (stick a b c) = len a + len b + len c := by
  rw [stick,bend,len_join (ha.ramp.join hb.rotate).1 hc.arch.1,
    len_join ha.arch.1 hb.rotate.1,len_map]

theorem W_stick (ha : Gem a) (hb : Gem b) (hc : Gem c) :
    W (stick a b c) = W a * W b * W c := by
  rw [stick,bend,W_join (ha.ramp.join hb.rotate).1 hc.arch.1,
    W_join ha.arch.1 hb.rotate.1,show W (b.map cw) = W b by rw [W,W,len_map]]

def tallGems (m n : ℕ) := (gems m).filter fun a => 2*(n:ℤ) < (tip a).2

theorem mem_tall : a ∈ tallGems m n ↔ Gem a ∧ len a ≤ m ∧ 2*(n:ℤ) < (tip a).2 := by
  rw [tallGems,mem_filter,mem_gems,and_assoc]

theorem stick_bound (m n : ℕ) :
    mass (tallGems m n) * mass (gems n) * mass (tallGems m n) ≤
      ((2*m+n:ℕ)+1:ℝ) * ((m:ℝ)+1) := by
  let S := (tallGems m n ×ˢ gems n) ×ˢ tallGems m n
  let T := pool (2*m+n) ×ˢ range (m+1)
  let f (t : (Path × Path) × Path) := (stick t.1.1 t.1.2 t.2,len t.2)
  have e : mass (tallGems m n) * mass (gems n) * mass (tallGems m n) =
      ∑ t ∈ S, W t.1.1 * W t.1.2 * W t.2 := by
    unfold mass S
    rw [sum_product]
    simp_rw [← mul_sum]
    rw [← sum_mul,sum_product]
    simp_rw [← mul_sum]
    rw [← sum_mul]
  have u : ∑ t ∈ T, W t.1 ≤ ((2*m+n:ℕ)+1:ℝ) * ((m:ℝ)+1) := by
    unfold T
    rw [sum_product]
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
    rw [← mul_sum,← mass,mul_comm]
    exact mul_le_mul_of_nonneg_right (mass_bound _) (by positivity)
  have mem {x y z : Path} (h : ((x,y),z) ∈ S) :
      (Gem x ∧ len x ≤ m ∧ 2*(n:ℤ) < (tip x).2) ∧
      (Gem y ∧ len y ≤ n) ∧ (Gem z ∧ len z ≤ m ∧ 2*(n:ℤ) < (tip z).2) := by
    simpa only [S,mem_product,mem_gems,mem_tall,and_assoc] using h
  rw [e]
  apply le_trans _ u
  apply sum_le_sum_of_injOn f
  · rintro ⟨⟨a,b⟩,c⟩ h ⟨⟨u,v⟩,w⟩ h' he
    obtain ⟨ha,hb,hc⟩ := mem h
    obtain ⟨hu,hv,hw⟩ := mem h'
    have hl : len c = len w := congrArg Prod.snd he
    obtain ⟨ej,rfl⟩ := join_injective (hl ▸ hc.1.arch.1.walk) hw.1.arch.1.walk (congrArg Prod.fst he)
    obtain ⟨rfl,rfl⟩ := bend_unique ha.1 hb.1 hu.1 hv.1 ej
    rfl
  · apply image_subset_iff.mpr
    rintro ⟨⟨a,b⟩,c⟩ h
    obtain ⟨⟨ha,la,h₁⟩,⟨hb,lb⟩,⟨hc,lc,h₂⟩⟩ := mem h
    have hg := stick_arch ha hb hc (by omega) (by omega)
    refine mem_product.mpr ⟨mem_pool.mpr ⟨hg,?_⟩,mem_range.mpr (Nat.lt_succ_of_le lc)⟩
    change len (stick a b c) ≤ _
    rw [len_stick ha hb hc]
    omega
  · rintro ⟨⟨a,b⟩,c⟩ h
    obtain ⟨ha,hb,hc⟩ := mem h
    exact (W_stick ha.1 hb.1 hc.1).symm.le
  · exact fun _ _ _ => (W_pos _).le

end
end MarbleWalk.Bridges
