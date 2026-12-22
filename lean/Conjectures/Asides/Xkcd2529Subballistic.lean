import Conjectures.Asides.Xkcd2529Segment
import Conjectures.Asides.Xkcd2529Inputs

/-! # Exponentially unlikely linear displacement on the square lattice

This is the square-lattice instance of the sub-ballisticity theorem of
Duminil-Copin and Hammond. The proof uses critical weights and finite sums.
-/

namespace MarbleWalk
open Finset Filter
open scoped Classical
noncomputable section
namespace Bridges

variable {v : ℝ}

theorem vertical_rare (hv : 0 < v) : Rare (vertical v) := by
  obtain ⟨c,hc,H⟩ := bridge_speed hv
  obtain ⟨m₀,hm⟩ := eventually_atTop.mp H
  let t := c*v/8
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨C,hC⟩ := log_bound ht
  obtain ⟨D,hD⟩ := absorb ht
  have he (i : ℕ) : weight i (fun _ => True) ≤ Real.exp (C+t*i) := by
    rw [weight_all,Real.exp_le_exp]
    linarith [hC i]
  apply Rare.of_bound (C := 2*C+2*D) (c := 4*t) (by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hv).eventually
    (eventually_ge_atTop (m₀:ℝ))] with n hn
  let S := (range (n+1) ×ˢ range (n+1)).filter fun p => p.1+p.2 ≤ n ∧ v*n ≤ (p.2:ℝ)
  have h : weight n (vertical v n) ≤ (S.card:ℝ) * Real.exp (2*C-6*t*n) := by
    refine weight_union_bound S (fun p => segment v p.1 p.2 (n-(p.1+p.2))) ?_ ?_
    · intro w hw hg
      obtain ⟨i,m,h₁,h₂,he'⟩ := has_segment hw hg hv
      exact ⟨(i,m),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
        mem_range.mpr (by dsimp; omega)⟩,h₁,h₂⟩,he'⟩
    · rintro ⟨i,m⟩ hp
      have h₁ : i+m ≤ n := (mem_filter.mp hp).2.1
      have h₂ : v*n ≤ (m:ℝ) := (mem_filter.mp hp).2.2
      have g := hm m (Nat.cast_le.mp (hn.trans h₂))
      let k := n-(i+m)
      have e : i+m+k = n := Nat.add_sub_of_le h₁
      have b := segment_weight v i m k
      rw [e] at b
      apply b.trans
      apply (mul_le_mul (mul_le_mul (he i) g (weight_nonneg _ _) (Real.exp_pos _).le)
        (he k) (weight_nonneg _ _) (by positivity)).trans
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      have h₃ : (i:ℝ)+k ≤ n := by exact_mod_cast (show i+k ≤ n by omega)
      have h₄ : 8*t = c*v := by unfold t; ring
      linarith [mul_le_mul_of_nonneg_left h₂ hc.le,mul_le_mul_of_nonneg_left h₃ ht.le,
        mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) n),congrArg (· * (n:ℝ)) h₄]
  have hs : (S.card:ℝ) ≤ ((n:ℝ)+1)^2 := by
    have e : S.card ≤ (range (n+1) ×ˢ range (n+1)).card := card_filter_le _ _
    rw [card_product,card_range,← sq] at e
    exact_mod_cast e
  apply h.trans
  apply (mul_le_mul_of_nonneg_right (hs.trans (pow_le_pow_left₀ (by positivity) (hD n) 2))
    (Real.exp_pos _).le).trans
  rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  exact le_of_eq (by ring)

theorem reflect_rare {P : ℕ → Path → Prop} {f : Point → Point}
    (h : Rare P) (hf : Symmetry f) : Rare (fun n w => P n (w.map f)) := by
  obtain ⟨c,hc,H⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with n hn
  refine le_trans ?_ hn
  rw [weight,weight,volume_eq,volume_eq]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (List.map f) _ hf.inject.injOn
  intro w hw
  obtain ⟨hw,he⟩ := mem_filter.mp hw
  have hs := mem_space.mp hw
  have hv := (hf.walk (valid hs)).walk
  rw [len_map,len_eq hs] at hv
  exact mem_filter.mpr ⟨mem_space.mpr hv,he⟩

private theorem either_side {x y t : ℝ} (h : t^2 ≤ x^2 + y^2) :
    t/2 ≤ y ∨ t/2 ≤ -y ∨ t/2 ≤ -x ∨ t/2 ≤ x := by
  by_contra! e
  obtain ⟨a,b,c,d⟩ := e
  nlinarith [mul_pos (sub_pos.mpr a) (sub_pos.mpr b),mul_pos (sub_pos.mpr c) (sub_pos.mpr d)]

theorem excursion_rare (hv : 0 < v) :
    Rare (fun n w => ∃ p ∈ w, (v*n)^2 ≤ (p.1:ℝ)^2 + (p.2:ℝ)^2) := by
  have h := vertical_rare (half_pos hv)
  have g := reflect_rare h flipY_sym
  apply (h.union (g.union ((reflect_rare h cw_sym).union (reflect_rare g cw_sym)))).mono
  refine Eventually.of_forall fun n w _ he => ?_
  obtain ⟨p,hp,e⟩ := he
  have eq : v*n/2 = v/2*n := by ring
  have q := List.mem_map_of_mem (f := cw) hp
  have u := either_side e
  rw [eq] at u
  rcases u with u|u|u|u
  · exact Or.inl ⟨p,hp,u⟩
  · exact Or.inr (Or.inl ⟨_,List.mem_map_of_mem (f := flipY) hp,by simpa [flipY] using u⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_,q,by simpa [cw] using u⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_,List.mem_map_of_mem (f := flipY) q,
      by simpa [cw,flipY] using u⟩))

end Bridges

theorem sub_ballistic : SubBallistic := by
  intro v hv
  obtain ⟨c,hc,H⟩ := Bridges.excursion_rare hv
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with n hn using (chance_le_weight _ _).trans hn

end
end MarbleWalk
