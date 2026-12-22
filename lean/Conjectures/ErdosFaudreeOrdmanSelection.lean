import Conjectures.ErdosFaudreeOrdmanPackTable

/-! A finite greedy argument for selecting disjoint high neighbors.
Choose a vertex of maximum price per unit rate and remove its closed
neighborhood. Its price covers all contributions just removed. -/

namespace ErdosFaudreeOrdmanRectangle.Packing
open Finset
open scoped Classical
noncomputable section

variable {I C D : Type} {S : C → Finset I}

private theorem greedy (R : I → I → Prop) (t : Finset I) (rate value price : I → ℝ)
    (sym : ∀ i j, R i j → R j i) (refl : ∀ i ∈ t, R i i)
    (hr : ∀ i, 0 ≤ rate i) (hv : ∀ i ∈ t, 0 ≤ value i)
    (cap : ∀ i ∈ t, (∑ j ∈ t.filter (R i), rate j) * value i ≤ price i)
    (u : Finset I) (hu : u ⊆ t) :
    ∃ b ⊆ u, (∀ j ∈ b, ∀ k ∈ b, j ≠ k → ¬R j k) ∧
      ∑ j ∈ u, rate j * value j ≤ ∑ j ∈ b, price j := by
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    rcases u.eq_empty_or_nonempty with he|hn
    · exact ⟨∅,empty_subset _,by simp,by simp [he]⟩
    obtain ⟨i,hi,top⟩ := exists_max_image u value hn
    let N := u.filter (R i)
    have ni : i ∈ N := mem_filter.mpr ⟨hi,refl i (hu hi)⟩
    have sub : N ⊆ u := filter_subset _ _
    obtain ⟨b,hb,hfree,hpay⟩ := ih (u \ N) (sdiff_ssubset sub ⟨i,ni⟩)
      (sdiff_subset.trans hu)
    have outside (j : I) (hj : j ∈ b) : ¬R i j := by
      obtain ⟨hj',hn'⟩ := mem_sdiff.mp (hb hj)
      exact fun h => hn' (mem_filter.mpr ⟨hj',h⟩)
    have hnot : i ∉ b := fun h => (mem_sdiff.mp (hb h)).2 ni
    refine ⟨insert i b,insert_subset hi (hb.trans sdiff_subset),?_,?_⟩
    · intro j hj k hk ne
      rcases mem_insert.mp hj with he|hj'
      · subst j
        exact outside k ((mem_insert.mp hk).resolve_left (Ne.symm ne))
      rcases mem_insert.mp hk with he|hk'
      · subst k
        exact fun h => outside j hj' (sym _ _ h)
      exact hfree j hj' k hk' ne
    have charge : ∑ j ∈ N, rate j * value j ≤ price i := by
      calc
        _ ≤ ∑ j ∈ N, rate j * value i :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (top j (sub hj)) (hr j)
        _ = (∑ j ∈ N, rate j) * value i := (sum_mul _ _ _).symm
        _ ≤ _ := (mul_le_mul_of_nonneg_right
          (sum_le_sum_of_subset_of_nonneg (filter_subset_filter (R i) hu)
            (fun j _ _ => hr j)) (hv i (hu hi))).trans (cap i (hu hi))
    rw [sum_insert hnot,← sum_sdiff sub,add_comm (price i)]
    exact add_le_add hpay charge

theorem reverse {i j : I} (h : meet S i j) : meet S j i := by
  obtain ⟨c,hi,hj⟩ := h
  exact ⟨c,hj,hi⟩

variable {Y : I → I → ℝ}

theorem high_meet (h : Dual S Y) {i j : I} (hp : 0 < excess Y i j) : meet S i j := by
  apply h.present
  intro he
  simp [excess,he] at hp

theorem excess_nn (Y : I → I → ℝ) (i j : I) : 0 ≤ excess Y i j := le_max_left _ _
theorem negative_nn (Y : I → I → ℝ) (i j : I) : 0 ≤ negative Y i j := le_max_left _ _

theorem excess_sym (h : Dual S Y) (i j : I) : excess Y i j = excess Y j i := by
  rw [excess,excess,h.sym i j]

private theorem rate_product (h : Dual S Y) {i j k : I} (hm : meet S j k)
    (hj : 0 < excess Y i j) (hk : 0 < excess Y i k) :
    Real.sqrt (excess Y i k) * Real.sqrt (excess Y i j) ≤ negative Y j k := by
  rw [excess_sym h i j] at hj ⊢
  rw [excess_sym h i k] at hk ⊢
  have ht := h.high_pair hm hj hk
  nlinarith [Real.sq_sqrt hj.le,Real.sq_sqrt hk.le,
    sq_nonneg (Real.sqrt (excess Y j i) - Real.sqrt (excess Y k i))]

variable [Fintype I] {x : I → ℝ}

def off (Y : I → I → ℝ) (x : I → ℝ) (i : I) :=
  ∑ k, if k = i then 0 else negative Y i k * x k

theorem off_nn (Y : I → I → ℝ) (hx : ∀ i, 0 < x i) (i : I) : 0 ≤ off Y x i := by
  refine sum_nonneg fun k _ => ?_
  split
  · exact le_rfl
  exact mul_nonneg (negative_nn _ _ _) (hx k).le

def share (Y : I → I → ℝ) (x : I → ℝ) (i j : I) :=
  x j * excess Y i j / (x j * excess Y i j + off Y x j)

private theorem rate_bound (h : Dual S Y) (hx : ∀ i, 0 < x i) (i j : I)
    (hj : 0 < excess Y i j) :
    (∑ k ∈ (univ.filter fun k => 0 < excess Y i k).filter (meet S j),
      x k * Real.sqrt (excess Y i k)) * Real.sqrt (excess Y i j) ≤
      x j * excess Y i j + off Y x j := by
  have diag : x j * excess Y i j = ∑ k, if k = j then x k * excess Y i k else 0 := by simp
  rw [sum_mul,sum_filter,sum_filter,diag,off,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  by_cases he : k = j
  · subst k
    have hm : meet S j j := by
      obtain ⟨c,_,hc⟩ := high_meet h hj
      exact ⟨c,hc,hc⟩
    simp [hj,hm,mul_assoc,Real.mul_self_sqrt hj.le]
  simp only [ite_eq_right he,zero_add]
  split
  · rename_i hk
    split
    · rename_i hm
      rw [mul_assoc,mul_comm (negative Y j k)]
      exact mul_le_mul_of_nonneg_left (rate_product h hm hj hk) (hx k).le
    exact mul_nonneg (negative_nn _ _ _) (hx k).le
  exact mul_nonneg (negative_nn _ _ _) (hx k).le

variable [Fintype D] {v : I → D → ℝ} {L : I → I → ℝ} {H : I → ℝ} {τ : ℝ}

theorem Data.select (a : Data S v L H τ) (h : Dual S Y) (hx : ∀ i, 0 < x i) (i : I) :
    ∑ j, L i j * share Y x i j ≤ H i := by
  let t := univ.filter fun j => 0 < excess Y i j
  let rate (j : I) := x j * Real.sqrt (excess Y i j)
  let value (j : I) := Real.sqrt (excess Y i j) * L i j /
    (x j * excess Y i j + off Y x j)
  have ht (j : I) (hj : j ∈ t) : 0 < excess Y i j := (mem_filter.mp hj).2
  have meet' (j : I) (hj : j ∈ t) : meet S j j := by
    obtain ⟨c,_,hc⟩ := high_meet h (ht j hj)
    exact ⟨c,hc,hc⟩
  have hr (j : I) : 0 ≤ rate j := mul_nonneg (hx j).le (Real.sqrt_nonneg _)
  have hd (j : I) (hj : j ∈ t) : 0 < x j * excess Y i j + off Y x j :=
    add_pos_of_pos_of_nonneg (mul_pos (hx j) (ht j hj)) (off_nn Y hx j)
  have hv (j : I) (hj : j ∈ t) : 0 ≤ value j :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (a.price _ _)) (hd j hj).le
  have hc (j : I) (hj : j ∈ t) :
      (∑ k ∈ t.filter (meet S j), rate k) * value j ≤ L i j := by
    unfold value
    rw [← mul_div_assoc,div_le_iff₀ (hd j hj),← mul_assoc,mul_comm (L i j)]
    exact mul_le_mul_of_nonneg_right (rate_bound h hx i j (ht j hj)) (a.price _ _)
  obtain ⟨B,hB,hf,hpay⟩ := greedy (meet S) t rate value (L i)
    (fun _ _ => reverse) meet' hr hv hc t (Subset.refl _)
  have he (j : I) : L i j * share Y x i j = rate j * value j := by
    unfold share rate value
    rw [← mul_div_assoc,← mul_div_assoc]
    congr 1
    calc
      _ = L i j * (x j * Real.sqrt (excess Y i j)^2) := by rw [Real.sq_sqrt (excess_nn Y i j)]
      _ = _ := by ring
  refine le_trans ?_ (hpay.trans (a.cap i B (fun j hj => high_meet h (ht _ (hB hj))) hf))
  rw [show (∑ j ∈ t, rate j * value j) = ∑ j ∈ t, L i j * share Y x i j from
    sum_congr rfl fun j _ => (he j).symm]
  exact (sum_subset (subset_univ t) fun j _ hj => by
    have hz := (excess_nn Y i j).antisymm (le_of_not_gt fun hp => hj (mem_filter.mpr ⟨mem_univ _,hp⟩))
    simp [share,← hz]).ge

end
end ErdosFaudreeOrdmanRectangle.Packing
