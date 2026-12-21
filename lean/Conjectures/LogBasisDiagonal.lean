import Conjectures.LogBasisNested

/-!
Diagonal selection: take the k-th set only after its count is on the required
side for every subsequent target. Nesting controls the entire prefix at n.
Relative to any fixed earlier set, only a finite prefix can be lost or gained
on the other side. This costs at most two ordered pairs per changed point.
-/

namespace LogBasis
open Finset Filter Real
open scoped Classical Topology
noncomputable section

theorem diagonal_index (P : ℕ → ℕ → Prop) (h : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ i : ℕ → ℕ, Monotone i ∧ Tendsto i atTop atTop ∧ ∀ᶠ n in atTop, P (i n) n := by
  choose K hK using fun k => eventually_atTop.mp (h k)
  let i := fun n => Nat.findGreatest (fun k => K k ≤ n) n
  refine ⟨i, ?_, tendsto_atTop.mpr ?_, ?_⟩
  · intro n m hnm
    by_cases hz : i n = 0
    · rw [hz]; exact Nat.zero_le _
    have hk : K (i n) ≤ n :=
      Nat.findGreatest_of_ne_zero (P := fun k => K k ≤ n) (n := n) rfl hz
    have hi : i n ≤ n := Nat.findGreatest_le n
    exact Nat.le_findGreatest (P := fun k => K k ≤ m) (hi.trans hnm) (hk.trans hnm)
  · intro k
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (K k)] with n hn hk
    exact Nat.le_findGreatest (P := fun i => K i ≤ n) hn hk
  filter_upwards [eventually_ge_atTop (K 0)] with n hn
  exact hK _ _ (Nat.findGreatest_spec (P := fun k => K k ≤ n) (Nat.zero_le n) hn)

theorem prefix_ratio {A B : Set ℕ} {n : ℕ} (hn : 1 < n)
    (h : ∀ x ≤ n, x ∈ A → x ∈ B) : ratio A n ≤ ratio B n := by
  unfold ratio
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_))
    (log_nonneg (by exact_mod_cast hn.le))
  intro p hp
  obtain ⟨hs, hx, hy⟩ := mem_filter.mp hp
  have he := mem_antidiagonal.mp hs
  exact mem_filter.mpr ⟨hs, h _ (by omega) hx, h _ (by omega) hy⟩

theorem finite_loss {A B : Set ℕ} {K : ℕ} (h : ∀ x ≥ K, x ∈ A → x ∈ B) (n : ℕ) :
    (pairs A n).card ≤ (pairs B n).card + 2*K := by
  let T := pairs A n \ pairs B n
  have ht : T.card ≤ (range (2*K)).card := by
    let index := fun p : ℕ × ℕ => if p.1 < K then 2*p.1 else 2*p.2+1
    apply card_le_card_of_injOn index
    · intro p hp
      obtain ⟨ha, hb⟩ := mem_sdiff.mp hp
      obtain ⟨hs, hx, hy⟩ := mem_filter.mp ha
      have ho : p.1 < K ∨ p.2 < K := by
        by_contra! hh
        exact hb (mem_filter.mpr ⟨hs, h _ hh.1 hx, h _ hh.2 hy⟩)
      apply mem_range.mpr
      unfold index
      split <;> omega
    intro p hp q hq e
    have hs : p.1 + p.2 = n := mem_antidiagonal.mp (mem_filter.mp (mem_sdiff.mp hp).1).1
    have ht' : q.1 + q.2 = n := mem_antidiagonal.mp (mem_filter.mp (mem_sdiff.mp hq).1).1
    unfold index at e
    apply Prod.ext <;> split_ifs at e <;> omega
  rw [card_range] at ht
  have hsub : (pairs A n).card ≤ T.card + (pairs B n).card := card_le_card_sdiff_add_card
  omega

theorem eventual_ratio {A B : Set ℕ} (h : ∀ᶠ x in atTop, x ∈ A → x ∈ B) :
    ∃ error : ℕ → ℝ, Tendsto error atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ratio A n ≤ ratio B n + error n := by
  obtain ⟨K, hk⟩ := eventually_atTop.mp h
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨fun n => ((2*K:ℕ):ℝ) / log n, tendsto_const_nhds.div_atTop ht, ?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  unfold ratio
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast finite_loss hk n) hn.le

theorem diagonal {up : Bool} {c : ℝ} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 c))
    (hs : ∀ k, if up then b k < c else c < b k) {M : ℕ → Set ℕ}
    (hp : ∀ k, ∀ x ∈ M k, 0 < x)
    (ht : ∀ k, Tendsto (ratio (M k)) atTop (𝓝 (b k)))
    (hm : ∀ k, Along up (M k) (M (k+1))) :
    ∃ A : Set ℕ, (∀ x ∈ A, 0 < x) ∧ Tendsto (ratio A) atTop (𝓝 c) ∧
      ∀ᶠ n in atTop, Along up (ratio A n) c := by
  have hf (k : ℕ) : ∀ᶠ n in atTop, Along up (ratio (M k) n) c := by
    cases up
    · exact ((ht k).eventually (lt_mem_nhds (show c < b k from hs k))).mono fun _ h => le_of_lt h
    exact ((ht k).eventually (gt_mem_nhds (show b k < c from hs k))).mono fun _ h => le_of_lt h
  obtain ⟨i, hi, htop, hg⟩ := diagonal_index _ hf
  let A := {x | x ∈ M (i x)}
  have hside : ∀ᶠ n in atTop, Along up (ratio A n) c := by
    filter_upwards [hg, eventually_gt_atTop 1] with n hn h1
    cases up
    · have ha : Antitone M := antitone_nat_of_succ_le hm
      exact le_trans (show c ≤ ratio (M (i n)) n from hn)
        (prefix_ratio (B := A) h1 fun _ hx hx' => ha (hi hx) hx')
    have ha : Monotone M := monotone_nat_of_le_succ hm
    exact le_trans (prefix_ratio (A := A) (B := M (i n)) h1 fun _ hx hx' => ha (hi hx) hx')
      (show ratio (M (i n)) n ≤ c from hn)
  refine ⟨A, fun x hx => hp (i x) x hx, tendsto_order.mpr ⟨?_, ?_⟩, hside⟩
  · intro a ha
    cases up
    · exact hside.mono fun _ hn => ha.trans_le hn
    obtain ⟨k, hk⟩ := (hb.eventually (lt_mem_nhds ha)).exists
    have hmo : Monotone M := monotone_nat_of_le_succ hm
    obtain ⟨err, he, h⟩ := eventual_ratio (A := M k) (B := A)
      ((htop.eventually_ge_atTop k).mono fun _ hx hx' => hmo hx hx')
    have ht' := ((ht k).sub he).eventually (lt_mem_nhds (show a < b k - 0 by simpa using hk))
    filter_upwards [h, ht'] with n hn h'
    have : a < ratio (M k) n - err n := h'
    linarith
  intro a ha
  cases up
  · obtain ⟨k, hk⟩ := (hb.eventually (gt_mem_nhds ha)).exists
    have hmo : Antitone M := antitone_nat_of_succ_le hm
    obtain ⟨err, he, h⟩ := eventual_ratio (A := A) (B := M k)
      ((htop.eventually_ge_atTop k).mono fun _ hx hx' => hmo hx hx')
    have ht' := ((ht k).add he).eventually (gt_mem_nhds (show b k + 0 < a by simpa using hk))
    filter_upwards [h, ht'] with n hn h'
    exact hn.trans_lt h'
  exact hside.mono fun _ hn => lt_of_le_of_lt hn ha

end
end LogBasis
