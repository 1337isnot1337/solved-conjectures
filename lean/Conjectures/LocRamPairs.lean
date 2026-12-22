import Conjectures.LocRamMerge
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi

/-!
# Merging two cliques in the presence of noise

Among enough branches, some two have few pairs of the wrong colour in the tree
colouring. Many disjoint cliques in one branch then have many common neighbours
in the other, and enough of those survive the noise.
-/

namespace LocRam

open Finset

variable {T : ℕ}

/-- Two coordinates of a uniform choice from a product are independent. -/
theorem card_pair_fiber {q : ℕ} {V : Type*} [DecidableEq V] (X : Fin q → Finset V) {i i' : Fin q}
    (hne : i ≠ i') (R : V → V → Prop) [∀ u v, Decidable (R u v)] :
    #{f ∈ Fintype.piFinset X | R (f i) (f i')}*(#(X i)*#(X i')) =
      #{r ∈ X i ×ˢ X i' | R r.1 r.2}*#(Fintype.piFinset X) := by
  have fib (u v : V) (hu : u ∈ X i) (hv : v ∈ X i') :
      #{f ∈ Fintype.piFinset X | f i = u ∧ f i' = v}*(#(X i)*#(X i')) = #(Fintype.piFinset X) := by
    let Y : Fin q → Finset V := fun k => if k = i then {u} else if k = i' then {v} else X k
    have e : {f ∈ Fintype.piFinset X | f i = u ∧ f i' = v} = Fintype.piFinset Y := by
      ext f
      simp only [mem_filter, Fintype.mem_piFinset, Y]
      constructor
      · rintro ⟨h, h1, h2⟩ k
        split_ifs with h3 h4
        · rw [h3, h1]; exact mem_singleton_self _
        · rw [h4, h2]; exact mem_singleton_self _
        · exact h k
      · intro h
        have h1 : f i = u := by simpa using h i
        have h2 : f i' = v := by simpa [hne.symm] using h i'
        refine ⟨fun k => ?_, h1, h2⟩
        by_cases h3 : k = i
        · rw [h3, h1]; exact hu
        · by_cases h4 : k = i'
          · rw [h4, h2]; exact hv
          · simpa [h3, h4] using h k
    have hi' : i' ∈ (univ : Finset (Fin q)).erase i := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
    rw [e, Fintype.card_piFinset, Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ _ hi', ← mul_prod_erase _ (fun k => #(X k)) (mem_univ i),
      ← mul_prod_erase _ (fun k => #(X k)) hi']
    have : ∏ k ∈ (univ.erase i).erase i', #(Y k) = ∏ k ∈ (univ.erase i).erase i', #(X k) :=
      prod_congr rfl fun k hk => by
        have h1 := mem_erase.mp hk
        simp [Y, h1.1, (mem_erase.mp h1.2).1]
    rw [this]
    simp only [Y, ite_true, hne.symm, ite_false, card_singleton]
    ring
  have e : #{f ∈ Fintype.piFinset X | R (f i) (f i')} =
      ∑ r ∈ X i ×ˢ X i' with R r.1 r.2, #{f ∈ Fintype.piFinset X | f i = r.1 ∧ f i' = r.2} := by
    rw [card_eq_sum_card_fiberwise (f := fun f => (f i, f i')) (t := {r ∈ X i ×ˢ X i' | R r.1 r.2})]
    · refine sum_congr rfl fun r hr => congrArg card ?_
      ext f
      simp only [mem_filter, Prod.ext_iff]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · rintro ⟨h, h1, h2⟩
        exact ⟨⟨h, by rw [h1, h2]; exact (mem_filter.mp hr).2⟩, h1, h2⟩
    · intro f hf
      obtain ⟨h1, h2⟩ := mem_filter.mp hf
      have h3 := Fintype.mem_piFinset.mp h1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h3 i, h3 i'⟩, h2⟩
  rw [e, sum_mul, sum_congr rfl fun r hr => ?_, sum_const, smul_eq_mul]
  have h1 := mem_product.mp (mem_filter.mp hr).1
  exact fib r.1 r.2 h1.1 h1.2

/-- Among any lists in `q` branches, two have the right colour in all positions. -/
def TwoGood (x : Coin T → Bool) (n j q h : ℕ) (c : Bool) : Prop :=
  ∀ g : Fin q → Fin (h+1) → Leaf T, Lists T j q (h+1) g →
    ∃ i i', i ≠ i' ∧ ∀ k, col n x (g i k) (g i' k) = c

theorem noTwo_eq_zero {j q h n : ℕ} {g : Fin q → Fin (h+1) → Leaf T}
    (hg : Lists T j q (h+1) g) {c : Bool} {x : Coin T → Bool}
    (h0 : noTwo (fun e => hg.diag.joined n c e x) = 0) :
    ∃ i i', i ≠ i' ∧ ∀ k, col n x (g i k) (g i' k) = c := by
  unfold noTwo at h0
  split_ifs at h0 with h1
  · exact absurd h0 one_ne_zero
  push Not at h1
  obtain ⟨e, he, h1⟩ := h1
  obtain ⟨i, i', hne, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
  exact ⟨i, i', hne, fun k => hg.diag.of_joined hne (Bool.eq_true_of_not_eq_false h1)
    (g i k, g i' k) (mem_image.mpr ⟨k, mem_univ _, rfl⟩)⟩

/-- Some two branches have a small proportion of wrong pairs. -/
theorem base_pairs {n j q h : ℕ} {c : Bool} {x : Coin T → Bool} (hgood : TwoGood x n j q h c)
    (b : Fin q → Leaf T) (hb : ∀ i i', pre (j+1) (b i) = pre (j+1) (b i') → i = i')
    (X : Fin q → Finset (Leaf T)) (hX : ∀ i, (X i).Nonempty)
    (hXb : ∀ i, ∀ v ∈ X i, pre (j+1) v = pre (j+1) (b i)) {θ : ℝ} (t1 : θ ≤ 1)
    (hθ : (q:ℝ)^2*(1-θ)^(h+1) < 1) :
    ∃ i i', i ≠ i' ∧ (#{r ∈ X i ×ˢ X i' | col n x r.1 r.2 ≠ c} : ℝ) ≤ θ*(#(X i)*#(X i')) := by
  by_contra! hc
  let P := Fintype.piFinset X
  have hP : P.Nonempty := Fintype.piFinset_nonempty.mpr hX
  have P0 : (0:ℝ) < #P := by exact_mod_cast hP.card_pos
  let S (e : Fin q × Fin q) : Finset (Fin (h+1) → Fin q → Leaf T) :=
    if e.1 = e.2 then ∅ else
      Fintype.piFinset fun _ => {f ∈ P | col n x (f e.1) (f e.2) = c}
  have hS (e) : (#(S e) : ℝ) ≤ (1-θ)^(h+1)*(#P:ℝ)^(h+1) := by
    by_cases he : e.1 = e.2
    · simp only [S, he, ite_true, card_empty, Nat.cast_zero]
      exact mul_nonneg (pow_nonneg (by linarith) _) (by positivity)
    · simp only [S, he, ite_false, Fintype.card_piFinset_const, Nat.cast_pow]
      rw [← mul_pow]
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
      have h1 := card_pair_fiber X he fun u v => col n x u v = c
      have h2 := card_filter_add_card_filter_not (s := X e.1 ×ˢ X e.2)
        fun r => col n x r.1 r.2 = c
      rw [card_product] at h2
      have h3 := hc e.1 e.2 he
      have h1' : (#{f ∈ P | col n x (f e.1) (f e.2) = c} : ℝ)*(#(X e.1)*#(X e.2)) =
          #{r ∈ X e.1 ×ˢ X e.2 | col n x r.1 r.2 = c}*#P := by exact_mod_cast h1
      have h2' : (#{r ∈ X e.1 ×ˢ X e.2 | col n x r.1 r.2 = c} : ℝ)+
          #{r ∈ X e.1 ×ˢ X e.2 | ¬col n x r.1 r.2 = c} = #(X e.1)*#(X e.2) := by exact_mod_cast h2
      have p : (0:ℝ) < #(X e.1)*#(X e.2) := by
        have := (hX e.1).card_pos; have := (hX e.2).card_pos; positivity
      refine le_of_mul_le_mul_right ?_ p
      rw [h1']
      have h4 : (#{r ∈ X e.1 ×ˢ X e.2 | col n x r.1 r.2 = c} : ℝ) ≤
          (1-θ)*(#(X e.1)*#(X e.2)) := by linarith
      calc _ ≤ (1-θ)*(#(X e.1)*#(X e.2))*#P := mul_le_mul_of_nonneg_right h4 P0.le
        _ = _ := by ring
  have hlt : #(univ.biUnion S) < #(Fintype.piFinset fun _ : Fin (h+1) => P) := by
    have h1 : (#(univ.biUnion S) : ℝ) ≤ ∑ e, (#(S e) : ℝ) := by exact_mod_cast card_biUnion_le
    have h2 := h1.trans (sum_le_sum fun e _ => hS e)
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at h2
    rw [Fintype.card_piFinset_const, ← Nat.cast_lt (α := ℝ)]
    push_cast at h2 ⊢
    have p : (0:ℝ) < (#P:ℝ)^(h+1) := by positivity
    calc _ ≤ _ := h2
      _ = (q:ℝ)^2*(1-θ)^(h+1)*(#P:ℝ)^(h+1) := by ring
      _ < 1*(#P:ℝ)^(h+1) := mul_lt_mul_of_pos_right hθ p
      _ = _ := one_mul _
  obtain ⟨f, hf, hfS⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hf' (k i) : f k i ∈ X i := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hf k) i
  obtain ⟨i, i', hne, hr⟩ := hgood (fun i k => f k i)
    ⟨fun i k l => by rw [hXb i _ (hf' k i), hXb i _ (hf' l i)], fun i i' k l h => by
      rw [hXb i _ (hf' k i), hXb i' _ (hf' l i')] at h; exact hb _ _ h⟩
  refine hfS (mem_biUnion.mpr ⟨(i, i'), mem_univ _, ?_⟩)
  simp only [S, hne, ite_false]
  exact Fintype.mem_piFinset.mpr fun k => mem_filter.mpr ⟨Fintype.mem_piFinset.mp hf k, hr k⟩

/-- Many disjoint cliques fit in a large set. -/
theorem pack {V : Type*} [DecidableEq V] {P : Finset V → Prop} {M a : ℕ}
    (hM : ∀ S : Finset V, M ≤ #S → ∃ A ⊆ S, #A = a ∧ P A) (X : Finset V) (k : ℕ)
    (hX : M+k*a ≤ #X) :
    ∃ A : ℕ → Finset V, (∀ i < k, A i ⊆ X ∧ #(A i) = a ∧ P (A i)) ∧
      ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (A i) (A i') := by
  induction k with
  | zero => exact ⟨fun _ => ∅, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨A, h1, h2⟩ := ih (by rw [add_mul] at hX; omega)
    have h3 : #((range k).biUnion A) ≤ k*a := by
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ a fun i hi => ?_).trans (by simp))
      exact (h1 i (mem_range.mp hi)).2.1.le
    obtain ⟨B, hB, hBa, hBP⟩ := hM (X \ (range k).biUnion A) (by
      have := le_card_sdiff ((range k).biUnion A) X
      rw [add_mul] at hX; omega)
    have hd (i) (hi : i < k) : Disjoint (A i) B := by
      rw [disjoint_left]
      exact fun v hv hv' => (mem_sdiff.mp (hB hv')).2 (mem_biUnion.mpr ⟨i, mem_range.mpr hi, hv⟩)
    refine ⟨fun i => if i < k then A i else B, fun i hi => ?_, fun i hi i' hi' hne => ?_⟩
    · dsimp only; split_ifs with h
      · exact h1 i h
      · exact ⟨hB.trans sdiff_subset, hBa, hBP⟩
    · dsimp only; split_ifs with h h' h'
      · exact h2 i h i' h' hne
      · exact hd i h
      · exact (hd i' h').symm
      · omega

/-- Common neighbours of some set survive the noise. -/
def Survive (x : Coin T → Bool) (c : Bool) (a D H : ℕ) (β : ℝ) : Prop :=
  ∀ Y : Finset (Leaf T), #Y = H → ∀ A : Fin D → Finset (Leaf T), (∀ i, #(A i) = a) →
    (∀ i i', i ≠ i' → Disjoint (A i) (A i')) → (∀ i, Disjoint (A i) Y) →
    (∀ i, H ≤ 2*#{y ∈ Y | ∀ u ∈ A i, col T x u y = c}) →
    ∃ i, β*H ≤ 4*#{y ∈ Y | ∀ u ∈ A i, col (T+1) x u y = c}

theorem two_merge {j q h a s D H M k : ℕ} {c : Bool} {x : Coin T → Bool} {β θ : ℝ}
    (hgood : TwoGood x T j q h c) (hsurv : Survive x c a D H β)
    (hM : ∀ S : Finset (Leaf T), M ≤ #S → ∃ A ⊆ S, #A = a ∧ Mono (T+1) x c A)
    (b : Fin q → Leaf T) (hb : ∀ i i', pre (j+1) (b i) = pre (j+1) (b i') → i = i')
    (X : Fin q → Finset (Leaf T)) (hX : ∀ i, #(X i) = H) (H0 : 0 < H)
    (hXb : ∀ i, ∀ v ∈ X i, pre (j+1) v = pre (j+1) (b i)) (t1 : θ ≤ 1)
    (hθ : (q:ℝ)^2*(1-θ)^(h+1) < 1) (hk : M+k*a ≤ H) (hD : D+2*θ*H ≤ k) (hMb : 4*M ≤ β*H)
    (hs : s ≤ 2*a) :
    ∃ S ⊆ univ.biUnion X, #S = s ∧ Mono (T+1) x c S := by
  obtain ⟨i, i', hne, hw⟩ := base_pairs hgood b hb X
    (fun i => card_pos.mp (by rw [hX]; exact H0)) hXb t1 hθ
  rw [hX, hX] at hw
  have hdXY : Disjoint (X i) (X i') := by
    rw [disjoint_left]
    exact fun v hv hv' => hne (hb _ _ ((hXb i v hv).symm.trans (hXb i' v hv')))
  obtain ⟨A, hA, hAd⟩ := pack hM (X i) k (by rw [hX]; exact hk)
  let N (l : ℕ) := {y ∈ X i' | ∀ u ∈ A l, col T x u y = c}
  let W := {r ∈ X i ×ˢ X i' | col T x r.1 r.2 ≠ c}
  let bad := {l ∈ range k | 2*#(N l) < H}
  -- few cliques have few common neighbours
  have hbad : (#bad : ℝ) ≤ 2*θ*H := by
    have h1 (l) (hl : l ∈ bad) : H ≤ 2*#{r ∈ W | r.1 ∈ A l} := by
      have hl' := mem_filter.mp hl
      have h2 : X i' \ N l ⊆ {r ∈ W | r.1 ∈ A l}.image Prod.snd := by
        intro y hy
        obtain ⟨hy1, hy2⟩ := mem_sdiff.mp hy
        have : ¬∀ u ∈ A l, col T x u y = c := fun h => hy2 (mem_filter.mpr ⟨hy1, h⟩)
        push Not at this
        obtain ⟨u, hu, huy⟩ := this
        exact mem_image.mpr ⟨(u, y), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
          ⟨(hA l (mem_range.mp hl'.1)).1 hu, hy1⟩, huy⟩, hu⟩, rfl⟩
      have h3 := (card_le_card h2).trans card_image_le
      have h4 := le_card_sdiff (N l) (X i')
      rw [hX] at h4
      omega
    have h2 : ∑ l ∈ bad, #{r ∈ W | r.1 ∈ A l} ≤ #W := by
      rw [← card_biUnion]
      · exact card_le_card (biUnion_subset.mpr fun l _ => filter_subset _ _)
      · intro l hl l' hl' hll
        refine disjoint_left.mpr fun r hr hr' => ?_
        exact disjoint_left.mp (hAd l (mem_range.mp (mem_filter.mp hl).1) l'
          (mem_range.mp (mem_filter.mp hl').1) hll) (mem_filter.mp hr).2 (mem_filter.mp hr').2
    have h3 : #bad*H ≤ 2*#W := by
      have := card_nsmul_le_sum bad _ _ h1
      rw [smul_eq_mul, ← mul_sum] at this
      omega
    have h3' : (#bad:ℝ)*H ≤ 2*#W := by exact_mod_cast h3
    have H0' : (0:ℝ) < H := by exact_mod_cast H0
    refine le_of_mul_le_mul_right ?_ H0'
    nlinarith
  let G := {l ∈ range k | ¬2*#(N l) < H}
  have hG : D ≤ #G := by
    have h1 := card_filter_add_card_filter_not (s := range k) fun l => 2*#(N l) < H
    rw [card_range] at h1
    have h2 : (#bad:ℝ)+#G = k := by exact_mod_cast h1
    have : (D:ℝ) ≤ #G := by linarith
    exact_mod_cast this
  let e := G.orderEmbOfCardLe hG
  have he (l) : e l < k ∧ ¬2*#(N (e l)) < H := by
    have := mem_filter.mp (orderEmbOfCardLe_mem G hG l)
    exact ⟨mem_range.mp this.1, this.2⟩
  obtain ⟨l, hl⟩ := hsurv (X i') (hX i') (fun l => A (e l)) (fun l => (hA _ (he l).1).2.1)
    (fun l l' hll => hAd _ (he l).1 _ (he l').1 fun h => hll (e.injective h))
    (fun l => hdXY.mono_left (hA _ (he l).1).1) fun l => not_lt.mp (he l).2
  obtain ⟨B, hB, hBa, hBm⟩ := hM {y ∈ X i' | ∀ u ∈ A (e l), col (T+1) x u y = c} (by
    have : (4*M:ℝ) ≤ 4*#{y ∈ X i' | ∀ u ∈ A (e l), col (T+1) x u y = c} := hMb.trans hl
    have : (M:ℝ) ≤ #{y ∈ X i' | ∀ u ∈ A (e l), col (T+1) x u y = c} := by linarith
    exact_mod_cast this)
  have hAl := hA _ (he l).1
  have hBX : B ⊆ X i' := hB.trans (filter_subset _ _)
  have hAB : Disjoint (A (e l)) B := (hdXY.mono_left hAl.1).mono_right hBX
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (s := A (e l) ∪ B) (n := s) (by
    rw [card_union_of_disjoint hAB, hAl.2.1, hBa]; omega)
  have hm : Mono (T+1) x c (A (e l) ∪ B) := by
    intro u hu v hv huv
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
    · exact hAl.2.2 u hu v hv huv
    · exact (mem_filter.mp (hB hv)).2 u hu
    · rw [col_symm]; exact (mem_filter.mp (hB hu)).2 v hv
    · exact hBm u hu v hv huv
  refine ⟨S, hS.trans (union_subset (hAl.1.trans ?_) (hBX.trans ?_)), hSc, hm.subset hS⟩
  · exact subset_biUnion_of_mem X (mem_univ i)
  · exact subset_biUnion_of_mem X (mem_univ i')

end LocRam
