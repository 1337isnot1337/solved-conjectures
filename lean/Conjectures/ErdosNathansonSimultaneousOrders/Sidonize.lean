import Conjectures.ErdosNathansonSimultaneousOrders.Manyreps
import Mathlib.Data.Finset.Sort

/-!
# Removing pair collisions from the random set, and the sparse sets for `w ≥ 4`
-/

namespace ErdosNathansonSimultaneousOrders

open MeasureTheory Filter Finset
open scoped ENNReal

/-- Almost surely all large targets have at least `(log z) ^ 3 / 2` disjoint balanced
representations in the random set. -/
lemma ae_many {α : ℝ} {n q : ℕ} (hn : 3 ≤ n) (hq : 0 < q) (hα0 : 0 < α) (hα1 : α < 1)
    (h1 : 1 < ((n + 1 : ℕ) : ℝ) * α) (r : Fin (n + 1) → ℕ) :
    ∀ᵐ ω ∂resμ α, ∀ᶠ z : ℕ in atTop, z ≡ ∑ i, r i [MOD q] →
      ∃ F : Finset (Fin (n + 1) → ℕ), Real.log z ^ 3 / 2 ≤ F.card ∧
        BalancedFam (randSet ω) q r z F := by
  classical
  set E : ℕ → ℕ → Set (ℕ → Bool) := fun z b =>
    ⋃ k : Fin n → Fin (spacing n z / q),
      inc (univ.image (bkTuple q z (spacing n z) b r k)) with hE
  set bad : ℕ → Set (ℕ → Bool) := fun z => {ω | BlockOK q n z (spacing n z) (nblocks z)
    (spacing n z / q) ∧ (((range (nblocks z)).filter fun b => ω ∈ E z b).card : ℝ) <
      (nblocks z : ℝ) * (1 / 2) / 2} with hbad
  have hbadle : ∀ᶠ z : ℕ in atTop, resμ α (bad z) ≤ ENNReal.ofReal (1 / (z : ℝ) ^ 2) := by
    have hlog : ∀ᶠ z : ℕ in atTop, (8 : ℝ) ≤ Real.log z :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 8
    filter_upwards [eventually_params n q hn hq hα1 h1 (2 * n * 8 ^ (n + 1) + 4), hlog,
      eventually_gt_atTop 0] with z hz hl hz0
    obtain ⟨hok, hsm, hμ⟩ := hz
    have hpos : (0 : ℝ) ≤ 2 * n * 8 ^ (n + 1) := by positivity
    have hsm' := le_trans (by linarith : (2 : ℝ) * n * 8 ^ (n + 1) ≤ 2 * n * 8 ^ (n + 1) + 4) hsm
    have hμ' := le_trans (by linarith : (2 : ℝ) + 2 ≤ 2 * n * 8 ^ (n + 1) + 4) hμ
    set L := nblocks z with hL
    set δ := spacing n z with hδ
    set h := δ / q with hh
    have hdisj : ((range L : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun b => (univ : Finset (Fin n → Fin h)).biUnion fun k =>
          univ.image (bkTuple q z δ b r k)) := by
      intro b hb b' hb' hne
      refine disjoint_left.2 fun x hx hx' => hne ?_
      obtain ⟨k, -, hk⟩ := mem_biUnion.1 hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 hk
      obtain ⟨k', -, hk'⟩ := mem_biUnion.1 hx'
      obtain ⟨j, -, he⟩ := mem_image.1 hk'
      exact (bk_distinct hok r (mem_range.1 hb) (mem_range.1 hb') k k' i j he.symm).1
    have hdep : ∀ b ∈ range L, Depends (E z b) ((univ : Finset (Fin n → Fin h)).biUnion
        fun k => univ.image (bkTuple q z δ b r k)) := by
      intro b _ ω ω' hω hmem
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hmem
      refine Set.mem_iUnion.2 ⟨k, depends_inc _ ω ω' (fun x hx => hω x ?_) hk⟩
      exact mem_biUnion.2 ⟨k, mem_univ _, hx⟩
    have hfew := measure_few_le (fun x : ℕ => coin ((x : ℝ) ^ (α - 1))) (range L) (E z) _ hdep
      hdisj (1 / 2) (fun b hb => block_prob hα0 hα1 hok r (mem_range.1 hb) hμ' hsm')
    rw [card_range] at hfew
    have hle : (resμ α).real (bad z) ≤ Real.exp (-(L * (1 / 2) / 8)) := by
      refine le_trans (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)) hfew
      exact hω.2
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
    have hz' : (0 : ℝ) < z := by exact_mod_cast hz0
    have hceil : 2 * Real.log z ^ 3 ≤ (L : ℝ) := by rw [hL]; exact Nat.le_ceil _
    have h64 : 64 * Real.log z ≤ Real.log z ^ 3 := by
      have : (64 : ℝ) ≤ Real.log z ^ 2 := by nlinarith
      calc 64 * Real.log z ≤ Real.log z ^ 2 * Real.log z :=
            mul_le_mul_of_nonneg_right this (by linarith)
        _ = _ := by ring
    have h3 : Real.exp (-(2 * Real.log z)) = 1 / (z : ℝ) ^ 2 := by
      rw [Real.exp_neg, one_div]
      congr 1
      rw [show 2 * Real.log z = Real.log z + Real.log z by ring, Real.exp_add,
        Real.exp_log hz', sq]
    rw [← h3, Real.exp_le_exp]
    linarith
  have hsum : Summable fun z : ℕ => 1 / (z : ℝ) ^ 2 := Real.summable_one_div_nat_pow.2 one_lt_two
  filter_upwards [ae_eventually_notMem_of_le (μ := resμ α) bad _ hsum hbadle] with ω hω
  filter_upwards [hω, eventually_params n q hn hq hα1 h1 1] with z hz hp hmod
  obtain ⟨hok, hp1, -⟩ := hp
  set L := nblocks z with hL
  set δ := spacing n z with hδ
  set h := δ / q with hh
  set G := (range L).filter fun b => ω ∈ E z b with hG
  have hGcard : (L : ℝ) * (1 / 2) / 2 ≤ G.card := by
    by_contra hc
    exact hz ⟨hok, not_le.1 hc⟩
  have hex : ∀ b ∈ G, ∃ k : Fin n → Fin h, ω ∈ inc (univ.image (bkTuple q z δ b r k)) := by
    intro b hb
    exact Set.mem_iUnion.1 (mem_filter.1 hb).2
  have hh0 : 0 < h := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have : (1 : ℝ) ≤ (h : ℝ) * ((z : ℝ) / (2 * (n + 1 : ℕ))) ^ (α - 1) := hp1
    rw [h0, Nat.cast_zero, zero_mul] at this
    linarith
  have : Nonempty (Fin n → Fin h) := ⟨fun _ => ⟨0, hh0⟩⟩
  choose! kk hkk using hex
  refine ⟨G.image fun b => bkTuple q z δ b r (kk b), ?_, ?_, ?_⟩
  · rw [card_image_of_injOn]
    · have hceil : 2 * Real.log z ^ 3 ≤ (L : ℝ) := by rw [hL]; exact Nat.le_ceil _
      linarith
    · intro b hb b' hb' he
      exact (bk_distinct hok r (mem_range.1 (mem_filter.1 hb).1)
        (mem_range.1 (mem_filter.1 hb').1) (kk b) (kk b') 0 0 (congrFun he 0)).1
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
    have hbL := mem_range.1 (mem_filter.1 hb).1
    have F := bk_facts hok r hbL (kk b)
    refine ⟨bk_isRep hok r hmod hbL (kk b) fun i => ?_, F.2.2.2.2⟩
    refine ⟨?_, hkk b hb _ (mem_image_of_mem _ (mem_univ _))⟩
    have := (F.2.2.2.2 i).1
    have hz4 := hok.hz
    rcases Nat.eq_zero_or_pos (bkTuple q z δ b r (kk b) i) with h0 | h0
    · rw [h0, Nat.mul_zero] at this; omega
    · exact h0
  · intro x hx y hy hne i j he
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
    obtain ⟨b', hb', rfl⟩ := mem_image.1 hy
    have := (bk_distinct hok r (mem_range.1 (mem_filter.1 hb).1)
      (mem_range.1 (mem_filter.1 hb').1) (kk b) (kk b') i j he).1
    exact hne (by rw [this])

/-! ### Damaged tuples -/

/-- A completion of a balanced tuple of `w` main entries by `m` auxiliary entries which witnesses
a pair collision in positions `σ`, with the auxiliary positions `ρ` prescribed by `val`. -/
def IsComp (w z m : ℕ) (σ : Fin 4 → Fin (w + m)) (ρ : Finset (Fin m)) (val : Fin m → ℕ)
    (v : Fin (w + m) → ℕ) : Prop :=
  Function.Injective v ∧ (∀ l, 0 < v l ∧ w * v l ≤ 2 * z) ∧
  (∀ i : Fin w, z ≤ 2 * w * v (Fin.castAdd m i)) ∧ ∑ i : Fin w, v (Fin.castAdd m i) = z ∧
  v (σ 0) + v (σ 1) = v (σ 2) + v (σ 3) ∧ (∀ a ∈ ρ, v (Fin.natAdd w a) = val a) ∧
  (∃ i0 : Fin w, σ 0 = Fin.castAdd m i0) ∧ σ 2 ≠ σ 0 ∧ σ 3 ≠ σ 0

def freePos (w : ℕ) {m : ℕ} (ρ : Finset (Fin m)) : Finset (Fin (w + m)) :=
  univ \ ρ.image (Fin.natAdd w)

def compSupp (w : ℕ) {m : ℕ} (ρ : Finset (Fin m)) (v : Fin (w + m) → ℕ) : Finset ℕ :=
  (freePos w ρ).image v

lemma castAdd_mem_freePos {w m : ℕ} (ρ : Finset (Fin m)) (i : Fin w) :
    Fin.castAdd m i ∈ freePos w ρ := by
  refine mem_sdiff.2 ⟨mem_univ _, fun h => ?_⟩
  obtain ⟨a, -, ha⟩ := mem_image.1 h
  have := congrArg Fin.val ha
  have hi := i.2
  simp at this
  omega

/-- The expected number of completions is `O(z ^ -(2 - (w + 3) α))`. -/
lemma comp_weight_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {w z m : ℕ} (hw : 4 ≤ w) (hz : 0 < z)
    (hm : m ≤ 3) (σ : Fin 4 → Fin (w + m)) (ρ : Finset (Fin m)) (val : Fin m → ℕ)
    (F : Finset (Fin (w + m) → ℕ)) (hF : ∀ v ∈ F, IsComp w z m σ ρ val v) :
    ∑ v ∈ F, ∏ x ∈ compSupp w ρ v, (x : ℝ) ^ (α - 1) ≤
      (((z : ℝ) / (2 * w)) ^ (α - 1)) ^ 2 * (((2 * z : ℕ) : ℝ) ^ α / α) ^ (w + 1) := by
  classical
  set p1 : ℝ := ((z : ℝ) / (2 * w)) ^ (α - 1) with hp1
  set S1 : ℝ := ((2 * z : ℕ) : ℝ) ^ α / α with hS
  have hS1 : 1 ≤ S1 := by
    rw [hS, le_div_iff₀ hα0, one_mul]
    exact hα1.le.trans (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ 2 * z by omega)) hα0.le)
  have hp10 : 0 ≤ p1 := Real.rpow_nonneg (by positivity) _
  rcases F.eq_empty_or_nonempty with rfl | ⟨v0, hv0⟩
  · simp only [sum_empty]; positivity
  obtain ⟨-, -, -, -, -, -, ⟨i0, hi0⟩, h20, h30⟩ := hF v0 hv0
  -- a second main position with a smaller coefficient
  obtain ⟨k, hk0, hk1⟩ : ∃ k : Fin w, Fin.castAdd m k ≠ σ 0 ∧ Fin.castAdd m k ≠ σ 1 := by
    by_contra hc
    push Not at hc
    have : (univ.image (Fin.castAdd m : Fin w → Fin (w + m))) ⊆ {σ 0, σ 1} := by
      intro x hx
      obtain ⟨k, -, rfl⟩ := mem_image.1 hx
      rw [mem_insert, mem_singleton]
      by_cases h : Fin.castAdd m k = σ 0
      exacts [Or.inl h, Or.inr (hc k h)]
    have h1 := card_le_card this
    rw [card_image_of_injective _ (Fin.castAdd_injective w m), card_univ, Fintype.card_fin] at h1
    have h2 : ({σ 0, σ 1} : Finset (Fin (w + m))).card ≤ 2 := card_le_two
    omega
  set a := σ 0 with ha
  set b : Fin (w + m) := Fin.castAdd m k with hb
  have hab : a ≠ b := Ne.symm hk0
  have haf : a ∈ freePos w ρ := by rw [hi0]; exact castAdd_mem_freePos _ _
  have hbf : b ∈ freePos w ρ := castAdd_mem_freePos _ _
  set G := ((freePos w ρ).erase a).erase b with hG
  have hGcard : G.card ≤ w + 1 := by
    have h1 : (freePos w ρ).card ≤ w + m := by
      refine (card_le_univ _).trans_eq (Fintype.card_fin _)
    have h2 := card_erase_of_mem (show b ∈ (freePos w ρ).erase a from
      mem_erase.2 ⟨hab.symm, hbf⟩)
    have h3 := card_erase_of_mem haf
    rw [← hG] at h2
    omega
  set g : (Fin (w + m) → ℕ) → (∀ l ∈ G, ℕ) := fun v l _ => v l with hg
  have hcoef : ∀ u v : Fin (w + m) → ℕ, IsComp w z m σ ρ val u → IsComp w z m σ ρ val v →
      (∀ l, l ≠ a → l ≠ b → u l = v l) → u = v := by
    intro u v hu hv hoff
    have hsum := hu.2.2.2.1.trans hv.2.2.2.1.symm
    have hcol : (u (σ 0) : ℤ) + u (σ 1) - u (σ 2) - u (σ 3) =
        (v (σ 0) : ℤ) + v (σ 1) - v (σ 2) - v (σ 3) := by
      have e1 := hu.2.2.2.2.1
      have e2 := hv.2.2.2.2.1
      omega
    have h2a : σ 2 ≠ a := h20
    have h3a : σ 3 ≠ a := h30
    have hΔm : (u a : ℤ) - v a + ((u b : ℤ) - v b) = 0 := by
      rw [hi0] at hab ⊢
      have hik : i0 ≠ k := fun h => hab (by rw [h])
      rw [← add_sum_erase _ _ (mem_univ i0), ← add_sum_erase _ _ (mem_univ i0),
        ← add_sum_erase _ _ (mem_erase.2 ⟨hik.symm, mem_univ k⟩),
        ← add_sum_erase _ _ (mem_erase.2 ⟨hik.symm, mem_univ k⟩)] at hsum
      have hrest : ∑ l ∈ (univ.erase i0).erase k, u (Fin.castAdd m l) =
          ∑ l ∈ (univ.erase i0).erase k, v (Fin.castAdd m l) := by
        refine sum_congr rfl fun l hl => ?_
        obtain ⟨h1, h2, -⟩ := by
          simpa only [mem_erase] using hl
        refine hoff _ (fun h => h2 ?_) (fun h => h1 ?_)
        · exact Fin.castAdd_injective w m (h.trans hi0)
        · exact Fin.castAdd_injective w m h
      rw [hrest, ← hb] at hsum
      omega
    have hother : ∀ j : Fin 4, σ j ≠ a → σ j ≠ b → u (σ j) = v (σ j) := fun j h1 h2 => hoff _ h1 h2
    have hua : u a = v a := by
      have e0 : σ 0 = a := rfl
      have d1 : σ 1 = a ∨ σ 1 ≠ a := em _
      rw [e0] at hcol
      have c1 : (u (σ 1) : ℤ) - v (σ 1) =
          if σ 1 = a then (u a : ℤ) - v a else 0 := by
        split_ifs with h
        · rw [h]
        · rw [hother 1 h (Ne.symm hk1), sub_self]
      have c2 : ∀ j : Fin 4, σ j ≠ a → (u (σ j) : ℤ) - v (σ j) =
          if σ j = b then (u b : ℤ) - v b else 0 := by
        intro j hj
        split_ifs with h
        · rw [h]
        · rw [hother j hj h, sub_self]
      have c3 := c2 2 h2a
      have c4 := c2 3 h3a
      split_ifs at c1 c3 c4 <;> omega
    funext l
    by_cases hla : l = a
    · rw [hla]; exact hua
    by_cases hlb : l = b
    · rw [hlb]; omega
    exact hoff l hla hlb
  have hinj : Set.InjOn g F := by
    intro u hu v hv h
    refine hcoef u v (hF u hu) (hF v hv) fun l hla hlb => ?_
    by_cases hl : l ∈ freePos w ρ
    · exact congrFun (congrFun h l) (mem_erase.2 ⟨hlb, mem_erase.2 ⟨hla, hl⟩⟩)
    · have : l ∈ ρ.image (Fin.natAdd w) := by
        by_contra h'
        exact hl (mem_sdiff.2 ⟨mem_univ _, h'⟩)
      obtain ⟨c, hc, rfl⟩ := mem_image.1 this
      rw [(hF u hu).2.2.2.2.2.1 c hc, (hF v hv).2.2.2.2.2.1 c hc]
  have hmainle : ∀ v ∈ F, ∀ i : Fin w, ((v (Fin.castAdd m i) : ℕ) : ℝ) ^ (α - 1) ≤ p1 := by
    intro v hv i
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast (hF v hv).2.2.1 i
  have hterm : ∀ v ∈ F, ∏ x ∈ compSupp w ρ v, (x : ℝ) ^ (α - 1) ≤
      p1 ^ 2 * ∏ x ∈ G.attach, (g v x.1 x.2 : ℝ) ^ (α - 1) := by
    intro v hv
    have h1 : ∏ x ∈ compSupp w ρ v, (x : ℝ) ^ (α - 1) =
        ∏ l ∈ freePos w ρ, (v l : ℝ) ^ (α - 1) :=
      prod_image (hF v hv).1.injOn
    rw [h1, ← mul_prod_erase _ _ haf,
      ← mul_prod_erase _ _ (mem_erase.2 ⟨hab.symm, hbf⟩), ← hG, ← mul_assoc, sq,
      prod_attach G (fun l => (v l : ℝ) ^ (α - 1))]
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (hmainle v hv k) (bias_nonneg _ _) hp10)
      (prod_nonneg fun _ _ => bias_nonneg _ _)
    rw [hi0]; exact hmainle v hv i0
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← sum_image (f := fun y : ∀ l ∈ G, ℕ => ∏ x ∈ G.attach, (y x.1 x.2 : ℝ) ^ (α - 1)) hinj]
  have hsub : F.image g ⊆ G.pi fun _ => range (2 * z + 1) := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hy
    refine mem_pi.2 fun l _ => mem_range.2 ?_
    have h1 := ((hF v hv).2.1 l).2
    have h2 : v l ≤ w * v l := Nat.le_mul_of_pos_left _ (by omega)
    show v l < 2 * z + 1
    omega
  refine (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => prod_nonneg fun _ _ => bias_nonneg _ _)).trans ?_
  rw [← prod_sum G (fun _ => range (2 * z + 1)) (fun _ x => (x : ℝ) ^ (α - 1)), prod_const]
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => bias_nonneg _ _)
    (sum_rpow_le hα0 hα1 (2 * z)) _).trans ?_
  exact pow_le_pow_right₀ hS1 hGcard

/-- Almost surely, for large `z`, no `k` completions have disjoint free supports. -/
lemma ae_no_completions {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {w : ℕ} (hw : 4 ≤ w)
    (h3 : ((w + 3 : ℕ) : ℝ) * α < 2) :
    ∃ k : ℕ, ∀ᵐ ω ∂resμ α, ∀ᶠ z : ℕ in atTop, ∀ m ≤ 3, ∀ σ : Fin 4 → Fin (w + m),
      ∀ ρ : Finset (Fin m), ∀ val : Fin m → Fin (2 * z + 1),
      ¬ ∃ f : Fin k → (Fin (w + m) → ℕ),
        (∀ a, IsComp w z m σ ρ (fun i => val i) (f a) ∧ ω ∈ inc (compSupp w ρ (f a))) ∧
        Pairwise fun a b => Disjoint (compSupp w ρ (f a)) (compSupp w ρ (f b)) := by
  classical
  set η : ℝ := 2 - ((w + 3 : ℕ) : ℝ) * α with hη
  have hη0 : 0 < η := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (6 / η)
  have hkη : 6 < (k : ℝ) * η := (div_lt_iff₀ hη0).1 hk
  refine ⟨k, ?_⟩
  set bad : ∀ z m : ℕ, (Fin 4 → Fin (w + m)) → Finset (Fin m) → (Fin m → Fin (2 * z + 1)) →
      Set (ℕ → Bool) := fun z m σ ρ val => {ω | ∃ f : Fin k → (Fin (w + m) → ℕ),
        (∀ a, IsComp w z m σ ρ (fun i => val i) (f a) ∧ ω ∈ inc (compSupp w ρ (f a))) ∧
        Pairwise fun a b => Disjoint (compSupp w ρ (f a)) (compSupp w ρ (f b))} with hbad
  set C : ℝ := ((2 * (w : ℝ)) ^ (1 - α)) ^ 2 * ((2 : ℝ) ^ α / α) ^ (w + 1) with hC
  have hwR : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hone : ∀ z : ℕ, 0 < z → ∀ m ≤ 3, ∀ σ ρ val,
      resμ α (bad z m σ ρ val) ≤ ENNReal.ofReal ((C * (z : ℝ) ^ (-η)) ^ k) := by
    intro z hz m hm σ ρ val
    have hzR : (0 : ℝ) < z := by exact_mod_cast hz
    let A := {v : Fin (w + m) → ℕ // IsComp w z m σ ρ (fun i => val i) v}
    have hsub : bad z m σ ρ val ⊆ {ω | ∃ f : Fin k → A,
        Pairwise (fun a b => Disjoint (compSupp w ρ (f a).1) (compSupp w ρ (f b).1)) ∧
          ∀ a, ω ∈ inc (compSupp w ρ (f a).1)} := by
      rintro ω ⟨f, hf, hd⟩
      exact ⟨fun a => ⟨f a, (hf a).1⟩, hd, fun a => (hf a).2⟩
    have hsum : ∑' v : A, resμ α (inc (compSupp w ρ v.1)) ≤
        ENNReal.ofReal (C * (z : ℝ) ^ (-η)) := by
      refine ENNReal.summable.tsum_le_of_sum_le fun F => ?_
      simp only [resμ_inc hα1]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => prod_nonneg fun _ _ => bias_nonneg _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← sum_image (s := F) (g := Subtype.val)
        (f := fun v => ∏ x ∈ compSupp w ρ v, (x : ℝ) ^ (α - 1)) Subtype.val_injective.injOn]
      refine (comp_weight_le hα0 hα1 hw hz hm σ ρ (fun i => val i) _ (fun v hv => by
        obtain ⟨u, -, rfl⟩ := mem_image.1 hv; exact u.2)).trans (le_of_eq ?_)
      have e1 : (((z : ℝ) / (2 * w)) ^ (α - 1)) =
          (2 * (w : ℝ)) ^ (1 - α) * (z : ℝ) ^ (α - 1) := by
        rw [Real.div_rpow hzR.le (by positivity), div_eq_mul_inv, mul_comm,
          ← Real.rpow_neg (by positivity), neg_sub]
      have e2 : (((2 * z : ℕ) : ℝ) ^ α / α) = (2 : ℝ) ^ α / α * (z : ℝ) ^ α := by
        push_cast
        rw [Real.mul_rpow zero_le_two hzR.le]; ring
      have e3 : (z : ℝ) ^ (-η) = ((z : ℝ) ^ (α - 1)) ^ 2 * ((z : ℝ) ^ α) ^ (w + 1) := by
        rw [← Real.rpow_mul_natCast hzR.le, ← Real.rpow_mul_natCast hzR.le, ← Real.rpow_add hzR]
        congr 1; rw [hη]; push_cast; ring
      rw [e1, e2, e3, hC]
      simp only [mul_pow]
      ring
    refine (measure_mono hsub).trans ?_
    have := measure_disjoint_le (fun x : ℕ => coin ((x : ℝ) ^ (α - 1)))
      (fun v : A => inc (compSupp w ρ v.1)) (fun v => compSupp w ρ v.1)
      (fun v => depends_inc _) k
    refine this.trans ((pow_le_pow_left₀ zero_le hsum k).trans_eq ?_)
    rw [← ENNReal.ofReal_pow (by positivity)]
  -- union over all patterns, root positions and root values
  set N : ℕ := ∑ m ∈ range 4, Fintype.card (Fin 4 → Fin (w + m)) * 2 ^ m with hN
  set badz : ℕ → Set (ℕ → Bool) := fun z =>
    ⋃ m ∈ range 4, ⋃ σ : Fin 4 → Fin (w + m), ⋃ ρ : Finset (Fin m),
      ⋃ val : Fin m → Fin (2 * z + 1), bad z m σ ρ val with hbadz
  have hbound : ∀ z : ℕ, 0 < z → resμ α (badz z) ≤
      ENNReal.ofReal (N * (3 * (z : ℝ)) ^ 3 * (C * (z : ℝ) ^ (-η)) ^ k) := by
    intro z hz
    have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
    set T : ℝ := (C * (z : ℝ) ^ (-η)) ^ k with hT
    have hT0 : 0 ≤ T := pow_nonneg (mul_nonneg hC0 (Real.rpow_nonneg (by positivity) _)) _
    have h1 : ∀ m ∈ range 4, resμ α (⋃ σ : Fin 4 → Fin (w + m), ⋃ ρ : Finset (Fin m),
        ⋃ val : Fin m → Fin (2 * z + 1), bad z m σ ρ val) ≤
        ((Fintype.card (Fin 4 → Fin (w + m)) * 2 ^ m : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal ((3 * (z : ℝ)) ^ 3 * T) := by
      intro m hm
      have hm3 : m ≤ 3 := by have := mem_range.1 hm; omega
      have h2 : ∀ (σ : Fin 4 → Fin (w + m)) (ρ : Finset (Fin m)),
          resμ α (⋃ val : Fin m → Fin (2 * z + 1), bad z m σ ρ val) ≤
            ENNReal.ofReal ((3 * (z : ℝ)) ^ 3 * T) := by
        intro σ ρ
        refine (measure_iUnion_fintype_le _ _).trans ?_
        refine (sum_le_sum fun val _ => hone z hz m hm3 σ ρ val).trans ?_
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hT0)
        push_cast
        have h3z : (2 : ℝ) * z + 1 ≤ 3 * z := by linarith
        exact (pow_le_pow_left₀ (by positivity) h3z m).trans
          (pow_le_pow_right₀ (by linarith) hm3)
      refine (measure_iUnion_fintype_le _ _).trans ?_
      have h4 : ∀ σ : Fin 4 → Fin (w + m), resμ α (⋃ ρ : Finset (Fin m),
          ⋃ val : Fin m → Fin (2 * z + 1), bad z m σ ρ val) ≤
          ((2 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((3 * (z : ℝ)) ^ 3 * T) := by
        intro σ
        refine (measure_iUnion_fintype_le _ _).trans ((sum_le_sum fun ρ _ => h2 σ ρ).trans_eq ?_)
        rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
      refine (sum_le_sum fun σ _ => h4 σ).trans_eq ?_
      rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
    refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum h1).trans_eq ?_)
    rw [← sum_mul, ← Nat.cast_sum, ← hN, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
  set D : ℝ := N * 27 * C ^ k with hD
  have hsum : Summable fun z : ℕ => D * (1 / (z : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
  have hle : ∀ᶠ z : ℕ in atTop, resμ α (badz z) ≤ ENNReal.ofReal (D * (1 / (z : ℝ) ^ 2)) := by
    filter_upwards [eventually_gt_atTop 0] with z hz
    refine (hbound z hz).trans (ENNReal.ofReal_le_ofReal ?_)
    have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
    have hz0 : (0 : ℝ) < z := by linarith
    have h1 : (z : ℝ) ^ 3 * ((z : ℝ) ^ (-η)) ^ k ≤ 1 / (z : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_right_comm, ← pow_add,
        ← Real.rpow_mul_natCast hz0.le, ← Real.rpow_natCast (z : ℝ) (3 + 2),
        ← Real.rpow_add hz0]
      refine Real.rpow_le_one_of_one_le_of_nonpos hzR ?_
      push_cast
      nlinarith
    calc (N : ℝ) * (3 * (z : ℝ)) ^ 3 * (C * (z : ℝ) ^ (-η)) ^ k
        = D * ((z : ℝ) ^ 3 * ((z : ℝ) ^ (-η)) ^ k) := by rw [hD, mul_pow C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by rw [hD]; positivity)
  filter_upwards [ae_eventually_notMem_of_le (μ := resμ α) badz _ hsum hle] with ω hω
  filter_upwards [hω] with z hz m hm σ ρ val hex
  refine hz ?_
  refine Set.mem_biUnion (show m ∈ range 4 from mem_range.2 (by omega)) ?_
  exact Set.mem_iUnion.2 ⟨σ, Set.mem_iUnion.2 ⟨ρ, Set.mem_iUnion.2 ⟨val, hex⟩⟩⟩

/-- The bound on the number of completions with disjoint main entries and `f` free auxiliary
positions. -/
def compBound (K : ℕ) : ℕ → ℕ
  | 0 => K
  | f + 1 => K + 3 * K * compBound K f

lemma compBound_mono (K : ℕ) : Monotone (compBound K) := by
  refine monotone_nat_of_le_succ fun f => ?_
  induction f with
  | zero => exact Nat.le_add_right _ _
  | succ f ih =>
    show K + 3 * K * compBound K f ≤ K + 3 * K * compBound K (f + 1)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _

lemma comp_family_le {w z k : ℕ} (hw : 0 < w) (V : Set ℕ)
    (hbad : ∀ m ≤ 3, ∀ σ : Fin 4 → Fin (w + m), ∀ ρ : Finset (Fin m),
      ∀ val : Fin m → Fin (2 * z + 1),
      ¬ ∃ f : Fin k → (Fin (w + m) → ℕ),
        (∀ a, IsComp w z m σ ρ (fun i => val i) (f a) ∧ ∀ x ∈ compSupp w ρ (f a), x ∈ V) ∧
        Pairwise fun a b => Disjoint (compSupp w ρ (f a)) (compSupp w ρ (f b)))
    {m : ℕ} (hm : m ≤ 3) (σ : Fin 4 → Fin (w + m)) :
    ∀ (f : ℕ) (ρ : Finset (Fin m)), m - ρ.card = f → ∀ (val : Fin m → ℕ)
      (F : Finset (Fin (w + m) → ℕ)),
      (∀ v ∈ F, IsComp w z m σ ρ val v ∧ ∀ x ∈ compSupp w ρ v, x ∈ V) →
      (∀ u ∈ F, ∀ v ∈ F, u ≠ v → ∀ i j : Fin w, u (Fin.castAdd m i) ≠ v (Fin.castAdd m j)) →
      F.card ≤ compBound (k * (w + 3)) f := by
  classical
  intro f
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro ρ hf val F hF hdis
    set K := k * (w + 3) with hK
    rcases F.eq_empty_or_nonempty with rfl | ⟨v0, hv0⟩
    · simp
    -- root values actually used
    set val' : Fin m → Fin (2 * z + 1) := fun a =>
      if h : val a < 2 * z + 1 then ⟨val a, h⟩ else ⟨0, by omega⟩ with hval'
    have hcomp : ∀ v, IsComp w z m σ ρ val v → IsComp w z m σ ρ (fun i => val' i) v := by
      intro v hv
      refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, fun a ha => ?_,
        hv.2.2.2.2.2.2⟩
      have h1 := hv.2.2.2.2.2.1 a ha
      have h2 := (hv.2.1 (Fin.natAdd w a)).2
      have h3 : v (Fin.natAdd w a) ≤ w * v (Fin.natAdd w a) := Nat.le_mul_of_pos_left _ hw
      have h4 : val a < 2 * z + 1 := by omega
      simp only [hval', dite_eq_left h4]
      exact h1
    obtain ⟨U, hUc, hU⟩ := exists_hitting (A := Fin (w + m) → ℕ) (F : Set (Fin (w + m) → ℕ))
      (compSupp w ρ) (w + 3) k
      (fun v _ => card_image_le.trans ((card_le_univ _).trans (by
        rw [Fintype.card_fin]; omega)))
      (fun ⟨g, hg, hd⟩ => hbad m hm σ ρ val'
        ⟨g, fun a => ⟨hcomp _ (hF _ (hg a)).1, (hF _ (hg a)).2⟩, hd⟩)
    rw [← hK] at hUc
    set F1 := F.filter fun v => ∃ i : Fin w, v (Fin.castAdd m i) ∈ U with hF1
    set F2 := fun (a : Fin m) (u : ℕ) => F.filter fun v => v (Fin.natAdd w a) = u with hF2
    have hcover : F ⊆ F1 ∪ (univ \ ρ).biUnion fun a => U.biUnion fun u => F2 a u := by
      intro v hv
      obtain ⟨u, hu, hus⟩ := hU v hv
        ⟨v (Fin.castAdd m ⟨0, hw⟩), mem_image_of_mem _ (castAdd_mem_freePos _ _)⟩
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hus
      rw [mem_union]
      induction l using Fin.addCases with
      | left i => exact Or.inl (mem_filter.2 ⟨hv, i, hu⟩)
      | right a =>
        refine Or.inr (mem_biUnion.2 ⟨a, mem_sdiff.2 ⟨mem_univ _, fun ha => ?_⟩,
          mem_biUnion.2 ⟨_, hu, mem_filter.2 ⟨hv, rfl⟩⟩⟩)
        exact (mem_sdiff.1 hl).2 (mem_image_of_mem _ ha)
    have h1 : F1.card ≤ U.card := by
      have : ∀ v ∈ F1, ∃ u ∈ U, ∃ i : Fin w, v (Fin.castAdd m i) = u := by
        intro v hv
        obtain ⟨i, hi⟩ := (mem_filter.1 hv).2
        exact ⟨_, hi, i, rfl⟩
      choose! g hgU hg using this
      refine card_le_card_of_injOn g hgU fun v hv v' hv' he => ?_
      by_contra hne
      obtain ⟨i, hi⟩ := hg v hv
      obtain ⟨j, hj⟩ := hg v' hv'
      exact hdis v (mem_filter.1 hv).1 v' (mem_filter.1 hv').1 hne i j (by rw [hi, hj, he])
    have h2 : ∀ a ∈ univ \ ρ, ∀ u : ℕ, (F2 a u).card ≤ compBound K (f - 1) := by
      intro a ha u
      have haρ := (mem_sdiff.1 ha).2
      have hcard : ρ.card < m := by
        have := card_lt_card (ssubset_univ_iff.2 (show ρ ≠ univ from fun h => haρ (by
          rw [h]; exact mem_univ a)))
        simpa using this
      have hf' : m - (insert a ρ).card = f - 1 := by
        rw [card_insert_of_notMem haρ]; omega
      refine ih (f - 1) (by omega) (insert a ρ) hf' (Function.update val a u) (F2 a u) ?_
        (fun v hv v' hv' => hdis v (mem_filter.1 hv).1 v' (mem_filter.1 hv').1)
      intro v hv
      obtain ⟨hvF, hvu⟩ := mem_filter.1 hv
      obtain ⟨hc, hsupp⟩ := hF v hvF
      refine ⟨⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, fun a' ha' => ?_,
        hc.2.2.2.2.2.2⟩, fun x hx => hsupp x ?_⟩
      · rcases mem_insert.1 ha' with rfl | ha''
        · rw [Function.update_self]; exact hvu
        · rw [Function.update_of_ne (fun h => by subst h; exact haρ ha'')]
          exact hc.2.2.2.2.2.1 a' ha''
      · obtain ⟨l, hl, rfl⟩ := mem_image.1 hx
        refine mem_image_of_mem _ (mem_sdiff.2 ⟨mem_univ _, fun h => ?_⟩)
        exact (mem_sdiff.1 hl).2 (image_subset_image (subset_insert _ _) h)
    have h3 : ((univ \ ρ).biUnion fun a => U.biUnion fun u => F2 a u).card ≤
        f * (U.card * compBound K (f - 1)) := by
      refine card_biUnion_le.trans ?_
      refine (sum_le_card_nsmul _ _ (U.card * compBound K (f - 1)) fun a ha => ?_).trans ?_
      · refine card_biUnion_le.trans ?_
        exact (sum_le_card_nsmul _ _ _ fun u _ => h2 a ha u).trans_eq (by simp)
      · rw [card_univ_sdiff, Fintype.card_fin, hf, smul_eq_mul]
    have htot := (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h3))
    refine htot.trans ?_
    cases f with
    | zero => simpa [compBound] using hUc
    | succ g =>
      have hg3 : g + 1 ≤ 3 := by omega
      show U.card + (g + 1) * (U.card * compBound K (g + 1 - 1)) ≤ K + 3 * K * compBound K g
      rw [Nat.add_sub_cancel, mul_assoc 3]
      exact Nat.add_le_add hUc (Nat.mul_le_mul hg3 (Nat.mul_le_mul_right _ hUc))

end ErdosNathansonSimultaneousOrders
