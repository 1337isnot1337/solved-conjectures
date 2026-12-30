import Conjectures.ErdosNathansonSimultaneousOrders.Edges
import Conjectures.ErdosNathansonSimultaneousOrders.Prob

/-!
# Thinning while preserving coverage (`thinning.md`)
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Filter MeasureTheory
open scoped ENNReal

/-- A greedy independent subfamily. -/
lemma exists_disjoint_subfamily {β : Type*} [DecidableEq β] (S : β → Finset ℕ) (b d : ℕ)
    (F : Finset β) (hb : ∀ x ∈ F, (S x).card ≤ b)
    (hd : ∀ u : ℕ, (F.filter fun x => u ∈ S x).card ≤ d) :
    ∃ G ⊆ F, (G : Set β).PairwiseDisjoint S ∧ F.card ≤ G.card * (1 + b * d) := by
  classical
  induction F using Finset.strongInduction with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, subset_rfl, by simp, by simp⟩
    set N := F.filter fun y => y = x ∨ ∃ u ∈ S x, u ∈ S y with hN
    have hxN : x ∈ N := mem_filter.2 ⟨hx, Or.inl rfl⟩
    have hsub : F \ N ⊂ F := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨sdiff_subset, fun h => ?_⟩
      rw [← h] at hx
      exact (mem_sdiff.1 hx).2 hxN
    obtain ⟨G, hG, hGd, hGc⟩ := ih _ hsub (fun y hy => hb y (mem_sdiff.1 hy).1)
      (fun u => le_trans (card_le_card (filter_subset_filter _ sdiff_subset)) (hd u))
    have hxG : x ∉ G := fun h => (mem_sdiff.1 (hG h)).2 hxN
    have hdisj : ∀ y ∈ G, Disjoint (S x) (S y) := by
      intro y hy
      refine disjoint_left.2 fun u hux huy => (mem_sdiff.1 (hG hy)).2 ?_
      exact mem_filter.2 ⟨(mem_sdiff.1 (hG hy)).1, Or.inr ⟨u, hux, huy⟩⟩
    have hNc : N.card ≤ 1 + b * d := by
      have h1 : N ⊆ insert x ((S x).biUnion fun u => F.filter fun y => u ∈ S y) := by
        intro y hy
        obtain ⟨hyF, h | ⟨u, hu, huy⟩⟩ := mem_filter.1 hy
        · exact mem_insert.2 (Or.inl h)
        · exact mem_insert.2 (Or.inr (mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨hyF, huy⟩⟩))
      have h2 : ((S x).biUnion fun u => F.filter fun y => u ∈ S y).card ≤ b * d := by
        refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ d fun u _ => hd u).trans ?_)
        exact Nat.mul_le_mul_right d (hb x hx)
      have := (card_le_card h1).trans (card_insert_le _ _)
      omega
    refine ⟨insert x G, ?_, ?_, ?_⟩
    · exact insert_subset hx (hG.trans sdiff_subset)
    · rw [coe_insert]
      exact hGd.insert fun y hy _ => hdisj y hy
    · have h1 := card_sdiff_add_card_eq_card (filter_subset (fun y => y = x ∨ ∃ u ∈ S x, u ∈ S y) F)
      rw [← hN] at h1
      rw [card_insert_of_notMem hxG, Nat.add_mul, Nat.one_mul]
      omega

/-- The vertices of an edge lying above the protected cutoff. -/
def upper (L : ℕ) (e : Finset ℕ) : Finset ℕ := e.filter fun v => L < v

/-- The random thinning: keep protected vertices and marked vertices lying on no wholly marked
reduced edge. -/
def thin (R : Set ℕ) (L : ℕ) (E : Finset ℕ → Prop) (ω : ℕ → Bool) : Set ℕ :=
  {v | v ∈ R ∧ (v ≤ L ∨ ω v = true ∧ ∀ e, E e → v ∈ e → ∃ u ∈ upper L e, ω u = false)}

lemma thin_free {R : Set ℕ} {L : ℕ} {E : Finset ℕ → Prop} {ω : ℕ → Bool} {e : Finset ℕ}
    (he : E e) (hlarge : ∃ v ∈ e, L < v) : ¬ (∀ v ∈ e, v ∈ thin R L E ω) := by
  intro h
  have hmark : ∀ u ∈ upper L e, ω u = true := by
    intro u hu
    obtain ⟨hue, huL⟩ := mem_filter.1 hu
    rcases (h u hue).2 with h1 | h1
    · omega
    · exact h1.1
  obtain ⟨v, hv, hvL⟩ := hlarge
  rcases (h v hv).2 with h1 | ⟨-, h1⟩
  · omega
  obtain ⟨u, hu, hf⟩ := h1 e he hv
  rw [hmark u hu] at hf
  exact Bool.noConfusion hf

/-- The fair coins. -/
noncomputable def fairμ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => coin (1 / 2)

instance : IsProbabilityMeasure fairμ := by unfold fairμ; infer_instance

/-- The survival rate, depending only on `w` and the degree bound `Δ`. -/
noncomputable def rate (w Δ : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (w + w * Δ * w) / (8 * (1 + (w + w * Δ * w) * (1 + w * Δ)))

lemma rate_pos (w Δ : ℕ) : 0 < rate w Δ := by unfold rate; positivity

/-- **Survival estimate.** From a disjoint family of representations containing no reduced edge,
a fixed proportion survives the thinning, except with exponentially small probability. -/
lemma survive_prob {w Δ L : ℕ} {E : Finset ℕ → Prop} {R : Set ℕ}
    (edges : ℕ → Finset (Finset ℕ)) (hedges : ∀ v ∈ R, ∀ e, E e → v ∈ e → e ∈ edges v)
    (hE : ∀ v ∈ R, ∀ e ∈ edges v, E e ∧ v ∈ e)
    (hdeg : ∀ v ∈ R, (edges v).card ≤ Δ) (hsub : ∀ e, E e → ∀ v ∈ e, v ∈ R)
    (hcard : ∀ e, E e → e.card ≤ w)
    (F : Finset (Fin w → ℕ)) (hF : DisjFam F) (hFR : ∀ x ∈ F, ∀ i, x i ∈ R)
    (hfree : ∀ x ∈ F, ∀ e, E e → ¬ upper L e ⊆ univ.image x)
    [∀ ω, DecidablePred fun x : Fin w → ℕ => ∀ i, x i ∈ thin R L E ω] :
    fairμ {ω | ((F.filter fun x => ∀ i, x i ∈ thin R L E ω).card : ℝ) < F.card * rate w Δ} ≤
      ENNReal.ofReal (Real.exp (-(F.card * rate w Δ))) := by
  classical
  set b := w + w * Δ * w with hb
  set d := 1 + w * Δ with hd
  set T1 : (Fin w → ℕ) → Finset ℕ := fun x => (univ.image x).filter fun v => L < v with hT1
  set T0 : (Fin w → ℕ) → Finset ℕ := fun x =>
    (T1 x).biUnion fun v => (edges v).biUnion fun e => upper L e \ univ.image x with hT0
  set S : (Fin w → ℕ) → Finset ℕ := fun x => T1 x ∪ T0 x with hS
  set Ev : (Fin w → ℕ) → Set (ℕ → Bool) := fun x =>
    {ω | ∀ u ∈ S x, ω u = decide (u ∈ T1 x)} with hEv
  have hT1R : ∀ x ∈ F, ∀ v ∈ T1 x, v ∈ R := by
    intro x hx v hv
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_filter.1 hv).1
    exact hFR x hx i
  have hT1c : ∀ x, (T1 x).card ≤ w := fun x =>
    (card_filter_le _ _).trans (card_image_le.trans (by simp))
  have hSc : ∀ x ∈ F, (S x).card ≤ b := by
    intro x hx
    refine (card_union_le _ _).trans (Nat.add_le_add (hT1c x) ?_)
    refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul _ _ (Δ * w) fun v hv => ?_).trans ?_
    · have hvR := hT1R x hx v hv
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ w fun e he => ?_).trans ?_)
      · exact (card_le_card sdiff_subset).trans
          ((card_filter_le _ _).trans (hcard e (hE v hvR e he).1))
      · exact Nat.mul_le_mul_right w (hdeg v hvR)
    · rw [smul_eq_mul, mul_assoc]
      exact Nat.mul_le_mul_right _ (hT1c x)
  have huniq : ∀ u : ℕ, (F.filter fun x => ∃ i, x i = u).card ≤ 1 := by
    intro u
    refine card_le_one.2 fun x hx y hy => ?_
    by_contra hne
    obtain ⟨hxF, i, hi⟩ := mem_filter.1 hx
    obtain ⟨hyF, j, hj⟩ := mem_filter.1 hy
    exact hF x hxF y hyF hne i j (hi.trans hj.symm)
  have hSd : ∀ u : ℕ, (F.filter fun x => u ∈ S x).card ≤ d := by
    intro u
    have h1 : (F.filter fun x => u ∈ S x) ⊆ (F.filter fun x => ∃ i, x i = u) ∪
        F.filter fun x => u ∈ T0 x := by
      intro x hx
      obtain ⟨hxF, h⟩ := mem_filter.1 hx
      rcases mem_union.1 h with h | h
      · obtain ⟨i, -, hi⟩ := mem_image.1 (mem_filter.1 h).1
        exact mem_union_left _ (mem_filter.2 ⟨hxF, i, hi⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hxF, h⟩)
    have h2 : (F.filter fun x => u ∈ T0 x).card ≤ w * Δ := by
      by_cases hu : u ∈ R
      swap
      · rw [filter_eq_empty_iff.2, card_empty]
        · exact Nat.zero_le _
        intro x hx h
        obtain ⟨v, hv, h⟩ := mem_biUnion.1 h
        obtain ⟨e, he, h⟩ := mem_biUnion.1 h
        exact hu (hsub e (hE v (hT1R x hx v hv) e he).1 u
          (mem_filter.1 (mem_sdiff.1 h).1).1)
      have h3 : (F.filter fun x => u ∈ T0 x) ⊆
          (edges u).biUnion fun e => e.biUnion fun v => F.filter fun x => ∃ i, x i = v := by
        intro x hx
        obtain ⟨hxF, h⟩ := mem_filter.1 hx
        obtain ⟨v, hv, h⟩ := mem_biUnion.1 h
        obtain ⟨e, he, h⟩ := mem_biUnion.1 h
        have hvR := hT1R x hxF v hv
        obtain ⟨heE, hve⟩ := hE v hvR e he
        have hue : u ∈ e := (mem_filter.1 (mem_sdiff.1 h).1).1
        obtain ⟨i, -, hi⟩ := mem_image.1 (mem_filter.1 hv).1
        exact mem_biUnion.2 ⟨e, hedges u hu e heE hue,
          mem_biUnion.2 ⟨v, hve, mem_filter.2 ⟨hxF, i, hi⟩⟩⟩
      refine (card_le_card h3).trans (card_biUnion_le.trans ?_)
      refine (sum_le_card_nsmul _ _ w fun e he => ?_).trans ?_
      · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 1 fun v _ => huniq v).trans ?_)
        rw [smul_eq_mul, mul_one]
        exact hcard e (hE u hu e he).1
      · rw [smul_eq_mul, mul_comm]
        exact Nat.mul_le_mul_left w (hdeg u hu)
    have := (card_le_card h1).trans (card_union_le _ _)
    have := huniq u
    omega
  obtain ⟨G, hGF, hGd, hGc⟩ := exists_disjoint_subfamily S b d F hSc hSd
  have hdep : ∀ x ∈ G, Depends (Ev x) (S x) := fun x _ =>
    depends_coins (S x) fun u => decide (u ∈ T1 x)
  set p : ℝ := (1 / 2 : ℝ) ^ b with hp
  have hprob : ∀ x ∈ G, p ≤ fairμ.real (Ev x) := by
    intro x hx
    have h1 : fairμ (Ev x) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (S x).card) := by
      unfold fairμ
      rw [hEv]
      dsimp only
      rw [measure_coins (fun _ : ℕ => (1 / 2 : ℝ)) (S x) fun u => decide (u ∈ T1 x),
        ENNReal.ofReal_pow (by norm_num), ← prod_const]
      refine prod_congr rfl fun u _ => ?_
      cases decide (u ∈ T1 x)
      · rw [coin_false (by norm_num) (by norm_num)]; norm_num
      · rw [coin_true (by norm_num) (by norm_num)]
    rw [measureReal_def, h1, ENNReal.toReal_ofReal (by positivity), hp]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hSc x (hGF hx))
  have hfew := measure_few_le (fun _ : ℕ => coin (1 / 2)) G Ev S hdep hGd p
    (by unfold fairμ at hprob; exact hprob)
  have e1 : ((b : ℕ) : ℝ) = (w : ℝ) + w * Δ * w := by rw [hb]; push_cast; ring
  have e2 : ((d : ℕ) : ℝ) = 1 + (w : ℝ) * Δ := by rw [hd]; push_cast; ring
  have hrate : rate w Δ = p / (8 * (1 + (b : ℝ) * d)) := by rw [rate, hp, e1, e2, hb]
  have hfinal : (F.card : ℝ) * rate w Δ ≤ G.card * p / 8 := by
    have h1 : (F.card : ℝ) ≤ G.card * (1 + (b : ℝ) * d) := by exact_mod_cast hGc
    have h2 : (0 : ℝ) < 1 + (b : ℝ) * d := by positivity
    have h3 : 0 ≤ p := by positivity
    rw [hrate, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right h1 h3]
  have hsubset : {ω | ((F.filter fun x => ∀ i, x i ∈ thin R L E ω).card : ℝ) < F.card * rate w Δ} ⊆
      {ω | ((G.filter fun x => ω ∈ Ev x).card : ℝ) < G.card * p / 2} := by
    intro ω hω
    have h0 : (G.filter fun x => ω ∈ Ev x) ⊆ F.filter fun x => ∀ i, x i ∈ thin R L E ω := by
      intro x hx
      obtain ⟨hx, hmem⟩ := mem_filter.1 hx
      have hxF := hGF hx
      refine mem_filter.2 ⟨hxF, fun i => ⟨hFR x hxF i, ?_⟩⟩
      by_cases hiL : x i ≤ L
      · exact Or.inl hiL
      have hiT : x i ∈ T1 x := mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), by omega⟩
      have hm : ω (x i) = true := by
        have := hmem (x i) (mem_union_left _ hiT)
        rwa [decide_eq_true hiT] at this
      refine Or.inr ⟨hm, fun e he hie => ?_⟩
      obtain ⟨u, hu, hunot⟩ := not_subset.1 (hfree x hxF e he)
      refine ⟨u, hu, ?_⟩
      have huT0 : u ∈ T0 x := mem_biUnion.2 ⟨x i, hiT, mem_biUnion.2
        ⟨e, hedges _ (hFR x hxF i) e he hie, mem_sdiff.2 ⟨hu, hunot⟩⟩⟩
      have huT1 : u ∉ T1 x := fun h => hunot (mem_filter.1 h).1
      have := hmem u (mem_union_right _ huT0)
      rwa [decide_eq_false huT1] at this
    have h1 : ((G.filter fun x => ω ∈ Ev x).card : ℝ) < F.card * rate w Δ :=
      lt_of_le_of_lt (by exact_mod_cast card_le_card h0) hω
    have h2 : (0 : ℝ) ≤ G.card * p := by positivity
    show ((G.filter fun x => ω ∈ Ev x).card : ℝ) < G.card * p / 2
    linarith
  have hle : fairμ.real {ω | ((F.filter fun x => ∀ i, x i ∈ thin R L E ω).card : ℝ) <
      F.card * rate w Δ} ≤ Real.exp (-(F.card * rate w Δ)) := by
    unfold fairμ
    refine (measureReal_mono hsubset (measure_ne_top _ _)).trans (hfew.trans ?_)
    exact Real.exp_le_exp.2 (neg_le_neg hfinal)
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hle

/-! ### Representations containing no edge -/

/-- There is a point of the hyperplane `∑ yᵢ = z` over `𝔽_p` avoiding few nonconstant
hyperplanes. -/
lemma exists_point {n p : ℕ} [hp : Fact p.Prime] (z : ZMod p)
    (Eq : Finset ((Fin (n + 1) → ZMod p) × ZMod p)) (hne : ∀ e ∈ Eq, ∃ i, e.1 i ≠ e.1 (Fin.last n))
    (hcard : Eq.card < p) (hn : 0 < n) :
    ∃ y : Fin (n + 1) → ZMod p, ∑ i, y i = z ∧ ∀ e ∈ Eq, ∑ i, e.1 i * y i ≠ e.2 := by
  classical
  set Y : (Fin n → ZMod p) → Fin (n + 1) → ZMod p := fun f => Fin.snoc f (z - ∑ i, f i) with hY
  have hsum : ∀ f, ∑ i, Y f i = z := by
    intro f
    simp [hY, Fin.sum_univ_castSucc]
  set bad : (Fin (n + 1) → ZMod p) × ZMod p → Finset (Fin n → ZMod p) := fun e =>
    univ.filter fun f => ∑ i, e.1 i * Y f i = e.2 with hbad
  have hbadc : ∀ e ∈ Eq, (bad e).card ≤ p ^ (n - 1) := by
    intro e he
    obtain ⟨i, hi⟩ := hne e he
    induction i using Fin.lastCases with
    | last => exact (hi rfl).elim
    | cast i0 =>
      set c : Fin n → ZMod p := fun i => e.1 i.castSucc - e.1 (Fin.last n) with hc
      have hc0 : c i0 ≠ 0 := sub_ne_zero.2 hi
      have hval : ∀ f, ∑ i, e.1 i * Y f i = ∑ i, c i * f i + e.1 (Fin.last n) * z := by
        intro f
        rw [Fin.sum_univ_castSucc]
        simp only [hY, Fin.snoc_castSucc, Fin.snoc_last, hc, sub_mul, sum_sub_distrib,
          mul_sub, mul_sum]
        ring
      have hinj : Set.InjOn (fun (f : Fin n → ZMod p) (j : {j : Fin n // j ≠ i0}) => f j)
          (bad e) := by
        intro f hf g hg h
        have h1 := (mem_filter.1 hf).2
        have h2 := (mem_filter.1 hg).2
        rw [hval] at h1 h2
        have h3 := add_right_cancel (h1.trans h2.symm)
        rw [← add_sum_erase _ _ (mem_univ i0), ← add_sum_erase _ _ (mem_univ i0)] at h3
        have h4 : ∑ j ∈ univ.erase i0, c j * f j = ∑ j ∈ univ.erase i0, c j * g j :=
          sum_congr rfl fun j hj => by
            rw [show f j = g j from congrFun h ⟨j, ne_of_mem_erase hj⟩]
        rw [h4] at h3
        have h5 := mul_left_cancel₀ hc0 (add_right_cancel h3)
        funext j
        by_cases hj : j = i0
        · rw [hj]; exact h5
        · exact congrFun h ⟨j, hj⟩
      refine (card_le_card_of_injOn _ (t := univ) (fun _ _ => mem_univ _) hinj).trans_eq ?_
      rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_fin]
  have hlt : (Eq.biUnion bad).card < (univ : Finset (Fin n → ZMod p)).card := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    refine lt_of_le_of_lt (card_biUnion_le.trans
      (sum_le_card_nsmul _ _ (p ^ (n - 1)) hbadc)) ?_
    rw [smul_eq_mul]
    calc Eq.card * p ^ (n - 1) < p * p ^ (n - 1) :=
          Nat.mul_lt_mul_of_pos_right hcard (pow_pos hp.out.pos _)
      _ = p ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  obtain ⟨f, -, hf⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨Y f, hsum f, fun e he h => hf ?_⟩
  exact mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨mem_univ _, h⟩⟩

/-- A bound for the number of linear equations to be avoided. -/
def eqBound (w K : ℕ) : ℕ := K * w ^ w + (K + w) ^ 4

/-- Residue classes modulo `m * p` on which no representation of `z` contains an edge. -/
lemma good_residues {w K J Q c m p z : ℕ} {R : Set ℕ} {D : Finset ℕ} {Λ : Finset (ℕ × ℕ)}
    (hw : 3 ≤ w) (hd : Data w K J R D Λ) (hm : 0 < m) (hp : p.Prime)
    (hcop : m.Coprime p) (hbig : eqBound w K + w + 4 < p) (r : Fin w → ℕ)
    (hz : z ≡ ∑ i, r i [MOD m]) (hH : ∀ q ∈ Λ, q.1 = w → z ≠ q.2) :
    ∃ r' : Fin w → Fin (m * p), (∀ i, (r' i : ℕ) % m = r i % m) ∧
      z ≡ ∑ i, (r' i : ℕ) [MOD m * p] ∧
      ∀ x : Fin w → ℕ, Function.Injective x → (∀ i, x i ∈ R) →
        (∀ i, x i % (m * p) = (r' i : ℕ) % (m * p)) → ∑ i, x i = z →
        ∀ e, IsEdge R Q c D Λ e → ¬ e ⊆ univ.image x := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  -- integers of small absolute value are distinct modulo `p`
  have hsmall : ∀ a b : ℤ, (a : ZMod p) = b → |a - b| < p → a = b := by
    intro a b h hlt
    have h1 : (p : ℤ) ∣ a - b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [h, sub_self]
    have := Int.eq_zero_of_abs_lt_dvd h1 hlt
    omega
  -- the equations
  set ind : Fin (n + 1) → Fin (n + 1) → ℤ := fun l j => if l = j then 1 else 0 with hind
  set coefS : (q : ℕ) → (Fin q → Fin (n + 1)) → Fin (n + 1) → ℤ :=
    fun q σ j => ∑ i, ind (σ i) j with hcoefS
  set slotC : ℕ ⊕ Fin (n + 1) → Fin (n + 1) → ℤ :=
    fun s j => Sum.elim (fun _ => 0) (fun l => ind l j) s with hslotC
  set slotV : ℕ ⊕ Fin (n + 1) → ℤ := fun s => Sum.elim (fun d : ℕ => (d : ℤ)) (fun _ => (0 : ℤ)) s with hslotV
  set coefC : (Fin 4 → ℕ ⊕ Fin (n + 1)) → Fin (n + 1) → ℤ :=
    fun s j => slotC (s 0) j + slotC (s 1) j - slotC (s 2) j - slotC (s 3) j with hcoefC
  set rhsC : (Fin 4 → ℕ ⊕ Fin (n + 1)) → ℤ :=
    fun s => slotV (s 2) + slotV (s 3) - slotV (s 0) - slotV (s 1) with hrhsC
  set slots : Finset (ℕ ⊕ Fin (n + 1)) := D.disjSum univ with hslots
  set E1 : Finset ((Fin (n + 1) → ZMod p) × ZMod p) := Λ.biUnion fun q =>
    if q.1 ≤ n + 1 then univ.image fun σ : Fin q.1 → Fin (n + 1) =>
      (fun j => (coefS q.1 σ j : ZMod p), (q.2 : ZMod p)) else ∅ with hE1
  set E2 : Finset ((Fin (n + 1) → ZMod p) × ZMod p) :=
    (Fintype.piFinset fun _ : Fin 4 => slots).image fun s =>
      (fun j => (coefC s j : ZMod p), (rhsC s : ZMod p)) with hE2
  set Eq := (E1 ∪ E2).filter fun e => ∃ i, e.1 i ≠ e.1 (Fin.last n) with hEq
  have hcard : Eq.card < p := by
    have h1 : E1.card ≤ K * (n + 1) ^ (n + 1) := by
      refine card_biUnion_le.trans ?_
      refine (sum_le_card_nsmul _ _ ((n + 1) ^ (n + 1)) fun q _ => ?_).trans
        (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hd.cardΛ)
      by_cases h : q.1 ≤ n + 1
      · rw [ite_eq_left h]
        refine card_image_le.trans ?_
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        exact Nat.pow_le_pow_right (Nat.succ_pos n) h
      · rw [ite_eq_right h]; simp
    have h2 : E2.card ≤ (K + (n + 1)) ^ 4 := by
      refine card_image_le.trans ?_
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      refine Nat.pow_le_pow_left ?_ 4
      rw [hslots, card_disjSum, card_univ, Fintype.card_fin]
      have := hd.cardD
      omega
    have h3 := (card_filter_le (E1 ∪ E2) fun e => ∃ i, e.1 i ≠ e.1 (Fin.last n)).trans
      (card_union_le _ _)
    rw [← hEq] at h3
    have : eqBound (n + 1) K = K * (n + 1) ^ (n + 1) + (K + (n + 1)) ^ 4 := rfl
    omega
  obtain ⟨y, hysum, hy⟩ := exists_point (z : ZMod p) Eq (fun e he => (mem_filter.1 he).2) hcard
    (by omega)
  have hmp : 0 < m * p := Nat.mul_pos hm hp.pos
  set r' : Fin (n + 1) → Fin (m * p) := fun i =>
    ⟨(Nat.chineseRemainder hcop (r i) (y i).val).1 % (m * p), Nat.mod_lt _ hmp⟩ with hr'
  have hr'm : ∀ i, (r' i : ℕ) ≡ r i [MOD m] := fun i =>
    ((Nat.mod_modEq _ _).of_mul_right p).trans (Nat.chineseRemainder hcop (r i) (y i).val).2.1
  have hr'p : ∀ i, ((r' i : ℕ) : ZMod p) = y i := by
    intro i
    have h1 : (r' i : ℕ) ≡ (y i).val [MOD p] :=
      ((Nat.mod_modEq _ _).of_mul_left m).trans (Nat.chineseRemainder hcop (r i) (y i).val).2.2
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 h1, ZMod.natCast_zmod_val]
  refine ⟨r', fun i => hr'm i, ?_, fun x hxinj hxR hxmod hxsum e he hsub => ?_⟩
  · rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    refine ⟨hz.trans ?_, ?_⟩
    · exact (Finset.sum_nat_mod _ _ _).trans
        ((congrArg (· % m) (sum_congr rfl fun i _ => (hr'm i).symm)).trans
          (Finset.sum_nat_mod _ _ _).symm)
    · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum]
      simp only [hr'p, hysum]
  have hxy : ∀ i, (x i : ZMod p) = y i := by
    intro i
    have h1 : x i ≡ (r' i : ℕ) [MOD m * p] := hxmod i
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 (h1.of_mul_left m), hr'p]
  -- an integral relation satisfied by `x` with nonconstant coefficients is impossible
  have hkill : ∀ (a : Fin (n + 1) → ℤ) (t : ℤ),
      ((fun j => (a j : ZMod p)), (t : ZMod p)) ∈ E1 ∪ E2 → ∑ j, a j * (x j : ℤ) = t →
      (∃ i, (a i : ZMod p) ≠ a (Fin.last n)) → False := by
    intro a t hmem heq hne
    refine hy _ (mem_filter.2 ⟨hmem, hne⟩) ?_
    have := congrArg (fun u : ℤ => (u : ZMod p)) heq
    push_cast at this
    simp only [hxy] at this
    exact this
  have hsumind : ∀ l : Fin (n + 1), ∑ j, ind l j * (x j : ℤ) = x l := by
    intro l; simp [hind, ite_mul]
  have hsumind1 : ∀ l : Fin (n + 1), ∑ j, ind l j = 1 := by
    intro l; simp [hind]
  rcases he with ⟨q, hq, v, hv, hvs, rfl⟩ | ⟨a, b, c', d, ⟨ha, hb, hc, hdd⟩, hs, hac, had, he⟩
  · -- a forbidden sum
    have hql := hd.list q hq
    have : ∀ i, ∃ j, x j = v i := by
      intro i
      obtain ⟨j, -, hj⟩ := mem_image.1 (hsub (mem_image_of_mem v (mem_univ i)))
      exact ⟨j, hj⟩
    choose σ hσ using this
    have heq : ∑ j, coefS q.1 σ j * (x j : ℤ) = q.2 := by
      simp only [hcoefS, sum_mul]
      rw [sum_comm]
      simp only [hsumind]
      rw [← hvs]; push_cast; exact sum_congr rfl fun i _ => by rw [hσ]
    refine hkill (coefS q.1 σ) q.2 (mem_union_left _ (mem_biUnion.2 ⟨q, hq, ?_⟩)) heq ?_
    · rw [ite_eq_left hql.2.1]
      exact mem_image.2 ⟨σ, mem_univ _, by push_cast; rfl⟩
    by_contra hcon
    push Not at hcon
    have hb : ∀ j, 0 ≤ coefS q.1 σ j ∧ coefS q.1 σ j ≤ ((n + 1 : ℕ) : ℤ) := by
      intro j
      refine ⟨sum_nonneg fun i _ => by simp only [hind]; split <;> omega, ?_⟩
      refine (sum_le_sum (g := fun _ => (1 : ℤ)) fun i _ => by
        simp only [hind]; split <;> omega).trans ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast hql.2.1
    have hall : ∀ j, coefS q.1 σ j = coefS q.1 σ (Fin.last n) := by
      intro j
      refine hsmall _ _ (hcon j) ?_
      have h1 := hb j
      have h2 := hb (Fin.last n)
      rw [abs_lt]; omega
    have htot : ∑ j, coefS q.1 σ j = (q.1 : ℤ) := by
      simp only [hcoefS]
      rw [sum_comm]
      simp [hsumind1]
    rw [sum_congr rfl fun j _ => hall j, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at htot
    set k := coefS q.1 σ (Fin.last n) with hk
    have hk0 : 0 ≤ k := (hb (Fin.last n)).1
    have h1 : (0 : ℤ) < q.1 := by exact_mod_cast hql.1
    have h2 : (q.1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hql.2.1
    have h3 : 0 < k := by
      rcases hk0.lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at htot; omega
    have h4 : k ≤ 1 := by
      by_contra h
      have := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ k by omega)
        (show (0 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) by positivity)
      omega
    have hk1 : k = 1 := by omega
    have hqw : q.1 = n + 1 := by
      rw [hk1, mul_one] at htot
      exact_mod_cast htot.symm
    refine hH q hq hqw ?_
    have h1 : ∑ j, coefS q.1 σ j * (x j : ℤ) = ((∑ j, x j : ℕ) : ℤ) := by
      push_cast
      exact sum_congr rfl fun j _ => by rw [hall j, hk1, one_mul]
    rw [heq, hxsum] at h1
    exact_mod_cast h1.symm
  · -- a collision
    have hslot : ∀ u ∈ (↑D ∪ R : Set ℕ), u = a ∨ u = b ∨ u = c' ∨ u = d →
        ∃ s ∈ slots, Sum.elim (fun d => d) x s = u ∧ (∀ l, s = Sum.inr l → x l = u) ∧
          (∀ t, s = Sum.inl t → t = u ∧ u ∈ D) := by
      intro u hu hor
      rcases hu with hu | hu
      · exact ⟨Sum.inl u, inl_mem_disjSum.2 hu, rfl, fun l h => (Sum.inl_ne_inr h).elim,
          fun t h => ⟨(Sum.inl.inj h).symm, hu⟩⟩
      · obtain ⟨l, -, hl⟩ := mem_image.1 (hsub ((he u).2 ⟨hu, hor⟩))
        exact ⟨Sum.inr l, inr_mem_disjSum.2 (mem_univ _), hl,
          fun l' h => by rw [← Sum.inr.inj h]; exact hl, fun t h => (Sum.inr_ne_inl h).elim⟩
    obtain ⟨sa, hsa, va, ra, la⟩ := hslot a ha (Or.inl rfl)
    obtain ⟨sb, hsb, vb, rb, lb⟩ := hslot b hb (Or.inr (Or.inl rfl))
    obtain ⟨sc, hsc, vc, rc, lc⟩ := hslot c' hc (Or.inr (Or.inr (Or.inl rfl)))
    obtain ⟨sd, hsd, vd, rd, ld⟩ := hslot d hdd (Or.inr (Or.inr (Or.inr rfl)))
    set s : Fin 4 → ℕ ⊕ Fin (n + 1) := ![sa, sb, sc, sd] with hs'
    have hsplit : ∀ (t : ℕ ⊕ Fin (n + 1)) (u : ℕ), Sum.elim (fun d => d) x t = u →
        (∑ j, slotC t j * (x j : ℤ)) + slotV t = u := by
      intro t u h
      cases t with
      | inl v => simp [hslotC, hslotV, ← h]
      | inr l => simp [hslotC, hslotV, hsumind, ← h]
    have heq : ∑ j, coefC s j * (x j : ℤ) = rhsC s := by
      have h1 := hsplit sa a va
      have h2 := hsplit sb b vb
      have h3 := hsplit sc c' vc
      have h4 := hsplit sd d vd
      have h5 : (a : ℤ) + b = c' + d := by exact_mod_cast hs
      have h6 : ∑ j, coefC s j * (x j : ℤ) = (∑ j, slotC sa j * (x j : ℤ)) +
          (∑ j, slotC sb j * (x j : ℤ)) - (∑ j, slotC sc j * (x j : ℤ)) -
          (∑ j, slotC sd j * (x j : ℤ)) := by
        rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        show (slotC sa j + slotC sb j - slotC sc j - slotC sd j) * (x j : ℤ) = _
        ring
      have h7 : rhsC s = slotV sc + slotV sd - slotV sa - slotV sb := rfl
      omega
    have hsmem : s ∈ Fintype.piFinset fun _ : Fin 4 => slots := by
      rw [Fintype.mem_piFinset]
      intro i
      fin_cases i <;> assumption
    refine hkill (coefC s) (rhsC s) (mem_union_right _ (mem_image.2 ⟨s, hsmem, rfl⟩)) heq ?_
    by_contra hcon
    push Not at hcon
    have hb01 : ∀ t j, 0 ≤ slotC t j ∧ slotC t j ≤ 1 := by
      intro t j
      cases t with
      | inl v => simp [hslotC]
      | inr l => simp only [hslotC, Sum.elim_inr, hind]; split <;> omega
    have hsame : ∀ j, coefC s j = slotC sa j + slotC sb j - slotC sc j - slotC sd j :=
      fun _ => rfl
    have hall : ∀ j, coefC s j = coefC s (Fin.last n) := by
      intro j
      refine hsmall _ _ (hcon j) ?_
      have h : ∀ j, -2 ≤ coefC s j ∧ coefC s j ≤ 2 := by
        intro j
        have := hb01 sa j
        have := hb01 sb j
        have := hb01 sc j
        have := hb01 sd j
        rw [hsame]
        omega
      have h1 := h j
      have h2 := h (Fin.last n)
      rw [abs_lt]; omega
    have hzero : ∀ j, coefC s j = 0 := by
      have htot : ∑ j, coefC s j = (∑ j, slotC sa j) + (∑ j, slotC sb j) -
          (∑ j, slotC sc j) - (∑ j, slotC sd j) := by
        simp only [hsame, sum_sub_distrib, sum_add_distrib]
      have h01 : ∀ t, 0 ≤ ∑ j, slotC t j ∧ ∑ j, slotC t j ≤ 1 := by
        intro t
        cases t with
        | inl v => simp [hslotC]
        | inr l => simp [hslotC, hsumind1]
      rw [sum_congr rfl fun j _ => hall j, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul] at htot
      have := h01 sa
      have := h01 sb
      have := h01 sc
      have := h01 sd
      intro j
      rw [hall j]
      set k := coefC s (Fin.last n)
      have h3 : (3 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hw
      rcases lt_trichotomy k 0 with h | h | h
      · have := mul_le_mul h3 (show (1 : ℤ) ≤ -k by omega) (by omega) (by positivity)
        rw [mul_neg] at this
        omega
      · exact h
      · have := mul_le_mul h3 (show (1 : ℤ) ≤ k by omega) (by omega) (by positivity)
        omega
    -- the variable terms cancel, so the collision is trivial
    have hcancel : ∀ j, slotC sa j + slotC sb j = slotC sc j + slotC sd j := by
      intro j
      have h := hzero j
      rw [hsame] at h
      omega
    have hz0 : ∀ (u : ℕ ⊕ Fin (n + 1)) l, u ≠ Sum.inr l → slotC u l = 0 := by
      intro u l hu
      cases u with
      | inl v => simp [hslotC]
      | inr l' =>
        have : l' ≠ l := fun e => hu (by rw [e])
        simp [hslotC, hind, this]
    have h1l : ∀ l : Fin (n + 1), slotC (Sum.inr l) l = 1 := by
      intro l; simp [hslotC, hind]
    have hmatch : ∀ l, sa = Sum.inr l ∨ sb = Sum.inr l → sc = Sum.inr l ∨ sd = Sum.inr l := by
      intro l h
      have h1 := hcancel l
      by_contra hcon
      push Not at hcon
      rw [hz0 sc l hcon.1, hz0 sd l hcon.2] at h1
      have := (hb01 sa l).1
      have := (hb01 sb l).1
      rcases h with h | h <;> rw [h, h1l] at h1 <;> omega
    cases hA : sa with
    | inr l =>
      rcases hmatch l (Or.inl hA) with h | h
      · exact hac ((ra l hA).symm.trans (rc l h))
      · exact had ((ra l hA).symm.trans (rd l h))
    | inl t =>
      cases hB : sb with
      | inr l =>
        have hbl := rb l hB
        rcases hmatch l (Or.inr hB) with h | h
        · have : b = c' := hbl.symm.trans (rc l h)
          exact had (by omega)
        · have : b = d := hbl.symm.trans (rd l h)
          exact hac (by omega)
      | inl t' =>
        -- `a, b ∈ D`, so all four lie in `D`
        have hD : ∀ (u : ℕ ⊕ Fin (n + 1)), u = sc ∨ u = sd → ∃ v, u = Sum.inl v := by
          intro u hu
          cases u with
          | inl v => exact ⟨v, rfl⟩
          | inr l =>
            have h1 := hcancel l
            rw [hz0 sa l (by rw [hA]; exact Sum.inl_ne_inr),
              hz0 sb l (by rw [hB]; exact Sum.inl_ne_inr)] at h1
            have := (hb01 sc l).1
            have := (hb01 sd l).1
            rcases hu with h | h <;> rw [← h, h1l] at h1 <;> omega
        obtain ⟨tc, htc⟩ := hD sc (Or.inl rfl)
        obtain ⟨td, htd⟩ := hD sd (Or.inr rfl)
        rcases hd.sidon a (Or.inl (la t hA).2) b (Or.inl (lb t' hB).2) c' (Or.inl (lc tc htc).2)
          d (Or.inl (ld td htd).2) hs with ⟨h, -⟩ | ⟨h, -⟩
        exacts [hac h, had h]

end ErdosNathansonSimultaneousOrders
