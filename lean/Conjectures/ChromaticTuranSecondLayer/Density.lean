import Conjectures.ChromaticTuranSecondLayer.Moves
import Conjectures.GtzExpansionMatching.Extremal

/-!
# Few vertices of a dense saturated graph have no twin

The list bound and the initial density estimate of the finite reductions.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- In a saturated graph two nonadjacent vertices have an `(r-1)`-clique of common neighbors. -/
lemma Saturated.exists_clique {r : ℕ} {G : SimpleGraph V} (hs : Saturated r G)
    (hc : G.CliqueFree (r + 1)) {u y : V} (hne : u ≠ y) (huy : ¬ G.Adj u y) :
    ∃ D : Finset V, G.IsNClique (r - 1) D ∧ ∀ w ∈ D, G.Adj u w ∧ G.Adj y w := by
  set H := G ⊔ SimpleGraph.edge u y with hH
  have hadj : ∀ a b, H.Adj a b ↔ G.Adj a b ∨ ((u = a ∧ y = b ∨ u = b ∧ y = a) ∧ a ≠ b) := by
    intro a b
    simp only [hH, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    tauto
  have hnf : ¬ H.CliqueFree (r + 1) := fun h => huy <| by
    have := hs H le_sup_left h
    rw [← this]
    exact (hadj u y).2 (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
  simp only [SimpleGraph.CliqueFree, not_forall, not_not] at hnf
  obtain ⟨S, hS⟩ := hnf
  have hboth : u ∈ S ∧ y ∈ S := by
    by_contra hb
    refine hc S ⟨fun a ha b hb' hab => ?_, hS.2⟩
    rcases (hadj a b).1 (hS.1 ha hb' hab) with h1 | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
    · exact h1
    · exact absurd ⟨ha, hb'⟩ hb
    · exact absurd ⟨hb', ha⟩ hb
  refine ⟨(S.erase u).erase y, ⟨fun a ha b hb hab => ?_, ?_⟩, fun w hw => ?_⟩
  · simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at ha hb
    rcases (hadj a b).1 (hS.1 ha.1.1 hb.1.1 hab) with h1 | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, -⟩
    · exact h1
    · exact absurd h1.symm ha.1.2
    · exact absurd h1.symm hb.1.2
  · rw [card_erase_of_mem (mem_erase.2 ⟨hne.symm, hboth.2⟩), card_erase_of_mem hboth.1, hS.2]
    omega
  · simp only [mem_erase] at hw
    constructor
    · rcases (hadj u w).1 (hS.1 hboth.1 hw.2.2 hw.2.1.symm) with h1 | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, -⟩
      · exact h1
      · exact absurd h2.symm hw.1
      · exact absurd h1.symm hw.2.1
    · rcases (hadj y w).1 (hS.1 hboth.2 hw.2.2 hw.1.symm) with h1 | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, -⟩
      · exact h1
      · exact absurd h1 hne
      · exact absurd h1.symm hw.2.1

/-- The nonneighbors of `u` in the other parts, outside the discarded set `B`. -/
noncomputable def missList {r : ℕ} (G : SimpleGraph V) (f : V → Fin r) (B : Finset V) (u : V) :
    Finset V := univ.filter fun w => w ∉ B ∧ f w ≠ f u ∧ ¬ G.Adj u w

/-- The neighbors of `u` in `B`. -/
noncomputable def nbIn (G : SimpleGraph V) (B : Finset V) (u : V) : Finset V :=
  B.filter fun w => G.Adj u w

/-- The bound `H_r(d)` on the number of lists of size `d`. -/
def listBound (r d : ℕ) : ℕ := ∑ j ∈ range (d + 1), ((r - 1) * d) ^ j

section Lists

variable {r : ℕ} {G : SimpleGraph V} {f : V → Fin r} {B : Finset V}

private lemma branch (hc : G.CliqueFree (r + 1)) (hs : Saturated r G) (hr : 1 ≤ r)
    (hind : ∀ u v, u ∉ B → v ∉ B → f u = f v → ¬ G.Adj u v) (i : Fin r) (A : Finset V) (d : ℕ) :
    ∀ m : ℕ, ∀ P X : Finset V, #P + m = d →
      (∀ u ∈ X, u ∉ B ∧ f u = i ∧ nbIn G B u = A ∧ #(missList G f B u) = d ∧
        P ⊆ missList G f B u) →
      Set.InjOn (missList G f B) X → #X ≤ ∑ j ∈ range (m + 1), ((r - 1) * d) ^ j := by
  intro m
  induction m with
  | zero =>
    intro P X hP hX hinj
    simp only [zero_add, range_one, sum_singleton, pow_zero]
    refine card_le_one.2 fun u hu v hv => hinj hu hv ?_
    have h : ∀ u ∈ X, missList G f B u = P := fun u hu =>
      (eq_of_subset_of_card_le (hX u hu).2.2.2.2 (by have := (hX u hu).2.2.2.1; omega)).symm
    rw [h u hu, h v hv]
  | succ m ih =>
    intro P X hP hX hinj
    rcases X.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp
    obtain ⟨huB, hfu, hAu, hdu, hPu⟩ := hX u hu
    have hD : ∀ y, ∃ D : Finset V, #D ≤ r - 1 ∧ (y ∈ missList G f B u →
        G.IsNClique (r - 1) D ∧ ∀ w ∈ D, G.Adj u w ∧ G.Adj y w) := by
      intro y
      by_cases hy : y ∈ missList G f B u
      · simp only [missList, mem_filter, mem_univ, true_and] at hy
        obtain ⟨D, hD, h⟩ := hs.exists_clique hc (fun h => hy.2.1 (by rw [h])) hy.2.2
        exact ⟨D, hD.2.le, fun _ => ⟨hD, h⟩⟩
      · exact ⟨∅, by simp, fun h => absurd h hy⟩
    choose D hDcard hDprop using hD
    set T := ((missList G f B u).biUnion D) \ missList G f B u with hT
    have hTcard : #T ≤ (r - 1) * d := by
      refine (card_le_card sdiff_subset).trans (card_biUnion_le.trans ?_)
      refine (sum_le_card_nsmul _ _ (r - 1) fun y _ => hDcard y).trans ?_
      rw [hdu, smul_eq_mul, mul_comm]
    have hcover : X ⊆ insert u (T.biUnion fun w => X.filter fun v => w ∈ missList G f B v) := by
      intro v hv
      rw [mem_insert]
      by_cases hvu : v = u
      · exact Or.inl hvu
      right
      obtain ⟨hvB, hfv, hAv, hdv, hPv⟩ := hX v hv
      have hns : ¬ missList G f B u ⊆ missList G f B v := fun h => hvu
        (hinj hv hu (eq_of_subset_of_card_le h (by omega)).symm)
      obtain ⟨y, hyu, hyv⟩ := not_subset.1 hns
      obtain ⟨hDc, hDa⟩ := hDprop y hyu
      have hyu' := hyu
      simp only [missList, mem_filter, mem_univ, true_and] at hyu' hyv
      have hvy : G.Adj v y := by
        by_contra h
        exact hyv ⟨hyu'.1, by rw [hfv, ← hfu]; exact hyu'.2.1, h⟩
      have : ∃ w ∈ D y, ¬ G.Adj v w := by
        by_contra hcon
        push Not at hcon
        have h1 : G.IsNClique (r - 1 + 1) (insert y (D y)) :=
          hDc.insert fun w hw => (hDa w hw).2
        have h2 := h1.insert (a := v) fun w hw => by
          rcases mem_insert.1 hw with rfl | hw
          · exact hvy
          · exact hcon w hw
        rw [show r - 1 + 1 + 1 = r + 1 by omega] at h2
        exact hc _ h2
      obtain ⟨w, hw, hvw⟩ := this
      have huw := (hDa w hw).1
      have hwB : w ∉ B := fun hwB => hvw <| by
        have : w ∈ nbIn G B u := mem_filter.2 ⟨hwB, huw⟩
        rw [hAu, ← hAv] at this
        exact (mem_filter.1 this).2
      have hfw : f w ≠ f u := fun h => hind u w huB hwB h.symm huw
      refine mem_biUnion.2 ⟨w, mem_sdiff.2 ⟨mem_biUnion.2 ⟨y, hyu, hw⟩, ?_⟩, mem_filter.2 ⟨hv, ?_⟩⟩
      · simp [missList, huw]
      · simp only [missList, mem_filter, mem_univ, true_and]
        exact ⟨hwB, by rw [hfv, ← hfu]; exact hfw, hvw⟩
    have hchild : ∀ w ∈ T, #(X.filter fun v => w ∈ missList G f B v)
        ≤ ∑ j ∈ range (m + 1), ((r - 1) * d) ^ j := by
      intro w hw
      have hwu := (mem_sdiff.1 hw).2
      refine ih (insert w P) _ ?_ ?_ ?_
      · rw [card_insert_of_notMem fun h => hwu (hPu h)]; omega
      · intro v hv
        obtain ⟨hv, hwv⟩ := mem_filter.1 hv
        obtain ⟨h1, h2, h3, h4, h5⟩ := hX v hv
        exact ⟨h1, h2, h3, h4, insert_subset hwv h5⟩
      · exact hinj.mono fun v hv => (mem_filter.1 hv).1
    calc #X ≤ _ := card_le_card hcover
      _ ≤ #(T.biUnion fun w => X.filter fun v => w ∈ missList G f B v) + 1 := card_insert_le _ _
      _ ≤ #T * (∑ j ∈ range (m + 1), ((r - 1) * d) ^ j) + 1 := by
          gcongr
          exact card_biUnion_le.trans (by
            simpa using sum_le_card_nsmul _ _ _ hchild)
      _ ≤ (r - 1) * d * (∑ j ∈ range (m + 1), ((r - 1) * d) ^ j) + 1 := by gcongr
      _ = _ := by
          rw [sum_range_succ' _ (m + 1), mul_sum]
          simp [pow_succ, mul_comm]

/-- **List bound.** Among the vertices of one part with the same neighbors in the discarded set
and exactly `d` nonneighbors in the other parts, at most `H_r(d)` distinct lists occur. -/
theorem list_bound (hc : G.CliqueFree (r + 1)) (hs : Saturated r G) (hr : 1 ≤ r)
    (hind : ∀ u v, u ∉ B → v ∉ B → f u = f v → ¬ G.Adj u v) (i : Fin r) (A : Finset V) (d : ℕ) :
    #((univ.filter fun u => u ∉ B ∧ f u = i ∧ nbIn G B u = A ∧ #(missList G f B u) = d).image
      (missList G f B)) ≤ listBound r d := by
  set S := univ.filter fun u => u ∉ B ∧ f u = i ∧ nbIn G B u = A ∧ #(missList G f B u) = d
  obtain ⟨X, hXS, hXinj, hXim⟩ : ∃ X ⊆ S, Set.InjOn (missList G f B) X ∧
      X.image (missList G f B) = S.image (missList G f B) := by
    obtain ⟨X, h1, h2⟩ := Set.exists_subset_bijOn (S : Set V) (missList G f B)
    lift X to Finset V using S.finite_toSet.subset h1
    exact ⟨X, coe_subset.1 h1, h2.injOn, by
      apply coe_injective; rw [coe_image, coe_image]; exact h2.image_eq⟩
  rw [← hXim, card_image_of_injOn hXinj]
  refine branch hc hs hr hind i A d d ∅ X (by simp) (fun u hu => ?_) hXinj
  have := (mem_filter.1 (hXS hu)).2
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, empty_subset _⟩

/-- The bound `B(r,b,D)` on the number of vertices without twins and with short lists. -/
def singleBound (r b D : ℕ) : ℕ := r * 2 ^ b * ∑ d ∈ range (D + 1), listBound r d

/-- At most `B(r,b,D)` vertices outside the discarded set have a list of size at most `D` and
no twin. -/
theorem single_bound (hc : G.CliqueFree (r + 1)) (hs : Saturated r G) (hr : 1 ≤ r)
    (hind : ∀ u v, u ∉ B → v ∉ B → f u = f v → ¬ G.Adj u v) (D : ℕ) :
    #(univ.filter fun u => u ∉ B ∧ ¬ Repeated G u ∧ #(missList G f B u) ≤ D)
      ≤ singleBound r #B D := by
  set X := univ.filter fun u => u ∉ B ∧ ¬ Repeated G u ∧ #(missList G f B u) ≤ D with hX
  let cat : Fin r → Finset V → ℕ → Finset V := fun i A d =>
    univ.filter fun u => u ∉ B ∧ f u = i ∧ nbIn G B u = A ∧ #(missList G f B u) = d
  have hcov : X ⊆ univ.biUnion fun i : Fin r => B.powerset.biUnion fun A =>
      (range (D + 1)).biUnion fun d => X ∩ cat i A d := by
    intro u hu
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hu
    simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨f u, nbIn G B u, mem_powerset.2 (filter_subset _ _), _, mem_range.2 (by omega),
      mem_inter.2 ⟨hu, mem_filter.2 ⟨mem_univ _, h1, rfl, rfl, rfl⟩⟩⟩
  have hcat : ∀ i A d, #(X ∩ cat i A d) ≤ listBound r d := by
    intro i A d
    rw [← card_image_of_injOn (f := missList G f B) (s := X ∩ cat i A d)]
    · exact (card_le_card (image_subset_image inter_subset_right)).trans
        (list_bound hc hs hr hind i A d)
    · intro u hu v hv huv
      obtain ⟨hu, hu'⟩ := mem_inter.1 hu
      obtain ⟨hv, hv'⟩ := mem_inter.1 hv
      obtain ⟨-, hu1, hu2, hu3, -⟩ := mem_filter.1 hu'
      obtain ⟨-, hv1, hv2, hv3, -⟩ := mem_filter.1 hv'
      by_contra hne
      refine (mem_filter.1 hu).2.2.1 ⟨v, Ne.symm hne, fun w => ?_⟩
      by_cases hwB : w ∈ B
      · have : w ∈ nbIn G B u ↔ w ∈ nbIn G B v := by rw [hu3, hv3]
        simpa [nbIn, hwB] using this
      · by_cases hw : f w = i
        · exact iff_of_false (hind u w hu1 hwB (hu2.trans hw.symm))
            (hind v w hv1 hwB (hv2.trans hw.symm))
        · have : w ∈ missList G f B u ↔ w ∈ missList G f B v := by rw [huv]
          simp only [missList, mem_filter, mem_univ, true_and, hwB, not_false_eq_true, hu2, hv2,
            ne_eq, hw] at this
          exact not_iff_not.1 this
  refine (card_le_card hcov).trans (card_biUnion_le.trans ?_)
  have h1 : ∀ i : Fin r, #(B.powerset.biUnion fun A => (range (D + 1)).biUnion fun d => X ∩ cat i A d)
      ≤ 2 ^ #B * ∑ d ∈ range (D + 1), listBound r d := by
    intro i
    refine card_biUnion_le.trans ?_
    rw [← card_powerset, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun A _ => card_biUnion_le.trans ?_
    exact sum_le_sum fun d _ => hcat i A d
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  simp [singleBound, mul_assoc]

end Lists

section Dense

variable {r : ℕ} {G : SimpleGraph V}

/-- The number of nonneighbors of `u` in the other parts. -/
noncomputable def miss (G : SimpleGraph V) (f : V → Fin r) (u : V) : ℕ :=
  #(univ.filter fun w => f w ≠ f u ∧ ¬ G.Adj u w)

private lemma greedy (f : V → Fin r) (R : Finset V) (μ : ℝ) (hm : ∀ u ∈ R, (miss G f u : ℝ) ≤ μ)
    (hp : ∀ j, r * μ < #(R.filter fun w => f w = j)) {u v : V} (hu : u ∈ R) (hv : v ∈ R)
    (huv : G.Adj u v) (hf : f u = f v) (T : Finset (Fin r)) : f u ∉ T →
      ∃ Q ⊆ R, G.IsNClique (#T + 2) Q ∧ ∀ w ∈ Q, f w = f u ∨ f w ∈ T := by
  induction T using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨{u, v}, by simp [insert_subset_iff, hu, hv], ⟨?_, by rw [card_pair huv.ne]; simp⟩, ?_⟩
    · rw [coe_pair]; exact SimpleGraph.isClique_pair.2 fun _ => huv
    · intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · exact Or.inl rfl
      · rw [mem_singleton.1 hw]; exact Or.inl hf.symm
  | insert j T hj ih =>
    intro hT
    rw [mem_insert, not_or] at hT
    obtain ⟨Q, hQR, hQ, hQf⟩ := ih hT.2
    have hμ : 0 ≤ μ := (Nat.cast_nonneg _).trans (hm u hu)
    have hcard : #Q ≤ r := by
      have h1 : #(insert (f u) (insert j T)) ≤ r := by
        simpa using card_le_univ (insert (f u) (insert j T))
      rw [card_insert_of_notMem (by simp [hT.1, hT.2]), card_insert_of_notMem hj] at h1
      rw [hQ.2]; omega
    have hex : ∃ w ∈ R.filter (fun w => f w = j), ∀ q ∈ Q, G.Adj w q := by
      by_contra hcon
      push Not at hcon
      have hsub : R.filter (fun w => f w = j)
          ⊆ Q.biUnion fun q => univ.filter fun w => f w ≠ f q ∧ ¬ G.Adj q w := by
        intro w hw
        obtain ⟨q, hq, hwq⟩ := hcon w hw
        refine mem_biUnion.2 ⟨q, hq, mem_filter.2 ⟨mem_univ _, ?_, mt G.adj_symm hwq⟩⟩
        rw [(mem_filter.1 hw).2]
        rcases hQf q hq with h | h
        · rw [h]; exact Ne.symm hT.1
        · intro h'; exact hj (h' ▸ h)
      have h1 : (#(R.filter fun w => f w = j) : ℝ) ≤ ∑ q ∈ Q, (miss G f q : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      have h2 : ∑ q ∈ Q, (miss G f q : ℝ) ≤ #Q * μ := by
        simpa using sum_le_card_nsmul Q (fun q => (miss G f q : ℝ)) μ fun q hq => hm q (hQR hq)
      have h3 : (#Q : ℝ) * μ ≤ r * μ := by gcongr
      linarith [hp j]
    obtain ⟨w, hw, hwQ⟩ := hex
    obtain ⟨hwR, hwj⟩ := mem_filter.1 hw
    refine ⟨insert w Q, insert_subset hwR hQR, ?_, ?_⟩
    · rw [card_insert_of_notMem hj, show #T + 1 + 2 = #T + 2 + 1 by ring]
      exact hQ.insert hwQ
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact Or.inr (by simp [hwj])
      · rcases hQf x hx with h | h
        · exact Or.inl h
        · exact Or.inr (mem_insert_of_mem h)

/-- **Initial density estimate.** A saturated graph with at least `(r-1)n²/(2r) - An` edges has
few vertices without twins. -/
theorem few_singles (hr : 1 ≤ r) (hc : G.CliqueFree (r + 1)) (hs : Saturated r G) {A : ℝ}
    (hA : 0 ≤ A) (D : ℕ)
    (he : ((r - 1 : ℝ) / r) * (Fintype.card V : ℝ) ^ 2 / 2 - A * Fintype.card V ≤ edges G)
    (hlarge : 0 < (Fintype.card V : ℝ) / r - 2 * √(A * Fintype.card V) - 16 * A * r ^ 2
      - Fintype.card V / (4 * r)) :
    (#(univ.filter fun u => ¬ Repeated G u) : ℝ) ≤ ⌈16 * A * r ^ 2⌉₊
      + singleBound r ⌈16 * A * r ^ 2⌉₊ D + 4 * A * Fintype.card V / (D + 1) := by
  obtain ⟨f, hf⟩ := GtzExpansionMatching.furedi G r hr univ fun T _ => hc T
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hnpos : 0 < n := by
    rcases hn0.eq_or_lt with h | h
    · rw [← h] at hlarge; simp at hlarge; nlinarith [sq_nonneg (r : ℝ), mul_nonneg hA (sq_nonneg (r:ℝ))]
    · exact h
  set p : Fin r → ℝ := fun i => (#(univ.filter fun v => f v = i) : ℝ) with hp
  have hsum : ∑ i, p i = n := by
    rw [hn, ← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]
    push_cast; rfl
  have hE : (GtzExpansionMatching.pr univ univ G.Adj : ℝ) = 2 * edges G := by
    rw [← quad_one]
    simp only [GtzExpansionMatching.pr, quad, nsum, one_mul]
    push_cast; rfl
  have hcross : (GtzExpansionMatching.pr univ univ (fun x y => f x ≠ f y) : ℝ)
      = n ^ 2 - ∑ i, p i ^ 2 := by
    have h3 : ∀ x, (∑ y, if f x = f y then (1 : ℝ) else 0) = p (f x) := fun x => by
      simp only [hp, sum_boole]
      congr 2; ext y; simp [eq_comm]
    have h2 : ∑ x, ∑ y, (if f x = f y then (1 : ℝ) else 0) = ∑ i, p i ^ 2 := by
      simp only [h3]
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_congr rfl (g := fun _ => p i) fun x hx => by rw [(mem_filter.1 hx).2]]
      simp [sq, hp]
    have h4 : (GtzExpansionMatching.pr univ univ (fun x y => f x ≠ f y) : ℝ)
        + ∑ x, ∑ y, (if f x = f y then (1 : ℝ) else 0) = n ^ 2 := by
      simp only [GtzExpansionMatching.pr]
      push_cast
      simp only [← sum_add_distrib]
      have : ∀ x y : V, ((if f x ≠ f y then (1 : ℝ) else 0) + if f x = f y then 1 else 0) = 1 :=
        fun x y => by split_ifs <;> simp_all
      simp only [this]
      simp [sq, hn]
    linarith
  have hbal : ∑ i, (p i - n / r) ^ 2 = ∑ i, p i ^ 2 - n ^ 2 / r := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hsum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hmissum : ∑ u, (miss G f u : ℝ) + 2 * edges G
      = (GtzExpansionMatching.pr univ univ (fun x y => f x ≠ f y) : ℝ)
        + (GtzExpansionMatching.pr univ univ (fun x y => G.Adj x y ∧ f x = f y) : ℝ) := by
    rw [← hE]
    simp only [miss, GtzExpansionMatching.pr, card_filter]
    push_cast
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h1 : G.Adj x y <;> by_cases h2 : f x = f y <;> simp [h1, h2, eq_comm]
  have hfR : (GtzExpansionMatching.pr univ univ G.Adj : ℝ)
      + (GtzExpansionMatching.pr univ univ (fun x y => G.Adj x y ∧ f x = f y) : ℝ)
      ≤ (GtzExpansionMatching.pr univ univ (fun x y => f x ≠ f y) : ℝ) := by exact_mod_cast hf
  rw [hE] at hfR
  have hint0 : (0 : ℝ) ≤ (GtzExpansionMatching.pr univ univ (fun x y => G.Adj x y ∧ f x = f y) : ℝ) :=
    Nat.cast_nonneg _
  have hkey : (r - 1 : ℝ) / r * n ^ 2 = n ^ 2 - n ^ 2 / r := by field_simp
  have hsq : 0 ≤ ∑ i, (p i - n / r) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hmis4 : ∑ u, (miss G f u : ℝ) ≤ 4 * A * n := by nlinarith
  have hdev : ∑ i, (p i - n / r) ^ 2 ≤ 4 * A * n := by nlinarith
  have hpart : ∀ i, n / r - 2 * √(A * n) ≤ p i := by
    intro i
    have h1 : (p i - n / r) ^ 2 ≤ 4 * A * n :=
      (single_le_sum (fun i _ => sq_nonneg (p i - n / r)) (mem_univ i)).trans hdev
    have h2 : |p i - n / r| ≤ 2 * √(A * n) := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    linarith [neg_abs_le (p i - n / r)]
  set μ : ℝ := n / (4 * r ^ 2) with hμ
  have hμ0 : 0 < μ := by positivity
  set Z := univ.filter fun u => μ < (miss G f u : ℝ) with hZ
  have hZcard : (#Z : ℝ) ≤ 16 * A * r ^ 2 := by
    have h1 : (#Z : ℝ) * μ ≤ ∑ u ∈ Z, (miss G f u : ℝ) := by
      simpa using card_nsmul_le_sum Z (fun u => (miss G f u : ℝ)) μ
        fun u hu => (mem_filter.1 hu).2.le
    have h2 : ∑ u ∈ Z, (miss G f u : ℝ) ≤ 4 * A * n :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _).trans hmis4
    have h3 : (16 * A * r ^ 2) * μ = 4 * A * n := by rw [hμ]; field_simp; ring
    exact le_of_mul_le_mul_right (by linarith) hμ0
  have hind : ∀ u v, u ∉ Z → v ∉ Z → f u = f v → ¬ G.Adj u v := by
    intro u v hu hv huv hadj
    obtain ⟨Q, -, hQ, -⟩ := greedy f Zᶜ μ
      (fun u hu => by simpa [hZ] using hu) (fun j => by
        have h1 : p j ≤ #(Zᶜ.filter fun w => f w = j) + #Z := by
          have : univ.filter (fun v => f v = j) ⊆ (Zᶜ.filter fun w => f w = j) ∪ Z := by
            intro w hw
            by_cases h : w ∈ Z
            · exact mem_union_right _ h
            · exact mem_union_left _ (mem_filter.2 ⟨mem_compl.2 h, (mem_filter.1 hw).2⟩)
          simp only [hp]
          exact_mod_cast (card_le_card this).trans (card_union_le _ _)
        have h2 : r * μ = n / (4 * r) := by rw [hμ]; field_simp
        rw [h2]; linarith [hpart j])
      (mem_compl.2 hu) (mem_compl.2 hv) hadj huv (univ.erase (f u)) (by simp)
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hQ
    exact hc Q (by convert hQ using 1; omega)
  have hb : #Z ≤ ⌈16 * A * r ^ 2⌉₊ := by exact_mod_cast hZcard.trans (Nat.le_ceil _)
  have hlong : (#(univ.filter fun u => D < miss G f u) : ℝ) ≤ 4 * A * n / (D + 1) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hmis4
    have h1 : (#(univ.filter fun u => D < miss G f u) : ℝ) * (D + 1)
        ≤ ∑ u ∈ univ.filter (fun u => D < miss G f u), (miss G f u : ℝ) := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum (univ.filter fun u => D < miss G f u)
        (fun u => (miss G f u : ℝ)) ((D : ℝ) + 1) fun u hu => by
          have := (mem_filter.1 hu).2
          exact_mod_cast this
    exact h1.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _)
  have hsing := single_bound hc hs hr hind D
  have hmono : singleBound r #Z D ≤ singleBound r ⌈16 * A * r ^ 2⌉₊ D := by
    unfold singleBound
    gcongr
  have hcov : (univ.filter fun u => ¬ Repeated G u) ⊆ Z ∪ ((univ.filter fun u => u ∉ Z ∧
      ¬ Repeated G u ∧ #(missList G f Z u) ≤ D) ∪ univ.filter fun u => D < miss G f u) := by
    intro u hu
    by_cases h1 : u ∈ Z
    · simp [h1]
    by_cases h2 : D < miss G f u
    · simp [h2]
    refine mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1,
      (mem_filter.1 hu).2, le_trans (card_le_card ?_) (not_lt.1 h2)⟩))
    intro w hw
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2.2⟩
  have hfin := (card_le_card hcov).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have hfin' : (#(univ.filter fun u => ¬ Repeated G u) : ℝ) ≤ #Z + (#(univ.filter fun u => u ∉ Z ∧
      ¬ Repeated G u ∧ #(missList G f Z u) ≤ D) + #(univ.filter fun u => D < miss G f u)) := by
    exact_mod_cast hfin
  have h5 : (#(univ.filter fun u => u ∉ Z ∧ ¬ Repeated G u ∧ #(missList G f Z u) ≤ D) : ℝ)
      ≤ singleBound r ⌈16 * A * r ^ 2⌉₊ D := by exact_mod_cast hsing.trans hmono
  have h6 : (#Z : ℝ) ≤ ⌈16 * A * r ^ 2⌉₊ := by exact_mod_cast hb
  linarith

end Dense


end ChromaticTuranSecondLayer
