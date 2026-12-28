import Conjectures.KaulReinigerGraphPacking.Basic
import Mathlib.Analysis.Complex.Exponential

/-!
# Extending a prescribed placement under two short degree sums

The extension theorem and its corollary from the written note on logarithmic truncation.
-/

open Finset

namespace KaulReinigerGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The degeneracy of `H`: the least `d` for which `H` is `d`-degenerate. -/
def degeneracy (H : SimpleGraph α) : ℕ := sInf {d | IsDegenerate H d}

lemma isDegenerate_maxDegree (H : SimpleGraph α) : IsDegenerate H H.maxDegree := by
  intro s ⟨x, hx⟩
  exact ⟨x, hx, (filter_adj_card_le_degree H s x).trans (H.degree_le_maxDegree x)⟩

lemma isDegenerate_degeneracy (H : SimpleGraph α) : IsDegenerate H (degeneracy H) :=
  Nat.sInf_mem (s := {d | IsDegenerate H d}) ⟨_, isDegenerate_maxDegree H⟩

lemma degeneracy_le {H : SimpleGraph α} {d : ℕ} (h : IsDegenerate H d) : degeneracy H ≤ d :=
  Nat.sInf_le (s := {d | IsDegenerate H d}) h

lemma exists_adj_of_degeneracy_pos {H : SimpleGraph α} (h : 1 ≤ degeneracy H) :
    ∃ x y, H.Adj x y := by
  by_contra hc
  have : IsDegenerate H 0 := by
    intro s ⟨x, hx⟩
    refine ⟨x, hx, ?_⟩
    rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    exact fun y _ hxy => hc ⟨x, y, hxy⟩
  have := degeneracy_le this
  omega

lemma IsDegenerate.sum_le {H : SimpleGraph α} {d : ℕ} (h : IsDegenerate H d) (s : Finset α) :
    ∑ x ∈ s, (s.filter (H.Adj x)).card ≤ 2 * d * s.card := by
  induction s using Finset.strongInduction with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨u, hu, hc⟩ := h s hne
    have key : ∀ x, (s.filter (H.Adj x)).card
        = ((s.erase u).filter (H.Adj x)).card + if H.Adj x u then 1 else 0 := by
      intro x
      conv_lhs => rw [← insert_erase hu]
      rw [filter_insert]
      split
      · rw [card_insert_of_notMem (by simp)]
      · simp
    rw [← add_sum_erase s _ hu, sum_congr rfl (fun x (_ : x ∈ s.erase u) => key x),
      sum_add_distrib]
    have h1 := ih _ (erase_ssubset hu)
    have h2 : (∑ x ∈ s.erase u, if H.Adj x u then 1 else 0) ≤ d := by
      rw [sum_boole]
      refine le_trans (card_le_card fun x hx => ?_) hc
      rw [mem_filter] at hx ⊢
      exact ⟨mem_of_mem_erase hx.1, hx.2.symm⟩
    have h3 : (s.erase u).card + 1 = s.card := card_erase_add_one hu
    rw [← h3]
    nlinarith

lemma IsDegenerate.sum_degree_le {H : SimpleGraph α} {d : ℕ} (h : IsDegenerate H d) :
    ∑ x, H.degree x ≤ 2 * d * Fintype.card α := by
  have := h.sum_le (univ : Finset α)
  simp only [card_univ] at this
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) this
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

/-- An exchange of `u` with a label `v` which creates no conflict inside `s`. -/
lemma partialPack_swap {G : SimpleGraph β} {H : SimpleGraph α} {s : Finset α} {f : α ≃ β}
    {u v : α} (hus : u ∈ s)
    (hconf : ∀ a ∈ s, ∀ b ∈ s, H.Adj a b → G.Adj (f a) (f b) → a = u ∨ b = u)
    (h1 : ∀ a ∈ s, H.Adj u a → a ≠ v → ¬ G.Adj (f v) (f a))
    (h1' : v ∈ s → H.Adj u v → ¬ G.Adj (f u) (f v))
    (h2 : v ∈ s → ∀ c ∈ s, G.Adj (f u) (f c) → ¬ H.Adj c v) :
    PartialPack G H s ((Equiv.swap u v).trans f) := by
  refine ⟨((Equiv.swap u v).trans f).injective.injOn, fun a ha b hb hab hadj => ?_⟩
  have hsw : ∀ c, c ≠ u → c ≠ v → (Equiv.swap u v).trans f c = f c := by
    intro c hc hc'
    simp [Equiv.swap_apply_of_ne_of_ne hc hc']
  have gu : (Equiv.swap u v).trans f u = f v := by simp
  have gv : (Equiv.swap u v).trans f v = f u := by simp
  have keyu : ∀ b ∈ s, H.Adj u b →
      ¬ G.Adj ((Equiv.swap u v).trans f u) ((Equiv.swap u v).trans f b) := by
    intro b hb h
    rw [gu]
    by_cases e : b = v
    · subst e
      rw [gv]
      exact fun c => h1' hb h c.symm
    · rw [hsw b h.ne' e]
      exact h1 b hb h e
  have keyv : v ∈ s → ∀ b ∈ s, b ≠ u → H.Adj v b →
      ¬ G.Adj ((Equiv.swap u v).trans f v) ((Equiv.swap u v).trans f b) := by
    intro hv b hb hbu h hG
    rw [gv, hsw b hbu h.ne'] at hG
    exact h2 hv b hb hG h.symm
  by_cases au : a = u
  · subst au; exact keyu b hb hab hadj
  by_cases bu : b = u
  · subst bu; exact keyu a ha hab.symm hadj.symm
  by_cases av : a = v
  · subst av; exact keyv ha b hb bu hab hadj
  by_cases bv : b = v
  · subst bv; exact keyv hb a ha au hab.symm hadj.symm
  rw [hsw a au av, hsw b bu bv] at hadj
  rcases hconf a ha b hb hab hadj with e | e
  · exact au e
  · exact bu e

/-- The vertices of `G` whose degree exceeds `S_d(G) / d`. -/
def bigSet (G : SimpleGraph β) (d : ℕ) : Finset β :=
  univ.filter (fun v => topSum G d < d * G.degree v)

lemma card_bigSet_le (G : SimpleGraph β) {d : ℕ} (hd : 1 ≤ d) : (bigSet G d).card ≤ d := by
  by_contra hc
  obtain ⟨t, ht, htc⟩ := exists_subset_card_eq (s := bigSet G d) (n := d) (by omega)
  have h1 := le_topSum G htc.le
  have h2 : ∑ _v ∈ t, (topSum G d + 1) ≤ ∑ v ∈ t, d * G.degree v :=
    sum_le_sum fun v hv => (mem_filter.mp (ht hv)).2
  rw [sum_const, smul_eq_mul, ← mul_sum, htc] at h2
  have := Nat.mul_le_mul_left d h1
  nlinarith

set_option maxHeartbeats 1600000 in
-- one long proof: two greedy phases sharing many local definitions
/-- **The extension theorem.** Let `b = Δ(G) ≥ 2`, `d` the degeneracy of `H`, `d ≥ 1`,
`A = S_⌈log b⌉(H)`, `B = S_d(G)` with `A, B ≤ n/128`. Any placement `ψ` of the set `T` of
vertices of `G` of degree `> B/d` which is a packing on `T` and satisfies the neighbourhood
condition extends to a packing. -/
theorem extends_of_short_sums (G : SimpleGraph β) (H : SimpleGraph α)
    (hcard : Fintype.card α = Fintype.card β) (hb : 2 ≤ G.maxDegree)
    (hd1 : 1 ≤ degeneracy H)
    (hA : 128 * topSum H ⌈Real.log G.maxDegree⌉₊ ≤ Fintype.card α)
    (hB : 128 * topSum G (degeneracy H) ≤ Fintype.card α)
    (ψ : β → α) (hψ : PartialPack H G (bigSet G (degeneracy H)) ψ)
    (h1 : ∀ y ∉ bigSet G (degeneracy H),
      4 * ∑ v ∈ (bigSet G (degeneracy H)).filter (G.Adj y), H.degree (ψ v) ≤ Fintype.card α) :
    ∃ f : α ≃ β, IsPacking G H f ∧ ∀ v ∈ bigSet G (degeneracy H), f (ψ v) = v := by
  set n := Fintype.card α with hn
  set d := degeneracy H with hddef
  set b := G.maxDegree with hbdef
  set ℓ := ⌈Real.log b⌉₊ with hℓdef
  set A := topSum H ℓ with hAdef
  set B := topSum G d with hBdef
  set T := bigSet G d with hTdef
  have hdeg : IsDegenerate H d := isDegenerate_degeneracy H
  obtain ⟨e1, e2, he⟩ := exists_adj_of_degeneracy_pos hd1
  have : Nonempty α := ⟨e1⟩
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hlogpos : 0 < Real.log b := Real.log_pos (by linarith)
  have hℓ : 1 ≤ ℓ := Nat.one_le_ceil_iff.mpr hlogpos
  have hTd : T.card ≤ d := card_bigSet_le G hd1
  have hdA : d ≤ A := by
    have h2 : d ≤ H.maxDegree := degeneracy_le (isDegenerate_maxDegree H)
    obtain ⟨z, hz⟩ := H.exists_maximal_degree_vertex
    have h3 := le_topSum H (s := {z}) (k := ℓ) (by simpa using hℓ)
    rw [sum_singleton, ← hz] at h3
    exact h2.trans h3
  set Q := T.image ψ with hQdef
  have hQc : Q.card ≤ T.card := card_image_le
  -- the labels of `Q` go back to their positions
  have : Nonempty β := by
    have : 0 < Fintype.card β := by rw [← hcard]; exact Fintype.card_pos
    exact Fintype.card_pos_iff.mp this
  set g₀ : α → β := Function.invFunOn ψ (T : Set β) with hg₀
  have hg₀ψ : ∀ v ∈ T, g₀ (ψ v) = v := fun v hv => by
    exact hψ.1.leftInvOn_invFunOn hv
  have hg₀pack : PartialPack G H Q g₀ := by
    constructor
    · intro x hx y hy hxy
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      rw [hg₀ψ v hv, hg₀ψ w hw] at hxy
      rw [hxy]
    · intro x hx y hy hxy hadj
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      rw [hg₀ψ v hv, hg₀ψ w hw] at hadj
      exact hψ.2 v hv w hw hadj hxy
  set b0 := (Tᶜ).sup (fun y => G.degree y) with hb0
  have hb0le : ∀ y ∉ T, G.degree y ≤ b0 := fun y hy =>
    Finset.le_sup (f := fun y => G.degree y) (mem_compl.mpr hy)
  have hdb0 : d * b0 ≤ B := by
    rcases (Tᶜ).eq_empty_or_nonempty with h | h
    · simp [hb0, h]
    obtain ⟨y, hy, hyb⟩ := exists_mem_eq_sup _ h (fun y => G.degree y)
    have : ¬ B < d * G.degree y := fun c =>
      mem_compl.mp hy (mem_filter.mpr ⟨mem_univ _, c⟩)
    rw [hb0, hyb]
    omega
  have hb0b : b0 ≤ b := Finset.sup_le fun y _ => G.degree_le_maxDegree y
  rcases Nat.eq_zero_or_pos b0 with hb00 | hb0pos
  · have hc : Fintype.card α = (univ : Finset β).card := by rw [card_univ]; exact hcard
    obtain ⟨f, hf⟩ := Finset.exists_equiv_extend_of_card_eq hc (s := Q) (f := g₀)
      (subset_univ _) hg₀pack.1
    let f' : α ≃ β := f.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x))
    have hf' : ∀ x ∈ Q, f' x = g₀ x := fun x hx => hf x hx
    have hfψ : ∀ v ∈ T, f' (ψ v) = v := fun v hv => by
      rw [hf' _ (mem_image_of_mem _ hv), hg₀ψ v hv]
    refine ⟨f', fun x y hxy hadj => ?_, hfψ⟩
    have key : ∀ z w, G.Adj (f' z) w → z ∈ Q := by
      intro z w hz
      have hzT : f' z ∈ T := by
        by_contra hc
        have h0 : G.degree (f' z) = 0 := by have := hb0le _ hc; omega
        have := (G.degree_pos_iff_exists_adj (f' z)).mpr ⟨w, hz⟩
        omega
      refine mem_image.mpr ⟨f' z, hzT, f'.injective ?_⟩
      rw [hfψ _ hzT]
    have hx := key x _ hadj
    have hy := key y _ hadj.symm
    rw [hf' x hx, hf' y hy] at hadj
    exact hg₀pack.2 x hx y hy hxy hadj
  -- the large labels
  set Z := univ.filter (fun x => x ∉ Q ∧ n < 8 * b0 * H.degree x) with hZ
  have hZc : Z.card ≤ 16 * B := by
    have h2 : Z.card * n ≤ ∑ x ∈ Z, 8 * b0 * H.degree x := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun x hx => (mem_filter.mp hx).2.2.le
    have h3 : ∑ x ∈ Z, H.degree x ≤ 2 * d * n :=
      (sum_le_sum_of_subset (subset_univ _)).trans hdeg.sum_degree_le
    rw [← mul_sum] at h2
    have h4 : Z.card * n ≤ (16 * (d * b0)) * n := by
      refine h2.trans ((Nat.mul_le_mul_left _ h3).trans (le_of_eq ?_))
      ring
    have h5 := Nat.le_of_mul_le_mul_right h4 Fintype.card_pos
    omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
  have hAposN : 0 < A := by omega
  have hApos : (0 : ℝ) < A := by exact_mod_cast hAposN
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  set L : ℝ := A / ℓ with hL
  have hLpos : 0 < L := div_pos hApos hℓR
  have hLA : L ≤ A := div_le_self hApos.le (by exact_mod_cast hℓ)
  set w : α → ℝ := fun x => min (H.degree x : ℝ) L with hw
  have hw0 : ∀ x, 0 ≤ w x := fun x => le_min (Nat.cast_nonneg _) hLpos.le
  have hwL : ∀ x, w x ≤ L := fun x => min_le_right _ _
  have hwd : ∀ x, w x ≤ H.degree x := fun x => min_le_left _ _
  have hdisc : ∑ x, ((H.degree x : ℝ) - w x) ≤ A := by
    set S := univ.filter (fun x => L < H.degree x) with hS
    have hSc : S.card ≤ ℓ := by
      by_contra hc
      obtain ⟨t, ht, htc⟩ := exists_subset_card_eq (s := S) (n := ℓ) (by omega)
      have h2 := le_topSum H htc.le
      have h3 : ∑ _x ∈ t, L < ∑ x ∈ t, (H.degree x : ℝ) :=
        sum_lt_sum_of_nonempty (card_pos.mp (by omega))
          fun x hx => (mem_filter.mp (ht hx)).2
      rw [sum_const, htc, nsmul_eq_mul, hL, mul_div_cancel₀ _ hℓR.ne', ← Nat.cast_sum] at h3
      have : A < ∑ x ∈ t, H.degree x := by exact_mod_cast h3
      omega
    calc ∑ x, ((H.degree x : ℝ) - w x) = ∑ x ∈ S, ((H.degree x : ℝ) - w x) := by
          refine (sum_subset (subset_univ S) fun x _ hx => ?_).symm
          have : (H.degree x : ℝ) ≤ L := by
            by_contra hc
            exact hx (mem_filter.mpr ⟨mem_univ _, not_le.mp hc⟩)
          simp [hw, min_eq_left this]
      _ ≤ ∑ x ∈ S, (H.degree x : ℝ) := sum_le_sum fun x _ => by linarith [hw0 x]
      _ ≤ A := by
          rw [← Nat.cast_sum]
          exact_mod_cast le_topSum H hSc
  have hsumw : ∀ t : Finset α, ∑ x ∈ t, w x ≤ 2 * d * n := by
    intro t
    calc ∑ x ∈ t, w x ≤ ∑ x, w x :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hw0 x
      _ ≤ ∑ x, (H.degree x : ℝ) := sum_le_sum fun x _ => hwd x
      _ ≤ 2 * d * n := by
          rw [← Nat.cast_sum]
          exact_mod_cast hdeg.sum_degree_le
  set W : Finset α → (α → β) → β → ℝ :=
    fun t g y => ∑ x ∈ t.filter (fun x => G.Adj (g x) y), w x with hWdef
  set Φ : Finset α → (α → β) → ℝ := fun t g => ∑ y ∈ Tᶜ, Real.exp (W t g y / L) with hΦdef
  set c : ℝ := 4 * b0 / (n * L) with hc
  have hc0 : 0 ≤ c := by positivity
  have hA128 : 128 * (A : ℝ) ≤ n := by exact_mod_cast hA
  have hB128 : 128 * (B : ℝ) ≤ n := by exact_mod_cast hB
  have hQZ : Disjoint Q Z := by
    rw [Finset.disjoint_left]
    exact fun x hx hz => (mem_filter.mp hz).2.1 hx
  have phase1 : ∀ t ⊆ Z, ∃ g : α → β, PartialPack G H (Q ∪ t) g ∧ (∀ x ∈ Q, g x = g₀ x) ∧
      Φ t g ≤ n * Real.exp (c * ∑ x ∈ t, w x) ∧ ∀ y ∉ T, W t g y ≤ n / 8 + L := by
    intro t
    induction t using Finset.strongInduction with
    | _ t ih =>
      intro htZ
      rcases t.eq_empty_or_nonempty with rfl | hne
      · refine ⟨g₀, by simpa using hg₀pack, fun _ _ => rfl, ?_, fun y _ => ?_⟩
        · simp only [hΦdef, hWdef, filter_empty, sum_empty, zero_div, Real.exp_zero, sum_const,
            nsmul_eq_mul, mul_one, mul_zero]
          rw [hcard]
          exact_mod_cast card_le_univ _
        · simp only [hWdef, filter_empty, sum_empty]
          positivity
      obtain ⟨x, hxt, hxd⟩ := hdeg t hne
      obtain ⟨g, hg, hgQ, hgΦ, hgW⟩ :=
        ih _ (erase_ssubset hxt) ((erase_subset _ _).trans htZ)
      set t' := t.erase x with ht'
      set s := Q ∪ t' with hs
      have hxZ := htZ hxt
      have hxQ : x ∉ Q := (mem_filter.mp hxZ).2.1
      have hxs : x ∉ s := by simp [hs, ht', hxQ]
      have hxt' : x ∉ t' := by simp [ht']
      set bad := Tᶜ.filter (fun y => (n : ℝ) / 8 < W t' g y) with hbad
      set F := s.image g ∪ (s.filter (H.Adj x)).biUnion (fun y => G.neighborFinset (g y))
        ∪ bad.biUnion (fun y => G.neighborFinset y) with hF
      have hocc : (s.image g).card ≤ A + 16 * B := by
        have h2 := card_image_le (s := s) (f := g)
        have h3 := card_union_le Q t'
        have h4 := card_le_card ((erase_subset x t).trans htZ)
        rw [← hs] at h3
        rw [← ht'] at h4
        omega
      have hnbr : ((s.filter (H.Adj x)).biUnion (fun y => G.neighborFinset (g y))).card
          ≤ 2 * B := by
        refine card_biUnion_le.trans ?_
        have hsplit : s.filter (H.Adj x) = Q.filter (H.Adj x) ∪ t'.filter (H.Adj x) :=
          filter_union _ _ _
        rw [hsplit, sum_union (disjoint_filter_filter
          (hQZ.mono_right ((erase_subset _ _).trans htZ)))]
        have hQpart : ∑ y ∈ Q.filter (H.Adj x), (G.neighborFinset (g y)).card ≤ B := by
          have hinj : Set.InjOn g (Q.filter (H.Adj x) : Set α) :=
            hg.1.mono (coe_subset.mpr ((filter_subset _ _).trans subset_union_left))
          have h3 := le_topSum G (s := (Q.filter (H.Adj x)).image g) (k := d) (by
            exact card_image_le.trans ((card_filter_le _ _).trans (hQc.trans hTd)))
          rw [sum_image hinj] at h3
          simpa only [card_neighborFinset_eq_degree] using h3
        have htpart : ∑ y ∈ t'.filter (H.Adj x), (G.neighborFinset (g y)).card ≤ B := by
          have h3 : ∀ y ∈ t'.filter (H.Adj x), (G.neighborFinset (g y)).card ≤ b0 := by
            intro y hy
            rw [card_neighborFinset_eq_degree]
            apply hb0le
            intro hT
            have hyt := (mem_filter.mp hy).1
            have hQy : ψ (g y) ∈ Q := mem_image_of_mem _ hT
            have : ψ (g y) = y := by
              refine hg.1 (mem_union_left _ hQy) (mem_union_right _ hyt) ?_
              rw [hgQ _ hQy, hg₀ψ _ hT]
            exact Finset.disjoint_left.mp hQZ (this ▸ hQy) (htZ (mem_of_mem_erase hyt))
          refine (sum_le_sum h3).trans ?_
          rw [sum_const, smul_eq_mul]
          refine le_trans (Nat.mul_le_mul_right _ ?_) hdb0
          exact (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans hxd
        exact (Nat.add_le_add hQpart htpart).trans (two_mul B).ge
      have hbadc : 128 * (bad.biUnion (fun y => G.neighborFinset y)).card ≤ n := by
        have h2 : (bad.biUnion (fun y => G.neighborFinset y)).card ≤ bad.card * b := by
          refine card_biUnion_le.trans ?_
          rw [← smul_eq_mul, ← sum_const]
          refine sum_le_sum fun y _ => ?_
          rw [card_neighborFinset_eq_degree]
          exact G.degree_le_maxDegree y
        have h3 : (bad.card : ℝ) * Real.exp (n / 8 / L) ≤ Φ t' g := by
          rw [← nsmul_eq_mul, ← sum_const]
          refine le_trans (sum_le_sum fun y hy => ?_) (sum_le_sum_of_subset_of_nonneg
            (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le)
          exact Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (mem_filter.mp hy).2.le hLpos.le)
        have h4 : c * ∑ x ∈ t', w x ≤ 8 * B / L := by
          refine (mul_le_mul_of_nonneg_left (hsumw t') hc0).trans ?_
          have h5 : c * (2 * d * n) = 8 * ((d : ℝ) * b0) / L := by
            rw [hc]; field_simp; ring
          rw [h5]
          refine div_le_div_of_nonneg_right ?_ hLpos.le
          have : (d : ℝ) * b0 ≤ B := by exact_mod_cast hdb0
          linarith
        have h6 : (bad.card : ℝ) ≤ n * Real.exp (-(8 * ℓ)) := by
          have h7 : (bad.card : ℝ) * Real.exp (n / 8 / L) ≤ n * Real.exp (8 * B / L) :=
            h3.trans (hgΦ.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h4) hnpos.le))
          have h8 : 8 * (B : ℝ) / L + 8 * ℓ ≤ n / 8 / L := by
            rw [div_add' _ _ _ hLpos.ne']
            refine div_le_div_of_nonneg_right ?_ hLpos.le
            have h9 : (ℓ : ℝ) * L = A := by rw [hL]; exact mul_div_cancel₀ _ hℓR.ne'
            nlinarith
          have h10 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h8)
            (Nat.cast_nonneg (α := ℝ) bad.card)
          rw [Real.exp_add, ← mul_assoc, mul_comm (bad.card : ℝ), mul_assoc] at h10
          have h11 := h10.trans h7
          rw [mul_comm (n : ℝ)] at h11
          have h12 := le_of_mul_le_mul_left h11 (Real.exp_pos _)
          rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
          exact h12
        have h13 : (b : ℝ) ^ 8 ≤ Real.exp (8 * ℓ) := by
          have h14 : (b : ℝ) ≤ Real.exp ℓ := by
            rw [← Real.log_le_iff_le_exp (by linarith)]
            exact Nat.le_ceil _
          have h15 := pow_le_pow_left₀ (by positivity) h14 8
          rwa [← Real.exp_nat_mul] at h15
        have h16 : (bad.card : ℝ) * (b : ℝ) ^ 8 ≤ n := by
          refine (mul_le_mul h6 h13 (by positivity) (by positivity)).trans (le_of_eq ?_)
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        have h17 : 128 * ((bad.card : ℝ) * b) ≤ n := by
          refine le_trans ?_ h16
          have h18 : (128 : ℝ) ≤ (b : ℝ) ^ 7 := by
            have := pow_le_pow_left₀ (by norm_num) hbR 7
            norm_num at this ⊢
            linarith
          have h19 := mul_le_mul_of_nonneg_left h18
            (show (0 : ℝ) ≤ (bad.card : ℝ) * b by positivity)
          nlinarith
        have h20 : 128 * (bad.card * b) ≤ n := by exact_mod_cast h17
        omega
      have hFc : 2 * F.card ≤ n := by
        have h2 := card_union_le
          (s.image g ∪ (s.filter (H.Adj x)).biUnion (fun y => G.neighborFinset (g y)))
          (bad.biUnion (fun y => G.neighborFinset y))
        have h3 := card_union_le (s.image g)
          ((s.filter (H.Adj x)).biUnion (fun y => G.neighborFinset (g y)))
        rw [← hF] at h2
        omega
      set P := Fᶜ with hP
      have hPc : n ≤ 2 * P.card := by
        rw [hP, card_compl, ← hcard]
        omega
      have hPne : P.Nonempty := card_pos.mp (by
        have : 0 < n := Fintype.card_pos
        omega)
      set s1 := w x / L with hs1
      have hs10 : 0 ≤ s1 := div_nonneg (hw0 x) hLpos.le
      have hs11 : s1 ≤ 1 := by rw [hs1, div_le_one hLpos]; exact hwL x
      set E := Real.exp s1 - 1 with hE
      have hE0 : 0 ≤ E := by
        have := Real.one_le_exp hs10
        linarith
      have hE2 : E ≤ 2 * s1 := by
        have h2 := Real.abs_exp_sub_one_le (x := s1) (by rw [abs_of_nonneg hs10]; exact hs11)
        rw [abs_of_nonneg hs10, abs_of_nonneg hE0] at h2
        exact h2
      set inc : β → ℝ := fun p => ∑ y ∈ Tᶜ, if G.Adj p y then Real.exp (W t' g y / L) * E else 0
        with hinc
      have hΦ0 : 0 ≤ Φ t' g := sum_nonneg fun _ _ => (Real.exp_pos _).le
      have hsum : ∑ p ∈ P, inc p ≤ b0 * E * Φ t' g := by
        simp only [hinc]
        rw [sum_comm]
        simp only [hΦdef]
        rw [mul_sum]
        refine sum_le_sum fun y hy => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have h2 : (P.filter (fun p => G.Adj p y)).card ≤ b0 := by
          refine le_trans (card_le_card fun p hp => ?_) (hb0le y (mem_compl.mp hy))
          rw [mem_neighborFinset]
          exact (mem_filter.mp hp).2.symm
        have h3 : ((P.filter (fun p => G.Adj p y)).card : ℝ) ≤ b0 := by exact_mod_cast h2
        refine (mul_le_mul_of_nonneg_right h3
          (mul_nonneg (Real.exp_pos _).le hE0)).trans (le_of_eq (by ring))
      obtain ⟨p, hpP, hpmin⟩ := P.exists_min_image inc hPne
      have hinc_le : inc p ≤ c * w x * Φ t' g := by
        have h2 : (P.card : ℝ) * inc p ≤ ∑ q ∈ P, inc q := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_le_sum hpmin
        have hPR : (n : ℝ) ≤ 2 * P.card := by exact_mod_cast hPc
        have h0 : 0 ≤ inc p := by
          refine sum_nonneg fun y _ => ?_
          split
          · exact mul_nonneg (Real.exp_pos _).le hE0
          · exact le_rfl
        have h3 : (n : ℝ) * inc p ≤ 2 * (b0 * E * Φ t' g) := by
          have := mul_le_mul_of_nonneg_right hPR h0
          linarith [h2.trans hsum]
        have h4 : 2 * (b0 * E * Φ t' g) ≤ n * (c * w x * Φ t' g) := by
          have h5 : (n : ℝ) * (c * w x * Φ t' g) = 2 * (b0 * (2 * s1) * Φ t' g) := by
            rw [hc, hs1]; field_simp; ring
          rw [h5]
          have : (0 : ℝ) ≤ b0 := Nat.cast_nonneg _
          gcongr
        exact le_of_mul_le_mul_left (h3.trans h4) hnpos
      have hpF : p ∉ F := mem_compl.mp hpP
      rw [hF, mem_union, mem_union, not_or, not_or] at hpF
      obtain ⟨⟨hpimg, hpnbr⟩, hpbad⟩ := hpF
      set g' := Function.update g x p with hg'
      have hg'x : g' x = p := Function.update_self ..
      have hg'o : ∀ y, y ≠ x → g' y = g y := fun y hy => Function.update_of_ne hy _ _
      have htins : insert x t' = t := insert_erase hxt
      have hpack : PartialPack G H (Q ∪ t) g' := by
        rw [← htins, union_insert]
        refine hg.insert hxs hpimg fun y hy hxy hadj => hpnbr ?_
        exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩,
          (mem_neighborFinset _ _ _).mpr hadj.symm⟩
      have hWnew : ∀ y, W t g' y = W t' g y + if G.Adj p y then w x else 0 := by
        intro y
        have h2 : t'.filter (fun z => G.Adj (g' z) y) = t'.filter (fun z => G.Adj (g z) y) :=
          filter_congr fun z hz => by rw [hg'o z (fun e => hxt' (e ▸ hz))]
        simp only [hWdef]
        conv_lhs => rw [← htins]
        rw [filter_insert, hg'x, h2]
        split
        · rw [sum_insert (fun h => hxt' (mem_filter.mp h).1), add_comm]
        · rw [add_zero]
      refine ⟨g', hpack, fun y hy => ?_, ?_, fun y hy => ?_⟩
      · rw [hg'o y (fun e => hxQ (e ▸ hy)), hgQ y hy]
      · have h2 : Φ t g' = Φ t' g + inc p := by
          simp only [hΦdef, hinc]
          rw [← sum_add_distrib]
          refine sum_congr rfl fun y _ => ?_
          rw [hWnew]
          split
          · rw [add_div, Real.exp_add, hE]; ring
          · simp
        have h3 : ∑ z ∈ t, w z = ∑ z ∈ t', w z + w x := (sum_erase_add t w hxt).symm
        have h4 : Φ t g' ≤ Φ t' g * Real.exp (c * w x) := by
          have h5 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c * w x)) hΦ0
          rw [h2]
          nlinarith
        refine h4.trans ((mul_le_mul_of_nonneg_right hgΦ (Real.exp_pos _).le).trans
          (le_of_eq ?_))
        rw [mul_assoc, ← Real.exp_add, ← mul_add, h3]
      · rw [hWnew]
        split
        · rename_i hpy
          have h2 : W t' g y ≤ n / 8 := by
            by_contra hc'
            refine hpbad (mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨mem_compl.mpr hy, not_le.mp hc'⟩, ?_⟩)
            exact (mem_neighborFinset _ _ _).mpr hpy.symm
          linarith [hwL x]
        · rw [add_zero]; exact hgW y hy
  obtain ⟨g, hg, hgQ, _, hgW⟩ := phase1 Z Subset.rfl
  set F := Q ∪ Z with hFdef
  -- labels placed from `Z` next to a position
  have h3 : ∀ y ∉ T, ((∑ x ∈ Z.filter (fun x => G.Adj (g x) y), H.degree x : ℕ) : ℝ)
      ≤ n / 8 + 2 * A := by
    intro y hy
    rw [Nat.cast_sum]
    have h4 : ∑ x ∈ Z.filter (fun x => G.Adj (g x) y), ((H.degree x : ℝ) - w x) ≤ A :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun x _ _ => sub_nonneg.mpr (hwd x)).trans hdisc
    rw [sum_sub_distrib] at h4
    have h5 := hgW y hy
    simp only [hWdef] at h5
    linarith
  have hFc : F.card ≤ A + 16 * B := by
    have := card_union_le Q Z
    rw [← hFdef] at this
    omega
  have phase2 : ∀ R : Finset α, Disjoint F R → ∃ f : α ≃ β, (∀ x ∈ F, f x = g x) ∧
      PartialPack G H (F ∪ R) f := by
    intro R
    induction R using Finset.induction with
    | empty =>
      intro _
      have hc' : Fintype.card α = (univ : Finset β).card := by rw [card_univ]; exact hcard
      obtain ⟨f, hf⟩ := Finset.exists_equiv_extend_of_card_eq hc' (s := F) (f := g)
        (subset_univ _) hg.1
      let f' : α ≃ β := f.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x))
      have hf' : ∀ x ∈ F, f' x = g x := fun x hx => hf x hx
      refine ⟨f', hf', ?_⟩
      rw [union_empty]
      refine ⟨f'.injective.injOn, fun x hx y hy hxy => ?_⟩
      rw [hf' x hx, hf' y hy]
      exact hg.2 x hx y hy hxy
    | insert u R huR ih =>
      intro hdisj
      rw [disjoint_insert_right] at hdisj
      obtain ⟨f, hfF, hf⟩ := ih hdisj.2
      have huF := hdisj.1
      set s := F ∪ insert u R with hs
      have hus : u ∈ s := mem_union_right _ (mem_insert_self _ _)
      set K := s.filter (fun c => H.Adj u c ∧ G.Adj (f u) (f c)) with hK
      have hs' : ∀ a ∈ s, a ≠ u → a ∈ F ∪ R := by
        intro a ha hau
        rw [hs, mem_union, mem_insert] at ha
        rw [mem_union]
        tauto
      have hconf : ∀ a ∈ s, ∀ b ∈ s, H.Adj a b → G.Adj (f a) (f b) → a = u ∨ b = u := by
        intro a ha b hb hab hadj
        by_contra hc'
        rw [not_or] at hc'
        exact hf.2 a (hs' a ha hc'.1) b (hs' b hb hc'.2) hab hadj
      rcases K.eq_empty_or_nonempty with hK0 | ⟨k, hk⟩
      · refine ⟨f, hfF, f.injective.injOn, fun a ha b hb hab hadj => ?_⟩
        have hno : ∀ c ∈ s, H.Adj u c → ¬ G.Adj (f u) (f c) := fun c hc h h' => by
          have : c ∈ K := mem_filter.mpr ⟨hc, h, h'⟩
          rw [hK0] at this
          simp at this
        rcases hconf a ha b hb hab hadj with rfl | rfl
        · exact hno b hb hab hadj
        · exact hno a ha hab.symm hadj.symm
      have hfuT : f u ∉ T := by
        intro hT
        have hQy : ψ (f u) ∈ Q := mem_image_of_mem _ hT
        have : f (ψ (f u)) = f u := by
          rw [hfF _ (mem_union_left _ hQy), hgQ _ hQy, hg₀ψ _ hT]
        exact huF (f.injective this ▸ mem_union_left _ hQy)
      set X := s.filter (H.Adj u) with hX
      set O1 := univ.filter (fun v => ∃ x ∈ X, G.Adj (f v) (f x)) with hO1
      set Y := univ.filter (fun c => G.Adj (f u) (f c)) with hY
      set O2 := Y.biUnion (fun c => H.neighborFinset c) with hO2
      set O := F ∪ {u} ∪ K ∪ O1 ∪ O2 with hO
      have hYc : Y.card ≤ b0 := by
        refine le_trans (card_le_card_of_injOn f (fun c hc => ?_) f.injective.injOn)
          (hb0le _ hfuT)
        rw [mem_coe, mem_neighborFinset]
        exact (mem_filter.mp hc).2
      have hKc : K.card ≤ B := by
        have h4 : K ⊆ Y := fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.2⟩
        have h5 := card_le_card h4
        have h6 : b0 ≤ d * b0 := Nat.le_mul_of_pos_left _ hd1
        omega
      have huQ : u ∉ Q := fun h => huF (mem_union_left _ h)
      have huZ : u ∉ Z := fun h => huF (mem_union_right _ h)
      have hudeg : 8 * b0 * H.degree u ≤ n := by
        by_contra hc'
        exact huZ (mem_filter.mpr ⟨mem_univ _, huQ, not_le.mp hc'⟩)
      have hO1c : 8 * O1.card ≤ 8 * B + n := by
        have h4 : O1.card ≤ ∑ x ∈ X, G.degree (f x) := by
          have h5 : O1.card ≤ (X.biUnion (fun x => G.neighborFinset (f x))).card := by
            refine card_le_card_of_injOn f (fun v hv => ?_) f.injective.injOn
            obtain ⟨x, hx, hG⟩ := (mem_filter.mp hv).2
            exact mem_biUnion.mpr ⟨x, hx, (mem_neighborFinset _ _ _).mpr hG.symm⟩
          exact h5.trans card_biUnion_le
        have hQpart : ∑ x ∈ X.filter (fun x => x ∈ Q), G.degree (f x) ≤ B := by
          have h5 := le_topSum G (s := (X.filter (fun x => x ∈ Q)).image f) (k := d) (by
            refine card_image_le.trans (le_trans (card_le_card fun x hx => ?_) (hQc.trans hTd))
            exact (mem_filter.mp hx).2)
          rwa [sum_image f.injective.injOn] at h5
        have hrest : 8 * ∑ x ∈ X.filter (fun x => x ∉ Q), G.degree (f x) ≤ n := by
          have h5 : ∑ x ∈ X.filter (fun x => x ∉ Q), G.degree (f x)
              ≤ (X.filter (fun x => x ∉ Q)).card * b0 := by
            rw [← smul_eq_mul, ← sum_const]
            refine sum_le_sum fun x hx => hb0le _ fun hT => ?_
            have hQy : ψ (f x) ∈ Q := mem_image_of_mem _ hT
            have : f (ψ (f x)) = f x := by
              rw [hfF _ (mem_union_left _ hQy), hgQ _ hQy, hg₀ψ _ hT]
            exact (mem_filter.mp hx).2 (f.injective this ▸ hQy)
          have h6 : (X.filter (fun x => x ∉ Q)).card ≤ H.degree u :=
            (card_filter_le _ _).trans (filter_adj_card_le_degree H s u)
          have h7 := Nat.mul_le_mul_right b0 h6
          nlinarith
        have h8 := sum_filter_add_sum_filter_not X (fun x => x ∈ Q) (fun x => G.degree (f x))
        omega
      have hO2c : (O2.card : ℝ) ≤ n / 4 + (n / 8 + 2 * A) + n / 8 := by
        have h4 : O2.card ≤ ∑ c ∈ Y, H.degree c := card_biUnion_le
        have hQpart : 4 * ∑ c ∈ Y.filter (fun c => c ∈ Q), H.degree c ≤ n := by
          refine le_trans (Nat.mul_le_mul_left _ ?_) (h1 _ hfuT)
          have h5 : Y.filter (fun c => c ∈ Q) ⊆ (T.filter (G.Adj (f u))).image ψ := by
            intro c hc
            obtain ⟨hcY, hcQ⟩ := mem_filter.mp hc
            obtain ⟨v, hv, rfl⟩ := mem_image.mp hcQ
            have h6 : f (ψ v) = v := by
              rw [hfF _ (mem_union_left _ hcQ), hgQ _ hcQ, hg₀ψ _ hv]
            refine mem_image_of_mem _ (mem_filter.mpr ⟨hv, ?_⟩)
            have := (mem_filter.mp hcY).2
            rwa [h6] at this
          refine (sum_le_sum_of_subset h5).trans (le_of_eq (sum_image ?_))
          exact hψ.1.mono (coe_subset.mpr (filter_subset _ _))
        have hrest : ∑ c ∈ Y.filter (fun c => c ∉ Q), H.degree c
            ≤ (∑ x ∈ Z.filter (fun x => G.Adj (g x) (f u)), H.degree x)
              + ∑ c ∈ Y.filter (fun c => c ∉ Q ∧ c ∉ Z), H.degree c := by
          have h5 : Y.filter (fun c => c ∉ Q) ⊆ Z.filter (fun x => G.Adj (g x) (f u))
              ∪ Y.filter (fun c => c ∉ Q ∧ c ∉ Z) := by
            intro c hc
            obtain ⟨hcY, hcQ⟩ := mem_filter.mp hc
            rw [mem_union]
            by_cases hcZ : c ∈ Z
            · refine Or.inl (mem_filter.mpr ⟨hcZ, ?_⟩)
              rw [← hfF c (mem_union_right _ hcZ)]
              exact (mem_filter.mp hcY).2.symm
            · exact Or.inr (mem_filter.mpr ⟨hcY, hcQ, hcZ⟩)
          refine (sum_le_sum_of_subset h5).trans ?_
          rw [← sum_union_inter]
          exact Nat.le_add_right _ _
        have hsmall : 8 * ∑ c ∈ Y.filter (fun c => c ∉ Q ∧ c ∉ Z), H.degree c ≤ n := by
          set S := Y.filter (fun c => c ∉ Q ∧ c ∉ Z) with hS
          have h5 : b0 * (8 * ∑ c ∈ S, H.degree c) ≤ b0 * n := by
            have h6 : ∑ c ∈ S, 8 * b0 * H.degree c ≤ S.card * n := by
              rw [show S.card * n = ∑ _c ∈ S, n by rw [sum_const, smul_eq_mul]]
              refine sum_le_sum fun c hc => ?_
              obtain ⟨_, hcQ, hcZ⟩ := mem_filter.mp hc
              by_contra hc'
              exact hcZ (mem_filter.mpr ⟨mem_univ _, hcQ, not_le.mp hc'⟩)
            rw [← mul_sum] at h6
            have h7 : S.card ≤ b0 := (card_filter_le _ _).trans hYc
            have h8 := Nat.mul_le_mul_right n h7
            nlinarith
          exact Nat.le_of_mul_le_mul_left h5 hb0pos
        have h9 := sum_filter_add_sum_filter_not Y (fun c => c ∈ Q) (fun c => H.degree c)
        have h10 := h3 _ hfuT
        have h11 : (O2.card : ℝ) ≤ ((∑ c ∈ Y.filter (fun c => c ∈ Q), H.degree c : ℕ) : ℝ)
            + ((∑ x ∈ Z.filter (fun x => G.Adj (g x) (f u)), H.degree x : ℕ) : ℝ)
            + ((∑ c ∈ Y.filter (fun c => c ∉ Q ∧ c ∉ Z), H.degree c : ℕ) : ℝ) := by
          exact_mod_cast (show O2.card ≤ _ by omega)
        have h12 : 4 * ((∑ c ∈ Y.filter (fun c => c ∈ Q), H.degree c : ℕ) : ℝ) ≤ n := by
          exact_mod_cast hQpart
        have h13 : 8 * ((∑ c ∈ Y.filter (fun c => c ∉ Q ∧ c ∉ Z), H.degree c : ℕ) : ℝ) ≤ n := by
          exact_mod_cast hsmall
        linarith
      have hOc : O.card < n := by
        have h4 := card_union_le (F ∪ {u} ∪ K ∪ O1) O2
        have h5 := card_union_le (F ∪ {u} ∪ K) O1
        have h6 := card_union_le (F ∪ {u}) K
        have h7 := card_union_le F {u}
        rw [card_singleton] at h7
        rw [← hO] at h4
        have h8 : 8 * O.card ≤ 8 * (A + 16 * B + 1 + B + O2.card) + 8 * B + n := by omega
        have h9 : (8 : ℝ) * O.card ≤ 8 * (A + 16 * B + 1 + B + O2.card) + 8 * B + n := by
          exact_mod_cast h8
        have h10 : (128 : ℝ) ≤ n := by
          have : 128 ≤ n := by omega
          exact_mod_cast this
        have h11 : (O.card : ℝ) < n := by linarith
        exact_mod_cast h11
      obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card (s := O) (t := univ)
        (by rw [card_univ]; exact hOc)
      simp only [hO, mem_union, mem_singleton, not_or] at hv
      obtain ⟨⟨⟨⟨hvF, _⟩, hvK⟩, hv1⟩, hv2⟩ := hv
      refine ⟨(Equiv.swap u v).trans f, fun x hx => ?_, ?_⟩
      · have h4 : x ≠ u := fun e => huF (e ▸ hx)
        have h5 : x ≠ v := fun e => hvF (e ▸ hx)
        rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h4 h5, hfF x hx]
      refine partialPack_swap hus hconf ?_ ?_ ?_
      · intro a ha hua _ hG
        exact hv1 (mem_filter.mpr ⟨mem_univ _, a, mem_filter.mpr ⟨ha, hua⟩, hG⟩)
      · intro hvs huv hG
        exact hvK (mem_filter.mpr ⟨hvs, huv, hG⟩)
      · intro _ c _ hG hcv
        exact hv2 (mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hG⟩,
          (mem_neighborFinset _ _ _).mpr hcv⟩)
  obtain ⟨f, hfF, hf⟩ := phase2 Fᶜ disjoint_compl_right
  rw [union_compl] at hf
  refine ⟨f, fun x y hxy => hf.2 x (mem_univ _) y (mem_univ _) hxy, fun v hv => ?_⟩
  have hQv : ψ v ∈ Q := mem_image_of_mem _ hv
  rw [hfF _ (mem_union_left _ hQv), hgQ _ hQv, hg₀ψ v hv]

end

end KaulReinigerGraphPacking
