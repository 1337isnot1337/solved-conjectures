/-
Stability (via Füredi's inequality), Erdős' theorem on complete partite hypergraphs
(which includes Kővári–Sós–Turán for graphs) and the clique removal lemma.
-/
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Nat.Choose.Bounds

namespace GtzExpansionMatching

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Füredi's inequality and stability -/

/-- Ordered pairs in `s` satisfying a relation. -/
def pr (s t : Finset V) (R : V → V → Prop) [DecidableRel R] : ℕ :=
  ∑ x ∈ s, ∑ y ∈ t, if R x y then 1 else 0

lemma furedi (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (hq : 1 ≤ q) :
    ∀ s : Finset V, (∀ T ⊆ s, ¬G.IsNClique (q + 1) T) →
      ∃ f : V → Fin q, pr s s G.Adj + pr s s (fun x y => G.Adj x y ∧ f x = f y)
        ≤ pr s s (fun x y => f x ≠ f y) := by
  induction q, hq using Nat.le_induction with
  | base =>
    intro s hs
    refine ⟨fun _ => 0, ?_⟩
    have h : ∀ x ∈ s, ∀ y ∈ s, ¬G.Adj x y := by
      intro x hx y hy hxy
      refine hs {x, y} (by simp [insert_subset_iff, hx, hy]) ?_
      refine ⟨?_, card_pair hxy.ne⟩
      rw [coe_pair]
      exact SimpleGraph.isClique_pair.2 fun _ => hxy
    have h1 : pr s s G.Adj = 0 :=
      sum_eq_zero fun x hx => sum_eq_zero fun y hy => ite_eq_right (h x hx y hy)
    have h2 : pr s s (fun x y => G.Adj x y ∧ (0 : Fin 1) = 0) = 0 :=
      sum_eq_zero fun x hx => sum_eq_zero fun y hy => ite_eq_right fun c => h x hx y hy c.1
    rw [h1, h2]; exact Nat.zero_le _
  | succ q hq ih =>
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, by simp [pr]⟩
    obtain ⟨v, hv, hmax⟩ := s.exists_max_image (fun v => (s.filter (G.Adj v)).card) hne
    set A := s.filter (G.Adj v) with hA
    set B := s \ A with hB
    have hAs : A ⊆ s := filter_subset _ _
    have hAfree : ∀ T ⊆ A, ¬G.IsNClique (q + 1) T := by
      intro T hT hcl
      refine hs (insert v T) (insert_subset hv (hT.trans hAs)) (hcl.insert fun b hb => ?_)
      exact (mem_filter.1 (hT hb)).2
    obtain ⟨g, hg⟩ := ih A hAfree
    let f : V → Fin (q + 1) := fun x => if x ∈ A then (g x).castSucc else Fin.last q
    have hfA : ∀ x ∈ A, f x = (g x).castSucc := fun x hx => ite_eq_left hx
    have hfB : ∀ x ∈ B, f x = Fin.last q := fun x hx => ite_eq_right (mem_sdiff.1 hx).2
    refine ⟨f, ?_⟩
    have split : ∀ R : V → V → Prop, ∀ [DecidableRel R],
        pr s s R = pr A A R + pr A B R + pr B A R + pr B B R := by
      intro R _
      have h : ∀ F : V → ℕ, ∑ x ∈ s, F x = ∑ x ∈ A, F x + ∑ x ∈ B, F x := fun F => by
        rw [hB, add_comm, sum_sdiff hAs]
      simp only [pr, h, sum_add_distrib]
      ring
    have cong : ∀ (R S : V → V → Prop) [DecidableRel R] [DecidableRel S] (a b : Finset V),
        (∀ x ∈ a, ∀ y ∈ b, (R x y ↔ S x y)) → pr a b R = pr a b S := by
      intro R S _ _ a b h
      exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => if_congr (h x hx y hy) rfl rfl
    have swap : ∀ (R : V → V → Prop) [DecidableRel R] (a b : Finset V),
        (∀ x y, R x y ↔ R y x) → pr a b R = pr b a R := by
      intro R _ a b h
      rw [pr, sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => if_congr (h y x) rfl rfl
    have hsymm : ∀ x y, G.Adj x y ↔ G.Adj y x := fun x y => G.adj_comm x y
    rw [split, split (fun x y => G.Adj x y ∧ f x = f y), split (fun x y => f x ≠ f y)]
    have m1 : pr A A (fun x y => G.Adj x y ∧ f x = f y)
        = pr A A (fun x y => G.Adj x y ∧ g x = g y) :=
      cong _ _ _ _ fun x hx y hy => by rw [hfA x hx, hfA y hy, Fin.castSucc_inj]
    have m2 : pr A B (fun x y => G.Adj x y ∧ f x = f y) = 0 :=
      sum_eq_zero fun x hx => sum_eq_zero fun y hy => ite_eq_right fun h => by
        obtain ⟨-, h⟩ := h
        rw [hfA x hx, hfB y hy] at h
        exact Fin.castSucc_ne_last _ h
    have m3 : pr B A (fun x y => G.Adj x y ∧ f x = f y) = 0 :=
      sum_eq_zero fun x hx => sum_eq_zero fun y hy => ite_eq_right fun h => by
        obtain ⟨-, h⟩ := h
        rw [hfB x hx, hfA y hy] at h
        exact Fin.castSucc_ne_last _ h.symm
    have m4 : pr B B (fun x y => G.Adj x y ∧ f x = f y) = pr B B G.Adj :=
      cong _ _ _ _ fun x hx y hy => by rw [hfB x hx, hfB y hy]; simp
    have c1 : pr A A (fun x y => f x ≠ f y) = pr A A (fun x y => g x ≠ g y) :=
      cong _ _ _ _ fun x hx y hy => by
        show f x ≠ f y ↔ g x ≠ g y
        rw [hfA x hx, hfA y hy, Ne, Fin.castSucc_inj]
    have c2 : pr A B (fun x y => f x ≠ f y) = A.card * B.card := by
      have : pr A B (fun x y => f x ≠ f y) = ∑ x ∈ A, ∑ y ∈ B, 1 :=
        sum_congr rfl fun x hx => sum_congr rfl fun y hy => ite_eq_left (by
          show f x ≠ f y
          rw [hfA x hx, hfB y hy]; exact Fin.castSucc_ne_last _)
      simp [this]
    have c3 : pr B A (fun x y => f x ≠ f y) = A.card * B.card := by
      rw [swap _ _ _ (fun x y => ne_comm), c2]
    have e1 : pr B A G.Adj = pr A B G.Adj := swap _ _ _ hsymm
    have hdeg : pr B A G.Adj + pr B B G.Adj ≤ A.card * B.card := by
      have h : ∀ x ∈ B, (∑ y ∈ A, if G.Adj x y then 1 else 0)
          + (∑ y ∈ B, if G.Adj x y then 1 else 0) ≤ A.card := by
        intro x hx
        have h1 : (∑ y ∈ A, if G.Adj x y then 1 else 0)
            + (∑ y ∈ B, if G.Adj x y then 1 else 0) = (s.filter (G.Adj x)).card := by
          rw [card_filter, hB, add_comm, sum_sdiff hAs]
        rw [h1]; exact hmax x (mem_sdiff.1 hx).1
      have := sum_le_sum h
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at this
      exact this
    rw [m1, m2, m3, m4, c1, c2, c3]
    omega

open scoped Classical in
/-- **Erdős–Simonovits stability**, in an explicit form: a `K_{q+1}`-free graph with
`2 e(G) ≥ ((q-1)/q - 2ξ) N²` is within `6ξN²` ordered pairs of a complete `q`-partite graph
whose parts are balanced. -/
theorem stability [Fintype V] (G : SimpleGraph V) {q : ℕ} (hq : 1 ≤ q)
    (hG : G.CliqueFree (q + 1)) {ξ : ℝ}
    (he : ((q - 1 : ℝ) / q - 2 * ξ) * (Fintype.card V : ℝ) ^ 2
      ≤ (pr univ univ G.Adj : ℝ)) :
    ∃ f : V → Fin q,
      (pr univ univ (fun x y => ¬(G.Adj x y ↔ f x ≠ f y)) : ℝ) ≤ 6 * ξ * (Fintype.card V) ^ 2 ∧
      ∑ i, (((univ.filter fun v => f v = i).card : ℝ) - Fintype.card V / q) ^ 2
        ≤ 2 * ξ * (Fintype.card V) ^ 2 := by
  obtain ⟨f, hf⟩ := furedi G q hq univ fun T _ => hG T
  set N : ℝ := (Fintype.card V : ℝ) with hN
  set P : Fin q → Finset V := fun i => univ.filter fun v => f v = i with hP
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hsum : ∑ i, ((P i).card : ℝ) = N := by
    rw [hN, ← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]
    push_cast; rfl
  have hcross : (pr univ univ (fun x y => f x ≠ f y) : ℝ) = N ^ 2 - ∑ i, ((P i).card : ℝ) ^ 2 := by
    have h1 : pr univ univ (fun x y => f x ≠ f y) + pr univ univ (fun x y => f x = f y)
        = Fintype.card V ^ 2 := by
      have : ∀ x y : V, ((if f x ≠ f y then 1 else 0) + if f x = f y then 1 else 0) = 1 :=
        fun x y => by split_ifs <;> simp_all
      simp only [pr, ← sum_add_distrib, this]
      simp [sq]
    have h2 : pr univ univ (fun x y => f x = f y) = ∑ i, (P i).card ^ 2 := by
      have h3 : ∀ x, (∑ y, if f x = f y then 1 else 0) = (P (f x)).card := fun x => by
        rw [hP, card_filter]
        exact sum_congr rfl fun y _ => if_congr eq_comm rfl rfl
      simp only [pr, h3]
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_congr rfl (g := fun _ => (P i).card) fun x hx => by rw [(mem_filter.1 hx).2]]
      simp [sq, hP]
    have := congrArg (Nat.cast (R := ℝ)) h1
    rw [h2] at this
    push_cast at this
    rw [hN]; linarith
  have hbal : ∑ i, (((P i).card : ℝ) - N / q) ^ 2
      = ∑ i, ((P i).card : ℝ) ^ 2 - N ^ 2 / q := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hsum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hE : (pr univ univ G.Adj : ℝ) + (pr univ univ (fun x y => G.Adj x y ∧ f x = f y) : ℝ)
      ≤ (pr univ univ (fun x y => f x ≠ f y) : ℝ) := by exact_mod_cast hf
  have hM0 : (0 : ℝ) ≤ (pr univ univ (fun x y => G.Adj x y ∧ f x = f y) : ℝ) := Nat.cast_nonneg _
  have hkey : (q - 1 : ℝ) / q * N ^ 2 = N ^ 2 - N ^ 2 / q := by field_simp
  have hsq : 0 ≤ ∑ i, (((P i).card : ℝ) - N / q) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨f, ?_, by change ∑ i, (((P i).card : ℝ) - N / q) ^ 2 ≤ _; nlinarith⟩
  have hsd : pr univ univ (fun x y => ¬(G.Adj x y ↔ f x ≠ f y)) + pr univ univ G.Adj
      = pr univ univ (fun x y => f x ≠ f y)
        + 2 * pr univ univ (fun x y => G.Adj x y ∧ f x = f y) := by
    simp only [pr, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h1 : G.Adj x y <;> by_cases h2 : f x = f y <;> simp [h1, h2]
  have := congrArg (Nat.cast (R := ℝ)) hsd
  push_cast at this
  nlinarith

/-! ### Erdős' theorem on complete partite hypergraphs -/

/-- **Erdős (1964)**: a dense `t`-partite `t`-uniform family of tuples contains a complete
`t`-partite one with parts of size `m`. -/
theorem erdos_box (m : ℕ) : ∀ (t : ℕ) (ε : ℝ), 0 < ε → ∃ N0 : ℕ, ∀ (V : Type) [Fintype V]
    [DecidableEq V], N0 ≤ Fintype.card V → ∀ E : Finset (Fin t → V),
    ε * (Fintype.card V : ℝ) ^ t ≤ E.card →
    ∃ W : Fin t → Finset V, (∀ i, (W i).card = m) ∧
      ∀ f : Fin t → V, (∀ i, f i ∈ W i) → f ∈ E := by
  intro t
  induction t with
  | zero =>
    intro ε hε
    refine ⟨0, fun V _ _ _ E hE => ⟨fun _ => ∅, fun i => i.elim0, fun f _ => ?_⟩⟩
    have : 0 < E.card := by
      have : (0 : ℝ) < E.card := lt_of_lt_of_le (by simpa using hε) hE
      exact_mod_cast this
    obtain ⟨g, hg⟩ := card_pos.1 this
    rwa [Subsingleton.elim f g]
  | succ t ih =>
    intro ε hε
    obtain ⟨N1, h1⟩ := ih (ε / 2 * (ε / 4) ^ m) (by positivity)
    refine ⟨max N1 (max 1 ⌈4 * m / ε⌉₊), fun V _ _ hN E hE => ?_⟩
    set N := Fintype.card V with hNd
    have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
    have hN0 : 1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hNm : (4 * m / ε : ℝ) ≤ N :=
      le_trans (Nat.le_ceil _) (by
        exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
    have h4m : (4 * m : ℝ) ≤ ε * N := by
      rw [div_le_iff₀ hε] at hNm; linarith
    let d : (Fin t → V) → Finset V := fun x => univ.filter fun v => Fin.cons v x ∈ E
    have hsum : E.card = ∑ x, (d x).card := by
      have hb : E.card = ∑ p : V × (Fin t → V), if Fin.cons p.1 p.2 ∈ E then 1 else 0 := by
        rw [← card_filter]
        refine (card_bij' (fun p _ => Fin.cons p.1 p.2) (fun f _ => (f 0, Fin.tail f))
          (fun p hp => (mem_filter.1 hp).2) (fun f hf => ?_) (fun p _ => ?_) fun f _ => ?_).symm
        · simpa using hf
        · simp
        · simp
      rw [hb, Fintype.sum_prod_type, sum_comm]
      exact sum_congr rfl fun x _ => (card_filter _ _).symm
    set good := univ.filter fun x => ε * N / 2 ≤ ((d x).card : ℝ) with hgood
    have hcardT : (Fintype.card (Fin t → V) : ℝ) = (N : ℝ) ^ t := by
      simp [hNd]
    have hgc : ε / 2 * (N : ℝ) ^ t ≤ good.card := by
      have h2 : (E.card : ℝ) ≤ good.card * N + (N : ℝ) ^ t * (ε * N / 2) := by
        rw [hsum]; push_cast
        rw [← sum_filter_add_sum_filter_not univ (fun x => ε * N / 2 ≤ ((d x).card : ℝ))]
        refine add_le_add ?_ ?_
        · have := sum_le_card_nsmul good (fun x => ((d x).card : ℝ)) N fun x _ => by
            exact_mod_cast card_le_univ _
          simpa using this
        · refine (sum_le_card_nsmul _ (fun x => ((d x).card : ℝ)) (ε * N / 2) fun x hx =>
            (not_le.1 (mem_filter.1 hx).2).le).trans ?_
          rw [nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← hcardT]; exact_mod_cast card_le_univ _
      have h3 : ε * (N : ℝ) ^ (t + 1) = ε * N ^ t * N := by ring
      have h4 : ε / 2 * (N : ℝ) ^ t * N ≤ good.card * N := by
        rw [h3] at hE; nlinarith
      exact le_of_mul_le_mul_right h4 hNR
    set D := ⌈ε * N / 2⌉₊ with hD
    let F : Finset V → Finset (Fin t → V) := fun S => univ.filter fun x => S ⊆ d x
    have hdouble : ∑ S ∈ (univ : Finset V).powersetCard m, (F S).card
        = ∑ x, (d x).card.choose m := by
      have h1 : ∀ x, (d x).card.choose m
          = ∑ S ∈ (univ : Finset V).powersetCard m, if S ⊆ d x then 1 else 0 := by
        intro x
        rw [← card_filter, ← card_powersetCard]
        congr 1
        ext S
        simp [mem_powersetCard, and_comm]
      simp_rw [h1]
      rw [sum_comm]
      exact sum_congr rfl fun S _ => card_filter _ _
    have hlow : good.card * D.choose m ≤ ∑ S ∈ (univ : Finset V).powersetCard m, (F S).card := by
      rw [hdouble, ← smul_eq_mul]
      refine (card_nsmul_le_sum good _ _ fun x hx => Nat.choose_le_choose m ?_).trans
        (sum_le_sum_of_subset (subset_univ _))
      exact Nat.ceil_le.2 (mem_filter.1 hx).2
    have hDm : (ε * N / 4) ^ m / m.factorial ≤ (D.choose m : ℝ) := by
      refine le_trans ?_ (Nat.pow_le_choose (α := ℝ) m D)
      gcongr
      have hDR : ε * N / 2 ≤ D := Nat.le_ceil _
      have hmD : m ≤ D + 1 := by
        have : (m : ℝ) ≤ D := by linarith [show (0 : ℝ) ≤ m by positivity]
        have : m ≤ D := by exact_mod_cast this
        omega
      rw [Nat.cast_sub hmD]
      push_cast
      linarith
    have hNm' : (N.choose m : ℝ) ≤ (N : ℝ) ^ m / m.factorial := Nat.choose_le_pow_div m N
    have hex : ∃ S ∈ (univ : Finset V).powersetCard m,
        ε / 2 * (ε / 4) ^ m * (N : ℝ) ^ t ≤ (F S).card := by
      have hne : ((univ : Finset V).powersetCard m).Nonempty := by
        rw [powersetCard_nonempty, card_univ]
        have : (m : ℝ) ≤ N := by
          have : ε * N / 2 ≤ D := Nat.le_ceil _
          have hDN : D ≤ N := by
            refine Nat.ceil_le.2 ?_
            have h5 : (E.card : ℝ) ≤ (N : ℝ) ^ (t + 1) := by
              have : E.card ≤ Fintype.card (Fin (t + 1) → V) := card_le_univ _
              rw [Fintype.card_fun, Fintype.card_fin, ← hNd] at this
              exact_mod_cast this
            have h6 : ε ≤ 1 := by
              have := hE.trans h5
              exact le_of_mul_le_mul_right (by rwa [one_mul]) (show (0 : ℝ) < N ^ (t + 1) by
                positivity)
            nlinarith
          have hDN' : (D : ℝ) ≤ N := by exact_mod_cast hDN
          linarith [show (0 : ℝ) ≤ m by positivity]
        rw [← hNd]; exact_mod_cast this
      by_contra hcon
      push Not at hcon
      have h1 : (∑ S ∈ (univ : Finset V).powersetCard m, ((F S).card : ℝ))
          < ∑ S ∈ (univ : Finset V).powersetCard m, ε / 2 * (ε / 4) ^ m * (N : ℝ) ^ t :=
        sum_lt_sum_of_nonempty hne hcon
      rw [sum_const, card_powersetCard, card_univ, ← hNd, nsmul_eq_mul] at h1
      have h2 : (good.card : ℝ) * D.choose m
          ≤ ∑ S ∈ (univ : Finset V).powersetCard m, ((F S).card : ℝ) := by exact_mod_cast hlow
      have h3 : ε / 2 * (N : ℝ) ^ t * ((ε * N / 4) ^ m / m.factorial)
          ≤ (good.card : ℝ) * D.choose m := by
        exact mul_le_mul hgc hDm (by positivity) (by positivity)
      have h4 : (N.choose m : ℝ) * (ε / 2 * (ε / 4) ^ m * (N : ℝ) ^ t)
          ≤ (N : ℝ) ^ m / m.factorial * (ε / 2 * (ε / 4) ^ m * (N : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_right hNm' (by positivity)
      have h5 : ε / 2 * (N : ℝ) ^ t * ((ε * N / 4) ^ m / m.factorial)
          = (N : ℝ) ^ m / m.factorial * (ε / 2 * (ε / 4) ^ m * (N : ℝ) ^ t) := by
        rw [show ε * N / 4 = ε / 4 * N by ring, mul_pow]; ring
      linarith
    obtain ⟨S, hS, hFS⟩ := hex
    obtain ⟨W, hW, hWE⟩ := h1 V hN1 (F S) hFS
    refine ⟨Fin.cons S W, fun i => ?_, fun f hf => ?_⟩
    · refine Fin.cases ?_ ?_ i
      · simpa using (mem_powersetCard.1 hS).2
      · simpa using hW
    · have h0 : f 0 ∈ S := by simpa using hf 0
      have ht : Fin.tail f ∈ F S := hWE _ fun i => by simpa [Fin.tail] using hf i.succ
      have := (mem_filter.1 ht).2 h0
      simpa [d] using (mem_filter.1 this).2

/-- **Kővári–Sós–Turán**: a graph with at least `ε N²` ordered adjacent pairs, `N` large, contains
a complete bipartite graph with parts of size `m`. -/
theorem kovari_sos_turan (m : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], N0 ≤ Fintype.card V →
    ε * (Fintype.card V : ℝ) ^ 2 ≤ (pr univ univ G.Adj : ℝ) →
    ∃ A B : Finset V, A.card = m ∧ B.card = m ∧ Disjoint A B ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
  obtain ⟨N0, h⟩ := erdos_box m 2 ε hε
  refine ⟨N0, fun V _ _ G _ hV hG => ?_⟩
  set E := (univ : Finset (Fin 2 → V)).filter fun f => G.Adj (f 0) (f 1) with hE
  have hEc : E.card = pr univ univ G.Adj := by
    rw [pr, ← sum_product', univ_product_univ, ← card_filter]
    exact card_equiv (finTwoArrowEquiv V) fun f => by simp [hE]
  obtain ⟨W, hW, hWE⟩ := h V hV E (by rw [hEc]; exact hG)
  have hadj : ∀ a ∈ W 0, ∀ b ∈ W 1, G.Adj a b := by
    intro a ha b hb
    have := hWE ![a, b] (Fin.forall_fin_two.2 ⟨ha, hb⟩)
    simpa [hE] using this
  exact ⟨W 0, W 1, hW 0, hW 1, disjoint_left.2 fun x h0 h1 => G.irrefl (hadj x h0 x h1), hadj⟩

/-! ### Counting cliques -/

/-- Tuples `f i ∈ X i` that are pairwise adjacent. -/
def tup (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (X : Fin t → Finset V) :
    Finset (Fin t → V) :=
  (Fintype.piFinset X).filter fun f => ∀ i j, i ≠ j → G.Adj (f i) (f j)

omit [DecidableEq V] in
lemma mem_tup {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {X : Fin t → Finset V}
    {f : Fin t → V} : f ∈ tup G X ↔ (∀ i, f i ∈ X i) ∧ ∀ i j, i ≠ j → G.Adj (f i) (f j) := by
  simp [tup, Fintype.mem_piFinset]

/-- The counting lemma: parts whose pairs have density at least `d` on all large subsets span many
cliques. -/
theorem counting_lemma (d : ℝ) (hd : 0 < d) : ∀ (t : ℕ) (α : ℝ), 0 < α → ∃ ρ > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U X : Fin t → Finset V), (∀ i, X i ⊆ U i) → (∀ i, α * (U i).card ≤ (X i).card) →
    (∀ i, (U i).Nonempty) →
    (∀ i j, i ≠ j → ∀ A ⊆ U i, ∀ B ⊆ U j, ρ * (U i).card ≤ A.card → ρ * (U j).card ≤ B.card →
      d * A.card * B.card ≤ ∑ a ∈ A, ((B.filter (G.Adj a)).card : ℝ)) →
    c * ∏ i, ((U i).card : ℝ) ≤ (tup G X).card := by
  intro t
  induction t with
  | zero =>
    intro α _
    refine ⟨1, one_pos, 1, one_pos, fun V _ G _ U X _ _ _ _ => ?_⟩
    have : tup G X = {fun i => i.elim0} := by
      ext f
      rw [mem_tup, mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
    simp [this]
  | succ t ih =>
    intro α hα
    obtain ⟨ρ', hρ', c', hc', ih⟩ := ih (α * d / 2) (by positivity)
    refine ⟨min ρ' (min (α / (2 * (t + 1))) (α * d / 2)), by positivity,
      α / 2 * c', by positivity, fun V _ G _ U X hXU hX hU hdens => ?_⟩
    set ρ := min ρ' (min (α / (2 * (t + 1))) (α * d / 2)) with hρ
    have hρρ' : ρ ≤ ρ' := min_le_left _ _
    have hρα : ρ ≤ α / (2 * (t + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hρd : ρ ≤ α * d / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hUpos : ∀ i, (0 : ℝ) < (U i).card := fun i => by exact_mod_cast (hU i).card_pos
    -- the vertices of the first part with small degree into part `j`
    let bad : Fin t → Finset V := fun j =>
      (X 0).filter fun v => (((X j.succ).filter (G.Adj v)).card : ℝ) < d / 2 * (X j.succ).card
    have hXd : ∀ i, d ≤ 1 → ρ * (U i).card ≤ (X i).card := fun i hd1 => by
      refine le_trans (mul_le_mul_of_nonneg_right (hρd.trans ?_) (by positivity)) (hX i)
      nlinarith
    have hXρ : ∀ i, ρ * (U i).card ≤ (X i).card := fun i => by
      refine le_trans (mul_le_mul_of_nonneg_right (hρα.trans ?_) (by positivity)) (hX i)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ t by positivity]
    have hbad : ∀ j, ((bad j).card : ℝ) ≤ α / (2 * (t + 1)) * (U 0).card := by
      intro j
      by_contra hcon
      push Not at hcon
      have h1 : ρ * (U 0).card ≤ (bad j).card :=
        le_trans (mul_le_mul_of_nonneg_right hρα (by positivity)) hcon.le
      have hXpos : (0 : ℝ) < (X j.succ).card :=
        lt_of_lt_of_le (mul_pos hα (hUpos _)) (hX _)
      have hbpos : (0 : ℝ) < (bad j).card := lt_of_le_of_lt (by positivity) hcon
      have h2 := hdens 0 j.succ (Fin.succ_ne_zero j).symm (bad j)
        ((filter_subset _ _).trans (hXU 0)) (X j.succ) (hXU _) h1 (hXρ _)
      have h3 : (∑ a ∈ bad j, (((X j.succ).filter (G.Adj a)).card : ℝ))
          ≤ (bad j).card * (d / 2 * (X j.succ).card) := by
        have := sum_le_card_nsmul (bad j)
          (fun a => (((X j.succ).filter (G.Adj a)).card : ℝ)) (d / 2 * (X j.succ).card)
          fun a ha => (mem_filter.1 ha).2.le
        simpa using this
      have h4 : 0 < d * (bad j).card * (X j.succ).card := by positivity
      linarith
    set good := (X 0) \ univ.biUnion bad with hgood
    have hgc : α / 2 * (U 0).card ≤ good.card := by
      have h1 : ((univ.biUnion bad).card : ℝ) ≤ t * (α / (2 * (t + 1)) * (U 0).card) := by
        have h2 : ((univ.biUnion bad).card : ℝ) ≤ ∑ j, ((bad j).card : ℝ) := by
          exact_mod_cast card_biUnion_le
        refine h2.trans ?_
        have := sum_le_card_nsmul univ (fun j => ((bad j).card : ℝ)) _ fun j _ => hbad j
        simpa using this
      have h3 : (t : ℝ) * (α / (2 * (t + 1)) * (U 0).card) ≤ α / 2 * (U 0).card := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hα.le]
      have h4 : (X 0).card ≤ good.card + (univ.biUnion bad).card := by
        rw [hgood]; exact card_le_card_sdiff_add_card
      have h4' : ((X 0).card : ℝ) ≤ good.card + (univ.biUnion bad).card := by exact_mod_cast h4
      have := hX 0
      nlinarith
    have hext : ∀ v ∈ good, c' * ∏ j : Fin t, ((U j.succ).card : ℝ)
        ≤ (tup G fun j => (X j.succ).filter (G.Adj v)).card := by
      intro v hv
      refine ih V G (fun j => U j.succ) _ (fun j => (filter_subset _ _).trans (hXU _))
        (fun j => ?_) (fun j => hU _) fun i j hij A hA B hB h1 h2 => ?_
      · have h1 : d / 2 * (X j.succ).card ≤ (((X j.succ).filter (G.Adj v)).card : ℝ) := by
          rw [hgood, mem_sdiff] at hv
          refine le_of_not_gt fun h => hv.2 (mem_biUnion.2 ⟨j, mem_univ _, ?_⟩)
          exact mem_filter.2 ⟨hv.1, h⟩
        refine le_trans ?_ h1
        have := mul_le_mul_of_nonneg_left (hX j.succ) (show (0 : ℝ) ≤ d / 2 by positivity)
        linarith
      · exact hdens i.succ j.succ (fun h => hij (Fin.succ_injective _ h)) A hA B hB
          (le_trans (mul_le_mul_of_nonneg_right hρρ' (by positivity)) h1)
          (le_trans (mul_le_mul_of_nonneg_right hρρ' (by positivity)) h2)
    have hcount : ∑ v ∈ good, (tup G fun j => (X j.succ).filter (G.Adj v)).card
        ≤ (tup G X).card := by
      rw [← card_sigma]
      refine card_le_card_of_injOn (fun p => Fin.cons p.1 p.2) (fun p hp => ?_) ?_
      · rw [mem_coe, mem_sigma, mem_tup] at hp
        obtain ⟨hv, h1, h2⟩ := hp
        rw [mem_coe, mem_tup]
        refine ⟨fun i => ?_, fun i j hij => ?_⟩
        · refine Fin.cases ?_ (fun k => ?_) i
          · simpa using (mem_sdiff.1 hv).1
          · simpa using (mem_filter.1 (h1 k)).1
        · revert hij
          refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j <;>
            intro hij
          · exact absurd rfl hij
          · simpa using (mem_filter.1 (h1 l)).2
          · simpa using (mem_filter.1 (h1 k)).2.symm
          · simpa using h2 k l (fun h => hij (h ▸ rfl))
      · intro p _ p' _ h
        have h' := Fin.cons_inj.1 h
        exact Sigma.ext h'.1 (heq_of_eq h'.2)
    have h1 : (good.card : ℝ) * (c' * ∏ j : Fin t, ((U j.succ).card : ℝ)) ≤ (tup G X).card := by
      have h2 := card_nsmul_le_sum good
        (fun v => ((tup G fun j => (X j.succ).filter (G.Adj v)).card : ℝ)) _ hext
      rw [nsmul_eq_mul] at h2
      exact h2.trans (by exact_mod_cast hcount)
    refine le_trans ?_ h1
    rw [Fin.prod_univ_succ]
    have := mul_le_mul_of_nonneg_right hgc
      (show 0 ≤ c' * ∏ j : Fin t, ((U j.succ).card : ℝ) by positivity)
    linarith

/-! ### The clique removal lemma -/

open SzemerediRegularity

omit [DecidableEq V] in
lemma density_mul [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hA : A.Nonempty)
    (hB : B.Nonempty) :
    (G.edgeDensity A B : ℝ) * A.card * B.card = ∑ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) := by
  have h4 : (G.interedges A B).card = ∑ a ∈ A, (B.filter (G.Adj a)).card := by
    rw [SimpleGraph.interedges_def, card_filter, sum_product]
    exact sum_congr rfl fun a _ => (card_filter _ _).symm
  have h0 : (A.card : ℝ) * B.card ≠ 0 := by
    have := hA.card_pos
    have := hB.card_pos
    positivity
  rw [SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_natCast, Rat.cast_natCast, mul_assoc, div_mul_cancel₀ _ h0, h4, Nat.cast_sum]

open scoped Classical in
/-- **Graph removal lemma** for cliques. -/
theorem clique_removal (t : ℕ) (η : ℝ) (hη : 0 < η) : ∃ δ > (0 : ℝ), ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V),
    ((G.cliqueFinset t).card : ℝ) < δ * (Fintype.card V : ℝ) ^ t →
    ∃ G' ≤ G, G'.CliqueFree t ∧
      (pr univ univ (fun x y => G.Adj x y ∧ ¬G'.Adj x y) : ℝ) ≤ η * (Fintype.card V) ^ 2 := by
  obtain ⟨ρ, hρ, c, hc, hcount⟩ := counting_lemma (min η 1 / 16) (by positivity) t 1 one_pos
  set η' := min η 1 with hη'
  have hη'0 : 0 < η' := by positivity
  set ρ' := min ρ (η' / 16) with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  set l := ⌈4 / (η' / 8)⌉₊ with hl
  set M := bound ρ' l with hM
  have hM0 : 0 < M := bound_pos _ _
  set δ := min (c / (2 * M : ℝ) ^ t) (1 / ((l : ℝ) + 1) ^ t) with hδ
  refine ⟨δ, lt_min (by positivity) (by positivity), fun V _ _ G hG => ?_⟩
  set N := Fintype.card V with hN
  rcases lt_or_ge N l with hNl | hNl
  · have h0 : (G.cliqueFinset t) = ∅ := by
      rw [← card_eq_zero]
      have h1 : δ * (N : ℝ) ^ t ≤ 1 := by
        have h2 : (N : ℝ) ^ t ≤ ((l : ℝ) + 1) ^ t := by
          gcongr; exact_mod_cast hNl.le.trans (Nat.le_succ _)
        calc δ * (N : ℝ) ^ t ≤ 1 / ((l : ℝ) + 1) ^ t * ((l : ℝ) + 1) ^ t :=
              mul_le_mul (min_le_right _ _) h2 (by positivity) (by positivity)
          _ = 1 := by field_simp
      have := lt_of_lt_of_le hG h1
      have : (G.cliqueFinset t).card < 1 := by exact_mod_cast this
      omega
    refine ⟨G, le_rfl, SimpleGraph.cliqueFinset_eq_empty_iff.1 h0, ?_⟩
    have : pr univ univ (fun x y : V => G.Adj x y ∧ ¬G.Adj x y) = 0 :=
      sum_eq_zero fun x _ => sum_eq_zero fun y _ => ite_eq_right fun h => h.2 h.1
    rw [this, Nat.cast_zero]; positivity
  have hl0 : 0 < l := Nat.ceil_pos.2 (by positivity)
  have hNpos : 0 < N := lt_of_lt_of_le hl0 hNl
  have : Nonempty V := Fintype.card_pos_iff.1 hNpos
  obtain ⟨P, hP1, hP2, hP3, hP4⟩ := szemeredi_regularity G hρ'0 hNl
  set G' := G.regularityReduced P ρ' (η' / 8) with hG'
  refine ⟨G', SimpleGraph.regularityReduced_le, ?_, ?_⟩
  · -- a clique in the reduced graph yields many cliques in `G`
    intro S hS
    have e : Fin t ≃ S := (Finset.equivFinOfCardEq hS.card_eq).symm
    have hadj : ∀ i j : Fin t, i ≠ j → G'.Adj (e i) (e j) := fun i j h =>
      hS.isClique (e i).2 (e j).2 fun h' => h (e.injective (Subtype.ext h'))
    let U : Fin t → Finset V := fun i => P.part (e i : V)
    have hUP : ∀ i, U i ∈ P.parts := fun i => P.part_mem.2 (mem_univ _)
    have hUmem : ∀ i, (e i : V) ∈ U i := fun i => P.mem_part (mem_univ _)
    have hpair : ∀ i j, i ≠ j → U i ≠ U j ∧ G.IsUniform ρ' (U i) (U j) ∧
        η' / 8 ≤ (G.edgeDensity (U i) (U j) : ℝ) := by
      intro i j h
      obtain ⟨-, A, hA, B, hB, ha, hb, hab, hu, hden⟩ := hadj i j h
      rw [show U i = A from P.part_eq_of_mem hA ha, show U j = B from P.part_eq_of_mem hB hb]
      exact ⟨hab, hu, hden⟩
    have hsize : ∀ i, (N : ℝ) / (2 * M) ≤ (U i).card := by
      intro i
      have h1 := hP1.average_le_card_part (hUP i)
      rw [card_univ, ← hN] at h1
      have hk : 0 < P.parts.card := card_pos.2 ⟨_, hUP i⟩
      have hkN : P.parts.card ≤ N := by simpa [hN] using P.card_parts_le_card
      have h2 : N < 2 * P.parts.card * (N / P.parts.card) := by
        have h3 := Nat.lt_div_mul_add (a := N) hk
        have h4 : 1 ≤ N / P.parts.card := (Nat.one_le_div_iff hk).2 hkN
        have h5 : P.parts.card ≤ N / P.parts.card * P.parts.card :=
          Nat.le_mul_of_pos_left _ h4
        nlinarith
      have h6 : N ≤ 2 * M * (U i).card :=
        le_of_lt (lt_of_lt_of_le h2 (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hP3) h1))
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact_mod_cast h6
    have hcnt := hcount V G U U (fun _ => Subset.rfl) (fun i => by rw [one_mul])
      (fun i => ⟨_, hUmem i⟩) fun i j h A hA B hB hA' hB' => by
      obtain ⟨-, hu, hden⟩ := hpair i j h
      have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
      have hA'' : ((U i).card : ℝ) * ρ' ≤ A.card := by
        rw [mul_comm]
        exact le_trans (mul_le_mul_of_nonneg_right hρ'ρ (by positivity)) hA'
      have hB'' : ((U j).card : ℝ) * ρ' ≤ B.card := by
        rw [mul_comm]
        exact le_trans (mul_le_mul_of_nonneg_right hρ'ρ (by positivity)) hB'
      have h1 := hu hA hB hA'' hB''
      rw [abs_lt] at h1
      have h2 : η' / 16 ≤ (G.edgeDensity A B : ℝ) := by
        have : ρ' ≤ η' / 16 := min_le_right _ _
        linarith [h1.1]
      have hAne : A.Nonempty := card_pos.1 (by
        have : (0 : ℝ) < A.card :=
          lt_of_lt_of_le (mul_pos (Nat.cast_pos.2 (card_pos.2 ⟨_, hUmem i⟩)) hρ'0) hA''
        exact_mod_cast this)
      have hBne : B.Nonempty := card_pos.1 (by
        have : (0 : ℝ) < B.card :=
          lt_of_lt_of_le (mul_pos (Nat.cast_pos.2 (card_pos.2 ⟨_, hUmem j⟩)) hρ'0) hB''
        exact_mod_cast this)
      have h3 := density_mul G hAne hBne
      rw [← h3]
      gcongr
    have hinj : (tup G U).card ≤ (G.cliqueFinset t).card := by
      have hdisj : ∀ i j (x : V), x ∈ U i → x ∈ U j → i = j := by
        intro i j x hi hj
        by_contra h
        exact (hpair i j h).1 (P.disjoint.elim (hUP i) (hUP j)
          (not_disjoint_iff.2 ⟨x, hi, hj⟩))
      refine card_le_card_of_injOn (fun f => univ.image f) (fun f hf => ?_) fun f hf g hg h => ?_
      · rw [mem_coe, mem_tup] at hf
        have hfi : Function.Injective f := fun i j h => hdisj i j (f i) (hf.1 i) (h ▸ hf.1 j)
        rw [mem_coe, SimpleGraph.mem_cliqueFinset_iff]
        refine ⟨?_, by rw [card_image_of_injective _ hfi, card_univ, Fintype.card_fin]⟩
        intro a ha b hb hab
        obtain ⟨i, -, rfl⟩ := mem_image.1 ha
        obtain ⟨j, -, rfl⟩ := mem_image.1 hb
        exact hf.2 i j fun h => hab (h ▸ rfl)
      · rw [mem_coe, mem_tup] at hf hg
        funext i
        have : f i ∈ univ.image g := by
          have h' : univ.image f = univ.image g := h
          rw [← h']; exact mem_image_of_mem _ (mem_univ _)
        obtain ⟨j, -, hj⟩ := mem_image.1 this
        have : j = i := hdisj j i (f i) (hj ▸ hg.1 j) (hf.1 i)
        rw [this] at hj; exact hj.symm
    have h1 : δ * (N : ℝ) ^ t ≤ (G.cliqueFinset t).card := by
      have h2 : c * ((N : ℝ) / (2 * M)) ^ t ≤ c * ∏ i, ((U i).card : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ hc.le
        have : ∏ _i : Fin t, (N : ℝ) / (2 * M) ≤ ∏ i, ((U i).card : ℝ) := by
          gcongr with i
          exact hsize i
        rwa [prod_const, card_univ, Fintype.card_fin] at this
      have h3 : δ * (N : ℝ) ^ t ≤ c * ((N : ℝ) / (2 * M)) ^ t := by
        rw [div_pow, ← mul_div_assoc, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      exact h3.trans (h2.trans (hcnt.trans (by exact_mod_cast hinj)))
    exact absurd hG (not_lt.2 h1)
  · -- few edges are lost
    let A := (P.nonUniforms G ρ').biUnion fun (U, V) ↦ U ×ˢ V
    let B := P.parts.biUnion offDiag
    let C := (P.sparsePairs G (η' / 8)).biUnion fun (U, V) ↦ G.interedges U V
    have h1 : pr univ univ (fun x y => G.Adj x y ∧ ¬G'.Adj x y) ≤ (A ∪ B ∪ C).card := by
      rw [pr, ← sum_product', ← card_filter]
      refine card_le_card fun ⟨x, y⟩ h => ?_
      rw [mem_filter] at h
      obtain ⟨-, hxy, hn⟩ := h
      have hx := P.mem_part (mem_univ x)
      have hy := P.mem_part (mem_univ y)
      have hxP := P.part_mem.2 (mem_univ x)
      have hyP := P.part_mem.2 (mem_univ y)
      simp only [mem_union, A, B, C, mem_biUnion]
      by_cases h1 : P.part x = P.part y
      · refine Or.inl (Or.inr ⟨_, hxP, mem_offDiag.2 ⟨hx, h1 ▸ hy, hxy.ne⟩⟩)
      by_cases h2 : G.IsUniform ρ' (P.part x) (P.part y)
      swap
      · exact Or.inl (Or.inl ⟨(P.part x, P.part y),
          (Finpartition.mk_mem_nonUniforms P G).2 ⟨hxP, hyP, h1, h2⟩, mem_product.2 ⟨hx, hy⟩⟩)
      by_cases h3 : (G.edgeDensity (P.part x) (P.part y) : ℝ) < η' / 8
      · exact Or.inr ⟨(P.part x, P.part y),
          (Finpartition.mk_mem_sparsePairs _ _ _ _ _).2 ⟨hxP, hyP, h1, h3⟩,
          (SimpleGraph.mem_interedges_iff G).2 ⟨hx, hy, hxy⟩⟩
      exact absurd ⟨hxy, _, hxP, _, hyP, hx, hy, h1, h2, not_lt.1 h3⟩ hn
    have hA : (A.card : ℝ) ≤ 4 * ρ' * (N : ℝ) ^ 2 := by
      have := hP1.sum_nonUniforms_lt (G := G) univ_nonempty hρ'0 hP4
      rw [card_univ] at this
      exact_mod_cast this.le
    have hB : (B.card : ℝ) ≤ η' / 16 * (N : ℝ) ^ 2 := by
      have h4 : 4 / (η' / 8) ≤ (P.parts.card : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hP2)
      have := hP1.card_biUnion_offDiag_le (ε := η' / 8) (by positivity) h4
      rw [card_univ] at this
      refine le_trans this (le_of_eq ?_)
      push_cast [hN]; ring
    have hC : (C.card : ℝ) ≤ η' / 2 * (N : ℝ) ^ 2 := by
      have := hP1.card_interedges_sparsePairs_le (G := G) (ε := η' / 8) (by positivity)
      rw [card_univ] at this
      refine le_trans this (le_of_eq ?_)
      push_cast [hN]; ring
    have h2 : ((A ∪ B ∪ C).card : ℝ) ≤ A.card + B.card + C.card := by
      exact_mod_cast le_trans (card_union_le _ _) (Nat.add_le_add_right (card_union_le _ _) _)
    have h3 : 4 * ρ' ≤ η' / 4 := by
      have : ρ' ≤ η' / 16 := min_le_right _ _
      linarith
    have h4 : η' ≤ η := min_le_left _ _
    have h5 : (pr univ univ (fun x y => G.Adj x y ∧ ¬G'.Adj x y) : ℝ)
        ≤ (A ∪ B ∪ C).card := by exact_mod_cast h1
    have h6 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (N : ℝ))
    have h7 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (N : ℝ))
    suffices h9 : ((A ∪ B ∪ C).card : ℝ) ≤ η * (N : ℝ) ^ 2 by
      refine le_trans ?_ h9
      convert h5
    refine h2.trans ((add_le_add (add_le_add (hA.trans h6) hB) hC).trans ?_)
    have h8 := mul_nonneg hη'0.le (sq_nonneg (N : ℝ))
    calc η' / 4 * (N : ℝ) ^ 2 + η' / 16 * (N : ℝ) ^ 2 + η' / 2 * (N : ℝ) ^ 2
        ≤ η' * (N : ℝ) ^ 2 := by linarith
      _ ≤ η * (N : ℝ) ^ 2 := h7

end GtzExpansionMatching
