import Conjectures.ErdosNathansonSimultaneousOrders.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Fintype.BigOperators

/-!
# Forbidden sums and mixed Sidon collisions as edges of bounded degree
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Filter

/-- A residue class. -/
def cls (Q c : ℕ) : Set ℕ := {x | x % Q = c % Q}

/-- The data chosen after the cutoffs: a finite set `D` and a list `Λ` of forbidden sums. -/
structure Data (w K J : ℕ) (R : Set ℕ) (D : Finset ℕ) (Λ : Finset (ℕ × ℕ)) : Prop where
  cardD : D.card ≤ K
  disj : Disjoint (↑D) R
  sidon : Sidon (↑D ∪ (R ∩ Set.Iic J))
  cardΛ : Λ.card ≤ K
  list : ∀ p ∈ Λ, 1 ≤ p.1 ∧ p.1 ≤ w ∧ w * J < p.2

/-- The edges: supports of forbidden sums, and `R`-parts of nontrivial pair collisions. -/
def IsEdge (R : Set ℕ) (Q c : ℕ) (D : Finset ℕ) (Λ : Finset (ℕ × ℕ)) (e : Finset ℕ) : Prop :=
  (∃ p ∈ Λ, ∃ x : Fin p.1 → ℕ, (∀ i, x i ∈ R ∩ cls Q c) ∧ ∑ i, x i = p.2 ∧ e = univ.image x) ∨
  (∃ a b c' d : ℕ, (a ∈ (↑D ∪ R : Set ℕ) ∧ b ∈ (↑D ∪ R : Set ℕ) ∧ c' ∈ (↑D ∪ R : Set ℕ) ∧
    d ∈ (↑D ∪ R : Set ℕ)) ∧ a + b = c' + d ∧ a ≠ c' ∧ a ≠ d ∧
    ∀ v, v ∈ e ↔ v ∈ R ∧ (v = a ∨ v = b ∨ v = c' ∨ v = d))

lemma IsEdge.subset {R : Set ℕ} {Q c D Λ e} (h : IsEdge R Q c D Λ e) : ∀ v ∈ e, v ∈ R := by
  intro v hv
  rcases h with ⟨p, -, x, hx, -, rfl⟩ | ⟨a, b, c', d, -, -, -, -, he⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    exact (hx i).1
  · exact ((he v).1 hv).1

section

variable {w K J Q c : ℕ} {R : Set ℕ} {D : Finset ℕ} {Λ : Finset (ℕ × ℕ)}

/-- Every edge has a vertex above `J`. -/
lemma edge_large (hd : Data w K J R D Λ) {e : Finset ℕ}
    (he : IsEdge R Q c D Λ e) : ∃ v ∈ e, J < v := by
  by_contra h
  push Not at h
  rcases he with ⟨p, hp, x, hx, hs, rfl⟩ | ⟨a, b, c', d, ⟨ha, hb, hc, hd'⟩, hsum, hac, had, he⟩
  · have h1 := (hd.list p hp).2
    have : ∑ i, x i ≤ ∑ _i : Fin p.1, J :=
      sum_le_sum fun i _ => h _ (mem_image_of_mem _ (mem_univ _))
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hs] at this
    have := Nat.mul_le_mul_right J h1.1
    omega
  · have key : ∀ v ∈ (↑D ∪ R : Set ℕ), (v = a ∨ v = b ∨ v = c' ∨ v = d) →
        v ∈ (↑D ∪ (R ∩ Set.Iic J) : Set ℕ) := by
      intro v hv hor
      rcases hv with hv | hv
      · exact Or.inl hv
      · exact Or.inr ⟨hv, h v ((he v).2 ⟨hv, hor⟩)⟩
    rcases hd.sidon a (key a ha (Or.inl rfl)) b (key b hb (Or.inr (Or.inl rfl)))
      c' (key c' hc (Or.inr (Or.inr (Or.inl rfl)))) d (key d hd' (Or.inr (Or.inr (Or.inr rfl))))
      hsum with ⟨h1, -⟩ | ⟨h1, -⟩
    exacts [hac h1, had h1]

lemma edge_card (hw : 3 ≤ w) (hR : Sidon R) (hd : Data w K J R D Λ) {e : Finset ℕ}
    (he : IsEdge R Q c D Λ e) : e.card ≤ w := by
  classical
  rcases he with ⟨p, hp, x, hx, hs, rfl⟩ | ⟨a, b, c', d, ⟨ha, hb, hc, hd'⟩, hsum, hac, had, he⟩
  · exact card_image_le.trans (by simpa using (hd.list p hp).2.1)
  · have hsub : e ⊆ {a, b, c', d} := by
      intro v hv
      simpa using ((he v).1 hv).2
    have hD : ∃ v ∈ ({a, b, c', d} : Finset ℕ), v ∈ D := by
      by_contra hcon
      push Not at hcon
      have key : ∀ v, v ∈ (↑D ∪ R : Set ℕ) → v ∈ ({a, b, c', d} : Finset ℕ) → v ∈ R := by
        intro v hv hm
        exact hv.resolve_left (hcon v hm)
      rcases hR a (key a ha (by simp)) b (key b hb (by simp)) c' (key c' hc (by simp))
        d (key d hd' (by simp)) hsum with ⟨h1, -⟩ | ⟨h1, -⟩
      exacts [hac h1, had h1]
    obtain ⟨v, hv, hvD⟩ := hD
    have hve : v ∉ e := fun h => Set.disjoint_left.1 hd.disj hvD ((he v).1 h).1
    have h1 : e ⊆ ({a, b, c', d} : Finset ℕ).erase v := fun u hu =>
      mem_erase.2 ⟨fun h => hve (h ▸ hu), hsub hu⟩
    have h2 : ({a, b, c', d} : Finset ℕ).card ≤ 4 := card_le_four
    have h3 := card_le_card h1
    rw [card_erase_of_mem hv] at h3
    omega

/-- The degree bound, depending only on `K`, `w` and the short-sums bound `B`. -/
def degBound (w K B : ℕ) : ℕ := K * (w * (B + 1)) + (2 * K + K + K + 3 * (K * K))

lemma edge_degree (hR : Sidon R) {B : ℕ}
    (hB : ∀ j, 1 ≤ j → j < w → ∀ t : ℕ, {x : Fin j → ℕ | (∀ i, x i ∈ R) ∧ ∑ i, x i = t}.ncard ≤ B)
    (hd : Data w K J R D Λ) {v : ℕ} (hv : v ∈ R) (S : Finset (Finset ℕ))
    (hS : ∀ e ∈ S, IsEdge R Q c D Λ e ∧ v ∈ e) : S.card ≤ degBound w K B := by
  classical
  -- supports of forbidden sums through `v`
  have hfin : ∀ (j t : ℕ), {x : Fin j → ℕ | (∀ i, x i ∈ R) ∧ ∑ i, x i = t}.Finite :=
    fun j t => finite_tuples_sum j t R
  have hB' : ∀ j, j < w → ∀ t : ℕ, (hfin j t).toFinset.card ≤ B + 1 := by
    intro j hj t
    rw [← Set.ncard_eq_toFinset_card _ (hfin j t)]
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · refine le_trans ?_ (Nat.le_add_left 1 B)
      exact (Set.ncard_le_one (hfin 0 t)).2 fun a _ b _ => funext fun i => i.elim0
    · exact (hB j h0 hj t).trans (Nat.le_succ B)
  set S1 : Finset (Finset ℕ) := Λ.biUnion fun p =>
    if h : 1 ≤ p.1 ∧ p.1 ≤ w then
      (range p.1).biUnion fun _ => (hfin (p.1 - 1) (p.2 - v)).toFinset.image
        fun y => insert v (univ.image y)
    else ∅ with hS1
  -- collisions through `v`
  set coll : ℕ × ℕ × ℕ → Prop := fun q => q.1 ∈ (↑D ∪ R : Set ℕ) ∧ q.2.1 ∈ (↑D ∪ R : Set ℕ) ∧
    q.2.2 ∈ (↑D ∪ R : Set ℕ) ∧ v + q.1 = q.2.1 + q.2.2 ∧ v ≠ q.2.1 ∧ v ≠ q.2.2 with hcoll
  have hvD : v ∉ D := fun h => Set.disjoint_left.1 hd.disj h hv
  -- the four kinds of collision triples
  set A1 : Set (ℕ × ℕ × ℕ) := {q | coll q ∧ q.1 ∈ D ∧ q.2.1 ∈ R ∧ q.2.2 ∈ R}
  set A2 : Set (ℕ × ℕ × ℕ) := {q | coll q ∧ q.1 ∈ R ∧ q.2.1 ∈ D ∧ q.2.2 ∈ R}
  set A3 : Set (ℕ × ℕ × ℕ) := {q | coll q ∧ q.1 ∈ R ∧ q.2.1 ∈ R ∧ q.2.2 ∈ D}
  set A4 : Set (ℕ × ℕ × ℕ) := {q | coll q ∧ q.1 ∈ D ∧ q.2.1 ∈ D}
  set A5 : Set (ℕ × ℕ × ℕ) := {q | coll q ∧ q.1 ∈ D ∧ q.2.2 ∈ D}
  set A6 : Set (ℕ × ℕ × ℕ) := {q | coll q ∧ q.2.1 ∈ D ∧ q.2.2 ∈ D}
  -- bounding a set by its image under an injective code
  have hbound : ∀ (A : Set (ℕ × ℕ × ℕ)) (F : Finset (ℕ × ℕ)) (g : ℕ × ℕ × ℕ → ℕ × ℕ),
      Set.MapsTo g A F → Set.InjOn g A → A.Finite ∧ A.ncard ≤ F.card := by
    intro A F g hm hi
    refine ⟨Set.Finite.of_injOn hm hi F.finite_toSet, ?_⟩
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn g hm hi F.finite_toSet
  have hbool : (range 2 ×ˢ D).card ≤ 2 * K := by
    rw [card_product, card_range]; exact Nat.mul_le_mul_left _ hd.cardD
  have h1 : A1.Finite ∧ A1.ncard ≤ 2 * K := by
    obtain ⟨hf, hc⟩ := hbound A1 (range 2 ×ˢ D)
      (fun q => (if q.2.1 ≤ q.2.2 then 0 else 1, q.1)) (by
        intro q hq
        refine mem_product.2 ⟨mem_range.2 ?_, hq.2.1⟩
        dsimp only; split <;> omega) (by
        rintro ⟨b, x, y⟩ ⟨hc, hb, hx, hy⟩ ⟨b', x', y'⟩ ⟨hc', hb', hx', hy'⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨ho, rfl⟩ := h
        have e1 := hc.2.2.2.1
        have e2 := hc'.2.2.2.1
        dsimp only at e1 e2 hx hy hx' hy'
        rcases hR x hx y hy x' hx' y' hy' (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · split_ifs at ho <;> (have : x = y := by omega) <;> subst this <;> rfl)
    exact ⟨hf, hc.trans hbool⟩
  have h2 : A2.Finite ∧ A2.ncard ≤ K := by
    obtain ⟨hf, hc⟩ := hbound A2 (D.image fun d => (d, 0)) (fun q => (q.2.1, 0))
      (fun q hq => mem_image.2 ⟨_, hq.2.2.1, rfl⟩) (by
        rintro ⟨b, x, y⟩ ⟨hc, hb, hx, hy⟩ ⟨b', x', y'⟩ ⟨hc', hb', hx', hy'⟩ h
        simp only [Prod.mk.injEq, and_true] at h
        subst h
        have e1 := hc.2.2.2.1
        have e2 := hc'.2.2.2.1
        dsimp only at e1 e2 hx hb hy hb' hy'
        have hne : v ≠ x := fun h => hvD (h ▸ hx)
        rcases hR y hy b' hb' y' hy' b hb (by omega) with ⟨rfl, rfl⟩ | ⟨h3, -⟩
        · rfl
        · omega)
    exact ⟨hf, hc.trans (card_image_le.trans hd.cardD)⟩
  have h3 : A3.Finite ∧ A3.ncard ≤ K := by
    obtain ⟨hf, hc⟩ := hbound A3 (D.image fun d => (d, 0)) (fun q => (q.2.2, 0))
      (fun q hq => mem_image.2 ⟨_, hq.2.2.2, rfl⟩) (by
        rintro ⟨b, x, y⟩ ⟨hc, hb, hx, hy⟩ ⟨b', x', y'⟩ ⟨hc', hb', hx', hy'⟩ h
        simp only [Prod.mk.injEq, and_true] at h
        subst h
        have e1 := hc.2.2.2.1
        have e2 := hc'.2.2.2.1
        dsimp only at e1 e2 hy hb hx hb' hx'
        have hne : v ≠ y := fun h => hvD (h ▸ hy)
        rcases hR x hx b' hb' x' hx' b hb (by omega) with ⟨rfl, rfl⟩ | ⟨h3, -⟩
        · rfl
        · omega)
    exact ⟨hf, hc.trans (card_image_le.trans hd.cardD)⟩
  have hDD : (D ×ˢ D).card ≤ K * K := by
    rw [card_product]; exact Nat.mul_le_mul hd.cardD hd.cardD
  have h4 : A4.Finite ∧ A4.ncard ≤ K * K := by
    obtain ⟨hf, hc⟩ := hbound A4 (D ×ˢ D) (fun q => (q.1, q.2.1))
      (fun q hq => mem_product.2 ⟨hq.2.1, hq.2.2⟩) (by
        rintro ⟨b, x, y⟩ ⟨hc, -⟩ ⟨b', x', y'⟩ ⟨hc', -⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have e1 := hc.2.2.2.1
        have e2 := hc'.2.2.2.1
        dsimp only at e1 e2
        obtain rfl : y = y' := by omega
        rfl)
    exact ⟨hf, hc.trans hDD⟩
  have h5 : A5.Finite ∧ A5.ncard ≤ K * K := by
    obtain ⟨hf, hc⟩ := hbound A5 (D ×ˢ D) (fun q => (q.1, q.2.2))
      (fun q hq => mem_product.2 ⟨hq.2.1, hq.2.2⟩) (by
        rintro ⟨b, x, y⟩ ⟨hc, -⟩ ⟨b', x', y'⟩ ⟨hc', -⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have e1 := hc.2.2.2.1
        have e2 := hc'.2.2.2.1
        dsimp only at e1 e2
        obtain rfl : x = x' := by omega
        rfl)
    exact ⟨hf, hc.trans hDD⟩
  have h6 : A6.Finite ∧ A6.ncard ≤ K * K := by
    obtain ⟨hf, hc⟩ := hbound A6 (D ×ˢ D) (fun q => (q.2.1, q.2.2))
      (fun q hq => mem_product.2 ⟨hq.2.1, hq.2.2⟩) (by
        rintro ⟨b, x, y⟩ ⟨hc, -⟩ ⟨b', x', y'⟩ ⟨hc', -⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have e1 := hc.2.2.2.1
        have e2 := hc'.2.2.2.1
        dsimp only at e1 e2
        obtain rfl : b = b' := by omega
        rfl)
    exact ⟨hf, hc.trans hDD⟩
  set A := A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6 with hA
  have hAf : A.Finite := ((((h1.1.union h2.1).union h3.1).union h4.1).union h5.1).union h6.1
  have hAc : A.ncard ≤ 2 * K + K + K + 3 * (K * K) := by
    have u := fun s t : Set (ℕ × ℕ × ℕ) => Set.ncard_union_le s t
    have := u (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5) A6
    have := u (A1 ∪ A2 ∪ A3 ∪ A4) A5
    have := u (A1 ∪ A2 ∪ A3) A4
    have := u (A1 ∪ A2) A3
    have := u A1 A2
    have := h1.2
    have := h2.2
    have := h3.2
    have := h4.2
    have := h5.2
    have := h6.2
    rw [hA]; omega
  set S2 : Finset (Finset ℕ) := hAf.toFinset.image fun q =>
    ({v, q.1, q.2.1, q.2.2} : Finset ℕ).filter fun u => u ∉ D with hS2
  have hcover : S ⊆ S1 ∪ S2 := by
    intro e heS
    obtain ⟨he, hve⟩ := hS e heS
    rw [mem_union]
    rcases he with ⟨p, hp, x, hx, hs, rfl⟩ | ⟨a, b, c', d, ⟨ha, hb, hc, hd'⟩, hsum, hac, had, he⟩
    · left
      obtain ⟨i, -, hi⟩ := mem_image.1 hve
      have hpl := hd.list p hp
      refine mem_biUnion.2 ⟨p, hp, ?_⟩
      rw [dite_eq_left (show 1 ≤ p.1 ∧ p.1 ≤ w from ⟨hpl.1, hpl.2.1⟩)]
      refine mem_biUnion.2 ⟨0, mem_range.2 hpl.1, ?_⟩
      obtain ⟨n, hn⟩ : ∃ n, p.1 = n + 1 := ⟨p.1 - 1, by omega⟩
      have key : ∀ (m : ℕ) (x : Fin m → ℕ), m = n + 1 → (∀ i, x i ∈ R) → ∀ t, ∑ i, x i = t →
          ∀ i, x i = v → ∃ y : Fin n → ℕ, (∀ i, y i ∈ R) ∧ ∑ i, y i = t - v ∧
            insert v (univ.image y) = univ.image x := by
        intro m x hm hx t ht i hi
        subst hm
        refine ⟨x ∘ i.succAbove, fun _ => hx _, ?_, ?_⟩
        · rw [Fin.sum_univ_succAbove _ i, hi] at ht
          simp only [Function.comp_apply]
          omega
        · ext u
          simp only [mem_insert, mem_image, mem_univ, true_and, Function.comp_apply]
          constructor
          · rintro (rfl | ⟨l, rfl⟩)
            exacts [⟨i, hi⟩, ⟨_, rfl⟩]
          · rintro ⟨l, rfl⟩
            rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨l', rfl⟩
            exacts [Or.inl hi, Or.inr ⟨l', rfl⟩]
      obtain ⟨y, hy, hys, hyi⟩ := key p.1 x hn (fun i => (hx i).1) p.2 hs i hi
      have : p.1 - 1 = n := by omega
      rw [this]
      exact mem_image.2 ⟨y, (hfin _ _).mem_toFinset.2 ⟨hy, hys⟩, hyi⟩
    · right
      have hvor := ((he v).1 hve).2
      have hfilter : ∀ b1 c1 d1 : ℕ, b1 ∈ (↑D ∪ R : Set ℕ) → c1 ∈ (↑D ∪ R : Set ℕ) →
          d1 ∈ (↑D ∪ R : Set ℕ) →
          (∀ u, (u = v ∨ u = b1 ∨ u = c1 ∨ u = d1) ↔ (u = a ∨ u = b ∨ u = c' ∨ u = d)) →
          e = ({v, b1, c1, d1} : Finset ℕ).filter fun u => u ∉ D := by
        intro b1 c1 d1 hb1 hc1 hd1 hiff
        ext u
        rw [mem_filter, he u]
        simp only [mem_insert, mem_singleton]
        constructor
        · rintro ⟨huR, hor⟩
          exact ⟨(hiff u).2 hor, fun h => Set.disjoint_left.1 hd.disj h huR⟩
        · rintro ⟨hor, huD⟩
          refine ⟨?_, (hiff u).1 hor⟩
          have : u ∈ (↑D ∪ R : Set ℕ) := by
            rcases hor with rfl | rfl | rfl | rfl
            exacts [Or.inr hv, hb1, hc1, hd1]
          exact this.resolve_left huD
      have key : ∀ b1 c1 d1 : ℕ, coll (b1, c1, d1) →
          (∀ u, (u = v ∨ u = b1 ∨ u = c1 ∨ u = d1) ↔ (u = a ∨ u = b ∨ u = c' ∨ u = d)) →
          e ∈ S2 := by
        intro b1 c1 d1 hco hiff
        refine mem_image.2 ⟨(b1, c1, d1), hAf.mem_toFinset.2 ?_,
          (hfilter b1 c1 d1 hco.1 hco.2.1 hco.2.2.1 hiff).symm⟩
        obtain ⟨m1, m2, m3, hs, n1, n2⟩ := hco
        dsimp only at m1 m2 m3 hs n1 n2
        have hco : coll (b1, c1, d1) := ⟨m1, m2, m3, hs, n1, n2⟩
        simp only [hA, Set.mem_union]
        by_cases p1 : b1 ∈ D <;> by_cases p2 : c1 ∈ D <;> by_cases p3 : d1 ∈ D
        all_goals try first
          | exact Or.inr ⟨hco, p2, p3⟩
          | exact Or.inl (Or.inr ⟨hco, p1, p3⟩)
          | exact Or.inl (Or.inl (Or.inr ⟨hco, p1, p2⟩))
          | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
              ⟨hco, p1, m2.resolve_left p2, m3.resolve_left p3⟩))))
          | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              ⟨hco, m1.resolve_left p1, p2, m3.resolve_left p3⟩))))
          | exact Or.inl (Or.inl (Or.inl (Or.inr
              ⟨hco, m1.resolve_left p1, m2.resolve_left p2, p3⟩)))
        -- no entry in `D`: the collision would lie in `R`
        rcases hR v hv b1 (m1.resolve_left p1) c1 (m2.resolve_left p2) d1 (m3.resolve_left p3) hs
          with ⟨h, -⟩ | ⟨h, -⟩
        exacts [(n1 h).elim, (n2 h).elim]
      rcases hvor with rfl | rfl | rfl | rfl
      · exact key b c' d ⟨hb, hc, hd', hsum, hac, had⟩ (fun u => by tauto)
      · exact key a c' d ⟨ha, hc, hd', by dsimp only; omega,
          show v ≠ c' by omega, show v ≠ d by omega⟩ (fun u => by tauto)
      · exact key d a b ⟨hd', ha, hb, by dsimp only; omega,
          show v ≠ a from Ne.symm hac, show v ≠ b by omega⟩ (fun u => by tauto)
      · exact key c' a b ⟨hc, ha, hb, by dsimp only; omega,
          show v ≠ a from Ne.symm had, show v ≠ b by omega⟩ (fun u => by tauto)
  have hS1c : S1.card ≤ K * (w * (B + 1)) := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul _ _ (w * (B + 1)) fun p hp => ?_).trans
      (by simpa using Nat.mul_le_mul_right _ hd.cardΛ)
    by_cases h : 1 ≤ p.1 ∧ p.1 ≤ w
    · rw [dite_eq_left h]
      refine card_biUnion_le.trans ?_
      refine (sum_le_card_nsmul _ _ (B + 1) fun _ _ =>
        card_image_le.trans (hB' _ (by omega) _)).trans ?_
      rw [card_range, smul_eq_mul]
      exact Nat.mul_le_mul_right _ h.2
    · rw [dite_eq_right h]; simp
  have hS2c : S2.card ≤ 2 * K + K + K + 3 * (K * K) := by
    refine card_image_le.trans ?_
    rw [← Set.ncard_eq_toFinset_card _ hAf]
    exact hAc
  exact (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add hS1c hS2c))

end

end ErdosNathansonSimultaneousOrders
