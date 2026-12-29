import Conjectures.RamaniCrownBlocks.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.LinearCombination

/-!
# From intersecting blocks to crown-free linear hypergraphs

A proof of the transfer of Ramani (Theorem 3.3 and Corollary 3.4 of arXiv:2608.16035v1): a block
`G` with an `(r + 2 - k)`-fold transversal `B` gives linear `r`-uniform hypergraphs on `n` vertices
without a `k`-crown and with at least `(#G / #B) n - C √n` edges. Copies of `G` indexed by points of
an affine plane of prime order keep the points of `B` private, and share the other points.
-/

open Finset

namespace RamaniCrownBlocks

/-- An `r`-uniform hypergraph in which two distinct edges share at most one vertex. -/
structure IsLinearUniform {V : Type*} [DecidableEq V] (r : ℕ) (H : Finset (Finset V)) : Prop where
  card_edge : ∀ E ∈ H, #E = r
  card_inter : ∀ E ∈ H, ∀ F ∈ H, E ≠ F → #(E ∩ F) ≤ 1

/-- `H` contains no `k`-crown: no edge (the base) meets each of `k` pairwise disjoint edges in
exactly one vertex. -/
def CrownFree {V : Type*} [DecidableEq V] (k : ℕ) (H : Finset (Finset V)) : Prop :=
  ¬ ∃ E₀ ∈ H, ∃ E : Fin k → Finset V, (∀ i, E i ∈ H) ∧ (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
    ∀ i, #(E₀ ∩ E i) = 1

/-- In a linear uniform hypergraph and for `k ≥ 2` it is the same to ask that the base meets every
petal. -/
lemma crownFree_iff {V : Type*} [DecidableEq V] {r k : ℕ} {H : Finset (Finset V)}
    (hH : IsLinearUniform r H) (hk : 2 ≤ k) : CrownFree k H ↔
      ¬ ∃ E₀ ∈ H, ∃ E : Fin k → Finset V, (∀ i, E i ∈ H) ∧
        (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧ ∀ i, (E₀ ∩ E i).Nonempty := by
  refine not_congr (exists_congr fun E₀ => and_congr_right fun h0 => exists_congr fun E =>
    and_congr_right fun hE => and_congr_right fun hd =>
      ⟨fun h i => card_pos.1 (by rw [h i]; exact one_pos), fun h i => ?_⟩)
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  obtain ⟨j, hj⟩ := exists_ne i
  refine le_antisymm (hH.card_inter _ h0 _ (hE i) fun he => ?_) (card_pos.2 (h i))
  have h1 := h j
  rw [he, disjoint_iff_inter_eq_empty.1 (hd i j hj.symm)] at h1
  exact not_nonempty_empty h1

open Classical in
/-- The largest number of edges of a linear `r`-uniform hypergraph on `n` vertices without a
`k`-crown. -/
noncomputable def exLin (r k n : ℕ) : ℕ :=
  ({H | IsLinearUniform r H ∧ CrownFree k H} : Finset (Finset (Finset (Fin n)))).sup card

lemma le_exLin {r k n : ℕ} {H : Finset (Finset (Fin n))} (h1 : IsLinearUniform r H)
    (h2 : CrownFree k H) : #H ≤ exLin r k n := by
  classical
  exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, h1, h2⟩)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Finset (Finset V)} {B : Finset V}

/-- The amalgamation with `N` copies over the affine plane of prime order `K`. -/
lemma amalgamation {r k K N n : ℕ} (hG : IsBlock r G) (hk : 3 ≤ k) (hkr : k ≤ r)
    (hB : ∀ F ∈ G, r + 2 - k ≤ #(F ∩ B)) (hK : K.Prime) (hV : Fintype.card V ≤ K)
    (hN : N ≤ K ^ 2) (hn : N * #B + Fintype.card V * K ≤ n) : N * #G ≤ exLin r k n := by
  have : Fact K.Prime := ⟨hK⟩
  obtain ⟨c⟩ : Nonempty (V ↪ ZMod K) :=
    Function.Embedding.nonempty_of_card_le (by rwa [ZMod.card])
  obtain ⟨e⟩ : Nonempty (Fin N ↪ ZMod K × ZMod K) :=
    Function.Embedding.nonempty_of_card_le (by
      rwa [Fintype.card_fin, Fintype.card_prod, ZMod.card, ← sq])
  obtain ⟨f⟩ : Nonempty ((Fin N × B) ⊕ (V × ZMod K) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by
      rwa [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, ZMod.card,
        Fintype.card_fin, Fintype.card_coe])
  let φ : Fin N → V → (Fin N × B) ⊕ (V × ZMod K) := fun x p =>
    if h : p ∈ B then .inl (x, ⟨p, h⟩) else .inr (p, (e x).1 + c p * (e x).2)
  have hφ : ∀ {x y p p'}, φ x p = φ y p' → p = p' ∧ (p ∈ B → x = y) ∧
      (p ∉ B → (e x).1 + c p * (e x).2 = (e y).1 + c p * (e y).2) := by
    intro x y p p' h
    by_cases h1 : p ∈ B <;> by_cases h2 : p' ∈ B <;> simp only [φ, h1, h2, dite_true, dite_false,
      Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq, reduceCtorEq] at h
    · exact ⟨h.2, fun _ => h.1, fun h3 => absurd h1 h3⟩
    · obtain ⟨rfl, h⟩ := h
      exact ⟨rfl, fun h3 => absurd h3 h1, fun _ => h⟩
  let Φ : Fin N → V ↪ Fin n := fun x => ⟨fun p => f (φ x p), fun p p' h => (hφ (f.injective h)).1⟩
  have hΦ : ∀ {x y p p'}, Φ x p = Φ y p' → p = p' ∧ (p ∈ B → x = y) ∧
      (p ∉ B → (e x).1 + c p * (e x).2 = (e y).1 + c p * (e y).2) := fun h => hφ (f.injective h)
  -- two copies share at most one vertex
  have hcopy : ∀ x y, x ≠ y → ∀ E F : Finset V, #(E.map (Φ x) ∩ F.map (Φ y)) ≤ 1 := by
    intro x y hxy E F
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [mem_inter, mem_map] at ha hb
    obtain ⟨⟨p, -, rfl⟩, p', -, hp⟩ := ha
    obtain ⟨⟨s, -, rfl⟩, s', -, hs⟩ := hb
    obtain ⟨-, h1, h2⟩ := hΦ hp.symm
    obtain ⟨-, h3, h4⟩ := hΦ hs.symm
    have h2 := h2 fun h => hxy (h1 h)
    have h4 := h4 fun h => hxy (h3 h)
    by_contra hne
    have hps : c p - c s ≠ 0 := sub_ne_zero.2 fun h => hne (by rw [c.injective h])
    have h5 : (e x).2 = (e y).2 := by
      refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hps)
      linear_combination h2 - h4
    have h6 : (e x).1 = (e y).1 := by rw [h5] at h2; exact add_right_cancel h2
    exact hxy (e.injective (Prod.ext h6 h5))
  let H : Finset (Finset (Fin n)) := (univ ×ˢ G).image fun x => x.2.map (Φ x.1)
  have hHmem : ∀ {E}, E ∈ H ↔ ∃ x, ∃ F ∈ G, F.map (Φ x) = E := by simp [H]
  have hcard : #H = N * #G := by
    rw [card_image_of_injOn, card_product, card_univ, Fintype.card_fin]
    rintro ⟨x, E⟩ hE ⟨y, F⟩ hF h
    simp only at h
    have hE' : E ∈ G := (mem_product.1 hE).2
    by_cases hxy : x = y
    · subst hxy
      rw [map_injective _ h]
    · have h1 := hcopy x y hxy E F
      rw [h, inter_self, card_map,
        hG.card_edge F (mem_product.1 hF).2] at h1
      omega
  rw [← hcard]
  refine le_exLin ⟨fun E hE => ?_, fun E hE F hF hne => ?_⟩ ?_
  · obtain ⟨x, E, hE', rfl⟩ := hHmem.1 hE
    rw [card_map, hG.card_edge E hE']
  · obtain ⟨x, E, hE', rfl⟩ := hHmem.1 hE
    obtain ⟨y, F, hF', rfl⟩ := hHmem.1 hF
    by_cases hxy : x = y
    · subst hxy
      rw [← map_inter, card_map, hG.card_inter E hE' F hF' fun h => hne (by rw [h])]
    · exact hcopy x y hxy E F
  · rintro ⟨E₀, hE₀, E, hE, hdis, hmeet⟩
    obtain ⟨x, F₀, hF₀, rfl⟩ := hHmem.1 hE₀
    choose y F hF hFE using fun i => hHmem.1 (hE i)
    have hat : ∀ i, ∃ p ∈ F₀, Φ x p ∈ E i := fun i => by
      obtain ⟨a, ha⟩ := card_pos.1 (by rw [hmeet i]; exact one_pos)
      rw [mem_inter, mem_map] at ha
      obtain ⟨⟨p, hp, rfl⟩, h⟩ := ha
      exact ⟨p, hp, h⟩
    choose p hp hpE using hat
    have hpinj : Function.Injective p := fun i j hij => by
      by_contra hne
      exact disjoint_left.1 (hdis i j hne) (hpE i) (hij ▸ hpE j)
    -- two attachment points are private
    have h1 : #{i | p i ∉ B} ≤ #(F₀ \ B) :=
      card_le_card_of_injOn p (fun i hi => mem_coe.2
        (mem_sdiff.2 ⟨hp i, (mem_filter.1 (mem_coe.1 hi)).2⟩)) hpinj.injOn
    have h2 := card_inter_add_card_sdiff F₀ B
    rw [hG.card_edge F₀ hF₀] at h2
    have h3 := hB F₀ hF₀
    have h4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun i => p i ∈ B)
    rw [card_univ, Fintype.card_fin] at h4
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (by omega : 1 < #{i | p i ∈ B})
    have hsame : ∀ i, p i ∈ B → y i = x := fun i hi => by
      have h5 := hpE i
      rw [← hFE i, mem_map] at h5
      obtain ⟨p', -, h6⟩ := h5
      exact ((hΦ h6.symm).2.1 hi).symm
    have hi := hsame i (mem_filter.1 hi).2
    have hj := hsame j (mem_filter.1 hj).2
    have hd := hdis i j hij
    rw [← hFE i, ← hFE j, hi, hj, disjoint_map] at hd
    have h7 := disjoint_iff_inter_eq_empty.1 hd
    by_cases h8 : F i = F j
    · rw [h8, inter_self] at h7
      have := hG.card_edge _ (hF j)
      rw [h7, card_empty] at this
      omega
    · have := hG.card_inter _ (hF i) _ (hF j) h8
      rw [h7, card_empty] at this
      omega

/-- **Transfer.** A block `G` and an `(r + 2 - k)`-fold transversal `B` give crown-free linear
hypergraphs with at least `(#G / #B) n - C √n` edges, for every number `n` of vertices. -/
theorem exists_exLin_lower {r k : ℕ} (hG : IsBlock r G) (hk : 3 ≤ k) (hkr : k ≤ r)
    (hB : ∀ F ∈ G, r + 2 - k ≤ #(F ∩ B)) :
    ∃ C : ℝ, ∀ n : ℕ, (#G / #B : ℝ) * n - C * √n ≤ exLin r k n := by
  have hb : 0 < #B := by
    obtain ⟨F, hF⟩ := hG.nonempty
    have := hB F hF
    have := card_le_card (inter_subset_right (s₁ := F) (s₂ := B))
    omega
  set s := Fintype.card V
  have hb' : (0 : ℝ) < #B := by exact_mod_cast hb
  refine ⟨(#G / #B : ℝ) * (s * (2 * (s + 2))) + #G, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨K, hK, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.sqrt n + s + 1) (by omega)
  have hsn : (1 : ℝ) ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hKn : (K : ℝ) ≤ 2 * (s + 2) * √n := by
    have h3 : (K : ℝ) ≤ 2 * (Nat.sqrt n + s + 1) := by exact_mod_cast h2
    have h4 : (Nat.sqrt n : ℝ) ≤ √n := Real.nat_sqrt_le_real_sqrt
    have h5 : ((s : ℝ) + 1) * 1 ≤ (s + 1) * √n := mul_le_mul_of_nonneg_left hsn (by positivity)
    linarith
  have hm : (0 : ℝ) ≤ #G / #B := by positivity
  have hsK : (#G / #B : ℝ) * (s * K) ≤ (#G / #B : ℝ) * (s * (2 * (s + 2))) * √n := by
    have : (s : ℝ) * K ≤ s * (2 * (s + 2) * √n) := mul_le_mul_of_nonneg_left hKn (by positivity)
    calc _ ≤ (#G / #B : ℝ) * (s * (2 * (s + 2) * √n)) := mul_le_mul_of_nonneg_left this hm
      _ = _ := by ring
  have hG' : (#G : ℝ) ≤ #G * √n := le_mul_of_one_le_right (by positivity) hsn
  by_cases hc : s * K ≤ n
  · have hN : (n - s * K) / #B ≤ K ^ 2 := by
      refine (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans ?_)
      have h3 := Nat.lt_succ_sqrt n
      have : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ K * K := Nat.mul_le_mul (by omega) (by omega)
      rw [sq]
      exact h3.le.trans this
    have h3 := amalgamation (n := n) hG hk hkr hB hK (by omega) hN (by
      have := Nat.div_mul_le_self (n - s * K) #B
      change _ + s * K ≤ n
      omega)
    have h4 : (n : ℝ) - s * K ≤ (((n - s * K) / #B : ℕ) + 1) * #B := by
      have := Nat.lt_div_mul_add (a := n - s * K) hb
      have h5 : n ≤ (n - s * K) / #B * #B + #B + s * K := by omega
      have h6 : (n : ℝ) ≤ ((n - s * K) / #B : ℕ) * #B + #B + s * K := by exact_mod_cast h5
      linarith
    have h5 : (#G / #B : ℝ) * (n - s * K) ≤ (((n - s * K) / #B : ℕ) + 1) * #G := by
      calc _ ≤ (#G / #B : ℝ) * ((((n - s * K) / #B : ℕ) + 1) * #B) :=
            mul_le_mul_of_nonneg_left h4 hm
        _ = _ := by field_simp
    have h6 : (((n - s * K) / #B : ℕ) : ℝ) * #G ≤ exLin r k n := by exact_mod_cast h3
    linarith
  · have h3 : (n : ℝ) ≤ s * K := by exact_mod_cast (not_le.1 hc).le
    have h4 := mul_le_mul_of_nonneg_left h3 hm
    have h5 : (0 : ℝ) ≤ exLin r k n := by positivity
    linarith

end RamaniCrownBlocks
