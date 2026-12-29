import Conjectures.AcyclicGenusUniversal.Defs
import Conjectures.AcyclicGenusUniversal.Sparse
import Mathlib.Combinatorics.Compactness
import Mathlib.Logic.Encodable.Basic

/-!
# Orderings, and Lemma 2 of the written proof

* `exists_order_finite`: a finite graph of Euler genus at most `g` has an ordering and a proper colouring
  with `max(21, 6 g)` colours such that the earlier neighbours of every vertex have different colours. The
  position of a vertex is bounded in terms of its number in a given enumeration.
* `exists_order`: the same for countable graphs, by compactness. The bound for the positions makes sure
  that the ordering has the order type of the natural numbers.
* `exists_coloring_genus`: the colouring of such an ordering is acyclic, and the initial segments of the
  ordering are a closed filtration.
* `lemma_two`: the case of planar graphs, with 21 colours.
-/

namespace AcyclicGenusUniversal

open SimpleGraph TreeAlphaFragileIndependenceDegeneracy
open scoped Classical

variable {V : Type*} {g k : ℕ}

lemma exists_order_aux [Fintype V] {G : SimpleGraph V} (hG : EulerGenusAtMost G g) (h21 : 21 ≤ k)
    (hk : 6 * g ≤ k) {e : V → ℕ} (he : Function.Injective e) (n : ℕ) :
    ∀ U : Finset V, U.card = n → (∀ r ∉ U, (nbr G U r).card ≤ 6) → ∃ (pos : V → ℕ) (c : V → Fin k),
      (∀ v ∈ U, pos v < n) ∧ (∀ u ∈ U, ∀ v ∈ U, pos u = pos v → u = v) ∧
      (∀ v ∈ U, pos v ≤ 7 * e v + 6 * g + 6) ∧ (∀ w ∈ U, ∀ u ∈ conflict G U w, c u ≠ c w) ∧
      ∀ r ∈ U, ∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj r u → G.Adj r v → pos u < pos r → pos v < pos r →
        c u ≠ c v := by
  induction n with
  | zero =>
    intro U hU _
    obtain rfl := Finset.card_eq_zero.1 hU
    exact ⟨fun _ => 0, fun _ => ⟨0, by omega⟩, by simp⟩
  | succ n ih =>
  intro U hU hnbr
  by_cases hn : n + 1 ≤ 6 * g
  · -- few vertices: all colours are different
    let pos : V → ℕ := fun v => if h : v ∈ U then (U.equivFin ⟨v, h⟩).val else 0
    have h1 : ∀ v (h : v ∈ U), pos v = (U.equivFin ⟨v, h⟩).val := fun v h => dite_eq_left h
    have h2 : ∀ v ∈ U, pos v < n + 1 := fun v h => by
      rw [h1 v h, ← hU]; exact (U.equivFin ⟨v, h⟩).2
    have h3 : ∀ u ∈ U, ∀ v ∈ U, pos u = pos v → u = v := by
      intro u hu v hv h
      rw [h1 u hu, h1 v hv] at h
      exact congrArg Subtype.val (U.equivFin.injective (Fin.ext h))
    let c : V → Fin k := fun v => if h : pos v < k then ⟨pos v, h⟩ else ⟨0, by omega⟩
    have h4 : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → c u ≠ c v := by
      intro u hu v hv huv h
      have k1 := h2 u hu
      have k2 := h2 v hv
      simp only [c, dite_eq_left (show pos u < k by omega), dite_eq_left (show pos v < k by omega),
        Fin.mk.injEq] at h
      exact huv (h3 u hu v hv h)
    refine ⟨pos, c, h2, h3, fun v hv => ?_, fun w hw u hu => ?_, fun r _ u hu v hv huv _ _ _ _ =>
      h4 u hu v hv huv⟩
    · have := h2 v hv; omega
    · obtain ⟨h5, h6, -⟩ := mem_conflict.1 hu
      exact h4 u h5 w hw h6
  -- a good vertex that need not be early
  obtain ⟨w, hw, hgood, hew⟩ : ∃ w ∈ U, Good G U w ∧ n ≤ 7 * e w + 6 * g + 6 := by
    by_contra hcon
    push Not at hcon
    have h1 := card_le_good hG hnbr
    have h2 : (U.filter (Good G U)).card ≤ (Finset.range ((n - 6 * g) / 7)).card := by
      refine Finset.card_le_card_of_injOn e (fun w hw => ?_) he.injOn
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hw
      have := hcon w h3 h4
      refine Finset.mem_coe.2 (Finset.mem_range.2 ?_)
      omega
    rw [Finset.card_range] at h2
    omega
  have hsub : ∀ r, nbr G (U.erase w) r ⊆ nbr G U r := fun r =>
    Finset.filter_subset_filter _ (Finset.erase_subset _ _)
  obtain ⟨pos, c, h1, h2, h3, h4, h5⟩ := ih (U.erase w) (by
    rw [Finset.card_erase_of_mem hw, hU]; rfl) (by
    intro r hr
    refine (Finset.card_le_card (hsub r)).trans ?_
    by_cases hrw : r = w
    · rw [hrw]; exact hgood.1
    · exact hnbr r fun h => hr (Finset.mem_erase.2 ⟨hrw, h⟩))
  obtain ⟨a, ha⟩ : ∃ a : Fin k, a ∉ (conflict G U w).image c := by
    by_contra h
    push Not at h
    have h6 := Finset.card_le_card (fun a _ => h a : (Finset.univ : Finset (Fin k)) ⊆ _)
    rw [Finset.card_univ, Fintype.card_fin] at h6
    have := h6.trans Finset.card_image_le
    have := hgood.2
    omega
  have e1 : ∀ v, v ≠ w → Function.update pos w n v = pos v := fun v h => Function.update_of_ne h _ _
  have e2 : ∀ v, v ≠ w → Function.update c w a v = c v := fun v h => Function.update_of_ne h _ _
  have e3 : Function.update pos w n w = n := Function.update_self _ _ _
  have e4 : Function.update c w a w = a := Function.update_self _ _ _
  have hmem : ∀ {v}, v ∈ U → v ≠ w → v ∈ U.erase w := fun h h' => Finset.mem_erase.2 ⟨h', h⟩
  have hacol : ∀ u ∈ conflict G U w, c u ≠ a := fun u hu h => ha (Finset.mem_image.2 ⟨u, hu, h⟩)
  refine ⟨Function.update pos w n, Function.update c w a, fun v hv => ?_, fun u hu v hv h => ?_,
    fun v hv => ?_, fun v hv u hu => ?_, fun r hr u hu v hv huv hru hrv h6 h7 => ?_⟩
  · by_cases h : v = w
    · rw [h, e3]; omega
    · rw [e1 v h]; exact (h1 v (hmem hv h)).trans (Nat.lt_succ_self _)
  · by_cases hu' : u = w <;> by_cases hv' : v = w
    · rw [hu', hv']
    · rw [hu', e3, e1 v hv'] at h
      exact absurd h (h1 v (hmem hv hv')).ne'
    · rw [hv', e3, e1 u hu'] at h
      exact absurd h (h1 u (hmem hu hu')).ne
    · rw [e1 u hu', e1 v hv'] at h
      exact h2 u (hmem hu hu') v (hmem hv hv') h
  · by_cases h : v = w
    · rw [h, e3]; exact hew
    · rw [e1 v h]; exact h3 v (hmem hv h)
  · obtain ⟨k1, k2, k3⟩ := mem_conflict.1 hu
    by_cases hv' : v = w
    · subst hv'
      rw [e4, e2 u k2]
      exact hacol u hu
    by_cases hu' : u = w
    · subst hu'
      rw [e4, e2 v hv']
      refine (hacol v (mem_conflict.2 ⟨hv, hv', ?_⟩)).symm
      exact k3.imp Adj.symm fun ⟨r, hr, m1, m2⟩ => ⟨r, hr, m2, m1⟩
    · rw [e2 u hu', e2 v hv']
      refine h4 v (hmem hv hv') u (mem_conflict.2 ⟨hmem k1 hu', k2, ?_⟩)
      exact k3.imp id fun ⟨r, hr, m⟩ => ⟨r, fun h => hr (Finset.mem_of_mem_erase h), m⟩
  · have hlt : ∀ v ∈ U, Function.update pos w n v ≤ n := fun v hv => by
      by_cases h : v = w
      · rw [h, e3]
      · rw [e1 v h]; exact (h1 v (hmem hv h)).le
    have hu' : u ≠ w := by
      rintro rfl
      rw [e3] at h6
      exact absurd (hlt r hr) (not_le.2 h6)
    have hv' : v ≠ w := by
      rintro rfl
      rw [e3] at h7
      exact absurd (hlt r hr) (not_le.2 h7)
    rw [e2 u hu', e2 v hv']
    by_cases hr' : r = w
    · subst hr'
      refine h4 v (hmem hv hv') u (mem_conflict.2 ⟨hmem hu hu', huv, .inr ⟨r, ?_, hrv, hru⟩⟩)
      exact Finset.notMem_erase _ _
    · rw [e1 r hr', e1 u hu'] at h6
      rw [e1 r hr', e1 v hv'] at h7
      exact h5 r (hmem hr hr') u (hmem hu hu') v (hmem hv hv') huv hru hrv h6 h7

/-- An ordering, given by the position of each vertex, and a proper colouring such that the earlier
neighbours of every vertex have pairwise different colours. -/
structure IsOrder (G : SimpleGraph V) (pos : V → ℕ) (c : V → Fin k) : Prop where
  injective : Function.Injective pos
  proper : ∀ u v, G.Adj u v → c u ≠ c v
  back : ∀ r u v, u ≠ v → G.Adj r u → G.Adj r v → pos u < pos r → pos v < pos r → c u ≠ c v

theorem exists_order_finite [Finite V] {G : SimpleGraph V} (hG : EulerGenusAtMost G g) (h21 : 21 ≤ k)
    (hk : 6 * g ≤ k) {e : V → ℕ} (he : Function.Injective e) :
    ∃ (pos : V → ℕ) (c : V → Fin k), IsOrder G pos c ∧ ∀ v, pos v ≤ 7 * e v + 6 * g + 6 := by
  have := Fintype.ofFinite V
  obtain ⟨pos, c, -, h2, h3, h4, h5⟩ := exists_order_aux hG h21 hk he _ Finset.univ rfl
    (fun r hr => absurd (Finset.mem_univ r) hr)
  refine ⟨pos, c, ⟨fun u v h => h2 u (Finset.mem_univ _) v (Finset.mem_univ _) h, fun u v h => ?_,
    fun r u v => h5 r (Finset.mem_univ _) u (Finset.mem_univ _) v (Finset.mem_univ _)⟩,
    fun v => h3 v (Finset.mem_univ _)⟩
  exact h4 v (Finset.mem_univ _) u (mem_conflict.2 ⟨Finset.mem_univ _, h.ne, .inl h.symm⟩)

theorem exists_order [Countable V] {G : SimpleGraph V} (hG : GenusAtMost G g) (h21 : 21 ≤ k)
    (hk : 6 * g ≤ k) : ∃ (pos : V → ℕ) (c : V → Fin k), IsOrder G pos c := by
  obtain ⟨e, he⟩ := exists_injective_nat V
  have key : ∀ s : Finset V, ∃ F : (a : s) → Fin (7 * e a + 6 * g + 7) × Fin k,
      IsOrder (G.induce (s : Set V)) (fun a => (F a).1.val) (fun a => (F a).2) := by
    intro s
    obtain ⟨pos, c, h1, h2⟩ := exists_order_finite (hG s) h21 hk (e := fun a => e a)
      (he.comp Subtype.val_injective)
    exact ⟨fun a => (⟨pos a, Nat.lt_succ_of_le (h2 a)⟩, c a), h1⟩
  choose F hF using key
  obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype
    (β := fun a : V => Fin (7 * e a + 6 * g + 7) × Fin k) F
  refine ⟨fun a => (χ a).1.val, fun a => (χ a).2, fun u v h => ?_, fun u v huv => ?_,
    fun r u v huv hru hrv h1 h2 => ?_⟩
  · obtain ⟨t, ht, h1⟩ := hχ {u, v}
    have hu := h1 ⟨u, by simp⟩
    have hv := h1 ⟨v, by simp⟩
    simp only [hu, hv] at h
    exact congrArg Subtype.val ((hF t).injective h)
  · obtain ⟨t, ht, h1⟩ := hχ {u, v}
    have hu := h1 ⟨u, by simp⟩
    have hv := h1 ⟨v, by simp⟩
    simp only [hu, hv]
    exact (hF t).proper _ _ huv
  · obtain ⟨t, ht, h3⟩ := hχ {r, u, v}
    have hr := h3 ⟨r, by simp⟩
    have hu := h3 ⟨u, by simp⟩
    have hv := h3 ⟨v, by simp⟩
    simp only [hr, hu, hv] at h1 h2 ⊢
    exact (hF t).back (Set.inclusion ht ⟨r, by simp⟩) _ _
      (fun h => huv (congrArg Subtype.val h)) hru hrv h1 h2

/-- The colouring of an ordering is acyclic: consider the last vertex of a cycle. -/
theorem IsOrder.isAcyclicColoring {G : SimpleGraph V} {pos : V → ℕ} {c : V → Fin k}
    (h : IsOrder G pos c) : IsAcyclicColoring G c := by
  refine ⟨h.proper, fun v p hp ⟨a, b, hab⟩ => ?_⟩
  obtain ⟨x, hx, hmax⟩ := p.support.toFinset.exists_max_image pos ⟨v, by simp⟩
  rw [List.mem_toFinset] at hx
  obtain ⟨y, hy, z, hz, hyz, h1, h2⟩ := exists_two_of_cycle hp hx
  have hlt : ∀ y ∈ p.support, G.Adj x y → pos y < pos x := fun y hy hxy =>
    lt_of_le_of_ne (hmax y (List.mem_toFinset.2 hy)) fun h' => hxy.ne (h.injective h').symm
  exact h.back x y z hyz h1 h2 (hlt y hy h1) (hlt z hz h2)
    (eq_of_two (hab x hx) (hab y hy) (hab z hz) (h.proper _ _ h1) (h.proper _ _ h2))

/-- Initial segments are closed: consider the last inner vertex of a path. -/
theorem IsOrder.hasClosedFiltration {G : SimpleGraph V} {pos : V → ℕ} {c : V → Fin k}
    (h : IsOrder G pos c) : HasClosedFiltration G c := by
  have hfin : ∀ n, {v | pos v < n}.Finite := fun n =>
    Set.Finite.preimage h.injective.injOn (Set.finite_Iio n)
  have hmem : ∀ n v, v ∈ (hfin n).toFinset ↔ pos v < n := fun n v => by simp
  refine ⟨fun n => (hfin n).toFinset, fun m n hmn v hv => ?_, fun n => ?_,
    fun v => ⟨pos v + 1, (hmem _ v).2 (Nat.lt_succ_self _)⟩⟩
  · exact (hmem n v).2 (((hmem m v).1 hv).trans_le hmn)
  rintro u v p hp hu hv huv hlen hinner ⟨a, b, hab⟩
  rw [Finset.mem_coe, hmem] at hu hv
  have hin : ∀ x ∈ p.support, x ≠ u → x ≠ v → n ≤ pos x := fun x hx h1 h2 =>
    not_lt.1 fun h3 => hinner x hx h1 h2 (Finset.mem_coe.2 ((hmem n x).2 h3))
  have hne : (p.support.toFinset.filter fun x => x ≠ u ∧ x ≠ v).Nonempty := by
    refine ⟨p.getVert 1, Finset.mem_filter.2 ⟨List.mem_toFinset.2 (p.getVert_mem_support 1),
      fun h1 => ?_, fun h1 => ?_⟩⟩
    · have := hp.getVert_injOn (show 1 ≤ p.length by omega) (show 0 ≤ p.length by omega)
        (h1.trans p.getVert_zero.symm)
      omega
    · have := hp.getVert_injOn (show 1 ≤ p.length by omega) (show p.length ≤ p.length from le_rfl)
        (h1.trans p.getVert_length.symm)
      omega
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image _ pos hne
  obtain ⟨hx, hxu, hxv⟩ := Finset.mem_filter.1 hx
  rw [List.mem_toFinset] at hx
  obtain ⟨y, hy, z, hz, hyz, h1, h2⟩ := exists_two_of_path hp hx hxu hxv
  have hlt : ∀ y ∈ p.support, G.Adj x y → pos y < pos x := by
    intro y hy hxy
    by_cases hyu : y = u
    · rw [hyu]; exact hu.trans_le (hin x hx hxu hxv)
    by_cases hyv : y = v
    · rw [hyv]; exact hv.trans_le (hin x hx hxu hxv)
    exact lt_of_le_of_ne (hmax y (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hy, hyu, hyv⟩))
      fun h' => hxy.ne (h.injective h').symm
  exact h.back x y z hyz h1 h2 (hlt y hy h1) (hlt z hz h2)
    (eq_of_two (hab x hx) (hab y hy) (hab z hz) (h.proper _ _ h1) (h.proper _ _ h2))

/-- A graph of Euler genus at most `g` has an acyclic colouring with `max(21, 6 g)` colours that has a
closed filtration. -/
theorem exists_coloring_genus [Countable V] {G : SimpleGraph V} (hG : GenusAtMost G g) :
    ∃ c : V → Fin (max 21 (6 * g)), IsAcyclicColoring G c ∧ HasClosedFiltration G c := by
  obtain ⟨pos, c, h⟩ := exists_order hG (le_max_left 21 _) (le_max_right _ (6 * g))
  exact ⟨c, h.isAcyclicColoring, h.hasClosedFiltration⟩

/-- **Lemma 2.** Every planar graph has an acyclic colouring with 21 colours that has a closed
filtration. -/
theorem lemma_two [Countable V] {G : SimpleGraph V} (hG : IsPlanar G) :
    ∃ c : V → Fin 21, IsAcyclicColoring G c ∧ HasClosedFiltration G c := by
  obtain ⟨pos, c, h⟩ := exists_order hG (le_refl 21) (by omega)
  exact ⟨c, h.isAcyclicColoring, h.hasClosedFiltration⟩

end AcyclicGenusUniversal
