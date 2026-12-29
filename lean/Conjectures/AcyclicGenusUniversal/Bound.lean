import Conjectures.AcyclicGenusUniversal.Degree
import Conjectures.AcyclicGenusUniversal.Genus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The upper bound of Alon, Mohar and Sanders

* `maxAcyclic_le`: if `g ≤ t ^ 7` and `t ≥ 1`, then `a(g) ≤ 132 t ^ 4`.
* `maxAcyclic_le_rpow`: `a(g) ≤ 2112 g ^ (4 / 7)` for `g ≥ 1`.

The good vertices from `card_le_good` are removed one by one until at most `6 g` vertices are left. The graph
of conflicts on these vertices has few edges. Its vertices of high degree get their own colours, and the
other ones are coloured with `hasAcyclicColoring_of_degree`.
-/

namespace AcyclicGenusUniversal

open SimpleGraph TreeAlphaFragileIndependenceDegeneracy
open scoped Classical

variable {V : Type*} {g k t : ℕ}

/-- Vertices with a conflict have different colours, and no cycle in `U` has two colours. -/
def Nice {α : Type*} (G : SimpleGraph V) (U : Finset V) (c : V → α) : Prop :=
  (∀ w ∈ U, ∀ u ∈ conflict G U w, c u ≠ c w) ∧
    ∀ (v : V) (p : G.Walk v v), p.IsCycle → (∀ x ∈ p.support, x ∈ U) → ¬ TwoColoured c p

lemma conflict_symm {G : SimpleGraph V} {U : Finset V} {u w : V} (hw : w ∈ U) (h : u ∈ conflict G U w) :
    w ∈ conflict G U u := by
  obtain ⟨-, h1, h2⟩ := mem_conflict.1 h
  exact mem_conflict.2 ⟨hw, h1.symm, h2.imp Adj.symm fun ⟨r, h, h3, h4⟩ => ⟨r, h, h4, h3⟩⟩

/-- The colouring of the last `6 g` vertices. -/
lemma exists_nice_small [Fintype V] {G : SimpleGraph V} (hG : EulerGenusAtMost G g) (ht : 1 ≤ t)
    (hgt : g ≤ t ^ 7) {U : Finset V} (hU : ∀ r ∉ U, (nbr G U r).card ≤ 6) (hcard : U.card ≤ 6 * g) :
    ∃ c : V → Fin (132 * t ^ 4), Nice G U c := by
  -- the vertices with many conflicts
  let X : Finset V := U.filter fun w => t ^ 3 < (conflict G U w).card
  have hX : X.card ≤ 126 * t ^ 4 := by
    have h1 : X.card * t ^ 3 ≤ ∑ w ∈ X, (conflict G U w).card := by
      rw [← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun w hw => (Finset.mem_filter.1 hw).2.le
    have h2 : ∑ w ∈ X, (conflict G U w).card ≤ ∑ w ∈ U, (conflict G U w).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h3 := sum_card_conflict_le hG hU
    have h4 : X.card * t ^ 3 ≤ 126 * t ^ 4 * t ^ 3 := by
      calc X.card * t ^ 3 ≤ 126 * g := by omega
        _ ≤ 126 * t ^ 7 := Nat.mul_le_mul_left _ hgt
        _ = 126 * t ^ 4 * t ^ 3 := by ring
    exact Nat.le_of_mul_le_mul_right h4 (by positivity)
  -- the conflicts between the other vertices
  let L : SimpleGraph V :=
    { Adj := fun u w => (u ∈ U ∧ u ∉ X) ∧ (w ∈ U ∧ w ∉ X) ∧ u ∈ conflict G U w
      symm := ⟨fun _ _ h => ⟨h.2.1, h.1, conflict_symm h.2.1.1 h.2.2⟩⟩
      loopless := ⟨fun _ h => (mem_conflict.1 h.2.2).2.1 rfl⟩ }
  obtain ⟨c₁, hc₁⟩ := hasAcyclicColoring_of_degree (H := L) ht fun v => by
    by_cases hv : v ∈ U ∧ v ∉ X
    · refine (Finset.card_le_card fun u hu => ?_).trans
        (not_lt.1 fun h => hv.2 (Finset.mem_filter.2 ⟨hv.1, h⟩))
      have h := mem_nb.1 hu
      exact conflict_symm h.2.1.1 h.2.2
    · have h : nb L v = ∅ := Finset.eq_empty_of_forall_notMem fun u hu => hv (mem_nb.1 hu).1
      rw [h]; exact Nat.zero_le _
  let c : V → Fin (6 * t ^ 4) ⊕ X := fun v => if h : v ∈ X then .inr ⟨v, h⟩ else .inl (c₁ v)
  have hin : ∀ {v} (h : v ∈ X), c v = .inr ⟨v, h⟩ := fun h => dite_eq_left h
  have hout : ∀ {v}, v ∉ X → c v = .inl (c₁ v) := fun h => dite_eq_right h
  have hbig : ∀ {u v}, v ∈ X → c u = c v → u = v := by
    intro u v hv h
    by_cases hu : u ∈ X
    · rw [hin hu, hin hv] at h
      exact congrArg Subtype.val (Sum.inr.inj h)
    · rw [hout hu, hin hv] at h
      exact absurd h Sum.inl_ne_inr
  have hc : ∀ w ∈ U, ∀ u ∈ conflict G U w, c u ≠ c w := by
    intro w hw u hu h
    obtain ⟨h1, h2, -⟩ := mem_conflict.1 hu
    by_cases hwX : w ∈ X
    · exact h2 (hbig hwX h)
    by_cases huX : u ∈ X
    · exact h2 (hbig huX h.symm).symm
    rw [hout hwX, hout huX] at h
    exact hc₁.1 u w ⟨⟨h1, huX⟩, ⟨hw, hwX⟩, hu⟩ (Sum.inl.inj h)
  have hadj : ∀ {u v}, u ∈ U → v ∈ U → G.Adj u v → u ∈ conflict G U v := fun hu hv h =>
    mem_conflict.2 ⟨hu, h.ne, .inl h.symm⟩
  have hnice : Nice G U c := by
    refine ⟨hc, fun v p hp hpU htwo => ?_⟩
    by_cases hx : ∃ x ∈ p.support, x ∈ X
    · obtain ⟨x, hx, hxX⟩ := hx
      obtain ⟨y, hy, -, -, -, hxy, -⟩ := exists_two_of_cycle hp hx
      obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := exists_two_of_cycle hp hy
      have h3 : ∀ {a}, a ∈ p.support → G.Adj y a → a = x := fun {a} ha h =>
        hbig hxX (htwo.third hy hx ha (hc x (hpU x hx) y (hadj (hpU y hy) (hpU x hx) hxy.symm))
          (hc y (hpU y hy) a (hadj (hpU a ha) (hpU y hy) h.symm)))
      exact hab ((h3 ha h1).trans (h3 hb h2).symm)
    · push Not at hx
      refine not_twoColoured_cycle (H := L) (s := {x | x ∈ U ∧ x ∉ X}) (φ := id) (Set.injOn_id _)
        (fun a ha b hb h => ⟨ha, hb, hadj ha.1 hb.1 h⟩) hc₁ (fun a ha b hb h => ?_)
        (fun x h => ⟨hpU x h, hx x h⟩) hp htwo
      rw [hout ha.2, hout hb.2] at h
      exact Sum.inl.inj h
  obtain ⟨f⟩ : Nonempty (Fin (6 * t ^ 4) ⊕ X ↪ Fin (132 * t ^ 4)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
    omega
  exact ⟨f ∘ c, fun w hw u hu h => hnice.1 w hw u hu (f.injective h), fun v p hp hpU h =>
    hnice.2 v p hp hpU (h.of_comp f.injective)⟩

/-- The other vertices are coloured one by one. -/
lemma exists_nice [Fintype V] {G : SimpleGraph V} (hG : EulerGenusAtMost G g) (ht : 1 ≤ t)
    (hgt : g ≤ t ^ 7) (n : ℕ) : ∀ U : Finset V, U.card = n → (∀ r ∉ U, (nbr G U r).card ≤ 6) →
      ∃ c : V → Fin (132 * t ^ 4), Nice G U c := by
  induction n with
  | zero => exact fun U hU hnbr => exists_nice_small hG ht hgt hnbr (by omega)
  | succ n ih =>
  intro U hU hnbr
  by_cases hn : U.card ≤ 6 * g
  · exact exists_nice_small hG ht hgt hnbr hn
  obtain ⟨w, hw⟩ : (U.filter (Good G U)).Nonempty := by
    have := card_le_good hG hnbr
    exact Finset.card_pos.1 (by omega)
  obtain ⟨hw, hgood⟩ := Finset.mem_filter.1 hw
  obtain ⟨c, h1, h2⟩ := ih (U.erase w) (by rw [Finset.card_erase_of_mem hw, hU]; rfl) (by
    intro r hr
    refine (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans ?_
    by_cases hrw : r = w
    · rw [hrw]; exact hgood.1
    · exact hnbr r fun h => hr (Finset.mem_erase.2 ⟨hrw, h⟩))
  obtain ⟨a, ha⟩ : ∃ a : Fin (132 * t ^ 4), a ∉ (conflict G U w).image c := by
    by_contra h
    push Not at h
    have h6 := Finset.card_le_card (fun a _ => h a : (Finset.univ : Finset (Fin (132 * t ^ 4))) ⊆ _)
    rw [Finset.card_univ, Fintype.card_fin] at h6
    have := h6.trans Finset.card_image_le
    have := hgood.2
    have : 1 ≤ t ^ 4 := Nat.one_le_pow _ _ ht
    omega
  have e2 : ∀ v, v ≠ w → Function.update c w a v = c v := fun v h => Function.update_of_ne h _ _
  have e4 : Function.update c w a w = a := Function.update_self _ _ _
  have hmem : ∀ {v}, v ∈ U → v ≠ w → v ∈ U.erase w := fun h h' => Finset.mem_erase.2 ⟨h', h⟩
  have hacol : ∀ u ∈ conflict G U w, c u ≠ a := fun u hu h => ha (Finset.mem_image.2 ⟨u, hu, h⟩)
  have hproper : ∀ v ∈ U, ∀ u ∈ conflict G U v, Function.update c w a u ≠ Function.update c w a v := by
    intro v hv u hu
    obtain ⟨k1, k2, k3⟩ := mem_conflict.1 hu
    by_cases hv' : v = w
    · subst hv'
      rw [e4, e2 u k2]
      exact hacol u hu
    by_cases hu' : u = w
    · subst hu'
      rw [e4, e2 v hv']
      exact (hacol v (conflict_symm hv hu)).symm
    · rw [e2 u hu', e2 v hv']
      exact h1 v (hmem hv hv') u (mem_conflict.2 ⟨hmem k1 hu', k2, k3.imp id
        fun ⟨r, hr, m⟩ => ⟨r, fun h => hr (Finset.mem_of_mem_erase h), m⟩⟩)
  refine ⟨Function.update c w a, hproper, fun v p hp hpU htwo => ?_⟩
  by_cases hwp : w ∈ p.support
  · obtain ⟨y, hy, z, hz, hyz, h3, h4⟩ := exists_two_of_cycle hp hwp
    have h5 : ∀ {y}, y ∈ p.support → G.Adj w y →
        Function.update c w a w ≠ Function.update c w a y := fun {y} hy h =>
      hproper y (hpU y hy) w (mem_conflict.2 ⟨hw, h.ne, .inl h.symm⟩)
    obtain ⟨α, β, h⟩ := htwo
    have h6 := eq_of_two (h w hwp) (h y hy) (h z hz) (h5 hy h3) (h5 hz h4)
    rw [e2 y h3.ne.symm, e2 z h4.ne.symm] at h6
    exact h1 z (hmem (hpU z hz) h4.ne.symm) y (mem_conflict.2 ⟨hmem (hpU y hy) h3.ne.symm, hyz,
      .inr ⟨w, Finset.notMem_erase _ _, h4, h3⟩⟩) h6
  · have hne : ∀ x ∈ p.support, x ≠ w := fun x hx h => hwp (h ▸ hx)
    obtain ⟨α, β, h⟩ := htwo
    exact h2 v p hp (fun x hx => hmem (hpU x hx) (hne x hx)) ⟨α, β, fun x hx => by
      rw [← e2 x (hne x hx)]; exact h x hx⟩

/-- **Alon, Mohar and Sanders.** `a(g) ≤ 132 t ^ 4` if `g ≤ t ^ 7`. -/
theorem maxAcyclic_le (ht : 1 ≤ t) (hgt : g ≤ t ^ 7) : maxAcyclic g ≤ 132 * t ^ 4 := by
  obtain ⟨n, G, hG, h⟩ := (isGreatest_maxAcyclic g).1
  obtain ⟨c, h1, h2⟩ := exists_nice hG ht hgt _ Finset.univ rfl
    fun r hr => absurd (Finset.mem_univ r) hr
  have h3 : HasAcyclicColoring G (132 * t ^ 4) := ⟨c, fun u v huv => h1 v (Finset.mem_univ _) u
    (mem_conflict.2 ⟨Finset.mem_univ _, huv.ne, .inl huv.symm⟩), fun v p hp =>
    h2 v p hp fun x _ => Finset.mem_univ x⟩
  rw [← acyclicChromaticNumber_le_iff, h] at h3
  exact Nat.cast_le.1 h3

/-- **Alon, Mohar and Sanders.** `a(g) = O(g ^ (4 / 7))`. -/
theorem maxAcyclic_le_rpow (hg : 1 ≤ g) : (maxAcyclic g : ℝ) ≤ 2112 * (g : ℝ) ^ (4 / 7 : ℝ) := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) ≤ g := by linarith
  set r : ℝ := (g : ℝ) ^ (1 / 7 : ℝ) with hr
  have hr1 : 1 ≤ r := Real.one_le_rpow hg' (by norm_num)
  have h7 : r ^ 7 = g := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hg0]; norm_num
  have h4 : r ^ 4 = (g : ℝ) ^ (4 / 7 : ℝ) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hg0]; norm_num
  have hle : r ≤ ⌈r⌉₊ := Nat.le_ceil r
  have hlt : (⌈r⌉₊ : ℝ) ≤ 2 * r := by
    have := Nat.ceil_lt_add_one (show 0 ≤ r by linarith)
    linarith
  have h1 : g ≤ ⌈r⌉₊ ^ 7 := by
    have : (g : ℝ) ≤ (⌈r⌉₊ : ℝ) ^ 7 := by
      rw [← h7]; exact pow_le_pow_left₀ (by linarith) hle 7
    exact_mod_cast this
  have h2 := maxAcyclic_le (t := ⌈r⌉₊) (Nat.one_le_ceil_iff.2 (by linarith)) h1
  calc (maxAcyclic g : ℝ) ≤ 132 * (⌈r⌉₊ : ℝ) ^ 4 := by exact_mod_cast h2
    _ ≤ 132 * (2 * r) ^ 4 := by
      gcongr
    _ = 2112 * (g : ℝ) ^ (4 / 7 : ℝ) := by rw [← h4]; ring

end AcyclicGenusUniversal
