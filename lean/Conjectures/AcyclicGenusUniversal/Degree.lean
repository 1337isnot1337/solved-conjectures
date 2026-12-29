import Conjectures.AcyclicGenusUniversal.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Acyclic colourings of graphs with bounded degree

`hasAcyclicColoring_of_degree`: a finite graph with maximum degree at most `t ^ 3` has an acyclic
colouring with `6 t ^ 4` colours. This is the theorem of Alon, McDiarmid and Reed that `O(Δ ^ (4/3))`
colours suffice. Their proof uses the local lemma. Here the local lemma is replaced by a count of the
colourings of vertex subsets, `exists_good`.
-/

namespace AcyclicGenusUniversal

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-! ## Counting colourings -/

section Count

variable {K ι : Type*} [Fintype K] (z : K) (Good : Finset V → (V → K) → Prop)

/-- The good colourings of `U`. Vertices outside `U` get the colour `z`. -/
noncomputable def goodSet (U : Finset V) : Finset (V → K) :=
  Finset.univ.filter fun c => Good U c ∧ ∀ v ∉ U, c v = z

variable {z Good}

lemma mem_goodSet {U : Finset V} {c : V → K} : c ∈ goodSet z Good U ↔ Good U c ∧ ∀ v ∉ U, c v = z := by
  simp [goodSet]

/-- Suppose that a good colouring of `U` can only fail on `insert v U` because of one of the events
`i ∈ T v`. In the event `i` every vertex `x` of a set `D i` that contains `v` has the colour of the vertex
`f i x`, which is not in `D i`. If the sum of `β ^ (3 - |D i|)` is small enough, then there is a good
colouring of the whole graph. -/
theorem exists_good (hmono : ∀ {U U' : Finset V} {c c' : V → K}, U' ⊆ U → (∀ v ∈ U', c' v = c v) →
      Good U c → Good U' c') (hempty : ∀ c, Good ∅ c)
    (T : V → Finset ι) (D : ι → Finset V) (f : ι → V → V) {β : ℕ} (hβ : 1 ≤ β)
    (hD : ∀ v, ∀ i ∈ T v, v ∈ D i ∧ (D i).card ≤ 3 ∧ ∀ x ∈ D i, f i x ∉ D i)
    (hfail : ∀ (U : Finset V) (v : V) (c : V → K), v ∉ U → Good U c → ¬ Good (insert v U) c →
      ∃ i ∈ T v, (∀ x ∈ D i, x ∈ insert v U ∧ f i x ∈ insert v U ∧ c x = c (f i x)))
    (hsum : ∀ v, ∑ i ∈ T v, β ^ (3 - (D i).card) + β ^ 3 ≤ Fintype.card K * β ^ 2) (z : K) :
    ∃ c, Good Finset.univ c := by
  have key : ∀ (n : ℕ) (U : Finset V), U.card = n → ∀ v ∉ U,
      β * (goodSet z Good U).card ≤ (goodSet z Good (insert v U)).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro U hU v hv
    -- deleting several vertices
    have hdel : ∀ W : Finset V, W ⊆ U →
        β ^ W.card * (goodSet z Good (U \ W)).card ≤ (goodSet z Good U).card := by
      intro W
      induction W using Finset.induction_on with
      | empty => simp
      | insert d W hd ihW =>
        intro hW
        have hdU : d ∈ U := hW (Finset.mem_insert_self _ _)
        have h1 := ihW fun x hx => hW (Finset.mem_insert_of_mem hx)
        have h2 : insert d (U \ insert d W) = U \ W := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_sdiff, not_or]
          constructor
          · rintro (rfl | h)
            · exact ⟨hdU, hd⟩
            · exact ⟨h.1, h.2.2⟩
          · intro h
            by_cases hx : x = d
            · exact .inl hx
            · exact .inr ⟨h.1, hx, h.2⟩
        have h3 := ih (U \ insert d W).card (by
          rw [← hU]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun h => by
            have := h ▸ hdU
            simp at this⟩)) _ rfl d (by simp)
        rw [h2] at h3
        calc β ^ (insert d W).card * (goodSet z Good (U \ insert d W)).card
            = β ^ W.card * (β * (goodSet z Good (U \ insert d W)).card) := by
              rw [Finset.card_insert_of_notMem hd]; ring
          _ ≤ β ^ W.card * (goodSet z Good (U \ W)).card := Nat.mul_le_mul_left _ h3
          _ ≤ _ := h1
    -- all extensions of the good colourings of `U`
    let X : Finset (V → K) := Finset.univ.filter fun c => Good U c ∧ ∀ w ∉ insert v U, c w = z
    have hX : Fintype.card K * (goodSet z Good U).card ≤ X.card := by
      rw [← Finset.card_univ, ← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun p => Function.update p.2 v p.1) ?_ ?_
      · rintro ⟨a, c⟩ hc
        obtain ⟨h1, h2⟩ := mem_goodSet.1 (Finset.mem_product.1 hc).2
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun w hw => ?_⟩)
        · exact hmono subset_rfl (fun w hw => Function.update_of_ne (by rintro rfl; exact hv hw) _ _) h1
        · rw [Finset.mem_insert, not_or] at hw
          exact (Function.update_of_ne hw.1 _ _).trans (h2 w hw.2)
      · rintro ⟨a, c⟩ hc ⟨a', c'⟩ hc' h
        have h1 := (mem_goodSet.1 (Finset.mem_product.1 hc).2).2 v hv
        have h2 := (mem_goodSet.1 (Finset.mem_product.1 hc').2).2 v hv
        have h3 : a = a' := by simpa using congrFun h v
        refine Prod.ext h3 (funext fun w => ?_)
        by_cases hw : w = v
        · rw [hw]; exact h1.trans h2.symm
        · simpa [Function.update_of_ne hw] using congrFun h w
    let B : ι → Finset (V → K) := fun i => X.filter fun c =>
      ∀ x ∈ D i, x ∈ insert v U ∧ f i x ∈ insert v U ∧ c x = c (f i x)
    have hcover : X ⊆ goodSet z Good (insert v U) ∪ (T v).biUnion B := by
      intro c hc
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hc
      by_cases h : Good (insert v U) c
      · exact Finset.mem_union_left _ (mem_goodSet.2 ⟨h, h2⟩)
      · obtain ⟨i, hi, h3⟩ := hfail U v c hv h1 h
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨hc, h3⟩⟩)
    have hB : ∀ i ∈ T v, β ^ 2 * (B i).card ≤ β ^ (3 - (D i).card) * (goodSet z Good U).card := by
      intro i hi
      obtain ⟨hvD, hD3, hfD⟩ := hD v i hi
      rcases (B i).eq_empty_or_nonempty with h0 | ⟨c₀, hc₀⟩
      · rw [h0]; simp
      have hDU : (D i).erase v ⊆ U := fun x hx => by
        obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hx
        exact (Finset.mem_insert.1 ((Finset.mem_filter.1 hc₀).2 x h2).1).resolve_left h1
      have h1 : (B i).card ≤ (goodSet z Good (U \ (D i).erase v)).card := by
        refine Finset.card_le_card_of_injOn (fun c w => if w ∈ D i then z else c w) ?_ ?_
        · intro c hc
          obtain ⟨hcX, -⟩ := Finset.mem_filter.1 hc
          obtain ⟨-, h2, h3⟩ := Finset.mem_filter.1 hcX
          refine Finset.mem_coe.2 (mem_goodSet.2 ⟨hmono Finset.sdiff_subset (fun w hw => ?_) h2,
            fun w hw => ?_⟩)
          · refine ite_eq_right fun h => ?_
            obtain ⟨h4, h5⟩ := Finset.mem_sdiff.1 hw
            exact h5 (Finset.mem_erase.2 ⟨by rintro rfl; exact hv h4, h⟩)
          · by_cases h : w ∈ D i
            · exact ite_eq_left h
            · refine (ite_eq_right h).trans (h3 w fun h4 => hw (Finset.mem_sdiff.2 ⟨?_, fun h5 =>
                h (Finset.mem_of_mem_erase h5)⟩))
              exact (Finset.mem_insert.1 h4).resolve_left (by rintro rfl; exact h hvD)
        · intro c hc c' hc' h
          have h2 : ∀ w ∉ D i, c w = c' w := fun w hw => by
            have := congrFun h w
            simpa only [ite_eq_right hw] using this
          funext w
          by_cases hw : w ∈ D i
          · rw [((Finset.mem_filter.1 hc).2 w hw).2.2, ((Finset.mem_filter.1 hc').2 w hw).2.2]
            exact h2 _ (hfD w hw)
          · exact h2 w hw
      have h2 := hdel _ hDU
      rw [Finset.card_erase_of_mem hvD] at h2
      have h3 : 1 ≤ (D i).card := Finset.card_pos.2 ⟨v, hvD⟩
      calc β ^ 2 * (B i).card ≤ β ^ 2 * (goodSet z Good (U \ (D i).erase v)).card :=
            Nat.mul_le_mul_left _ h1
        _ = β ^ (3 - (D i).card) * (β ^ ((D i).card - 1) *
            (goodSet z Good (U \ (D i).erase v)).card) := by
            rw [← mul_assoc, ← pow_add]; congr 2; omega
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have h1 : β ^ 2 * X.card ≤ β ^ 2 * (goodSet z Good (insert v U)).card +
        (∑ i ∈ T v, β ^ (3 - (D i).card)) * (goodSet z Good U).card := by
      rw [Finset.sum_mul]
      calc β ^ 2 * X.card ≤ β ^ 2 * ((goodSet z Good (insert v U)).card + ∑ i ∈ T v, (B i).card) :=
            Nat.mul_le_mul_left _ ((Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_left Finset.card_biUnion_le _)))
        _ = β ^ 2 * (goodSet z Good (insert v U)).card + ∑ i ∈ T v, β ^ 2 * (B i).card := by
            rw [mul_add, Finset.mul_sum]
        _ ≤ _ := Nat.add_le_add_left (Finset.sum_le_sum hB) _
    have h2 := Nat.mul_le_mul_right (goodSet z Good U).card (hsum v)
    have h3 := Nat.mul_le_mul_left (β ^ 2) hX
    refine Nat.le_of_mul_le_mul_left (?_ : β ^ 2 * _ ≤ β ^ 2 * _) (by positivity)
    nlinarith
  have hpos : ∀ U : Finset V, 0 < (goodSet z Good U).card := by
    intro U
    induction U using Finset.induction_on with
    | empty => exact Finset.card_pos.2 ⟨fun _ => z, mem_goodSet.2 ⟨hempty _, fun _ _ => rfl⟩⟩
    | insert v U hv ih =>
      exact lt_of_lt_of_le (Nat.mul_pos hβ ih) (key _ U rfl v hv)
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (hpos Finset.univ)
  exact ⟨c, (mem_goodSet.1 hc).1⟩

end Count

/-! ## The bad events for acyclic colourings -/

section Events

variable (H : SimpleGraph V) (t : ℕ)

/-- The neighbours of a vertex. -/
noncomputable def nb (v : V) : Finset V := Finset.univ.filter fun u => H.Adj v u

/-- Two different vertices with more than `t ^ 2` common neighbours. -/
def Special (u v : V) : Prop := u ≠ v ∧ t ^ 2 < (nb H u ∩ nb H v).card

/-- A colouring without bad events in `U`: adjacent vertices and special pairs have different colours, no
4-cycle without special opposite pairs has two colours, and no path with five vertices has two colours. -/
def GoodOn {K : Type*} (U : Finset V) (c : V → K) : Prop :=
  (∀ u ∈ U, ∀ v ∈ U, H.Adj u v ∨ Special H t u v → c u ≠ c v) ∧
  (∀ p₀ ∈ U, ∀ p₁ ∈ U, ∀ p₂ ∈ U, ∀ p₃ ∈ U, H.Adj p₀ p₁ → H.Adj p₁ p₂ → H.Adj p₂ p₃ → H.Adj p₃ p₀ →
    p₀ ≠ p₂ → p₁ ≠ p₃ → ¬ Special H t p₀ p₂ → ¬ Special H t p₁ p₃ → c p₀ = c p₂ → c p₁ = c p₃ →
    False) ∧
  ∀ q₀ ∈ U, ∀ q₁ ∈ U, ∀ q₂ ∈ U, ∀ q₃ ∈ U, ∀ q₄ ∈ U, [q₀, q₁, q₂, q₃, q₄].Nodup → H.Adj q₀ q₁ →
    H.Adj q₁ q₂ → H.Adj q₂ q₃ → H.Adj q₃ q₄ → c q₀ = c q₂ → c q₄ = c q₂ → c q₁ = c q₃ → False

variable {H t}

lemma mem_nb {u v : V} : u ∈ nb H v ↔ H.Adj v u := by simp [nb]

lemma card_sigma_le {α : Type*} {β : α → Type*} {s : Finset α} {T : ∀ a, Finset (β a)} {m n : ℕ}
    (hs : s.card ≤ m) (hT : ∀ a ∈ s, (T a).card ≤ n) : (s.sigma T).card ≤ m * n := by
  rw [Finset.card_sigma]
  refine (Finset.sum_le_sum hT).trans ?_
  rw [Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hs

/-- The number of special partners. -/
lemma card_special_le (ht : 1 ≤ t) (hdeg : ∀ v, (nb H v).card ≤ t ^ 3) (v : V) :
    (Finset.univ.filter fun u => Special H t v u).card ≤ t ^ 4 := by
  set S := Finset.univ.filter fun u => Special H t v u
  have h1 : S.card * t ^ 2 ≤ (S.sigma fun u => nb H v ∩ nb H u).card := by
    rw [Finset.card_sigma, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun u hu => (Finset.mem_filter.1 hu).2.2.le
  have h2 : (S.sigma fun u => nb H v ∩ nb H u).card ≤ ((nb H v).sigma fun w => nb H w).card := by
    refine Finset.card_le_card_of_injOn (fun p => ⟨p.2, p.1⟩) ?_ ?_
    · rintro ⟨u, w⟩ hp
      obtain ⟨-, h⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
      obtain ⟨h3, h4⟩ := Finset.mem_inter.1 h
      exact Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨h3, mem_nb.2 (mem_nb.1 h4).symm⟩)
    · rintro ⟨u, w⟩ - ⟨u', w'⟩ - h
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      rw [h.1, h.2]
  have h3 := h1.trans (h2.trans (card_sigma_le (hdeg v) fun w _ => hdeg w))
  refine Nat.le_of_mul_le_mul_right (?_ : _ * t ^ 2 ≤ _ * t ^ 2) (by positivity)
  calc S.card * t ^ 2 ≤ t ^ 3 * t ^ 3 := h3
    _ = t ^ 4 * t ^ 2 := by ring

/-- A set of vertices, and for each of them a vertex with the same colour. -/
abbrev Event (V : Type*) := Finset V × (V → V)

/-- The event that `v` has the colour of `u`. -/
def event₁ (v u : V) : Event V := ({v}, fun _ => u)

/-- The event that the 4-cycle `(v, a, b, d)` has two colours. -/
noncomputable def event₂ (v a b d : V) : Event V := ({v, a}, fun x => if x = v then b else d)

/-- The event that `a, b, d` have the colours of `a', b', b'`. -/
noncomputable def event₃ (a b d a' b' : V) : Event V := ({a, b, d}, fun x => if x = a then a' else b')

variable (H t)

/-- The 4-cycles through `v` without special opposite pairs, as triples of the other vertices. -/
noncomputable def cyclesAt (v : V) : Finset ((_ : V) × (_ : V) × V) :=
  (nb H v).sigma fun a => ((nb H a).filter fun b => v ≠ b ∧ ¬ Special H t v b).sigma fun b =>
    nb H v ∩ nb H b

/-- The paths of four edges that start at `v`. -/
noncomputable def pathsAt (v : V) : Finset ((_ : V) × (_ : V) × (_ : V) × V) :=
  (nb H v).sigma fun a => (nb H a).sigma fun b => (nb H b).sigma fun d => nb H d

/-- The paths of four edges with `v` as the second vertex. -/
noncomputable def pathsAt' (v : V) : Finset ((_ : V) × (_ : V) × (_ : V) × V) :=
  (nb H v).sigma fun _ => (nb H v).sigma fun b => (nb H b).sigma fun d => nb H d

/-- The paths of four edges with `v` in the middle. -/
noncomputable def pathsAt'' (v : V) : Finset ((_ : V) × (_ : V) × (_ : V) × V) :=
  (nb H v).sigma fun a => (nb H a).sigma fun _ => (nb H v).sigma fun d => nb H d

/-- The bad events at `v`. -/
noncomputable def events (v : V) : Finset (Event V) :=
  ((((nb H v ∪ Finset.univ.filter fun u => Special H t v u).image (event₁ v)).filter
      fun i => i.1.card = 1) ∪
    ((cyclesAt H t v).image fun p => event₂ v p.1 p.2.1 p.2.2).filter fun i => i.1.card = 2) ∪
  ((((pathsAt H v).image fun p => event₃ p.1 v p.2.2.2 p.2.2.1 p.2.1) ∪
    ((pathsAt' H v).image fun p => event₃ v p.1 p.2.2.2 p.2.2.1 p.2.1) ∪
    ((pathsAt'' H v).image fun p => event₃ p.1 v p.2.2.2 p.2.2.1 p.2.1)).filter
      fun i => i.1.card = 3)

/-- The bad events at `v` that can happen. -/
noncomputable def validEvents (v : V) : Finset (Event V) :=
  (events H t v).filter fun i => v ∈ i.1 ∧ ∀ x ∈ i.1, i.2 x ∉ i.1

variable {H t}

lemma sum_events_le (ht : 1 ≤ t) (hdeg : ∀ v, (nb H v).card ≤ t ^ 3) (β : ℕ) (v : V) :
    ∑ i ∈ validEvents H t v, β ^ (3 - i.1.card) ≤ 2 * t ^ 4 * β ^ 2 + t ^ 8 * β + 3 * t ^ 12 := by
  have key : ∀ (E : Finset (Event V)) (j n : ℕ), E.card ≤ n →
      ∑ i ∈ E.filter (fun i => i.1.card = j), β ^ (3 - i.1.card) ≤ n * β ^ (3 - j) := by
    intro E j n h
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
      smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans h)
  have hU : ∀ E F : Finset (Event V), ∑ i ∈ E ∪ F, β ^ (3 - i.1.card) ≤
      ∑ i ∈ E, β ^ (3 - i.1.card) + ∑ i ∈ F, β ^ (3 - i.1.card) := fun E F => by
    rw [← Finset.sum_union_inter]; exact Nat.le_add_right _ _
  have h1 : (nb H v ∪ Finset.univ.filter fun u => Special H t v u).card ≤ 2 * t ^ 4 := by
    have h2 : t ^ 3 ≤ t ^ 4 := Nat.pow_le_pow_right ht (by omega)
    have := Finset.card_union_le (nb H v) (Finset.univ.filter fun u => Special H t v u)
    have := card_special_le ht hdeg v
    have := hdeg v
    omega
  have h2 : (cyclesAt H t v).card ≤ t ^ 8 := by
    refine (card_sigma_le (hdeg v) fun a _ => card_sigma_le ((Finset.card_filter_le _ _).trans
      (hdeg a)) (n := t ^ 2) fun b hb => ?_).trans (le_of_eq (by ring))
    obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hb
    exact not_lt.1 fun h => h4 ⟨h3, h⟩
  have h3 : ∀ a : V, ((nb H a).sigma fun b => (nb H b).sigma fun d => nb H d).card ≤ t ^ 9 := fun a =>
    (card_sigma_le (hdeg a) fun b _ => card_sigma_le (hdeg b) fun d _ => hdeg d).trans
      (le_of_eq (by ring))
  have h4 : (pathsAt H v).card ≤ t ^ 12 :=
    (card_sigma_le (hdeg v) fun a _ => h3 a).trans (le_of_eq (by ring))
  have h5 : (pathsAt' H v).card ≤ t ^ 12 :=
    (card_sigma_le (hdeg v) fun a _ => h3 v).trans (le_of_eq (by ring))
  have h6 : (pathsAt'' H v).card ≤ t ^ 12 :=
    (card_sigma_le (hdeg v) fun a _ => card_sigma_le (hdeg a) fun b _ => card_sigma_le (hdeg v)
      fun d _ => hdeg d).trans (le_of_eq (by ring))
  refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
  unfold events
  refine (hU _ _).trans (Nat.add_le_add ((hU _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
  · exact key _ 1 _ (Finset.card_image_le.trans h1)
  · exact (key _ 2 _ (Finset.card_image_le.trans h2)).trans (le_of_eq (by ring))
  · refine (key _ 3 (3 * t ^ 12) ?_).trans (le_of_eq (by ring))
    refine (Finset.card_union_le _ _).trans ?_
    have h7 := (Finset.card_union_le ((pathsAt H v).image fun p => event₃ p.1 v p.2.2.2 p.2.2.1 p.2.1)
      ((pathsAt' H v).image fun p => event₃ v p.1 p.2.2.2 p.2.2.1 p.2.1)).trans
      (Nat.add_le_add (Finset.card_image_le.trans h4) (Finset.card_image_le.trans h5))
    have h8 := (Finset.card_image_le (s := pathsAt'' H v)
      (f := fun p => event₃ p.1 v p.2.2.2 p.2.2.1 p.2.1)).trans h6
    omega

lemma Special.symm {u v : V} (h : Special H t u v) : Special H t v u :=
  ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩

/-- If a good colouring of `U` fails on `insert v U`, then one of the bad events at `v` happens. -/
lemma exists_event {K : Type*} {U : Finset V} {v : V} {c : V → K} (hU : GoodOn H t U c)
    (hfail : ¬ GoodOn H t (insert v U) c) : ∃ i ∈ validEvents H t v,
      ∀ x ∈ i.1, x ∈ insert v U ∧ i.2 x ∈ insert v U ∧ c x = c (i.2 x) := by
  by_contra hno
  have hin : ∀ {x}, x ∈ insert v U → x ≠ v → x ∈ U := fun h h' => (Finset.mem_insert.1 h).resolve_left h'
  have hv : v ∈ insert v U := Finset.mem_insert_self _ _
  have h1 : ∀ u ∈ insert v U, H.Adj v u ∨ Special H t v u → c v ≠ c u := by
    intro u hu h hc
    have huv : u ≠ v := by
      rintro rfl
      exact h.elim (fun h => h.ne rfl) fun h => h.1 rfl
    refine hno ⟨event₁ v u, Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_union.2 (h.imp mem_nb.2 fun h =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)), rfl⟩)), ?_⟩, ?_⟩
    · simp [event₁, huv]
    · simp only [event₁, Finset.mem_singleton]
      rintro x rfl
      exact ⟨hv, hu, hc⟩
  have h2 : ∀ a ∈ insert v U, ∀ b ∈ insert v U, ∀ d ∈ insert v U, H.Adj v a → H.Adj a b → H.Adj b d →
      H.Adj d v → v ≠ b → a ≠ d → ¬ Special H t v b → c v = c b → c a = c d → False := by
    intro a ha b hb d hd e1 e2 e3 e4 e5 e6 e7 e8 e9
    have k1 := e1.ne
    have k2 := e2.ne
    have k4 := e4.ne
    refine hno ⟨event₂ v a b d, Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨⟨a, b, d⟩, ?_, rfl⟩, Finset.card_pair k1⟩)), ?_⟩, ?_⟩
    · exact Finset.mem_sigma.2 ⟨mem_nb.2 e1, Finset.mem_sigma.2 ⟨Finset.mem_filter.2
        ⟨mem_nb.2 e2, e5, e7⟩, Finset.mem_inter.2 ⟨mem_nb.2 e4.symm, mem_nb.2 e3⟩⟩⟩
    · simp [event₂, k1.symm, e5.symm, k2.symm, k4, e6.symm]
    · simp only [event₂, Finset.mem_insert, Finset.mem_singleton]
      rintro x (rfl | rfl)
      · simp only [ite_true]
        exact ⟨.inl trivial, Finset.mem_insert.1 hb, e8⟩
      · simp only [k1.symm, ite_false]
        exact ⟨.inr (hin ha k1.symm), Finset.mem_insert.1 hd, e9⟩
  have h3 : ∀ a b d a' b' : V, event₃ a b d a' b' ∈ (((pathsAt H v).image fun p =>
        event₃ p.1 v p.2.2.2 p.2.2.1 p.2.1) ∪ ((pathsAt' H v).image fun p =>
        event₃ v p.1 p.2.2.2 p.2.2.1 p.2.1) ∪ ((pathsAt'' H v).image fun p =>
        event₃ p.1 v p.2.2.2 p.2.2.1 p.2.1)) → v ∈ ({a, b, d} : Finset V) → [a, b, d, a', b'].Nodup →
      a ∈ insert v U → b ∈ insert v U → d ∈ insert v U → a' ∈ insert v U → b' ∈ insert v U →
      c a = c a' → c b = c b' → c d = c b' → False := by
    intro a b d a' b' hmem hvm hnd ha hb hd ha' hb' e1 e2 e3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, -⟩ := hnd
    refine hno ⟨event₃ a b d a' b', Finset.mem_filter.2 ⟨Finset.mem_union_right _
      (Finset.mem_filter.2 ⟨hmem, Finset.card_eq_three.2 ⟨a, b, d, n1, n2, n5, rfl⟩⟩), hvm, ?_⟩, ?_⟩
    · simp only [event₃, Finset.mem_insert, Finset.mem_singleton]
      rintro x (rfl | rfl | rfl)
      · simp [Ne.symm n3, Ne.symm n6, Ne.symm n8]
      · simp [Ne.symm n1, Ne.symm n4, Ne.symm n7, Ne.symm n9]
      · simp [Ne.symm n2, Ne.symm n4, Ne.symm n7, Ne.symm n9]
    · simp only [event₃, Finset.mem_insert, Finset.mem_singleton]
      rintro x (rfl | rfl | rfl)
      · simp only [ite_true]
        exact ⟨Finset.mem_insert.1 ha, Finset.mem_insert.1 ha', e1⟩
      · simp only [Ne.symm n1, ite_false]
        exact ⟨Finset.mem_insert.1 hb, Finset.mem_insert.1 hb', e2⟩
      · simp only [Ne.symm n2, ite_false]
        exact ⟨Finset.mem_insert.1 hd, Finset.mem_insert.1 hb', e3⟩
  -- paths with `v` in one of the first three places
  have h4 : ∀ q₀ ∈ insert v U, ∀ q₁ ∈ insert v U, ∀ q₂ ∈ insert v U, ∀ q₃ ∈ insert v U,
      ∀ q₄ ∈ insert v U, [q₀, q₁, q₂, q₃, q₄].Nodup → H.Adj q₀ q₁ → H.Adj q₁ q₂ → H.Adj q₂ q₃ →
      H.Adj q₃ q₄ → c q₀ = c q₂ → c q₄ = c q₂ → c q₁ = c q₃ → q₀ = v ∨ q₁ = v ∨ q₂ = v → False := by
    intro q₀ m0 q₁ m1 q₂ m2 q₃ m3 q₄ m4 hnd e1 e2 e3 e4 e5 e6 e7 hv'
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10, -⟩ := hnd
    rcases hv' with rfl | rfl | rfl
    · refine h3 q₁ q₀ q₄ q₃ q₂ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2
        ⟨⟨q₁, q₂, q₃, q₄⟩, ?_, rfl⟩))) (by simp) ?_ m1 m0 m4 m3 m2 e7 e5 e6
      · simp [pathsAt, mem_nb, e1, e2, e3, e4]
      · simp [Ne.symm n1, n7, n6, n5, n4, n3, n2, Ne.symm n10, Ne.symm n9, Ne.symm n8]
    · refine h3 q₁ q₀ q₄ q₃ q₂ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨⟨q₀, q₂, q₃, q₄⟩, ?_, rfl⟩))) (by simp) ?_ m1 m0 m4 m3 m2 e7 e5 e6
      · simp [pathsAt', mem_nb, e1.symm, e2, e3, e4]
      · simp [Ne.symm n1, n7, n6, n5, n4, n3, n2, Ne.symm n10, Ne.symm n9, Ne.symm n8]
    · refine h3 q₁ q₂ q₄ q₃ q₀ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨⟨q₁, q₀, q₃, q₄⟩, ?_, rfl⟩)) (by simp) ?_ m1 m2 m4 m3 m0 e7 e5.symm (e6.trans e5.symm)
      · simp [pathsAt'', mem_nb, e1.symm, e2.symm, e3, e4]
      · simp [n5, n7, n6, Ne.symm n1, n9, n8, Ne.symm n2, Ne.symm n10, Ne.symm n4, Ne.symm n3]
  refine hfail ⟨fun u hu w hw h hc => ?_, ?_, ?_⟩
  · by_cases hu' : u = v
    · subst hu'; exact h1 w hw h hc
    by_cases hw' : w = v
    · subst hw'; exact h1 u hu (h.imp Adj.symm Special.symm) hc.symm
    exact hU.1 u (hin hu hu') w (hin hw hw') h hc
  · intro p₀ m0 p₁ m1 p₂ m2 p₃ m3 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    by_cases k0 : p₀ = v
    · subst k0; exact h2 _ m1 _ m2 _ m3 e1 e2 e3 e4 e5 e6 e7 e9 e10
    by_cases k1 : p₁ = v
    · subst k1; exact h2 _ m2 _ m3 _ m0 e2 e3 e4 e1 e6 e5.symm e8 e10 e9.symm
    by_cases k2 : p₂ = v
    · subst k2
      exact h2 _ m3 _ m0 _ m1 e3 e4 e1 e2 e5.symm e6.symm (fun h => e7 h.symm) e9.symm e10.symm
    by_cases k3 : p₃ = v
    · subst k3
      exact h2 _ m0 _ m1 _ m2 e4 e1 e2 e3 e6.symm e5 (fun h => e8 h.symm) e10.symm e9
    exact hU.2.1 _ (hin m0 k0) _ (hin m1 k1) _ (hin m2 k2) _ (hin m3 k3) e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  · intro q₀ m0 q₁ m1 q₂ m2 q₃ m3 q₄ m4 hnd e1 e2 e3 e4 e5 e6 e7
    by_cases k : q₀ = v ∨ q₁ = v ∨ q₂ = v
    · exact h4 _ m0 _ m1 _ m2 _ m3 _ m4 hnd e1 e2 e3 e4 e5 e6 e7 k
    by_cases k' : q₄ = v ∨ q₃ = v
    · refine h4 _ m4 _ m3 _ m2 _ m1 _ m0 ?_ e4.symm e3.symm e2.symm e1.symm e6 e5 e7.symm
        (k'.imp_right .inl)
      simpa using List.nodup_reverse.2 hnd
    push Not at k k'
    exact hU.2.2 _ (hin m0 k.1) _ (hin m1 k.2.1) _ (hin m2 k.2.2) _ (hin m3 k'.2) _ (hin m4 k'.1)
      hnd e1 e2 e3 e4 e5 e6 e7

/-- A colouring without bad events is acyclic. -/
lemma GoodOn.isAcyclicColoring {K : Type*} {c : V → K} (h : GoodOn H t Finset.univ c) :
    IsAcyclicColoring H c := by
  have hprop : ∀ u v, H.Adj u v → c u ≠ c v := fun u v huv =>
    h.1 u (Finset.mem_univ _) v (Finset.mem_univ _) (.inl huv)
  refine ⟨hprop, fun v p hp ⟨a, b, hab⟩ => ?_⟩
  have hl := hp.three_le_length
  have hadj : ∀ i < p.length, H.Adj (p.getVert i) (p.getVert (i + 1)) := fun i hi =>
    p.adj_getVert_succ hi
  have hmem : ∀ i, c (p.getVert i) = a ∨ c (p.getVert i) = b := fun i => hab _ (p.getVert_mem_support i)
  have htwo : ∀ i, i + 2 ≤ p.length → c (p.getVert i) = c (p.getVert (i + 2)) := fun i hi =>
    eq_of_two (hmem (i + 1)) (hmem i) (hmem (i + 2)) (hprop _ _ (hadj i (by omega))).symm
      (hprop _ _ (hadj (i + 1) (by omega)))
  have hinj : ∀ {i j}, 1 ≤ i → i ≤ p.length → 1 ≤ j → j ≤ p.length → i ≠ j →
      p.getVert i ≠ p.getVert j := fun h1 h2 h3 h4 h5 h6 =>
    h5 (hp.getVert_injOn (show _ ∈ {i | 1 ≤ i ∧ i ≤ p.length} from ⟨h1, h2⟩)
      (show _ ∈ {i | 1 ≤ i ∧ i ≤ p.length} from ⟨h3, h4⟩) h6)
  have h0 : p.getVert p.length = p.getVert 0 := by simp
  have hu := fun i => Finset.mem_univ (p.getVert i)
  by_cases h5 : 5 ≤ p.length
  · refine h.2.2 _ (hu 1) _ (hu 2) _ (hu 3) _ (hu 4) _ (hu 5) ?_ (hadj 1 (by omega))
      (hadj 2 (by omega)) (hadj 3 (by omega)) (hadj 4 (by omega)) (htwo 1 (by omega))
      (htwo 3 (by omega)).symm (htwo 2 (by omega))
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      exact hinj (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h4 : p.length = 4
  · rw [h4] at h0
    have e4 : H.Adj (p.getVert 4) (p.getVert 1) := by rw [h0]; exact hadj 0 (by omega)
    have k1 : p.getVert 1 ≠ p.getVert 3 := hinj (by omega) (by omega) (by omega) (by omega) (by omega)
    have k2 : p.getVert 2 ≠ p.getVert 4 := hinj (by omega) (by omega) (by omega) (by omega) (by omega)
    have c1 := htwo 1 (by omega)
    have c2 := htwo 2 (by omega)
    exact h.2.1 _ (hu 1) _ (hu 2) _ (hu 3) _ (hu 4) (hadj 1 (by omega)) (hadj 2 (by omega))
      (hadj 3 (by omega)) e4 k1 k2 (fun hs => h.1 _ (hu 1) _ (hu 3) (.inr hs) c1)
      (fun hs => h.1 _ (hu 2) _ (hu 4) (.inr hs) c2) c1 c2
  · have h3 : p.length = 3 := by omega
    rw [h3] at h0
    have c1 := htwo 1 (by omega)
    rw [h0] at c1
    exact hprop _ _ (hadj 0 (by omega)) c1.symm

/-- **Alon, McDiarmid and Reed.** A finite graph with maximum degree at most `t ^ 3` has an acyclic
colouring with `6 t ^ 4` colours. -/
theorem hasAcyclicColoring_of_degree (ht : 1 ≤ t) (hdeg : ∀ v, (nb H v).card ≤ t ^ 3) :
    HasAcyclicColoring H (6 * t ^ 4) := by
  have hpos : 0 < 6 * t ^ 4 := by positivity
  refine Exists.elim (exists_good (K := Fin (6 * t ^ 4)) (Good := GoodOn H t) (β := 2 * t ^ 4)
    (fun {U U' c c'} hU hc h => ⟨fun u hu v hv huv => by
        rw [hc u hu, hc v hv]; exact h.1 u (hU hu) v (hU hv) huv,
      fun p₀ m0 p₁ m1 p₂ m2 p₃ m3 => by
        rw [hc p₀ m0, hc p₁ m1, hc p₂ m2, hc p₃ m3]
        exact h.2.1 p₀ (hU m0) p₁ (hU m1) p₂ (hU m2) p₃ (hU m3),
      fun q₀ m0 q₁ m1 q₂ m2 q₃ m3 q₄ m4 => by
        rw [hc q₀ m0, hc q₁ m1, hc q₂ m2, hc q₃ m3, hc q₄ m4]
        exact h.2.2 q₀ (hU m0) q₁ (hU m1) q₂ (hU m2) q₃ (hU m3) q₄ (hU m4)⟩)
    (fun c => ⟨by simp, by simp, by simp⟩) (validEvents H t) Prod.fst Prod.snd
    (Nat.mul_pos two_pos (by positivity)) (fun v i hi => ?_) (fun U v c _ => exists_event)
    (fun v => ?_) ⟨0, hpos⟩) fun c hc => ⟨c, hc.isAcyclicColoring⟩
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hi
    refine ⟨h2, ?_, h3⟩
    unfold events at h1
    simp only [Finset.mem_union, Finset.mem_filter] at h1
    rcases h1 with (⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩ <;> omega
  · rw [Fintype.card_fin]
    have h1 := sum_events_le ht hdeg (2 * t ^ 4) v
    have h2 : 2 * t ^ 4 * (2 * t ^ 4) ^ 2 + t ^ 8 * (2 * t ^ 4) + 3 * t ^ 12 + (2 * t ^ 4) ^ 3 +
        3 * t ^ 12 = 6 * t ^ 4 * (2 * t ^ 4) ^ 2 := by ring
    omega

end Events

end AcyclicGenusUniversal
