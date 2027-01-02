import Conjectures.SudakovDegenerateRamsey.Avg

/-!
# The common embedding step

Vertices outside an embedded set `C` are placed one at a time in the order of an injective rank.
An earlier neighbour of `v` is either *near* (placed in the same layer) or *far*. The far
neighbours are controlled by a score, the mean of a function `f v` over uniform choices of the
missing far neighbours; the near ones by requiring that the candidate set shrinks by at most a
fixed factor.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V W : Type*} [Fintype W]

/-- The data and the numerical conditions of the embedding step. -/
structure Setup (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- the order in which vertices are placed -/
  rk : W → ℕ
  /-- the vertices that are already embedded -/
  C : Finset W
  /-- their images -/
  φ₀ : W → V
  /-- the earlier neighbours controlled by the score -/
  far : W → Finset W
  /-- the earlier neighbours in the same layer -/
  near : W → Finset W
  /-- the set in which the image of a vertex is chosen -/
  B : W → Finset V
  /-- the set over which the score of a vertex averages -/
  S : W → Finset V
  /-- the function measuring bad images of the far neighbours -/
  f : W → (W → V) → ℝ
  /-- initial bound for the score -/
  a : W → ℝ
  /-- factor by which placing a vertex may raise a score -/
  γ : W → ℝ
  /-- guaranteed number of candidates -/
  τ : W → ℝ
  /-- factor for the near neighbours -/
  p : ℝ
  /-- bound for the number of near neighbours -/
  d : W → ℕ
  /-- cost of one near neighbour -/
  β : W → ℝ
  rk_inj : Function.Injective rk
  C_lower : ∀ v ∈ C, ∀ w, rk w < rk v → w ∈ C
  φ₀_inj : Set.InjOn φ₀ C
  φ₀_adj : ∀ v ∈ C, ∀ w ∈ C, H.Adj v w → G.Adj (φ₀ v) (φ₀ w)
  nbrs : ∀ v, v ∉ C → ∀ w, H.Adj v w → rk w < rk v → w ∈ far v ∪ near v
  far_adj : ∀ v, v ∉ C → ∀ w ∈ far v, H.Adj v w ∧ rk w < rk v
  near_adj : ∀ v, v ∉ C → ∀ w ∈ near v, H.Adj v w ∧ rk w < rk v ∧ w ∉ C
  order : ∀ v, v ∉ C → ∀ u ∈ near v, ∀ w ∈ far v, rk w < rk u
  φ₀_notMem : ∀ v, v ∉ C → ∀ w ∈ C, φ₀ w ∉ B v
  B_sub : ∀ v, v ∉ C → ∀ u ∈ far v, u ∉ C → B u ⊆ S v
  S_ne : ∀ v, v ∉ C → (S v).Nonempty
  f_nonneg : ∀ v y, 0 ≤ f v y
  f_dep : ∀ v, v ∉ C → ∀ y z, (∀ w ∈ far v, y w = z w) → f v y = f v z
  γ_pos : ∀ v, 0 < γ v
  start : ∀ v, v ∉ C → score (fun _ => S v) (f v) C φ₀ ≤ a v
  finish : ∀ v, v ∉ C → ∀ φ : W → V, (∀ w ∈ C, φ w = φ₀ w) →
    (∀ w ∈ far v, w ∉ C → φ w ∈ B w) → f v φ ≤ a v * ∏ u ∈ far v \ C, γ u →
    τ v ≤ #(com G ((far v).image φ) (B v))
  p_pos : 0 < p
  p_le : p ≤ 1
  τ_nonneg : ∀ v, 0 ≤ τ v
  near_card : ∀ v, v ∉ C → #(near v) ≤ d v
  internal : ∀ v, v ∉ C → ∀ u ∈ near v, ∀ Z ⊆ B v, p ^ d v * τ v ≤ #Z →
    (#{x ∈ B u | (#(nb G x Z) : ℝ) < p * #Z} : ℝ) ≤ β u
  budget : ∀ u, u ∉ C →
    (#{w | w ∉ C ∧ rk w < rk u ∧ ¬ Disjoint (B w) (B u)} : ℝ)
      + ∑ v with v ∉ C ∧ u ∈ far v, (#(S v) : ℝ) / γ u
      + #{v | v ∉ C ∧ u ∈ near v} * β u < p ^ d u * τ u

namespace Setup

variable {G : SimpleGraph V} {H : SimpleGraph W} (E : Setup G H)

/-- The state invariant: `φ` has been chosen on `s`. -/
structure Inv (s : Finset W) (φ : W → V) : Prop where
  base : ∀ w ∈ E.C, φ w = E.φ₀ w
  pool : ∀ w ∈ s, w ∉ E.C → φ w ∈ E.B w
  inj : Set.InjOn φ s
  adj : ∀ v ∈ s, ∀ w ∈ s, H.Adj v w → G.Adj (φ v) (φ w)
  score_le : ∀ v, v ∉ s →
    score (fun _ => E.S v) (E.f v) s φ ≤ E.a v * ∏ u ∈ (E.far v ∩ s) \ E.C, E.γ u
  cand : ∀ v, v ∉ s → E.p ^ #(E.near v ∩ s) * #(com G ((E.far v ∩ s).image φ) (E.B v))
    ≤ #(com G (((E.far v ∪ E.near v) ∩ s).image φ) (E.B v))

lemma image_update_of_notMem {s : Finset W} {u : W} (hu : u ∉ s) (φ : W → V) (x : V) :
    s.image (Function.update φ u x) = s.image φ :=
  image_congr fun _ hw => Function.update_of_ne (ne_of_mem_of_not_mem (mem_coe.mp hw) hu) _ _

variable {E}

/-- When the far neighbours of `v` have been placed, `v` has many candidates. -/
lemma Inv.many {s : Finset W} {φ : W → V} (h : E.Inv s φ) (hCs : E.C ⊆ s) {v : W} (hv : v ∉ s)
    (hfar : E.far v ⊆ s) :
    E.p ^ E.d v * E.τ v ≤ #(com G (((E.far v ∪ E.near v) ∩ s).image φ) (E.B v)) := by
  have hvC : v ∉ E.C := fun h => hv (hCs h)
  have h1 := h.score_le v hv
  rw [score_eq (fun _ => E.S_ne v hvC) (fun y z hyz => E.f_dep v hvC y z
    fun w hw => hyz w (hfar hw)), inter_eq_left.mpr hfar] at h1
  have h2 := E.finish v hvC φ h.base (fun w hw hwC => h.pool w (hfar hw) hwC) h1
  have h3 := h.cand v hv
  rw [inter_eq_left.mpr hfar] at h3
  refine le_trans ?_ h3
  have h4 : E.p ^ E.d v ≤ E.p ^ #(E.near v ∩ s) :=
    pow_le_pow_of_le_one E.p_pos.le E.p_le ((card_le_card inter_subset_left).trans
      (E.near_card v hvC))
  exact mul_le_mul h4 h2 (E.τ_nonneg v) (pow_nonneg E.p_pos.le _)

lemma Inv.step {s : Finset W} {φ : W → V} (h : E.Inv s φ) (hCs : E.C ⊆ s) {u : W} (hu : u ∉ s)
    (hlow : ∀ w, E.rk w < E.rk u → w ∈ s) (hup : ∀ w ∈ s, w ∉ E.C → E.rk w < E.rk u) :
    ∃ x, E.Inv (insert u s) (Function.update φ u x) := by
  have huC : u ∉ E.C := fun h => hu (hCs h)
  have hsub : E.far u ∪ E.near u ⊆ s := by
    intro w hw
    rcases mem_union.mp hw with hw | hw
    · exact hlow w (E.far_adj u huC w hw).2
    · exact hlow w (E.near_adj u huC w hw).2.1
  set Zu := com G (((E.far u ∪ E.near u) ∩ s).image φ) (E.B u) with hZu
  have hZ := h.many hCs hu (subset_union_left.trans hsub)
  set X1 := ({w | w ∉ E.C ∧ E.rk w < E.rk u ∧ ¬ Disjoint (E.B w) (E.B u)} : Finset W).image φ
  set bad := fun v => {x ∈ E.S v | E.γ u * score (fun _ => E.S v) (E.f v) s φ <
    score (fun _ => E.S v) (E.f v) (insert u s) (Function.update φ u x)}
  set X2 := ({v | v ∉ E.C ∧ u ∈ E.far v} : Finset W).biUnion bad
  set cur := fun v => com G (((E.far v ∪ E.near v) ∩ s).image φ) (E.B v)
  set weak := fun v => if v ∈ s then ∅ else
    {x ∈ E.B u | (#(nb G x (cur v)) : ℝ) < E.p * #(cur v)}
  set X3 := ({v | v ∉ E.C ∧ u ∈ E.near v} : Finset W).biUnion weak
  have hnearC : ∀ v, v ∉ E.C → u ∈ E.near v → E.far v ⊆ s := fun v hv huv w hw =>
    hlow w (E.order v hv u huv w hw)
  have c1 : (#X1 : ℝ) ≤ #{w | w ∉ E.C ∧ E.rk w < E.rk u ∧ ¬ Disjoint (E.B w) (E.B u)} := by
    exact_mod_cast card_image_le
  have c2 : (#X2 : ℝ) ≤ ∑ v with v ∉ E.C ∧ u ∈ E.far v, (#(E.S v) : ℝ) / E.γ u := by
    refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
    push_cast
    exact sum_le_sum fun v _ => card_score_gt (S := fun _ => E.S v) (E.f_nonneg v) hu φ (E.γ_pos u)
  have c3 : (#X3 : ℝ) ≤ #{v | v ∉ E.C ∧ u ∈ E.near v} * E.β u := by
    refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
    push_cast
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun v hv => ?_
    rw [mem_filter] at hv
    by_cases hvs : v ∈ s
    · have h0 : (0 : ℝ) ≤ E.β u := by
        refine le_trans (Nat.cast_nonneg _) (E.internal v hv.2.1 u hv.2.2 (E.B v) Subset.rfl ?_)
        have hvlt := hup v hvs hv.2.1
        exact absurd (E.near_adj v hv.2.1 u hv.2.2).2.1 (by omega)
      simpa only [weak, ite_eq_left hvs, card_empty, Nat.cast_zero] using h0
    · simp only [weak, ite_eq_right hvs]
      exact E.internal v hv.2.1 u hv.2.2 _ (com_subset _ _ _)
        (h.many hCs hvs (hnearC v hv.2.1 hv.2.2))
  have hlt : #(X1 ∪ X2 ∪ X3) < #Zu := by
    have hb := E.budget u huC
    have : (#(X1 ∪ X2 ∪ X3) : ℝ) ≤ #X1 + #X2 + #X3 := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have : (#(X1 ∪ X2 ∪ X3) : ℝ) < #Zu := by linarith
    exact_mod_cast this
  obtain ⟨x, hxZ, hx⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_union, not_or] at hx
  obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
  have hxB : x ∈ E.B u := com_subset _ _ _ hxZ
  have hnew : ∀ w ∈ s, φ w ≠ x := by
    intro w hw e
    by_cases hwC : w ∈ E.C
    · exact E.φ₀_notMem u huC w hwC (by rw [← h.base w hwC, e]; exact hxB)
    · refine hx1 (mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hwC, hup w hw hwC, ?_⟩, e⟩)
      exact not_disjoint_iff.mpr ⟨x, e ▸ h.pool w hw hwC, hxB⟩
  have hadj : ∀ w ∈ s, H.Adj u w → G.Adj x (φ w) := by
    intro w hw huw
    by_cases hlt : E.rk w < E.rk u
    · have h1 := E.nbrs u huC w huw hlt
      exact ((mem_com.mp hxZ).2 _ (mem_image_of_mem φ (mem_inter.mpr ⟨h1, hw⟩))).symm
    · exfalso
      by_cases hwC : w ∈ E.C
      · refine huC (E.C_lower w hwC u ?_)
        have : E.rk w ≠ E.rk u := fun e => hu (E.rk_inj e ▸ hw)
        omega
      · exact hlt (hup w hw hwC)
  have hne : ∀ w ∈ s, Function.update φ u x w = φ w := fun w hw =>
    Function.update_of_ne (ne_of_mem_of_not_mem hw hu) _ _
  refine ⟨x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw; rw [hne w (hCs hw), h.base w hw]
  · intro w hw hwC
    rcases mem_insert.mp hw with rfl | hw
    · simpa using hxB
    · rw [hne w hw]; exact h.pool w hw hwC
  · intro v hv w hw hvw
    rcases mem_insert.mp (mem_coe.mp hv) with hv' | hv' <;>
      rcases mem_insert.mp (mem_coe.mp hw) with hw' | hw'
    · rw [hv', hw']
    · rw [hv', Function.update_self, hne w hw'] at hvw; exact absurd hvw.symm (hnew w hw')
    · rw [hw', Function.update_self, hne v hv'] at hvw; exact absurd hvw (hnew v hv')
    · rw [hne v hv', hne w hw'] at hvw; exact h.inj hv' hw' hvw
  · intro v hv w hw hvw
    rcases mem_insert.mp hv with hv' | hv' <;> rcases mem_insert.mp hw with hw' | hw'
    · rw [hv', hw'] at hvw; exact absurd hvw H.irrefl
    · rw [hv'] at hvw ⊢; rw [Function.update_self, hne w hw']; exact hadj w hw' hvw
    · rw [hw'] at hvw ⊢; rw [Function.update_self, hne v hv']; exact (hadj v hv' hvw.symm).symm
    · rw [hne v hv', hne w hw']; exact h.adj v hv' w hw' hvw
  · intro v hv
    rw [mem_insert, not_or] at hv
    have hvC : v ∉ E.C := fun h => hv.2 (hCs h)
    have h1 := h.score_le v hv.2
    by_cases huv : u ∈ E.far v
    · have hxS : x ∈ E.S v := E.B_sub v hvC u huv huC hxB
      have h2 : ¬ E.γ u * score (fun _ => E.S v) (E.f v) s φ <
          score (fun _ => E.S v) (E.f v) (insert u s) (Function.update φ u x) := fun hlt =>
        hx2 (mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hvC, huv⟩,
          mem_filter.mpr ⟨hxS, hlt⟩⟩)
      have h3 : (E.far v ∩ insert u s) \ E.C = insert u ((E.far v ∩ s) \ E.C) := by
        ext w; simp only [mem_sdiff, mem_inter, mem_insert]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; tauto
        · rintro (rfl | h); exacts [⟨⟨huv, .inl rfl⟩, huC⟩, ⟨⟨h.1.1, .inr h.1.2⟩, h.2⟩]
      rw [h3, prod_insert (by simp [hu])]
      push Not at h2
      refine h2.trans ?_
      have := mul_le_mul_of_nonneg_left h1 (E.γ_pos u).le
      linarith
    · have h3 : E.far v ∩ insert u s = E.far v ∩ s := inter_insert_of_notMem huv
      rw [h3]
      refine le_of_eq_of_le (pavg_congr fun y _ => E.f_dep v hvC _ _ fun w hw => ?_) h1
      have hwu : w ≠ u := fun e => huv (e ▸ hw)
      by_cases hws : w ∈ s <;> simp [hwu, hws]
  · intro v hv
    rw [mem_insert, not_or] at hv
    have hvC : v ∉ E.C := fun h => hv.2 (hCs h)
    have h1 := h.cand v hv.2
    have hui : ∀ X : Finset W, u ∉ X ∩ s := fun X hh => hu (mem_inter.mp hh).2
    by_cases huv : u ∈ E.far v
    · have h3 : E.near v ∩ insert u s = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro w hw
        rw [mem_inter] at hw
        have h4 := E.order v hvC w hw.1 u huv
        rcases mem_insert.mp hw.2 with rfl | hws
        · omega
        · have := hup w hws (E.near_adj v hvC w hw.1).2.2; omega
      have h5 : (E.far v ∪ E.near v) ∩ insert u s = E.far v ∩ insert u s := by
        rw [union_inter_distrib_right, h3, union_empty]
      rw [h3, h5]; simp
    · by_cases hun : u ∈ E.near v
      · have h3 : E.far v ∩ insert u s = E.far v ∩ s := inter_insert_of_notMem huv
        have h4 : E.near v ∩ insert u s = insert u (E.near v ∩ s) := inter_insert_of_mem hun
        have h5 : (E.far v ∪ E.near v) ∩ insert u s = insert u ((E.far v ∪ E.near v) ∩ s) :=
          inter_insert_of_mem (mem_union_right _ hun)
        rw [h3, h4, h5, card_insert_of_notMem (hui _), image_insert, Function.update_self,
          image_update_of_notMem (hui _), image_update_of_notMem (hui _), com_insert, pow_succ]
        have h6 : ¬ ((#(nb G x (cur v)) : ℝ) < E.p * #(cur v)) := fun hlt =>
          hx3 (mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hvC, hun⟩, by
            simp only [weak, ite_eq_right hv.2]; exact mem_filter.mpr ⟨hxB, hlt⟩⟩)
        push Not at h6
        refine le_trans ?_ h6
        have := mul_le_mul_of_nonneg_left h1 E.p_pos.le
        linarith
      · have h3 : E.far v ∩ insert u s = E.far v ∩ s := inter_insert_of_notMem huv
        have h4 : E.near v ∩ insert u s = E.near v ∩ s := inter_insert_of_notMem hun
        have h5 : (E.far v ∪ E.near v) ∩ insert u s = (E.far v ∪ E.near v) ∩ s :=
          inter_insert_of_notMem (by simp [huv, hun])
        rw [h3, h4, h5, image_update_of_notMem (hui _), image_update_of_notMem (hui _)]
        exact h1

/-- All vertices can be placed. -/
theorem embeds (E : Setup G H) : ∃ φ : W → V, Function.Injective φ ∧
    (∀ v w, H.Adj v w → G.Adj (φ v) (φ w)) := by
  have key : ∀ t : ℕ, ∃ φ, E.Inv (E.C ∪ ({w | E.rk w < t} : Finset W)) φ := by
    intro t
    induction t with
    | zero =>
      refine ⟨E.φ₀, ?_⟩
      have h0 : E.C ∪ ({w | E.rk w < 0} : Finset W) = E.C := by simp
      rw [h0]
      refine ⟨fun _ _ => rfl, fun w h h' => absurd h h', E.φ₀_inj, E.φ₀_adj, fun v hv => ?_,
        fun v hv => ?_⟩
      · have : (E.far v ∩ E.C) \ E.C = ∅ := by simp
        rw [this]; simpa using E.start v hv
      · have h1 : E.near v ∩ E.C = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro w hw
          rw [mem_inter] at hw; exact (E.near_adj v hv w hw.1).2.2 hw.2
        rw [union_inter_distrib_right, h1]; simp
    | succ t ih =>
      obtain ⟨φ, hφ⟩ := ih
      by_cases hu : ∃ u, E.rk u = t ∧ u ∉ E.C
      · obtain ⟨u, hut, huC⟩ := hu
        have hset : E.C ∪ ({w | E.rk w < t + 1} : Finset W) =
            insert u (E.C ∪ ({w | E.rk w < t} : Finset W)) := by
          ext w
          simp only [mem_union, mem_filter, mem_univ, true_and, mem_insert]
          constructor
          · rintro (h | h)
            · exact .inr (.inl h)
            · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
              · exact .inr (.inr h)
              · exact .inl (E.rk_inj (h.trans hut.symm))
          · rintro (rfl | h | h)
            · exact .inr (by omega)
            · exact .inl h
            · exact .inr (by omega)
        obtain ⟨x, hx⟩ := hφ.step subset_union_left (u := u) (by simp [huC, hut])
          (fun w hw => by simp only [mem_union, mem_filter, mem_univ, true_and]; right; omega)
          (fun w hw hwC => by
            simp only [mem_union, mem_filter, mem_univ, true_and] at hw
            have := hw.resolve_left hwC; omega)
        exact ⟨_, hset ▸ hx⟩
      · push Not at hu
        have hset : E.C ∪ ({w | E.rk w < t + 1} : Finset W) =
            E.C ∪ ({w | E.rk w < t} : Finset W) := by
          ext w
          simp only [mem_union, mem_filter, mem_univ, true_and]
          constructor
          · rintro (h | h)
            · exact .inl h
            · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
              exacts [.inr h, .inl (hu w h)]
          · rintro (h | h)
            exacts [.inl h, .inr (by omega)]
        exact ⟨φ, hset ▸ hφ⟩
  obtain ⟨φ, hφ⟩ := key (univ.sup E.rk + 1)
  have hall : ∀ w, w ∈ E.C ∪ ({w | E.rk w < univ.sup E.rk + 1} : Finset W) := fun w =>
    mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_of_le (le_sup (mem_univ w))⟩)
  exact ⟨φ, fun v w h => hφ.inj (hall v) (hall w) h, fun v w h => hφ.adj v (hall v) w (hall w) h⟩

end Setup

end

end SudakovDegenerateRamsey
