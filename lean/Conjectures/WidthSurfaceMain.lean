import Conjectures.WidthSurfaceBuild
import Conjectures.WidthSurfaceGood
import Conjectures.WidthSurfaceCount
import Conjectures.WidthSurfaceCycle

/-!
# A triangulation of prescribed width from a graph of large girth
-/

namespace WidthSurface

open Finset

/-- The place of a vertex of the graph on the first loop. -/
def seat (s : ℕ) {N : ℕ} (a : Fin N) : Pt := (0, ((a : ℕ) + 1) * s)

theorem seat_inj {s N : ℕ} (hs : 0 < s) {a b : Fin N} (h : seat s a = seat s b) : a = b := by
  have h := congrArg Prod.snd h
  simp only [seat] at h
  have := Nat.eq_of_mul_eq_mul_right hs h
  exact Fin.ext (by omega)

theorem hub_seat {s N : ℕ} (a : Fin N) : Hub N s (seat s a) := ⟨a + 1, a.2, rfl⟩

theorem hub_cases {s N : ℕ} {x : Pt} (h : Hub N s x) : x = (0, 0) ∨ ∃ a : Fin N, x = seat s a := by
  obtain ⟨j, hj, rfl⟩ := h
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · left; simp
  · exact .inr ⟨⟨j - 1, by omega⟩, by simp only [seat]; congr 2; omega⟩

theorem seat_ne {s N : ℕ} (hs : 0 < s) (a : Fin N) : seat s a ≠ (0, 0) := by
  intro h
  have := congrArg Prod.snd h
  simp only [seat] at this
  exact (Nat.mul_pos (Nat.succ_pos a) hs).ne' this

/-- The number of visits to a vertex, as a count of entries. -/
theorem visits {W : List (Pt × Pt)} {L : ℤ} (hU : (W.length : ℤ) = 6 * L) (hL : 3 ≤ L)
    (hW : Ring W) (x : Pt) : ((Ico 0 (6 * L)).filter fun i => (hW.wall hU hL).w i = x).card =
      (W.map Prod.fst).count x := by
  have e : (Ico 0 (6 * L)).filter (fun i => (hW.wall hU hL).w i = x) =
      ((range W.length).filter fun i => (W.map Prod.fst)[i]? = some x).image Nat.cast := by
    ext i
    simp only [mem_filter, mem_Ico, mem_image, mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨i.toNat, ⟨by omega, ?_⟩, by omega⟩
      have h4 : (dart W L hU hL i).1 = x := h3
      rw [dart_eq hU hL i.toNat (by omega) (by rw [Int.emod_eq_of_lt h1 h2]; omega)] at h4
      rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some, h4]
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
      refine ⟨by omega, ?_⟩
      change (dart W L hU hL n).1 = x
      rw [dart_eq hU hL n h1 (Int.emod_eq_of_lt (by omega) (by omega))]
      rw [List.getElem?_map, List.getElem?_eq_getElem h1, Option.map_some] at h2
      exact Option.some.inj h2
  rw [e, card_image_of_injective _ Nat.cast_injective]
  have key : ∀ l : List Pt, ((range l.length).filter fun i => l[i]? = some x).card = l.count x := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l a ih =>
      rw [List.length_append, List.length_singleton, range_add_one, filter_insert,
        List.count_append, List.count_singleton]
      have : (range l.length).filter (fun i => (l ++ [a])[i]? = some x) =
          (range l.length).filter fun i => l[i]? = some x := by
        refine filter_congr fun i hi => ?_
        rw [List.getElem?_append_left (mem_range.1 hi)]
      rw [this, ← ih]
      simp only [List.getElem?_concat_length, Option.some.injEq, beq_iff_eq]
      split_ifs with h
      · rw [card_insert_of_notMem (by simp)]
      · rfl
  have := key (W.map Prod.fst)
  rwa [List.length_map] at this

theorem image_wall {W : List (Pt × Pt)} {L : ℤ} (hU : (W.length : ℤ) = 6 * L) (hL : 3 ≤ L)
    (hW : Ring W) : (Ico 0 (6 * L)).image (hW.wall hU hL).w = (W.map Prod.fst).toFinset := by
  ext x
  rw [List.mem_toFinset, ← List.count_pos_iff, ← visits hU hL hW x, card_pos, mem_image]
  exact ⟨fun ⟨i, h, e⟩ => ⟨i, mem_filter.2 ⟨h, e⟩⟩,
    fun ⟨i, h⟩ => ⟨i, (mem_filter.1 h).1, (mem_filter.1 h).2⟩⟩

theorem Trail.mono {X Γ : Type*} [Group Γ] {A B : X → X → Prop} {φ : X → X → Γ}
    (h : ∀ {x y}, A x y → B x y) {n : ℕ} {x y : X} {g : Γ} (t : Trail A φ n x y g) :
    Trail B φ n x y g := by
  induction t with
  | nil => exact .nil _
  | snoc _ e ih => exact ih.snoc (h e)

/-- The pairs `a < b` of adjacent vertices. -/
def pairs {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] : Finset (Fin N × Fin N) :=
  univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2

theorem incident {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (a : Fin N) :
    ((pairs G).filter fun p => p.1 = a ∨ p.2 = a).card ≤ (univ.filter fun b => G.Adj a b).card := by
  refine card_le_card_of_injOn (fun p => if p.1 = a then p.2 else p.1) ?_ ?_
  · rintro ⟨u, w⟩ hp
    simp only [pairs, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨⟨_, h2⟩, h3⟩ := hp
    split_ifs with h
    · subst h; exact h2
    · rcases h3 with h3 | h3
      · exact absurd h3 h
      · subst h3; exact h2.symm
  · rintro ⟨u, w⟩ hp ⟨u', w'⟩ hq e
    simp only [pairs, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hq e
    obtain ⟨⟨h1, _⟩, h3⟩ := hp
    obtain ⟨⟨h1', _⟩, h3'⟩ := hq
    ext <;> split_ifs at e <;> simp only at * <;> omega

/-- A graph without cycles shorter than `r` and with chromatic number `k` lies in a triangulation
of width `r` with chromatic number `k`. -/
theorem exists_triangulation {k r N D : ℕ} (hk : 5 ≤ k) (h3 : 3 ≤ r) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hG : NoShort G.Adj r) (hχ : G.chromaticNumber = k)
    (hD : ∀ a, (univ.filter fun b => G.Adj a b).card ≤ D) :
    ∃ (V : Type) (_ : Finite V) (T : Triangulation V), T.HasGenus ((pairs G).card + 7) ∧
      T.HasWidth r ∧ T.graph.chromaticNumber = k ∧
      ∀ v, 6 ∣ Nat.card (T.graph.neighborSet v) ∧
        Nat.card (T.graph.neighborSet v) ≤ max 78 (6 * D + 6) := by
  classical
  let s := r + 6
  have hs : 0 < s := by omega
  let ι : Fin N → Pt := seat s
  have ιi : Function.Injective ι := fun a b h => seat_inj hs h
  let P : List (Pt × Pt) := (pairs G).toList.map fun p => (ι p.1, ι p.2)
  have mP : ∀ {x y}, (x, y) ∈ P ↔ ∃ a b, a < b ∧ G.Adj a b ∧ x = ι a ∧ y = ι b := by
    intro x y
    simp only [P, List.mem_map, mem_toList, pairs, mem_filter, mem_univ, true_and, Prod.exists,
      Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ⟨h1, h2⟩, h3, h4⟩; exact ⟨a, b, h1, h2, h3.symm, h4.symm⟩
    · rintro ⟨a, b, h1, h2, h3, h4⟩; exact ⟨a, b, ⟨h1, h2⟩, h3.symm, h4.symm⟩
  have hP : ∀ p ∈ P, Hub N s p.1 ∧ Hub N s p.2 ∧ p.1 ≠ (0, 0) ∧ p.2 ≠ (0, 0) ∧ p.1 ≠ p.2 := by
    rintro ⟨x, y⟩ hp
    obtain ⟨a, b, h1, _, rfl, rfl⟩ := mP.1 hp
    exact ⟨hub_seat a, hub_seat b, seat_ne hs a, seat_ne hs b, fun e => h1.ne (ιi e)⟩
  have hN : P.Pairwise fun p q => p ≠ q ∧ p.swap ≠ q := by
    have nd : P.Nodup := by
      refine (nodup_toList _).map ?_
      rintro ⟨a, b⟩ ⟨c, d⟩ e
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (ιi e.1) (ιi e.2)
    refine List.Pairwise.imp_of_mem ?_ nd
    rintro ⟨x, y⟩ ⟨x', y'⟩ hp hq hne
    refine ⟨hne, fun e => ?_⟩
    obtain ⟨a, b, h1, _, rfl, rfl⟩ := mP.1 hp
    obtain ⟨c, d, h2, _, h5, h6⟩ := mP.1 hq
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at e
    have e1 := ιi (e.1.trans h5)
    have e2 := ιi (e.2.trans h6)
    omega
  obtain ⟨C, W, t, n, h, hrn, hU, hL, cor, c, hc, c0, c1, c2, c3⟩ :=
    exists_word h3 (by omega : r ≤ s) (by omega) P hP hN
  let F := h.ring.wall hU hL
  have hPl : P.length = (pairs G).card := by simp [P]
  have hE : ∀ {x y}, F.Edge x y ↔ (x, y) ∈ W := h.ring.wall_edge hU hL
  have hEa : ∀ {x y}, Has P x y ↔ ∃ a b, G.Adj a b ∧ x = ι a ∧ y = ι b := by
    intro x y
    constructor
    · rintro (hp | hp)
      · obtain ⟨a, b, _, h2, h3, h4⟩ := mP.1 hp; exact ⟨a, b, h2, h3, h4⟩
      · obtain ⟨a, b, _, h2, h3, h4⟩ := mP.1 hp; exact ⟨b, a, h2.symm, h4, h3⟩
    · rintro ⟨a, b, h1, h2, h3⟩
      rcases lt_or_gt_of_ne h1.ne with hab | hab
      · exact .inl (mP.2 ⟨a, b, hab, h1, h2, h3⟩)
      · exact .inr (mP.2 ⟨b, a, hab, h1.symm, h3, h2⟩)
  -- the graph is a subgraph
  have edge : ∀ {a b}, G.Adj a b → F.Edge (ι a) (ι b) := by
    intro a b hab
    rw [hE]
    rcases hEa.2 ⟨a, b, hab, rfl, rfl⟩ with hp | hp
    · exact h.done hp
    · exact h.ring.symm (h.done hp)
  have onW : ∀ a : Fin N, ∃ i, 0 ≤ i ∧ i < 6 * ((n : ℤ) + 1) ∧ F.w i = ι a := by
    intro a
    obtain ⟨x, y, hxy, _⟩ := h.free (hub_seat a) (seat_ne hs a)
    obtain ⟨i, i0, i1, e⟩ := exists_dart hU hL hxy.mem.2
    exact ⟨i, i0, i1, congrArg Prod.fst e⟩
  have pt : ∀ a : Fin N, ∃ p, Hex ((n : ℤ) + 1) p ∧ F.pt p = .inl (ι a) := by
    intro a
    obtain ⟨i, i0, i1, e⟩ := onW a
    exact ⟨per _ i, (per_rim i0 i1).1, by rw [F.pt_per i0 i1, e]⟩
  have sub : G →g F.surface.graph := by
    refine ⟨fun a => ⟨.inl (ι a), pt a⟩, fun {a b} hab => ?_⟩
    exact (edge hab).ad
  -- colors
  have hcol : F.surface.graph.Colorable k := by
    obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.1 hχ.le
    let ch : Pt → ℕ := fun x => if h : ∃ a, x = ι a then c h.choose else 0
    have ch1 : ∀ a, ch (ι a) = c a := by
      intro a
      have h : ∃ b, ι a = ι b := ⟨a, rfl⟩
      change (if h : ∃ b, ι a = ι b then _ else _) = _
      rw [dite_eq_left h, ← ιi h.choose_spec]
    obtain ⟨col, _, hg⟩ := h.good hU hL hk ch
      (dite_eq_right fun ⟨a, e⟩ => seat_ne hs a e.symm)
      (fun x => by
        by_cases h : ∃ a, x = ι a
        · obtain ⟨a, rfl⟩ := h; rw [ch1]; exact (c a).2
        · change (if h : ∃ a, x = ι a then _ else _) < _
          rw [dite_eq_right h]; omega)
      (fun {x y} hp => by
        obtain ⟨a, b, _, hab, rfl, rfl⟩ := mP.1 hp
        rw [ch1, ch1]
        exact fun e => c.valid hab (Fin.ext e))
      cor
    obtain ⟨C, _⟩ := F.colorable hk hg
    exact ⟨C⟩
  refine ⟨F.Vert, inferInstance, F.surface, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine F.genus (n := n) rfl ?_
    rw [image_wall hU hL h.ring]
    have := h.count
    omega
  · refine F.width_lower (by exact_mod_cast hrn) fun Γ _ φ hφ m hm x k ht => ?_
    let ψ : Pt → Pt → Γ := fun x y => if (x, y) ∈ W then φ x y else 1
    have ht' : Trail F.Edge ψ m x x k := by
      have : ∀ {l u w g}, Trail F.Edge φ l u w g → Trail F.Edge ψ l u w g := by
        intro l u w g t
        induction t with
        | nil => exact .nil _
        | @snoc _ _ y z _ _ e ih =>
          have := ih.snoc e
          rwa [show ψ y z = φ y z from ite_eq_left (hE.1 e)] at this
      exact this ht
    refine h.chains.closed_trivial (E := Has P) (φ := ψ)
      (fun hp => ⟨(h.has_hub hp).1, (h.has_hub hp).2.1⟩) ?_ ?_ ?_ hm
      (ht'.mono fun e => h.dart (hE.1 e))
    · intro x hx
      obtain ⟨a, b, hab, e1, e2⟩ := hEa.1 hx
      exact hab.ne (ιi (e1.symm.trans e2))
    · intro m m3 mr f f0 f1 f2
      have : ∀ i, ∃ a, i < m → f i = ι a := by
        intro i
        by_cases hi : i < m
        · obtain ⟨a, _, _, e, _⟩ := hEa.1 (f1 i hi); exact ⟨a, fun _ => e⟩
        · obtain ⟨a, _⟩ := hEa.1 (f1 0 (by omega)); exact ⟨a, fun h => absurd h hi⟩
      choose p hp using this
      let q : ℕ → Fin N := fun i => if i < m then p i else p 0
      have hq : ∀ i ≤ m, f i = ι (q i) := by
        intro i hi
        rcases (by omega : i < m ∨ i = m) with h1 | rfl
        · rw [hp i h1, show q i = p i from ite_eq_left h1]
        · rw [f0, hp 0 (by omega), show q i = p 0 from ite_eq_right (lt_irrefl i)]
      refine hG m m3 mr q (ιi ?_) (fun i hi => ?_) fun i hi j hj e => ?_
      · rw [← hq m le_rfl, ← hq 0 (by omega), f0]
      · obtain ⟨a, b, hab, e1, e2⟩ := hEa.1 (f1 i hi)
        rw [hq i hi.le] at e1
        rw [hq (i + 1) hi] at e2
        rw [ιi e1, ιi e2]; exact hab
      · exact f2 i hi j hj (by rw [hq i hi.le, hq j hj.le, e])
    · intro x y _
      by_cases hd : (x, y) ∈ W
      · rw [show ψ x y = φ x y from ite_eq_left hd,
          show ψ y x = φ y x from ite_eq_left (h.ring.symm hd)]
        exact hφ (hE.2 hd)
      · rw [show ψ x y = 1 from ite_eq_right hd,
          show ψ y x = 1 from ite_eq_right fun hd' => hd (h.ring.symm hd'), mul_one]
  · subst c2
    refine F.width_upper h3 c.1 (c1.trans c0.symm) ?_ ?_
    · exact fun i hi => hE.2 (c3 i hi)
    · intro i hi j hj e
      by_cases i0 : 0 < i
      · by_cases j0 : 0 < j
        · exact (h.chains.uniq hc hc i0 hi j0 hj e).2
        · obtain rfl : j = 0 := by omega
          exact absurd (e ▸ (h.chains.ends hc).1) (h.chains.inner hc i0 hi)
      · obtain rfl : i = 0 := by omega
        by_cases j0 : 0 < j
        · exact absurd (e ▸ (h.chains.ends hc).1) (h.chains.inner hc j0 hj)
        · omega
  · refine le_antisymm (SimpleGraph.chromaticNumber_le_iff_colorable.2 hcol) ?_
    rw [← hχ]
    exact SimpleGraph.chromaticNumber_mono_of_hom sub
  · rintro ⟨x | p, hx⟩
    · have hd := F.degree_inl ⟨.inl x, hx⟩ rfl
      have hv := visits hU hL h.ring x
      have hcz : ∀ i ∈ corners ((n : ℤ) + 1), F.w i = (0, 0) := by
        intro i hi
        obtain ⟨_, _, _, _, _, _, e, _⟩ := cor i (mem_corners.1 hi)
        exact congrArg Prod.fst e
      by_cases hz : x = (0, 0)
      · subst hz
        rw [filter_true_of_mem hcz, corners_card (by omega)] at hd
        rw [h.visitBase] at hv
        have : Nat.card (F.surface.graph.neighborSet ⟨.inl (0, 0), hx⟩) = 78 := by
          have hv' : ((Ico 0 (6 * ((n : ℤ) + 1))).filter fun i => F.w i = (0, 0)).card = 28 := hv
          omega
        rw [this]
        exact ⟨⟨13, rfl⟩, le_max_left _ _⟩
      · rw [filter_false_of_mem fun i hi e => hz (e.symm.trans (hcz i hi)), card_empty,
          add_zero] at hd
        obtain ⟨⟨q, hq⟩, hb⟩ := h.visit x hz
        have hv' : ((Ico 0 (6 * ((n : ℤ) + 1))).filter fun i => F.w i = x).card = q + q :=
          hv.trans hq
        rw [hv'] at hd
        refine ⟨⟨q, by omega⟩, le_max_of_le_right ?_⟩
        have hle : (P.countP fun p => p.1 = x ∨ p.2 = x) ≤ D := by
          by_cases ha : ∃ a, x = ι a
          · obtain ⟨a, rfl⟩ := ha
            refine le_trans (le_of_eq ?_) ((incident G a).trans (hD a))
            rw [List.countP_map, List.countP_eq_length_filter, card_def, filter_val,
              ← Multiset.coe_toList (pairs G).val, Multiset.filter_coe, Multiset.coe_card]
            congr 2
            funext p
            simp [ιi.eq_iff]
          · rw [List.countP_eq_zero.2]
            · exact Nat.zero_le _
            · rintro ⟨u, w⟩ hp hh
              obtain ⟨a, b, _, _, rfl, rfl⟩ := mP.1 hp
              simp only [decide_eq_true_eq] at hh
              exact ha (hh.elim (fun e => ⟨a, e.symm⟩) fun e => ⟨b, e.symm⟩)
        omega
    · rw [F.degree_inr ⟨.inr p, hx⟩ rfl]
      exact ⟨dvd_rfl, le_max_of_le_left (by omega)⟩

end WidthSurface
