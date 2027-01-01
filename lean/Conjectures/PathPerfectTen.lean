import Conjectures.PathPerfectForest

/-!
# The ten-color range

`results/cameron-clow-path-perfect-cut/TEN-COLORS.md`: a vertex-critical graph with no induced
`P₃ + 3P₁`, at most nine colors short of coloring, and independence number at least five has a
spanning path.
-/

namespace PathPerfectThreeIsolates

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ}
variable {J F : Finset V} {own : V → V} {rank : V → ℕ} {d : ℕ}

/-- The unmarked connectors. -/
abbrev free' (G : SimpleGraph V) [DecidableRel G.Adj] (J F : Finset V) : Finset V := conn G J \ F

/-- Each connector is exceptional at most twice. -/
lemma Bad.two_roots (B : Bad G J K d) {s : V} (hs : s ∈ conn G J) (A : Finset V) (hA : A ⊆ J)
    (h : ∀ i ∈ A, s ∈ exc G J i) : A.card ≤ 2 := by
  by_contra c
  exact not_three_exceptions B.free B.max B.five hs A hA (by lia)
    fun i hi => (mem_filter.mp (h i hi)).2

lemma Bad.size_pos (B : Bad G J K d) : 1 ≤ d := by
  obtain ⟨l, lJ, -, x, el, -⟩ := B.exists_leaf ∅ ∅ (by simp)
  rw [← B.size l lJ (by rw [el, card_singleton])]
  exact card_pos.mpr ⟨l, self_mem_branch lJ⟩

/-- Every branch has an exception. -/
lemma Bad.exc_nonempty' (B : Bad G J K d) {i : V} (hi : i ∈ J) : (exc G J i).Nonempty :=
  (exists_six_leaves B.free B.crit B.max B.five B.cut).1 i hi

/-- A branch other than a single-exception branch sharing its exception is larger. -/
lemma Bad.larger (B : Bad G J K d) {l x c : V} (lJ : l ∈ J) (el : exc G J l = {x}) (cJ : c ∈ J)
    (cl : c ≠ l) (xc : x ∈ exc G J c) : d + 1 ≤ (branch G J c).card := by
  classical
  by_contra h
  obtain ⟨σ, -, nf, rest⟩ := exists_private (K := K) B.free B.crit B.max B.five cJ
  have fl := rest l lJ cl.symm
  have ge := B.le_spare lJ el fl
  refine nf ?_
  rcases le_or_gt (branch G J c).card (spare G J σ) with h' | h'
  · exact fits_of_card_le h'
  have size := B.size l lJ (by rw [el, card_singleton])
  have alone : Alone G J σ x := by
    rcases (fits_single el).mp fl with h'' | ⟨-, a⟩
    · unfold spare at h'
      lia
    · exact a
  obtain ⟨xS, w, wb, wn⟩ := mem_filter.mp xc
  refine fits_of_match (X := {x}) (n := 1) ⟨{w}, by simpa, by simp, fun _ => x, by simp,
    fun z hz => ?_⟩ (by simpa) (by simpa) (by lia)
  rw [mem_singleton] at hz
  exact ⟨mem_singleton_self _, hz ▸ wn⟩

/-! ## Marked and unmarked connectors -/

/-- The roots which are not protected. -/
noncomputable def open' (G : SimpleGraph V) [DecidableRel G.Adj] (J F : Finset V) (own : V → V)
    (d : ℕ) : Finset V :=
  open Classical in (roots J F own).filter fun C => ¬Protected G J F d C

/-- The protected roots. -/
noncomputable def shut (G : SimpleGraph V) [DecidableRel G.Adj] (J F : Finset V) (own : V → V)
    (d : ℕ) : Finset V :=
  open Classical in (roots J F own).filter fun C => Protected G J F d C

lemma card_roots (T : Forest G J K d F own rank) : (roots J F own).card + F.card = J.card := by
  have sub : F.image own ⊆ J := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact (T.mem x hx).1
  have := card_sdiff_add_card_eq_card sub
  rwa [card_image_of_injOn T.inj] at this

lemma card_open_shut : (shut G J F own d).card + (open' G J F own d).card =
    (roots J F own).card := by
  classical
  exact card_filter_add_card_filter_not _

/-- In a coloring with `d - 1` unused colors where the other owners fit, `x` is the only marked
connector which may share a color. -/
lemma Forest.injOn_marked (T : Forest G J K d F own rank) {σ : V → Fin K} (proper : Proper G J σ)
    (sp : spare G J σ + 1 = d) {x : V} (rest : ∀ j ∈ J, j ≠ own x → Fits G J σ j)
    (xF : x ∈ F) : (∀ y ∈ F, y ≠ x → Alone G J σ y) ∧ Set.InjOn σ F := by
  have alone : ∀ y ∈ F, y ≠ x → Alone G J σ y := fun y yF ne =>
    T.forced y yF σ proper sp (rest _ (T.mem y yF).1 fun e => ne (T.inj yF xF e))
  refine ⟨alone, fun a ha b hb e => by_contra fun ne => ?_⟩
  by_cases ax : a = x
  · have bx : b ≠ x := fun h => ne (ax.trans h.symm)
    exact ne (alone b hb bx a (T.sub ha) e)
  · exact ne (alone a ha ax b (T.sub hb) e.symm).symm

/-- A root which is not protected uses a color with no marked connector. -/
lemma Forest.serve (B : Bad G J K d) (T : Forest G J K d F own rank) {σ : V → Fin K}
    (sp : spare G J σ + 1 = d) {C : V}
    (nm : ¬Match G J C F ((branch G J C).card + 1 - d)) (fit : Fits G J σ C) :
    ∃ c ∈ used G J σ \ F.image σ, ∃ v ∈ branch G J C, Usable G J σ c v := by
  classical
  obtain ⟨M, sub, f, inj, hf, few⟩ := (fits_iff_usable σ C).mp fit
  by_contra none
  push Not at none
  have pick : ∀ z, ∃ y, z ∈ M → y ∈ F ∧ σ y = f z := by
    intro z
    by_cases hz : z ∈ M
    · have : f z ∈ F.image σ := by
        by_contra h
        exact none _ (mem_sdiff.mpr ⟨(hf z hz).1, h⟩) z (sub hz) (hf z hz).2
      obtain ⟨y, hy⟩ := mem_image.mp this
      exact ⟨y, fun _ => hy⟩
    · exact ⟨z, fun h => absurd h hz⟩
  choose r hr using pick
  have split := card_sdiff_add_card_eq_card sub
  have dpos := B.size_pos
  refine nm ⟨M, sub, by lia, r, fun a ha b hb e => inj ha hb ?_, fun z hz => ⟨(hr z hz).1, ?_⟩⟩
  · rw [← (hr a ha).2, ← (hr b hb).2, e]
  · exact (hf z hz).2 _ (T.sub (hr z hz).1) (hr z hz).2

/-- A color without marked connectors serves at most two roots which are not protected. -/
lemma Forest.served_le_two (B : Bad G J K d) {σ : V → Fin K} {c : Fin K}
    (hc : c ∈ used G J σ \ F.image σ) (A : Finset V) (hA : A ⊆ J)
    (h : ∀ C ∈ A, ∃ v ∈ branch G J C, Usable G J σ c v) : A.card ≤ 2 := by
  obtain ⟨s, sS, e⟩ := mem_image.mp (mem_sdiff.mp hc).1
  refine B.two_roots sS A hA fun C hC => ?_
  obtain ⟨v, vC, u⟩ := h C hC
  exact mem_filter.mpr ⟨sS, v, vC, u s sS e⟩

/-! ## Facts about the protected roots -/

/-- A root without unmarked exceptions, or a removed branch, can spare two marked connectors. -/
lemma Forest.two_loss (B : Bad G J K d) (T : Forest G J K d F own rank) {C : V} (CJ : C ∈ J)
    (sub : exc G J C ⊆ F) (a b : V) :
    Match G J C (F \ {a, b}) ((branch G J C).card - d) := by
  have dpos := B.size_pos
  -- when one of the two is not exceptional, losing the other is enough
  have single : ∀ f g : V, g ∉ exc G J C →
      Match G J C (F \ {f, g}) ((branch G J C).card - d) := by
    intro f g gE
    refine ((T.one_loss B CJ (Or.inr sub) f).inter_exc ((erase_subset _ _).trans T.sub)).mono
      (fun x hx => ?_) le_rfl
    obtain ⟨hx, xE⟩ := mem_inter.mp hx
    obtain ⟨xf, xF⟩ := mem_erase.mp hx
    refine mem_sdiff.mpr ⟨xF, ?_⟩
    rw [mem_insert, mem_singleton, not_or]
    exact ⟨xf, fun e => gE (e ▸ xE)⟩
  by_cases bE : b ∈ exc G J C
  swap
  · exact single a b bE
  by_cases aE : a ∈ exc G J C
  swap
  · exact (single b a aE).mono (by rw [pair_comm]) le_rfl
  by_cases ab : a = b
  · subst ab
    refine (T.one_loss B CJ (Or.inr sub) a).mono (fun x hx => ?_) le_rfl
    obtain ⟨xa, xF⟩ := mem_erase.mp hx
    exact mem_sdiff.mpr ⟨xF, by simpa using xa⟩
  -- one of the two is incoming
  have incoming : ∀ y g : V, y ∈ exc G J C → own y ≠ C →
      Match G J C (F \ {y, g}) ((branch G J C).card - d) := by
    intro y g yE ne
    obtain ⟨σ, -, sp, rest, loose⟩ := T.loose y (sub yE)
    have m := (match_avoid (rest C CJ ne.symm) loose).inter_exc (erase_subset _ _)
    refine ((m.mono (Y := F.erase y) (fun x hx => ?_)
      (show (branch G J C).card + 1 - d ≤ _ by lia)).erase g).mono (fun x hx => ?_) (by lia)
    · obtain ⟨hx, xE⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1, sub xE⟩
    · obtain ⟨xg, hx⟩ := mem_erase.mp hx
      obtain ⟨xy, xF⟩ := mem_erase.mp hx
      refine mem_sdiff.mpr ⟨xF, ?_⟩
      rw [mem_insert, mem_singleton, not_or]
      exact ⟨xy, xg⟩
  by_cases h : own a = C
  · have : own b ≠ C := fun e => ab (T.inj (sub aE) (sub bE) (h.trans e.symm))
    exact (incoming b a bE this).mono (by rw [pair_comm]) le_rfl
  · exact incoming a b aE h

/-- A root without unmarked exceptions has a clique group. -/
lemma Forest.clique_of_sub (B : Bad G J K d) (T : Forest G J K d F own rank)
    (stuck : ∀ C ∈ J, C ∉ F.image own → ¬Removable G J K d F C) {C : V}
    (hC : C ∈ roots J F own) (sub : exc G J C ⊆ F) : CliqueGroup G J F own rank C := by
  classical
  intro y yF z zF dy dz yz
  by_contra nadj
  obtain ⟨CJ, -⟩ := mem_sdiff.mp hC
  -- a leaf in another group
  obtain ⟨-, A1, A2, h1, h2, dis, c1, c2⟩ :=
    exists_six_leaves B.free B.crit B.max B.five B.cut
  have inside : ∀ A, Tight G J A → ∀ w ∈ F, own w ∈ A →
      ∀ D, dest G J F own rank w = Sum.inl D → D ∈ A := by
    intro A hA
    have key : ∀ n w, F.card - rank w = n → w ∈ F → own w ∈ A →
        ∀ D, dest G J F own rank w = Sum.inl D → D ∈ A := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro w hn wF wA D e
        have wU : w ∈ A.biUnion (exc G J) := mem_biUnion.mpr ⟨_, wA, (T.mem w wF).2⟩
        rw [dest] at e
        split_ifs at e with h h'
        · obtain ⟨zF', zw, we, lt, bd⟩ := h.choose_spec
          exact ih (F.card - rank h.choose) (by lia) _ rfl zF'
            (hA.closed w wU _ (T.mem _ zF').1 we) D e
        · obtain ⟨r, we⟩ := h'.choose_spec
          rw [← Sum.inl_injective (β := V) e]
          exact hA.closed w wU _ (mem_sdiff.mp r).1 we
    exact fun w wF wA D e => key _ w rfl wF wA D e
  obtain ⟨A, hA, cA, CA⟩ : ∃ A, Tight G J A ∧ 3 ≤ (leaves G J A).card ∧ C ∉ A := by
    by_cases h : C ∈ A1
    · exact ⟨A2, h2, c2, fun h' => disjoint_left.mp dis h h'⟩
    · exact ⟨A1, h1, c1, h⟩
  obtain ⟨l, hl⟩ := card_pos.mp (show 0 < (leaves G J A).card by lia)
  obtain ⟨lA, l1⟩ := mem_filter.mp hl
  obtain ⟨x, el⟩ := card_eq_one.mp l1
  have lJ := hA.sub lA
  obtain ⟨xm, xF, ox, e⟩ := T.leaf_owned B stuck lJ el
  subst e
  have other : dest G J F own rank xm ≠ Sum.inl C := fun h =>
    CA (inside A hA xm xF (ox ▸ lA) C h)
  obtain ⟨σ, proper, sp, rest, -, -⟩ := B.leaf_private lJ el
  have owner : ∀ w ∈ F, w ≠ xm → Alone G J σ w := fun w wF ne =>
    T.forced w wF σ proper sp (rest _ (T.mem w wF).1 fun e => ne (T.inj wF xF (e.trans ox.symm)))
  have yx : y ≠ xm := fun e => other (e ▸ dy)
  have zx : z ≠ xm := fun e => other (e ▸ dz)
  have ay := owner y yF yx
  have az := owner z zF zx
  set τ := Function.update σ z (σ y) with hτ
  have fewer := merge_card (T.sub yF) (T.sub zF) yz az
  have more : spare G J σ + 1 ≤ spare G J τ := by
    have : (used G J σ).card ≤ K := (card_le_univ _).trans_eq (Fintype.card_fin K)
    unfold spare
    lia
  have pτ : Proper G J τ := merge_proper proper (T.sub yF) ay nadj
  obtain ⟨D, DJ, nf⟩ := exists_not_fits B.free B.crit B.max B.five pτ
  by_cases Dl : D = l
  · subst Dl
    have size := B.size D DJ (by rw [el, card_singleton])
    exact nf (fits_of_card_le (show (branch G J D).card ≤ spare G J τ by lia))
  by_cases sees : y ∈ exc G J D ∨ z ∈ exc G J D
  · have shape : exc G J D ⊆ F := by
      by_cases h : D ∈ F.image own
      · obtain ⟨w, wF, rfl⟩ := mem_image.mp h
        intro u uE
        by_cases e : u = w
        exacts [e ▸ wF, (T.older w wF u uE e).1]
      · have r : D ∈ roots J F own := mem_sdiff.mpr ⟨DJ, h⟩
        have : D = C := by
          rcases sees with s | s
          · exact Sum.inl_injective (β := V) ((T.dest_root B yF r s).symm.trans dy)
          · exact Sum.inl_injective (β := V) ((T.dest_root B zF r s).symm.trans dz)
        exact this ▸ sub
    have dD : ∀ u ∈ F, u ∈ exc G J D → dest G J F own rank u = Sum.inl C := by
      intro u uF uE
      rcases sees with s | s
      · exact (T.dest_eq B DJ uF yF uE s).trans dy
      · exact (T.dest_eq B DJ uF zF uE s).trans dz
    have m := (T.two_loss B DJ shape y z).inter_exc (sdiff_subset.trans T.sub)
    refine nf (fits_of_match m (fun u hu => T.sub (mem_sdiff.mp (mem_inter.mp hu).1).1)
      (fun u hu s sS e => ?_) (by lia))
    obtain ⟨hu, uE⟩ := mem_inter.mp hu
    obtain ⟨uF, un⟩ := mem_sdiff.mp hu
    rw [mem_insert, mem_singleton, not_or] at un
    have ux : u ≠ xm := fun h => other (h ▸ dD u uF uE)
    have au := owner u uF ux
    rw [hτ, Function.update_of_ne un.2] at e
    by_cases sz : s = z
    · rw [sz, Function.update_self] at e
      exact absurd (au y (T.sub yF) e).symm un.1
    · rw [Function.update_of_ne sz] at e
      exact au s sS e
  · rw [not_or] at sees
    refine nf (fits_of_keep (rest D DJ Dl) ∅ (fun v vD c hc _ usable => ?_) (by simp; lia))
    have ny : σ y ≠ c := fun e => not_usable (T.sub yF) vD sees.1 (e ▸ usable)
    have nz : σ z ≠ c := fun e => not_usable (T.sub zF) vD sees.2 (e ▸ usable)
    refine keep_of_ne {z} (fun s hs => Function.update_of_ne (mt mem_singleton.mpr hs) _ _) hc
      usable fun u hu => ?_
    rw [mem_singleton] at hu
    rw [hu, hτ, Function.update_self]
    exact ⟨nz, ny⟩

/-- Bounds on the protected roots. -/
lemma Forest.shut_bounds (B : Bad G J K d) (T : Forest G J K d F own rank)
    (stuck : ∀ C ∈ J, C ∉ F.image own → ¬Removable G J K d F C) [DecidablePred
      (CliqueGroup G J F own rank)] :
    ((shut G J F own d).filter fun C => ¬CliqueGroup G J F own rank C).card ≤ 1 ∧
      (((shut G J F own d).filter fun C => CliqueGroup G J F own rank C).Nonempty →
        ((shut G J F own d).filter fun C => CliqueGroup G J F own rank C).card <
          (free' G J F).card) ∧ 1 ≤ (free' G J F).card := by
  classical
  refine ⟨?_, fun h => ?_, ?_⟩
  · refine card_le_one.mpr fun a ha b hb => by_contra fun ab => ?_
    have na := (mem_filter.mp ha).2
    have nb := (mem_filter.mp hb).2
    simp only [CliqueGroup, not_forall] at na nb
    obtain ⟨y, yF, z, zF, dy, dz, yz, n⟩ := na
    obtain ⟨y', yF', z', zF', dy', dz', yz', n'⟩ := nb
    refine T.one_nonclique B yF zF yF' zF' yz yz' (dy.trans dz.symm) (dy'.trans dz'.symm)
      (fun h => ab ?_) n n'
    exact Sum.inl_injective (β := V) (dy.symm.trans (h.trans dy'))
  · set Q := (shut G J F own d).filter fun C => CliqueGroup G J F own rank C with hQ
    have qdata : ∀ C ∈ Q, C ∈ roots J F own ∧ Protected G J F d C ∧
        CliqueGroup G J F own rank C := by
      intro C hC
      obtain ⟨h, c⟩ := mem_filter.mp hC
      obtain ⟨r, p⟩ := mem_filter.mp h
      exact ⟨r, p, c⟩
    have := T.strict_hall B stuck Q qdata Q subset_rfl h
    exact this.trans_le (card_filter_le _ _)
  · obtain ⟨l, lJ, -, x, el, -⟩ := B.exists_leaf ∅ ∅ (by simp)
    obtain ⟨σ, proper, sp, rest, -, loose⟩ := B.leaf_private lJ el
    obtain ⟨y, yF, oy, e⟩ := T.leaf_owned B stuck lJ el
    subst e
    have alone := (T.injOn_marked proper sp (x := y) (fun j hj ne => rest j hj (oy ▸ ne)) yF).1
    simp only [Alone, not_forall] at loose
    obtain ⟨s, sS, es, ne⟩ := loose
    refine card_pos.mpr ⟨s, mem_sdiff.mpr ⟨sS, fun sF => ne ?_⟩⟩
    exact (alone s sF ne y (T.sub yF) es.symm).symm

/-- **Two unprotected roots.** -/
theorem Forest.two_open (B : Bad G J K d) (T : Forest G J K d F own rank)
    (stuck : ∀ C ∈ J, C ∉ F.image own → ¬Removable G J K d F C) :
    2 ≤ (open' G J F own d).card := by
  classical
  obtain ⟨E1, Qlt, t1⟩ := T.shut_bounds B stuck
  have QE : ((shut G J F own d).filter fun C => CliqueGroup G J F own rank C).card +
      ((shut G J F own d).filter fun C => ¬CliqueGroup G J F own rank C).card =
        (shut G J F own d).card := card_filter_add_card_filter_not _
  have roots_card := card_roots T
  have free_card : (free' G J F).card + F.card = (conn G J).card :=
    card_sdiff_add_card_eq_card T.sub
  have both : (shut G J F own d).card + (open' G J F own d).card = (roots J F own).card :=
    card_open_shut
  have cut := B.cut
  rcases ((shut G J F own d).filter fun C => CliqueGroup G J F own rank C).eq_empty_or_nonempty
    with h | h
  · rw [h, card_empty] at QE
    lia
  · have := Qlt h
    lia

/-- A branch which is not protected or removed: the unmarked exceptions of a family of branches
are counted at most twice. -/
lemma Bad.incidences (B : Bad G J K d) (A : Finset V) (hA : A ⊆ J) (X : Finset V)
    (hX : X ⊆ conn G J) : ∑ C ∈ A, (X ∩ exc G J C).card ≤ 2 * X.card := by
  have e : ∀ C ∈ A, X ∩ exc G J C = X.filter fun s => s ∈ exc G J C :=
    fun C _ => (filter_mem_eq_inter ..).symm
  rw [sum_congr rfl fun C hC => congrArg card (e C hC)]
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := X)
    (fun C s => s ∈ exc G J C)
  simp only [bipartiteAbove, bipartiteBelow] at this
  rw [this, mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun s hs => B.two_roots (hX hs) _ ((filter_subset _ _).trans hA)
    fun i hi => (mem_filter.mp hi).2

/-- Moving some connectors into the classes of others cannot color the graph. -/
lemma Bad.recolor_false (B : Bad G J K d) {σ : V → Fin K} (M : Finset V) (g : V → V)
    (gS : ∀ t ∈ M, g t ∈ conn G J) (τ : V → Fin K) (hτ : ∀ v, τ v = if v ∈ M then σ (g v) else σ v)
    (proper : Proper G J τ)
    (fit : ∀ C ∈ J, ¬Fits G J σ C ∨ (∃ t ∈ M, g t ∈ exc G J C) → Fits G J τ C) : False := by
  obtain ⟨C, CJ, nf⟩ := exists_not_fits B.free B.crit B.max B.five proper
  by_cases h : ¬Fits G J σ C ∨ ∃ t ∈ M, g t ∈ exc G J C
  · exact nf (fit C CJ h)
  rw [not_or, not_not] at h
  obtain ⟨old, unseen⟩ := h
  have sub : used G J τ ⊆ used G J σ := by
    intro c hc
    obtain ⟨s, sS, rfl⟩ := mem_image.mp hc
    rw [hτ]
    split_ifs with hs
    exacts [mem_image_of_mem _ (gS s hs), mem_image_of_mem _ sS]
  refine nf (fits_of_keep old (used G J σ \ used G J τ) (fun v vC c hc new usable => ?_) ?_)
  · refine ⟨by_contra fun h => new (mem_sdiff.mpr ⟨hc, h⟩), fun s sS e => ?_⟩
    rw [hτ] at e
    split_ifs at e with hs
    · intro _
      exact unseen ⟨s, hs, mem_filter.mpr ⟨gS s hs, v, vC, usable _ (gS s hs) e⟩⟩
    · exact usable s sS e
  · have a := card_sdiff_add_card_eq_card sub
    have : (used G J σ).card ≤ K := (card_le_univ _).trans_eq (Fintype.card_fin K)
    unfold spare
    lia

/-! ## One color without marked connectors -/

lemma Forest.false_of_w_one (B : Bad G J K d) (T : Forest G J K d F own rank)
    (stuck : ∀ C ∈ J, C ∉ F.image own → ¬Removable G J K d F C)
    (m2 : (open' G J F own d).card = 2) (w1 : K + 1 - d - F.card = 1)
    (count : ∀ σ : V → Fin K, Proper G J σ → spare G J σ + 1 = d → ∀ x ∈ F,
      (∀ j ∈ J, j ≠ own x → Fits G J σ j) →
      (used G J σ \ F.image σ).card = K + 1 - d - F.card ∧ F.card + d ≤ K + 1)
    (served : ∀ σ : V → Fin K, Proper G J σ → spare G J σ + 1 = d → ∀ x ∈ F,
      (∀ j ∈ J, j ≠ own x → Fits G J σ j) → ∀ C ∈ open' G J F own d,
      ∃ c ∈ used G J σ \ F.image σ, ∃ v ∈ branch G J C, Usable G J σ c v) : False := by
  classical
  obtain ⟨R1, R2, R12, hO⟩ := card_eq_two.mp m2
  have open_data : ∀ C ∈ open' G J F own d, C ∈ J ∧ 2 ≤ (exc G J C \ F).card := by
    intro C hC
    obtain ⟨r, np⟩ := mem_filter.mp hC
    unfold Protected at np
    rw [not_or, not_le] at np
    exact ⟨(mem_sdiff.mp r).1, np.2⟩
  have R1O : R1 ∈ open' G J F own d := hO ▸ mem_insert_self _ _
  have R2O : R2 ∈ open' G J F own d := hO ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨E1, Qlt, t1⟩ := T.shut_bounds B stuck
  set Q := (shut G J F own d).filter fun C => CliqueGroup G J F own rank C with hQ
  set E := (shut G J F own d).filter fun C => ¬CliqueGroup G J F own rank C with hE
  set Tf := free' G J F with hTf
  have TS : Tf ⊆ conn G J := sdiff_subset
  have QE : Q.card + E.card = (shut G J F own d).card := card_filter_add_card_filter_not _
  have qdata : ∀ C ∈ Q, C ∈ roots J F own ∧ Protected G J F d C ∧
      CliqueGroup G J F own rank C := by
    intro C hC
    obtain ⟨h, c⟩ := mem_filter.mp hC
    obtain ⟨r, p⟩ := mem_filter.mp h
    exact ⟨r, p, c⟩
  have shut_data : ∀ C ∈ shut G J F own d, C ∈ J ∧ C ≠ R1 ∧ C ≠ R2 := by
    intro C hC
    obtain ⟨r, p⟩ := mem_filter.mp hC
    refine ⟨(mem_sdiff.mp r).1, fun e => ?_, fun e => ?_⟩
    · exact (mem_filter.mp R1O).2 (e ▸ p)
    · exact (mem_filter.mp R2O).2 (e ▸ p)
  have shutJ : shut G J F own d ⊆ J := fun C hC => (shut_data C hC).1
  -- the counts
  have roots_card := card_roots T
  have free_card : Tf.card + F.card = (conn G J).card := card_sdiff_add_card_eq_card T.sub
  have both : (shut G J F own d).card + (open' G J F own d).card = (roots J F own).card :=
    card_open_shut
  have cut := B.cut
  have unm : ∀ C, exc G J C \ F = Tf ∩ exc G J C := by
    intro C
    ext s
    simp only [mem_sdiff, mem_inter, hTf]
    exact ⟨fun h => ⟨⟨(mem_filter.mp h.1).1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  have inc : ∀ A ⊆ J, ∑ C ∈ A, (exc G J C \ F).card ≤ 2 * Tf.card := by
    intro A hA
    rw [sum_congr rfl fun C _ => congrArg card (unm C)]
    exact B.incidences A hA Tf TS
  have two_T : 2 ≤ Tf.card := by
    have := inc {R1, R2} (by
      intro a ha
      rcases mem_insert.mp ha with h | h
      exacts [h ▸ (open_data R1 R1O).1, (mem_singleton.mp h) ▸ (open_data R2 R2O).1])
    rw [sum_pair R12] at this
    have := (open_data R1 R1O).2
    have := (open_data R2 R2O).2
    lia
  have Qsmall : Q.card + 1 ≤ Tf.card := by
    rcases Q.eq_empty_or_nonempty with h | h
    · rw [h, card_empty]
      lia
    · exact Qlt h
  have shutT : (shut G J F own d).card = Tf.card := by lia
  have Ecard : E.card = 1 := by lia
  have Qcard : Q.card + 1 = Tf.card := by lia
  -- the nonclique root has an unmarked exception
  obtain ⟨E0, hE0⟩ := card_eq_one.mp Ecard
  have E0E : E0 ∈ E := hE0 ▸ mem_singleton_self _
  obtain ⟨E0s, nc⟩ := mem_filter.mp E0E
  obtain ⟨β, βE, βF⟩ : ∃ β ∈ exc G J E0, β ∉ F := by
    by_contra h
    push Not at h
    exact nc (T.clique_of_sub B stuck (mem_filter.mp E0s).1 h)
  have βT : β ∈ Tf := mem_sdiff.mpr ⟨(mem_filter.mp βE).1, βF⟩
  set Bs := Tf.filter fun s => ¬(s ∈ exc G J R1 ∧ s ∈ exc G J R2) with hBs
  have notboth : ∀ C ∈ shut G J F own d, ∀ s ∈ exc G J C, s ∈ Tf → s ∈ Bs := by
    intro C hC s sE sT
    obtain ⟨CJ, c1, c2⟩ := shut_data C hC
    refine mem_filter.mpr ⟨sT, fun ⟨s1, s2⟩ => ?_⟩
    exact B.not_three CJ (open_data R1 R1O).1 (open_data R2 R2O).1 c1 c2 R12 sE s1 s2
  have βB : β ∈ Bs := notboth E0 E0s β βE βT
  -- in the private coloring of an owner, these lie in the class of its connector
  have inclass : ∀ x ∈ F, ∀ σ : V → Fin K, Proper G J σ → spare G J σ + 1 = d →
      (∀ j ∈ J, j ≠ own x → Fits G J σ j) → ∀ b ∈ Bs, σ b = σ x := by
    intro x xF σ proper sp rest b hb
    obtain ⟨bT, nb⟩ := mem_filter.mp hb
    have bS := TS bT
    have one := (count σ proper sp x xF rest).1
    rw [w1] at one
    obtain ⟨c, hc⟩ := card_eq_one.mp one
    have both_exc : ∀ R ∈ open' G J F own d, σ b = c → b ∈ exc G J R := by
      intro R hR e
      obtain ⟨c', hc', v, vR, u⟩ := served σ proper sp x xF rest R hR
      rw [hc, mem_singleton] at hc'
      exact mem_filter.mpr ⟨bS, v, vR, u b bS (e.trans hc'.symm)⟩
    have marked : σ b ∈ F.image σ := by
      by_contra h
      have : σ b ∈ used G J σ \ F.image σ := mem_sdiff.mpr ⟨mem_image_of_mem _ bS, h⟩
      rw [hc, mem_singleton] at this
      exact nb ⟨both_exc R1 R1O this, both_exc R2 R2O this⟩
    obtain ⟨y, yF, e⟩ := mem_image.mp marked
    by_cases yx : y = x
    · rw [← e, yx]
    have alone := (T.injOn_marked proper sp rest xF).1 y yF yx
    exact absurd (alone b bS e.symm ▸ yF) (mem_sdiff.mp bT).2
  -- a leaf coloring
  obtain ⟨l, lJ, -, x, el, -⟩ := B.exists_leaf ∅ ∅ (by simp)
  obtain ⟨σ, proper, sp, rest, -, -⟩ := B.leaf_private lJ el
  obtain ⟨xm, xF, ox, e⟩ := T.leaf_owned B stuck lJ el
  subst e
  have rest' : ∀ j ∈ J, j ≠ own xm → Fits G J σ j := fun j hj ne => rest j hj (ox ▸ ne)
  have inj := (T.injOn_marked proper sp rest' xF).2
  have Bind : ∀ a ∈ Bs, ∀ b ∈ Bs, ¬G.Adj a b := by
    intro a ha b hb adj
    refine proper a (TS (mem_filter.mp ha).1) b (TS (mem_filter.mp hb).1) adj ?_
    rw [inclass xm xF σ proper sp rest' a ha, inclass xm xF σ proper sp rest' b hb]
  have BF : ∀ b ∈ Bs, ∀ y ∈ F, ¬G.Adj y b := by
    intro b hb y yF adj
    obtain ⟨τ, pτ, sτ, rτ, -⟩ := T.loose y yF
    exact pτ y (T.sub yF) b (TS (mem_filter.mp hb).1) adj
      (inclass y yF τ pτ sτ rτ b hb).symm
  -- the groups are matched to all unmarked connectors but `β`
  have hall : ∃ m : Q → V, Function.Injective m ∧
      ∀ C : Q, m C ∈ (Tf.filter fun t => OmitsGroup G J F own rank C.1 t).erase β := by
    refine (all_card_le_biUnion_card_iff_exists_injective _).mp fun Y => ?_
    rcases Y.eq_empty_or_nonempty with h | h
    · simp [h]
    set A := Y.image Subtype.val with hA
    have Acard : A.card = Y.card := card_image_of_injective _ Subtype.val_injective
    have AQ : A ⊆ Q := by
      intro a ha
      obtain ⟨u, -, rfl⟩ := mem_image.mp ha
      exact u.2
    have strict := T.strict_hall B stuck Q qdata A AQ (h.image _)
    have sub : (Tf.filter fun t => ∃ C ∈ A, OmitsGroup G J F own rank C t).erase β ⊆
        Y.biUnion fun C => (Tf.filter fun t => OmitsGroup G J F own rank C.1 t).erase β := by
      intro t ht
      obtain ⟨tβ, ht⟩ := mem_erase.mp ht
      obtain ⟨tT, C, CA, o⟩ := mem_filter.mp ht
      obtain ⟨u, uY, rfl⟩ := mem_image.mp CA
      exact mem_biUnion.mpr ⟨u, uY, mem_erase.mpr ⟨tβ, mem_filter.mpr ⟨tT, o⟩⟩⟩
    have := card_le_card sub
    have := pred_card_le_card_erase
      (a := β) (s := Tf.filter fun t => ∃ C ∈ A, OmitsGroup G J F own rank C t)
    change A.card < (Tf.filter fun t => ∃ C ∈ A, OmitsGroup G J F own rank C t).card at strict
    lia
  obtain ⟨m, minj, hm⟩ := hall
  have mT : ∀ C : Q, m C ∈ Tf ∧ m C ≠ β := fun C => by
    obtain ⟨ne, h⟩ := mem_erase.mp (hm C)
    exact ⟨(mem_filter.mp h).1, ne⟩
  have pick : ∀ C : Q, ∃ y ∈ F, dest G J F own rank y = Sum.inl C.1 ∧ ¬G.Adj y (m C) :=
    fun C => (mem_filter.mp (mem_erase.mp (hm C)).2).2
  choose y yF yd yn using pick
  have cover : ∀ t ∈ Tf, t ≠ β → ∃ C : Q, m C = t := by
    have eq : univ.image m = Tf.erase β := by
      refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
      · obtain ⟨C, -, rfl⟩ := mem_image.mp ht
        exact mem_erase.mpr ⟨(mT C).2, (mT C).1⟩
      · rw [card_image_of_injective _ minj, card_univ, Fintype.card_coe, card_erase_of_mem βT]
        lia
    intro t tT ne
    have : t ∈ univ.image m := eq.symm ▸ mem_erase.mpr ⟨ne, tT⟩
    obtain ⟨C, -, e⟩ := mem_image.mp this
    exact ⟨C, e⟩
  -- a second destination for `β`
  obtain ⟨C1, y', y'F, y'd, which⟩ : ∃ C1 : Q, ∃ y' ∈ F,
      dest G J F own rank y' = Sum.inl C1.1 ∧
      (exc G J C1.1 ⊆ F ∧ y' ≠ y C1 ∨ y' = y C1 ∧ m C1 ∈ Bs) := by
    by_cases robust : ∃ C ∈ Q, exc G J C ⊆ F
    · obtain ⟨C0, C0Q, sub⟩ := robust
      have q0 := qdata C0 C0Q
      have C0J : C0 ∈ J := (mem_sdiff.mp q0.1).1
      obtain ⟨σ0, p0, nf0, r0⟩ := exists_private (K := K) B.free B.crit B.max B.five C0J
      have sp0 : d ≤ spare G J σ0 := by
        obtain ⟨l', l'J, l'C, x', el', -⟩ := B.exists_leaf {C0} ∅ (by simp)
        have ge := B.le_spare l'J el' (r0 l' l'J (by simpa using l'C))
        by_contra h
        exact T.protected_no_private stuck q0.1 q0.2.1 p0 (by lia) r0 nf0
      -- two of its exceptions share their colors
      have two : ∀ a : V, ∃ z ∈ exc G J C0, z ≠ a ∧ ¬Alone G J σ0 z := by
        intro a
        by_contra h
        push Not at h
        have m2' := (T.two_loss B C0J sub a a).inter_exc (sdiff_subset.trans T.sub)
        refine nf0 (fits_of_match m2'
          (fun u hu => T.sub (mem_sdiff.mp (mem_inter.mp hu).1).1) (fun u hu => ?_) (by lia))
        obtain ⟨hu, uE⟩ := mem_inter.mp hu
        exact h u uE (by simpa using (mem_sdiff.mp hu).2)
      obtain ⟨z, zE, ne, -⟩ := two (y ⟨C0, C0Q⟩)
      exact ⟨⟨C0, C0Q⟩, z, sub zE, T.dest_root B (sub zE) q0.1 zE, Or.inl ⟨sub, ne⟩⟩
    · push Not at robust
      have each : ∀ C ∈ shut G J F own d, 1 ≤ (exc G J C \ F).card := by
        intro C hC
        refine card_pos.mpr (sdiff_nonempty.mpr fun sub => ?_)
        by_cases c : CliqueGroup G J F own rank C
        · exact robust C (mem_filter.mpr ⟨hC, c⟩) sub
        · exact c (T.clique_of_sub B stuck (mem_filter.mp hC).1 sub)
      have four : 4 ≤ Tf.card := by
        have dis : Disjoint (shut G J F own d) {R1, R2} := by
          refine disjoint_left.mpr fun C hC h => ?_
          rcases mem_insert.mp h with h | h
          exacts [(shut_data C hC).2.1 h, (shut_data C hC).2.2 (mem_singleton.mp h)]
        have := inc (shut G J F own d ∪ {R1, R2}) (union_subset shutJ (by
          intro a ha
          rcases mem_insert.mp ha with h | h
          exacts [h ▸ (open_data R1 R1O).1, (mem_singleton.mp h) ▸ (open_data R2 R2O).1]))
        rw [sum_union dis, sum_pair R12] at this
        have low := card_nsmul_le_sum (shut G J F own d) (fun C => (exc G J C \ F).card) 1 each
        rw [smul_eq_mul, mul_one] at low
        have := (open_data R1 R1O).2
        have := (open_data R2 R2O).2
        lia
      have big : 2 ≤ Bs.card := by
        have e : ∀ C ∈ shut G J F own d, exc G J C \ F = Bs ∩ exc G J C := by
          intro C hC
          rw [unm]
          ext s
          simp only [mem_inter]
          exact ⟨fun h => ⟨notboth C hC s h.2 h.1, h.2⟩, fun h => ⟨(mem_filter.mp h.1).1, h.2⟩⟩
        have up := B.incidences _ shutJ Bs (fun s hs => TS (mem_filter.mp hs).1)
        rw [← sum_congr rfl fun C hC => congrArg card (e C hC)] at up
        have low := card_nsmul_le_sum (shut G J F own d) (fun C => (exc G J C \ F).card) 1 each
        rw [smul_eq_mul, mul_one] at low
        lia
      obtain ⟨b1, b1B, ne⟩ := exists_mem_ne (show 1 < Bs.card by lia) β
      obtain ⟨C1, e⟩ := cover b1 (mem_filter.mp b1B).1 ne
      exact ⟨C1, y C1, yF C1, yd C1, Or.inr ⟨rfl, e ▸ b1B⟩⟩
  -- move every unmarked connector
  have gex : ∀ t, ∃ u : V, t ∈ Tf →
      (t = β ∧ u = y') ∨ (t ≠ β ∧ ∃ C : Q, m C = t ∧ u = y C) := by
    intro t
    by_cases tT : t ∈ Tf
    swap
    · exact ⟨t, fun h => absurd h tT⟩
    by_cases tb : t = β
    · exact ⟨y', fun _ => Or.inl ⟨tb, rfl⟩⟩
    · obtain ⟨C, e⟩ := cover t tT tb
      exact ⟨y C, fun _ => Or.inr ⟨tb, C, e, rfl⟩⟩
  choose g hg using gex
  have gF : ∀ t ∈ Tf, g t ∈ F := by
    intro t tT
    rcases hg t tT with ⟨-, h⟩ | ⟨-, C, -, h⟩
    exacts [h ▸ y'F, h ▸ yF C]
  have gn : ∀ t ∈ Tf, ¬G.Adj (g t) t := by
    intro t tT
    rcases hg t tT with ⟨tb, h⟩ | ⟨-, C, e, h⟩
    · rw [h, tb]
      exact BF β βB y' y'F
    · rw [h, ← e]
      exact yn C
  have ydest : ∀ C D : Q, y C = y D → C = D := by
    intro C D e
    exact Subtype.ext (Sum.inl_injective (β := V) ((yd C).symm.trans (e ▸ yd D)))
  have compat : ∀ a ∈ Tf, ∀ b ∈ Tf, a ≠ b → g a = g b → ¬G.Adj a b := by
    have key : ∀ b ∈ Tf, β ≠ b → g β = g b → ¬G.Adj β b := by
      intro b bT ne e
      rcases hg β βT with ⟨-, h1⟩ | ⟨h1, -⟩
      swap
      · exact absurd rfl h1
      rcases hg b bT with ⟨h2, -⟩ | ⟨-, C, mC, h2⟩
      · exact absurd h2.symm ne
      have eq : y' = y C := h1.symm.trans (e.trans h2)
      have : C1 = C := Subtype.ext (Sum.inl_injective (β := V)
        (y'd.symm.trans (eq ▸ yd C)))
      subst this
      rcases which with ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd eq h
      · exact mC ▸ Bind β βB _ h
    intro a aT b bT ne e adj
    by_cases ab : a = β
    · subst ab
      exact key b bT ne e adj
    by_cases bb : b = β
    · subst bb
      exact key a aT ne.symm e.symm adj.symm
    rcases hg a aT with ⟨h, -⟩ | ⟨-, C, mC, h1⟩
    · exact ab h
    rcases hg b bT with ⟨h, -⟩ | ⟨-, D, mD, h2⟩
    · exact bb h
    have := ydest C D (h1.symm.trans (e.trans h2))
    exact ne (mC.symm.trans (this ▸ mD))
  set τ : V → Fin K := fun v => if v ∈ Tf then σ (g v) else σ v with hτ
  have τF : ∀ v ∈ F, τ v = σ v := fun v vF =>
    ite_eq_right fun h => (mem_sdiff.mp h).2 vF
  have τT : ∀ v ∈ Tf, τ v = σ (g v) := fun v vT => ite_eq_left vT
  have split : ∀ v ∈ conn G J, v ∈ F ∨ v ∈ Tf := by
    intro v vS
    by_cases h : v ∈ F
    exacts [Or.inl h, Or.inr (mem_sdiff.mpr ⟨vS, h⟩)]
  have pτ : Proper G J τ := by
    intro a aS b bS adj e
    rcases split a aS with ha | ha <;> rcases split b bS with hb | hb
    · rw [τF a ha, τF b hb] at e
      exact proper a aS b bS adj e
    · rw [τF a ha, τT b hb] at e
      exact gn b hb (inj ha (gF b hb) e ▸ adj)
    · rw [τT a ha, τF b hb] at e
      exact gn a ha (inj hb (gF a ha) e.symm ▸ adj.symm)
    · rw [τT a ha, τT b hb] at e
      exact compat a ha b hb adj.ne (inj (gF a ha) (gF b hb) e) adj
  have spτ : d ≤ spare G J τ := by
    have sub : used G J τ ⊆ F.image σ := by
      intro c hc
      obtain ⟨s, sS, rfl⟩ := mem_image.mp hc
      rcases split s sS with h | h
      · rw [τF s h]
        exact mem_image_of_mem _ h
      · rw [τT s h]
        exact mem_image_of_mem _ (gF s h)
    have := (card_le_card sub).trans card_image_le
    have := (count σ proper sp xm xF rest').2
    unfold spare
    lia
  -- every branch fits
  refine B.recolor_false Tf g (fun t ht => T.sub (gF t ht)) τ (fun v => rfl) pτ fun C CJ h => ?_
  by_cases Cl : C = l
  · subst Cl
    have size := B.size C CJ (by rw [el, card_singleton])
    exact fits_of_card_le (show (branch G J C).card ≤ spare G J τ by lia)
  rcases h with h | ⟨t, tT, tE⟩
  · exact absurd (rest C CJ Cl) h
  -- the group seen by `C`
  obtain ⟨D, dD⟩ : ∃ D : Q, dest G J F own rank (g t) = Sum.inl D.1 := by
    rcases hg t tT with ⟨-, h⟩ | ⟨-, D, -, h⟩
    exacts [⟨C1, h ▸ y'd⟩, ⟨D, h ▸ yd D⟩]
  have qD := qdata D.1 D.2
  have shape : C = D.1 ∨ exc G J C ⊆ F := by
    by_cases h : C ∈ F.image own
    · obtain ⟨w, wF, rfl⟩ := mem_image.mp h
      refine Or.inr fun u uE => ?_
      by_cases e : u = w
      exacts [e ▸ wF, (T.older w wF u uE e).1]
    · have r : C ∈ roots J F own := mem_sdiff.mpr ⟨CJ, h⟩
      exact Or.inl (Sum.inl_injective (β := V)
        ((T.dest_root B (gF t tT) r tE).symm.trans dD))
  have receivers : ∀ u ∈ Tf, g u ∈ exc G J C → g u = y D ∨ g u = y' ∧ D = C1 := by
    intro u uT uE
    have du := (T.dest_eq B CJ (gF u uT) (gF t tT) uE tE).trans dD
    rcases hg u uT with ⟨-, h⟩ | ⟨-, D', -, h⟩
    · refine Or.inr ⟨h, Subtype.ext (Sum.inl_injective (β := V) ?_)⟩
      rw [← du, h, y'd]
    · refine Or.inl (h.trans (congrArg y (Subtype.ext (Sum.inl_injective (β := V) ?_))))
      rw [← du, h, yd D']
  have alone : ∀ z ∈ F, (∀ u ∈ Tf, g u ≠ z) → Alone G J τ z := by
    intro z zF free s sS e
    rw [τF z zF] at e
    rcases split s sS with h | h
    · rw [τF s h] at e
      exact inj h zF e
    · rw [τT s h] at e
      exact absurd (inj (gF s h) zF e) (free s h)
  by_cases two : exc G J D.1 ⊆ F ∧ D = C1
  · have sub : exc G J C ⊆ F := by
      rcases shape with h | h
      exacts [h ▸ two.1, h]
    have m2' := (T.two_loss B CJ sub (y D) y').inter_exc (sdiff_subset.trans T.sub)
    refine fits_of_match m2' (fun u hu => T.sub (mem_sdiff.mp (mem_inter.mp hu).1).1)
      (fun u hu => ?_) (by lia)
    obtain ⟨hu, uE⟩ := mem_inter.mp hu
    obtain ⟨uF, un⟩ := mem_sdiff.mp hu
    rw [mem_insert, mem_singleton, not_or] at un
    refine alone u uF fun w wT e => ?_
    rcases receivers w wT (e ▸ uE) with h | ⟨h, -⟩
    exacts [un.1 (e.symm.trans h), un.2 (e.symm.trans h)]
  · have shape' : C ∈ roots J F own ∧ Protected G J F d C ∨ exc G J C ⊆ F := by
      rcases shape with h | h
      exacts [Or.inl (h ▸ ⟨qD.1, qD.2.1⟩), Or.inr h]
    refine T.fits_one_loss B CJ shape' spτ (y D) fun z zF zE ne => alone z zF fun w wT e => ?_
    rcases receivers w wT (e ▸ zE) with h | ⟨h, DC⟩
    · exact ne (e.symm.trans h)
    refine two ?_
    rcases which with ⟨sub, -⟩ | ⟨e', -⟩
    · exact ⟨DC ▸ sub, DC⟩
    · exact absurd (e.symm.trans (h.trans (e'.trans (congrArg y DC.symm)))) ne

/-! ## Two or more colors without marked connectors -/

/-- Two one-vertex branches with the same exceptions extend the same colorings. -/
lemma fits_twin {σ : V → Fin K} {a b : V} (aJ : a ∈ J) (bJ : b ∈ J)
    (a1 : (branch G J a).card = 1) (b1 : (branch G J b).card = 1) (same : exc G J a = exc G J b)
    (h : Fits G J σ a) : Fits G J σ b := by
  have ea : branch G J a = {a} := by
    obtain ⟨v, hv⟩ := card_eq_one.mp a1
    rw [hv, mem_singleton.mp (hv ▸ self_mem_branch aJ : a ∈ ({v} : Finset V))]
  have eb : branch G J b = {b} := by
    obtain ⟨v, hv⟩ := card_eq_one.mp b1
    rw [hv, mem_singleton.mp (hv ▸ self_mem_branch bJ : b ∈ ({v} : Finset V))]
  obtain ⟨M, sub, f, -, hf, few⟩ := (fits_iff_usable σ a).mp h
  rcases M.eq_empty_or_nonempty with e | ⟨v, vM⟩
  · rw [e, sdiff_empty, a1] at few
    exact fits_of_card_le (show (branch G J b).card ≤ spare G J σ by lia)
  have va : v = a := by simpa [ea] using sub vM
  subst va
  obtain ⟨cu, usable⟩ := hf v vM
  refine (fits_iff_usable σ b).mpr ⟨{b}, by rw [eb], fun _ => f v, by simp, fun z hz => ?_,
    by simp [eb]⟩
  rw [mem_singleton] at hz
  subst hz
  refine ⟨cu, fun s sS e adj => ?_⟩
  have sa : s ∈ exc G J v := mem_filter.mpr ⟨sS, v, sub vM, usable s sS e⟩
  rw [same] at sa
  obtain ⟨-, w, wb, wn⟩ := mem_filter.mp sa
  rw [eb, mem_singleton] at wb
  exact wn (wb ▸ adj)

lemma Forest.false_of_w_two (B : Bad G J K d) (T : Forest G J K d F own rank)
    (stuck : ∀ C ∈ J, C ∉ F.image own → ¬Removable G J K d F C) (hK : K ≤ 9)
    (w2 : 2 ≤ K + 1 - d - F.card)
    (count : ∀ σ : V → Fin K, Proper G J σ → spare G J σ + 1 = d → ∀ x ∈ F,
      (∀ j ∈ J, j ≠ own x → Fits G J σ j) →
      (used G J σ \ F.image σ).card = K + 1 - d - F.card ∧ F.card + d ≤ K + 1)
    (served : ∀ σ : V → Fin K, Proper G J σ → spare G J σ + 1 = d → ∀ x ∈ F,
      (∀ j ∈ J, j ≠ own x → Fits G J σ j) → ∀ C ∈ open' G J F own d,
      ∃ c ∈ used G J σ \ F.image σ, ∃ v ∈ branch G J C, Usable G J σ c v) : False := by
  classical
  have dpos := B.size_pos
  -- the leaf connectors
  set L := leaves G J J with hL
  have leaf : ∀ l, ∃ x, l ∈ L → x ∈ F ∧ own x = l ∧ exc G J l = {x} := by
    intro l
    by_cases h : l ∈ L
    swap
    · exact ⟨l, fun h' => absurd h' h⟩
    obtain ⟨lJ, l1⟩ := mem_filter.mp h
    obtain ⟨x, ex⟩ := card_eq_one.mp l1
    obtain ⟨y, yF, oy, e⟩ := T.leaf_owned B stuck lJ ex
    exact ⟨y, fun _ => ⟨yF, oy, e ▸ ex⟩⟩
  choose lx hlx using leaf
  have LJ : L ⊆ J := filter_subset _ _
  have lxinj : Set.InjOn lx L := fun a ha b hb e =>
    (hlx a ha).2.1.symm.trans (e ▸ (hlx b hb).2.1)
  set F0 := L.image lx with hF0
  have F0F : F0 ⊆ F := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
    exact (hlx l hl).1
  have F0card : F0.card = L.card := card_image_of_injOn lxinj
  have F0S : F0 ⊆ conn G J := F0F.trans T.sub
  have L6 : 6 ≤ L.card := B.six
  have F0le := card_le_card F0F
  obtain ⟨x0, x0F⟩ := card_pos.mp (show 0 < F.card by lia)
  have f7 : F.card ≤ 7 := by
    obtain ⟨σ, proper, sp, rest, -⟩ := T.loose x0 x0F
    have := (count σ proper sp x0 x0F rest).2
    lia
  -- branches which are not leaves
  set N := J \ L with hN
  have NJ : N ⊆ J := sdiff_subset
  have Ncard : N.card + L.card = J.card := card_sdiff_add_card_eq_card LJ
  have two_exc : ∀ C ∈ N, 2 ≤ (exc G J C).card := by
    intro C hC
    obtain ⟨CJ, CL⟩ := mem_sdiff.mp hC
    have pos := card_pos.mpr (B.exc_nonempty' CJ)
    have : (exc G J C).card ≠ 1 := fun h => CL (mem_filter.mpr ⟨CJ, h⟩)
    lia
  have three_exc : ∀ C ∈ N, (F0 ∩ exc G J C).Nonempty → 3 ≤ (exc G J C).card := by
    intro C hC ⟨x, hx⟩
    obtain ⟨xF0, xC⟩ := mem_inter.mp hx
    obtain ⟨l, lL, rfl⟩ := mem_image.mp xF0
    obtain ⟨l', l'L, ne⟩ := exists_mem_ne (show 1 < L.card by lia) l
    obtain ⟨CJ, CL⟩ := mem_sdiff.mp hC
    have := card_exc_ne_two B.free B.crit B.max B.five (LJ lL) (LJ l'L) CJ (hlx l lL).2.2
      (hlx l' l'L).2.2 ne.symm (fun e => CL (e ▸ lL)) xC
    have := two_exc C hC
    lia
  set R := conn G J \ F0 with hR
  have Rcard : R.card + F0.card = (conn G J).card := card_sdiff_add_card_eq_card F0S
  have jdef : ∀ C, exc G J C \ F0 = R ∩ exc G J C := by
    intro C
    ext s
    simp only [mem_sdiff, mem_inter, hR]
    exact ⟨fun h => ⟨⟨(mem_filter.mp h.1).1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  have split : ∀ C, (F0 ∩ exc G J C).card + (exc G J C \ F0).card = (exc G J C).card := by
    intro C
    rw [inter_comm, add_comm]
    exact card_sdiff_add_card_inter _ _
  have sum_j : ∑ C ∈ N, (exc G J C \ F0).card ≤ 2 * R.card := by
    rw [sum_congr rfl fun C _ => congrArg card (jdef C)]
    exact B.incidences N NJ R sdiff_subset
  have sum_i : ∑ C ∈ N, (F0 ∩ exc G J C).card ≤ L.card := by
    have e : ∀ C ∈ N, F0 ∩ exc G J C = F0.filter fun s => s ∈ exc G J C :=
      fun C _ => (filter_mem_eq_inter ..).symm
    rw [sum_congr rfl fun C hC => congrArg card (e C hC)]
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := N) (t := F0)
      (fun C s => s ∈ exc G J C)
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [this, ← F0card, card_eq_sum_ones]
    refine sum_le_sum fun x hx => card_le_one.mpr fun a ha b hb => by_contra fun ab => ?_
    obtain ⟨aN, ax⟩ := mem_filter.mp ha
    obtain ⟨bN, bx⟩ := mem_filter.mp hb
    obtain ⟨l, lL, rfl⟩ := mem_image.mp hx
    have al : a ≠ l := fun e => (mem_sdiff.mp aN).2 (e ▸ lL)
    have bl : b ≠ l := fun e => (mem_sdiff.mp bN).2 (e ▸ lL)
    exact B.not_three (NJ aN) (NJ bN) (LJ lL) ab al bl ax bx
      ((hlx l lL).2.2 ▸ mem_singleton_self _)
  set U0 := N.filter fun C => (exc G J C \ F0).card = 0 with hU0
  set U1 := N.filter fun C => (exc G J C \ F0).card = 1 with hU1
  set W := N.filter fun C => 2 ≤ (exc G J C \ F0).card with hW
  have parts : N = U0 ∪ U1 ∪ W := by
    ext C
    simp only [mem_union, mem_filter, hU0, hU1, hW]
    constructor
    · intro h
      rcases Nat.lt_or_ge (exc G J C \ F0).card 2 with c | c
      · rcases Nat.lt_or_ge (exc G J C \ F0).card 1 with c' | c'
        exacts [Or.inl (Or.inl ⟨h, by lia⟩), Or.inl (Or.inr ⟨h, by lia⟩)]
      · exact Or.inr ⟨h, c⟩
    · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h
  have d01 : Disjoint U0 U1 := disjoint_left.mpr fun C a b => by
    have := (mem_filter.mp a).2
    have := (mem_filter.mp b).2
    lia
  have d2 : Disjoint (U0 ∪ U1) W := disjoint_left.mpr fun C a b => by
    have := (mem_filter.mp b).2
    rcases mem_union.mp a with a | a <;> have := (mem_filter.mp a).2 <;> lia
  have sumN : ∀ f : V → ℕ, ∑ C ∈ N, f C = ∑ C ∈ U0, f C + ∑ C ∈ U1, f C + ∑ C ∈ W, f C := by
    intro f
    rw [← sum_union d01, ← sum_union d2, ← parts]
  have cardN : N.card = U0.card + U1.card + W.card := by
    rw [← card_union_of_disjoint d01, ← card_union_of_disjoint d2, ← parts]
  have i0 : ∀ C ∈ U0, 3 ≤ (F0 ∩ exc G J C).card := by
    intro C hC
    obtain ⟨CN, j⟩ := mem_filter.mp hC
    have := split C
    have := two_exc C CN
    have := three_exc C CN (card_pos.mp (by lia))
    lia
  have i1 : ∀ C ∈ U1, 2 ≤ (F0 ∩ exc G J C).card := by
    intro C hC
    obtain ⟨CN, j⟩ := mem_filter.mp hC
    have := split C
    have := two_exc C CN
    have := three_exc C CN (card_pos.mp (by lia))
    lia
  have low0 := card_nsmul_le_sum U0 (fun C => (F0 ∩ exc G J C).card) 3 i0
  have low1 := card_nsmul_le_sum U1 (fun C => (F0 ∩ exc G J C).card) 2 i1
  have lowW := card_nsmul_le_sum W (fun C => (exc G J C \ F0).card) 2
    fun C hC => (mem_filter.mp hC).2
  have j0 : ∑ C ∈ U0, (exc G J C \ F0).card = 0 :=
    sum_eq_zero fun C hC => (mem_filter.mp hC).2
  have j1 : ∑ C ∈ U1, (exc G J C \ F0).card = U1.card := by
    rw [card_eq_sum_ones]
    exact sum_congr rfl fun C hC => (mem_filter.mp hC).2
  rw [smul_eq_mul] at low0 low1 lowW
  have total_i := sumN fun C => (F0 ∩ exc G J C).card
  have total_j := sumN fun C => (exc G J C \ F0).card
  rw [j0, j1, zero_add] at total_j
  have cut := B.cut
  have uv : U0.card = 2 ∧ U1.card = 0 ∨ U0.card = 1 ∧ U1.card = 2 ∧ L.card = 7 := by lia
  -- no connector beyond the leaf connectors is marked
  have FF : F = F0 := by
    rcases uv with ⟨u2, v0⟩ | ⟨-, -, L7⟩
    swap
    · exact (eq_of_subset_of_card_le F0F (by lia)).symm
    refine (Subset.antisymm F0F fun x xF => by_contra fun xF0 => ?_).symm
    obtain ⟨z, hz, zmin⟩ := exists_min_image (F \ F0) rank ⟨x, mem_sdiff.mpr ⟨xF, xF0⟩⟩
    obtain ⟨zF, zF0⟩ := mem_sdiff.mp hz
    obtain ⟨oJ, zE⟩ := T.mem z zF
    have oL : own z ∉ L := by
      intro h
      rw [(hlx _ h).2.2, mem_singleton] at zE
      exact zF0 (mem_image.mpr ⟨_, h, zE.symm⟩)
    have one : exc G J (own z) \ F0 = {z} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨mem_sdiff.mpr ⟨zE, zF0⟩, fun a ha => ?_⟩
      obtain ⟨aE, aF0⟩ := mem_sdiff.mp ha
      by_contra az
      obtain ⟨aF, lt⟩ := T.older z zF a aE az
      have := zmin a (mem_sdiff.mpr ⟨aF, aF0⟩)
      lia
    have : own z ∈ U1 := mem_filter.mpr ⟨mem_sdiff.mpr ⟨oJ, oL⟩, by rw [one, card_singleton]⟩
    rw [card_eq_zero.mp v0] at this
    exact notMem_empty _ this
  have ownF : F.image own = L := by
    rw [FF, hF0, image_image]
    refine (image_congr fun l hl => ?_).trans image_id
    exact (hlx l hl).2.1
  have rootsN : roots J F own = N := by rw [roots, ownF]
  have W_i : ∑ C ∈ W, (F0 ∩ exc G J C).card + 3 * U0.card + 2 * U1.card ≤ L.card := by lia
  have Wsmall : ∀ C ∈ W, (F0 ∩ exc G J C).card ≤ 1 := by
    intro C hC
    have := single_le_sum (f := fun C => (F0 ∩ exc G J C).card) (fun _ _ => Nat.zero_le _) hC
    lia
  have positive : ∀ C ∈ J, d ≤ (branch G J C).card := by
    intro C CJ
    obtain ⟨σ, -, nf, rest⟩ := exists_private (K := K) B.free B.crit B.max B.five CJ
    obtain ⟨l, lJ, lC, x, el, -⟩ := B.exists_leaf {C} ∅ (by simp)
    have ge := B.le_spare lJ el (rest l lJ (by simpa using lC))
    by_contra h
    exact nf (fits_of_card_le (show (branch G J C).card ≤ spare G J σ by lia))
  have openW : open' G J F own d = W := by
    unfold open'
    rw [rootsN]
    ext C
    rw [mem_filter, hW, mem_filter]
    refine and_congr_right fun CN => ?_
    unfold Protected
    rw [FF, not_or, not_le]
    refine ⟨fun h => h.2, fun h => ⟨fun m => ?_, h⟩⟩
    obtain ⟨M, sub, le, r, inj, hr⟩ := m.inter_exc F0S
    have small : M.card ≤ (F0 ∩ exc G J C).card :=
      card_le_card_of_injOn r (fun z hz => (hr z hz).1) inj
    have CW : C ∈ W := mem_filter.mpr ⟨CN, h⟩
    have := Wsmall C CW
    have := positive C (NJ CN)
    rcases (F0 ∩ exc G J C).eq_empty_or_nonempty with e | ⟨x, hx⟩
    · rw [e, card_empty] at small
      lia
    obtain ⟨xF0, xC⟩ := mem_inter.mp hx
    obtain ⟨l, lL, rfl⟩ := mem_image.mp xF0
    have := B.larger (LJ lL) (hlx l lL).2.2 (NJ CN)
      (fun e => (mem_sdiff.mp CN).2 (e ▸ lL)) xC
    lia
  set t := R.card with ht
  have m_low : t + 2 ≤ W.card + U0.card + U1.card := by lia
  have Wj : ∀ C ∈ W, (exc G J C \ F0).card = 2 := by
    intro C hC
    have eq : ∑ C ∈ W, 2 = ∑ C ∈ W, (exc G J C \ F0).card := by
      refine le_antisymm (sum_le_sum fun C hC => (mem_filter.mp hC).2) ?_
      rw [sum_const, smul_eq_mul]
      lia
    exact ((sum_eq_sum_iff_of_le fun C hC => (mem_filter.mp hC).2).mp eq C hC).symm
  -- the three-leaf star
  obtain ⟨c, cU, c3⟩ : ∃ c ∈ U0, (exc G J c).card = 3 := by
    have e3 : ∀ C ∈ U0, (exc G J C).card = (F0 ∩ exc G J C).card := by
      intro C hC
      have := split C
      have := (mem_filter.mp hC).2
      lia
    have : ∃ c ∈ U0, (F0 ∩ exc G J c).card ≤ 3 := by
      by_contra h
      push Not at h
      have := card_nsmul_le_sum U0 (fun C => (F0 ∩ exc G J C).card) 4 fun C hC => h C hC
      rw [smul_eq_mul] at this
      lia
    obtain ⟨c, hc, le⟩ := this
    refine ⟨c, hc, ?_⟩
    rw [e3 c hc]
    exact le_antisymm le (i0 c hc)
  obtain ⟨cN, cj⟩ := mem_filter.mp cU
  have cJ := NJ cN
  have cF0 : exc G J c ⊆ F0 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp cj)
  have cF : exc G J c ⊆ F := cF0.trans F0F
  have croot : c ∈ roots J F own := rootsN.symm ▸ cN
  have cprot : Protected G J F d c := Or.inr (by
    rw [sdiff_eq_empty_iff_subset.mpr cF]
    simp)
  have cclique := T.clique_of_sub B stuck croot cF
  have csize : (branch G J c).card = d + 1 := by
    obtain ⟨y1, y2, y3, n12, n13, n23, e3⟩ := card_eq_three.mp c3
    refine le_antisymm ?_ ?_
    · obtain ⟨M, sub, le, r, inj, hr⟩ :=
        (T.two_loss B cJ cF y1 y2).inter_exc (sdiff_subset.trans T.sub)
      have small : M.card ≤ ({y3} : Finset V).card := by
        refine card_le_card_of_injOn r (fun z hz => ?_) inj
        obtain ⟨h, hE⟩ := mem_inter.mp (hr z hz).1
        have n := (mem_sdiff.mp h).2
        rw [e3] at hE
        rw [mem_insert, mem_singleton] at n
        simp only [mem_insert, mem_singleton] at hE
        rcases hE with h1 | h1 | h1
        exacts [absurd (Or.inl h1) n, absurd (Or.inr h1) n, mem_singleton.mpr h1]
      rw [card_singleton] at small
      lia
    · have : y1 ∈ exc G J c := e3 ▸ mem_insert_self _ _
      obtain ⟨l, lL, e⟩ := mem_image.mp (cF0 this)
      exact B.larger (LJ lL) (hlx l lL).2.2 cJ (fun h => (mem_sdiff.mp cN).2 (h ▸ lL)) (e ▸ this)
  -- three unmarked connectors next to the star
  obtain ⟨z, zR, zn, zinj⟩ : ∃ z : V → V, (∀ y ∈ exc G J c, z y ∈ R) ∧
      (∀ y ∈ exc G J c, ¬G.Adj y (z y)) ∧ Set.InjOn z (exc G J c) := by
    obtain ⟨σ, proper, nf, rest⟩ := exists_private (K := K) B.free B.crit B.max B.five cJ
    have sp : d ≤ spare G J σ := by
      obtain ⟨l, lJ, lC, x, el, -⟩ := B.exists_leaf {c} ∅ (by simp)
      have ge := B.le_spare lJ el (rest l lJ (by simpa using lC))
      by_contra h
      exact T.protected_no_private stuck croot cprot proper (by lia) rest nf
    have cdest : ∀ y ∈ exc G J c, dest G J F own rank y = Sum.inl c := fun y hy =>
      T.dest_root B (cF hy) croot hy
    have partner : ∀ y, ∃ s, y ∈ exc G J c → s ∈ R ∧ ¬G.Adj y s ∧ σ s = σ y := by
      intro y
      by_cases hy : y ∈ exc G J c
      swap
      · exact ⟨y, fun h => absurd h hy⟩
      have shared : ¬Alone G J σ y := by
        intro al
        obtain ⟨-, v, vc, vn⟩ := mem_filter.mp hy
        refine nf (fits_of_match (X := {y}) (n := 1) ⟨{v}, by simpa, by simp, fun _ => y,
          by simp, fun u hu => ?_⟩ (by simpa using T.sub (cF hy)) (by simpa) (by lia))
        rw [mem_singleton] at hu
        exact ⟨mem_singleton_self _, hu ▸ vn⟩
      simp only [Alone, not_forall] at shared
      obtain ⟨s, sS, e, ne⟩ := shared
      have nadj : ¬G.Adj y s := fun h => proper y (T.sub (cF hy)) s sS h e.symm
      refine ⟨s, fun _ => ⟨mem_sdiff.mpr ⟨sS, fun sF => nadj ?_⟩, nadj, e⟩⟩
      have sF' : s ∈ F := FF.symm ▸ sF
      by_cases h : dest G J F own rank s = Sum.inl c
      · exact cclique y (cF hy) s sF' (cdest y hy) h (Ne.symm ne)
      · exact T.adj_of_dest_ne B (cF hy) sF' (by rw [cdest y hy]; exact Ne.symm h)
    choose z hz using partner
    refine ⟨z, fun y hy => (hz y hy).1, fun y hy => (hz y hy).2.1, fun a ha b hb e => ?_⟩
    have ha' : a ∈ exc G J c := ha
    have hb' : b ∈ exc G J c := hb
    have eq : σ a = σ b := by rw [← (hz a ha').2.2, ← (hz b hb').2.2, e]
    by_contra ab
    exact proper a (T.sub (cF ha')) b (T.sub (cF hb'))
      (cclique a (cF ha') b (cF hb') (cdest a ha') (cdest b hb') ab) eq
  set Z := (exc G J c).image z with hZ
  have Zcard : Z.card = 3 := (card_image_of_injOn zinj).trans c3
  have ZR : Z ⊆ R := by
    intro s hs
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    exact zR y hy
  -- a leaf away from the star
  obtain ⟨l, lL, lc⟩ : ∃ l ∈ L, lx l ∉ exc G J c := by
    by_contra h
    push Not at h
    have : L.card ≤ (exc G J c).card := card_le_card_of_injOn lx (fun a ha => h a ha) lxinj
    lia
  set x := lx l with hx
  obtain ⟨xF, ox, el⟩ := hlx l lL
  have lJ := LJ lL
  obtain ⟨σ, proper, sp, rest, -, -⟩ := B.leaf_private lJ el
  have rest' : ∀ j ∈ J, j ≠ own x → Fits G J σ j := fun j hj ne => rest j hj (ox ▸ ne)
  obtain ⟨alone, inj⟩ := T.injOn_marked proper sp rest' xF
  set Ws := used G J σ \ F.image σ with hWs
  have Wscard : Ws.card = K + 1 - d - F.card := (count σ proper sp x xF rest').1
  set Wu := Ws.filter fun a => ∃ C ∈ W, ∃ v ∈ branch G J C, Usable G J σ a v with hWu
  have serving : ∀ a ∈ Wu, ∃ s ∈ R, s ∉ Z ∧ σ s = a := by
    intro a ha
    obtain ⟨aWs, C, CW, v, vC, usable⟩ := mem_filter.mp ha
    by_contra all
    push Not at all
    have aF : ∀ y ∈ F, σ y ≠ a := fun y yF e =>
      (mem_sdiff.mp aWs).2 (e ▸ mem_image_of_mem _ yF)
    set M := (conn G J).filter fun s => σ s = a with hM
    have MR : ∀ s ∈ M, s ∈ R := by
      intro s hs
      obtain ⟨sS, e⟩ := mem_filter.mp hs
      exact mem_sdiff.mpr ⟨sS, fun h => aF s (F0F h) e⟩
    have M2 : M.card ≤ 2 := by
      refine le_of_le_of_eq (card_le_card fun s hs => ?_) (Wj C CW)
      obtain ⟨sS, e⟩ := mem_filter.mp hs
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨sS, v, vC, usable s sS e⟩, ?_⟩
      exact (mem_sdiff.mp (MR s hs)).2
    have pick : ∀ s, ∃ y, s ∈ M → y ∈ exc G J c ∧ z y = s := by
      intro s
      by_cases hs : s ∈ M
      swap
      · exact ⟨s, fun h => absurd h hs⟩
      have : s ∈ Z := by
        by_contra h
        exact all s (MR s hs) h (mem_filter.mp hs).2
      obtain ⟨y, hy⟩ := mem_image.mp this
      exact ⟨y, fun _ => hy⟩
    choose g hg using pick
    have gF : ∀ s ∈ M, g s ∈ F := fun s hs => cF (hg s hs).1
    have gx : ∀ s ∈ M, g s ≠ x := fun s hs e => lc (e ▸ (hg s hs).1)
    have gn : ∀ s ∈ M, ¬G.Adj (g s) s := by
      intro s hs
      have := zn _ (hg s hs).1
      rwa [(hg s hs).2] at this
    have ginj : ∀ s ∈ M, ∀ u ∈ M, g s = g u → s = u := by
      intro s hs u hu e
      rw [← (hg s hs).2, ← (hg u hu).2, e]
    set τ : V → Fin K := fun u => if u ∈ M then σ (g u) else σ u with hτ
    have τM : ∀ u ∈ M, τ u = σ (g u) := fun u hu => ite_eq_left hu
    have τN : ∀ u, u ∉ M → τ u = σ u := fun u hu => ite_eq_right hu
    have cross : ∀ s ∈ M, ∀ u ∈ conn G J, σ u = σ (g s) → u = g s := fun s hs u uS e =>
      alone _ (gF s hs) (gx s hs) u uS e
    have pτ : Proper G J τ := by
      intro p pS q qS adj e
      by_cases hp : p ∈ M <;> by_cases hq : q ∈ M
      · rw [τM p hp, τM q hq] at e
        exact adj.ne (ginj p hp q hq (inj (gF p hp) (gF q hq) e))
      · rw [τM p hp, τN q hq] at e
        exact gn p hp (cross p hp q qS e.symm ▸ adj.symm)
      · rw [τN p hp, τM q hq] at e
        exact gn q hq (cross q hq p pS e ▸ adj)
      · rw [τN p hp, τN q hq] at e
        exact proper p pS q qS adj e
    have spτ : d ≤ spare G J τ := by
      have sub : used G J τ ⊆ (used G J σ).erase a := by
        intro b hb
        obtain ⟨s, sS, rfl⟩ := mem_image.mp hb
        by_cases hs : s ∈ M
        · rw [τM s hs]
          exact mem_erase.mpr ⟨aF _ (gF s hs), mem_image_of_mem _ (T.sub (gF s hs))⟩
        · rw [τN s hs]
          exact mem_erase.mpr ⟨fun e => hs (mem_filter.mpr ⟨sS, e⟩), mem_image_of_mem _ sS⟩
      have au : a ∈ used G J σ := (mem_sdiff.mp aWs).1
      have := card_le_card sub
      rw [card_erase_of_mem au] at this
      have := card_pos.mpr ⟨a, au⟩
      have : (used G J σ).card ≤ K := (card_le_univ _).trans_eq (Fintype.card_fin K)
      unfold spare at sp ⊢
      lia
    refine B.recolor_false M g (fun s hs => T.sub (gF s hs)) τ (fun u => rfl) pτ fun D DJ h => ?_
    by_cases DL : D ∈ L
    · have := B.size D DJ (mem_filter.mp DL).2
      exact fits_of_card_le (show (branch G J D).card ≤ spare G J τ by lia)
    rcases h with h | ⟨s, hs, sD⟩
    · exact absurd (rest D DJ fun e => DL (e ▸ lL)) h
    have Dc : D = c := by
      by_contra ne
      obtain ⟨l', l'L, e⟩ := mem_image.mp (cF0 (hg s hs).1)
      refine B.not_three DJ cJ (LJ l'L) ne (fun h => DL (h ▸ l'L))
        (fun h => (mem_sdiff.mp cN).2 (h ▸ l'L)) sD (hg s hs).1 ?_
      rw [(hlx l' l'L).2.2, mem_singleton]
      exact e.symm
    subst Dc
    obtain ⟨y1, y2, ys⟩ : ∃ y1 y2, ∀ u ∈ M, g u = y1 ∨ g u = y2 := by
      have : (M.image g).card ≤ 2 := card_image_le.trans M2
      rcases (M.image g).eq_empty_or_nonempty with e | ⟨a1, h1⟩
      · exact ⟨s, s, fun u hu => absurd (e ▸ mem_image_of_mem g hu) (notMem_empty _)⟩
      rcases ((M.image g).erase a1).eq_empty_or_nonempty with e | ⟨a2, h2⟩
      · refine ⟨a1, a1, fun u hu => Or.inl (by_contra fun ne => ?_)⟩
        exact notMem_empty (g u) (e ▸ mem_erase.mpr ⟨ne, mem_image_of_mem g hu⟩)
      refine ⟨a1, a2, fun u hu => by_contra fun ne => ?_⟩
      rw [not_or] at ne
      obtain ⟨n21, h2⟩ := mem_erase.mp h2
      have three : ({a1, a2, g u} : Finset V) ⊆ M.image g := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        exacts [h1, h2, mem_image_of_mem g hu]
      have := card_le_card three
      rw [card_eq_three.mpr ⟨_, _, _, n21.symm, Ne.symm ne.1, Ne.symm ne.2, rfl⟩] at this
      lia
    have m2' := (T.two_loss B cJ cF y1 y2).inter_exc (sdiff_subset.trans T.sub)
    refine fits_of_match m2' (fun u hu => T.sub (mem_sdiff.mp (mem_inter.mp hu).1).1)
      (fun u hu q qS e => ?_) (by lia)
    obtain ⟨hu, uE⟩ := mem_inter.mp hu
    obtain ⟨uF, un⟩ := mem_sdiff.mp hu
    rw [mem_insert, mem_singleton, not_or] at un
    have uM : u ∉ M := fun h => aF u uF (mem_filter.mp h).2
    have ux : u ≠ x := fun h => lc (h ▸ uE)
    rw [τN u uM] at e
    by_cases hq : q ∈ M
    · rw [τM q hq] at e
      have := inj (gF q hq) uF e
      rcases ys q hq with h | h
      exacts [absurd (this.symm.trans h) un.1, absurd (this.symm.trans h) un.2]
    · rw [τN q hq] at e
      exact alone u uF ux q qS e
  -- each class serving an unprotected root has a member away from the star
  have few : Wu.card + 3 ≤ t := by
    have pick : ∀ a, ∃ s, a ∈ Wu → s ∈ R ∧ s ∉ Z ∧ σ s = a := by
      intro a
      by_cases ha : a ∈ Wu
      · obtain ⟨s, h⟩ := serving a ha
        exact ⟨s, fun _ => h⟩
      · obtain ⟨y, -⟩ := card_pos.mp (show 0 < F.card by lia)
        exact ⟨y, fun h => absurd h ha⟩
    choose k hk using pick
    have : Wu.card ≤ (R \ Z).card := by
      refine card_le_card_of_injOn k (fun a ha => ?_) fun a ha b hb e => ?_
      · exact mem_sdiff.mpr ⟨(hk a ha).1, (hk a ha).2.1⟩
      · rw [← (hk a ha).2.2, ← (hk b hb).2.2, e]
    rw [card_sdiff_of_subset ZR, Zcard] at this
    have := card_le_card ZR
    lia
  have supply : W.card ≤ 2 * Wu.card := by
    have cover : W ⊆ Wu.biUnion fun a =>
        W.filter fun C => ∃ v ∈ branch G J C, Usable G J σ a v := by
      intro C hC
      obtain ⟨a, ha, h⟩ := served σ proper sp x xF rest' C (openW.symm ▸ hC)
      exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨ha, C, hC, h⟩, mem_filter.mpr ⟨hC, h⟩⟩
    refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun a ha => Forest.served_le_two B (mem_filter.mp ha).1 _
      (fun C hC => NJ (mem_filter.mp (mem_filter.mp hC).1).1) fun C hC => (mem_filter.mp hC).2
  have Wule : Wu.card ≤ Ws.card := card_filter_le _ _
  have fL : F.card = L.card := by rw [FF, F0card]
  have shape : d = 1 ∧ W.card = 2 * Ws.card ∧ (t = 6 ∧ Ws.card = 3 ∨ t = 5 ∧ Ws.card = 2) ∧
      3 * U0.card + 2 * U1.card = L.card := by
    rcases uv with ⟨u2, v0⟩ | ⟨u1, v2, L7⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> lia
  obtain ⟨d1, Wcard, tw, full⟩ := shape
  have noF : ∀ C ∈ W, ∀ y ∈ F, y ∉ exc G J C := by
    intro C hC y yF yE
    have le := single_le_sum (f := fun C => (F0 ∩ exc G J C).card) (fun _ _ => Nat.zero_le _) hC
    have : 0 < (F0 ∩ exc G J C).card := card_pos.mpr ⟨y, mem_inter.mpr ⟨FF ▸ yF, yE⟩⟩
    lia
  -- every unprotected root is a single vertex
  have sp0 : spare G J σ = 0 := by lia
  have uses : ∀ C ∈ W, (branch G J C).card ≤
      (Ws.filter fun a => ∃ v ∈ branch G J C, Usable G J σ a v).card := by
    intro C hC
    have CN : C ∈ N := (mem_filter.mp hC).1
    have fit : Fits G J σ C :=
      rest C (NJ CN) fun e => (mem_sdiff.mp CN).2 (e ▸ lL)
    obtain ⟨M, sub, f, finj, hf, fewM⟩ := (fits_iff_usable σ C).mp fit
    have Mall : M = branch G J C :=
      Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by lia)))
    rw [← Mall]
    refine card_le_card_of_injOn f (fun v hv => ?_) finj
    have vC : v ∈ branch G J C := sub hv
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(hf v hv).1, fun h => ?_⟩, v, Mall ▸ hv, (hf v hv).2⟩
    obtain ⟨y, yF, e⟩ := mem_image.mp h
    exact noF C hC y yF (mem_filter.mpr ⟨T.sub yF, v, vC, (hf v hv).2 y (T.sub yF) e⟩)
  have single : ∀ C ∈ W, (branch G J C).card = 1 := by
    have pos : ∀ C ∈ W, 1 ≤ (branch G J C).card := fun C hC =>
      card_pos.mpr ⟨C, self_mem_branch (NJ (mem_filter.mp hC).1)⟩
    have total : ∑ C ∈ W, (branch G J C).card ≤ ∑ C ∈ W, 1 := by
      refine (sum_le_sum uses).trans ?_
      have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := W) (t := Ws)
        (fun C a => ∃ v ∈ branch G J C, Usable G J σ a v)
      simp only [bipartiteAbove, bipartiteBelow] at this
      rw [this, ← card_eq_sum_ones, Wcard, mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun a ha => Forest.served_le_two B ha _
        (fun C hC => NJ (mem_filter.mp (mem_filter.mp hC).1).1) fun C hC => (mem_filter.mp hC).2
    intro C hC
    exact ((sum_eq_sum_iff_of_le pos).mp (le_antisymm (sum_le_sum pos) total) C hC).symm
  -- a private coloring for one of them
  obtain ⟨R0, R0W⟩ := card_pos.mp (show 0 < W.card by lia)
  have R0N : R0 ∈ N := (mem_filter.mp R0W).1
  obtain ⟨σ1, p1, nf1, r1⟩ := exists_private (K := K) B.free B.crit B.max B.five (NJ R0N)
  have s1 : spare G J σ1 = 0 := by
    have := single R0 R0W
    by_contra h
    exact nf1 (fits_of_card_le (show (branch G J R0).card ≤ spare G J σ1 by lia))
  have alone1 : ∀ y ∈ F, Alone G J σ1 y := by
    intro y yF
    have oL : own y ∈ L := ownF ▸ mem_image_of_mem _ yF
    exact T.forced y yF σ1 p1 (by lia)
      (r1 _ (T.mem y yF).1 fun e => (mem_sdiff.mp R0N).2 (e ▸ oL))
  have inj1 : Set.InjOn σ1 F := fun a ha b hb e => (alone1 b hb) a (T.sub ha) e
  set W1 := used G J σ1 \ F.image σ1 with hW1
  have W1card : W1.card = Ws.card := by
    have sub : F.image σ1 ⊆ used G J σ1 := image_subset_image T.sub
    have a := card_sdiff_add_card_eq_card sub
    rw [card_image_of_injOn inj1] at a
    have : (used G J σ1).card ≤ K := (card_le_univ _).trans_eq (Fintype.card_fin K)
    unfold spare at s1 sp0
    have := (count σ proper sp x xF rest').2
    lia
  set D : Fin K → Finset V := fun a => (conn G J).filter fun s => σ1 s = a with hD
  have Dsum : ∑ a ∈ W1, (D a).card = t := by
    have dis : (↑W1 : Set (Fin K)).PairwiseDisjoint D := by
      intro a _ b _ ab
      refine disjoint_left.mpr fun s ha hb => ab ?_
      exact (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2
    have eq : W1.biUnion D = R := by
      ext s
      rw [mem_biUnion]
      constructor
      · rintro ⟨a, ha, hs⟩
        obtain ⟨sS, e⟩ := mem_filter.mp hs
        exact mem_sdiff.mpr ⟨sS, fun h =>
          (mem_sdiff.mp ha).2 (e ▸ mem_image_of_mem _ (F0F h))⟩
      · intro hs
        obtain ⟨sS, sF⟩ := mem_sdiff.mp hs
        refine ⟨σ1 s, mem_sdiff.mpr ⟨mem_image_of_mem _ sS, fun h => sF (FF ▸ ?_)⟩,
          mem_filter.mpr ⟨sS, rfl⟩⟩
        obtain ⟨y, yF, e⟩ := mem_image.mp h
        exact alone1 y yF s sS e.symm ▸ yF
    rw [← card_biUnion dis, eq]
  have Dpos : ∀ a ∈ W1, 1 ≤ (D a).card := by
    intro a ha
    obtain ⟨s, sS, e⟩ := mem_image.mp (mem_sdiff.mp ha).1
    exact card_pos.mpr ⟨s, mem_filter.mpr ⟨sS, e⟩⟩
  set nr : Fin K → Finset V := fun a => (W.erase R0).filter fun C => D a ⊆ exc G J C with hnr
  have cover : W.erase R0 ⊆ W1.biUnion nr := by
    intro C hC
    obtain ⟨ne, CW⟩ := mem_erase.mp hC
    have CN : C ∈ N := (mem_filter.mp CW).1
    obtain ⟨M, sub, f, -, hf, fewM⟩ := (fits_iff_usable σ1 C).mp (r1 C (NJ CN) ne)
    have Cv := single C CW
    obtain ⟨v, vM⟩ : M.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro e
      rw [e, sdiff_empty] at fewM
      lia
    refine mem_biUnion.mpr ⟨f v, mem_sdiff.mpr ⟨(hf v vM).1, fun h => ?_⟩,
      mem_filter.mpr ⟨hC, fun s hs => ?_⟩⟩
    · obtain ⟨y, yF, e⟩ := mem_image.mp h
      exact noF C CW y yF
        (mem_filter.mpr ⟨T.sub yF, v, sub vM, (hf v vM).2 y (T.sub yF) e⟩)
    · obtain ⟨sS, e⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨sS, v, sub vM, (hf v vM).2 s sS e⟩
  have bound : ∀ a ∈ W1, (nr a).card ≤ 3 - (D a).card := by
    intro a ha
    have DF : ∀ s ∈ D a, s ∉ F := fun s hs h =>
      (mem_sdiff.mp ha).2 ((mem_filter.mp hs).2 ▸ mem_image_of_mem _ h)
    have inW : ∀ C ∈ nr a, C ∈ W ∧ D a ⊆ exc G J C := fun C hC => by
      obtain ⟨h, sub⟩ := mem_filter.mp hC
      exact ⟨(mem_erase.mp h).2, sub⟩
    have excW : ∀ C ∈ W, (exc G J C).card = 2 := by
      intro C hC
      rw [← Wj C hC]
      congr 1
      exact (sdiff_eq_self_of_disjoint (disjoint_left.mpr fun y yE yF =>
        noF C hC y (F0F yF) yE)).symm
    rcases (nr a).eq_empty_or_nonempty with e | ⟨C, hC⟩
    · simp [e]
    have D2 : (D a).card ≤ 2 := (card_le_card (inW C hC).2).trans_eq (excW C (inW C hC).1)
    obtain ⟨s, hs⟩ := card_pos.mp (Dpos a ha)
    have n2 : (nr a).card ≤ 2 := B.two_roots (mem_filter.mp hs).1 _
      (fun C hC => NJ (mem_filter.mp (inW C hC).1).1) fun C hC => (inW C hC).2 hs
    have := Dpos a ha
    rcases Nat.lt_or_ge (D a).card 2 with h | h
    · lia
    have n1 : (nr a).card ≤ 1 := by
      refine card_le_one.mpr fun P hP Q hQ => by_contra fun ne => ?_
      have eP : D a = exc G J P :=
        eq_of_subset_of_card_le (inW P hP).2 (by rw [excW P (inW P hP).1]; exact h)
      have eQ : D a = exc G J Q :=
        eq_of_subset_of_card_le (inW Q hQ).2 (by rw [excW Q (inW Q hQ).1]; exact h)
      have PJ := NJ (mem_filter.mp (inW P hP).1).1
      have QJ := NJ (mem_filter.mp (inW Q hQ).1).1
      obtain ⟨σ2, -, nf2, r2⟩ := exists_private (K := K) B.free B.crit B.max B.five PJ
      exact nf2 (fits_twin QJ PJ (single Q (inW Q hQ).1) (single P (inW P hP).1)
        (eQ.symm.trans eP) (r2 Q QJ (Ne.symm ne)))
    lia
  have total : W.card - 1 ≤ ∑ a ∈ W1, (3 - (D a).card) := by
    rw [← card_erase_of_mem R0W]
    exact (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum bound))
  rcases tw with ⟨t6, w3⟩ | ⟨t5, w2'⟩
  · obtain ⟨a, b, c', ab, ac, bc, e⟩ := card_eq_three.mp (W1card.trans w3)
    have sum3 : ∀ f : Fin K → ℕ, ∑ i ∈ W1, f i = f a + f b + f c' := by
      intro f
      rw [e, sum_insert (by simp [ab, ac]), sum_pair bc, add_assoc]
    rw [sum3] at Dsum total
    have := Dpos a (e ▸ by simp)
    have := Dpos b (e ▸ by simp)
    have := Dpos c' (e ▸ by simp)
    lia
  · obtain ⟨a, b, ab, e⟩ := card_eq_two.mp (W1card.trans w2')
    have sum2 : ∀ f : Fin K → ℕ, ∑ i ∈ W1, f i = f a + f b := by
      intro f
      rw [e, sum_pair ab]
    rw [sum2] at Dsum total
    have := Dpos a (e ▸ by simp)
    have := Dpos b (e ▸ by simp)
    lia

/-- **The ten-color range.** A cut with at least two more components than vertices cannot exist
when at most nine colors are available. -/
theorem Bad.false_of_le_nine (B : Bad G J K d) (hK : K ≤ 9) : False := by
  classical
  obtain ⟨F, own, rank, T, stuck⟩ := B.exists_forest
  have dpos := B.size_pos
  -- a private coloring of a leaf
  obtain ⟨l, lJ, -, x, el, -⟩ := B.exists_leaf ∅ ∅ (by simp)
  obtain ⟨y, yF, oy, -⟩ := T.leaf_owned B stuck lJ el
  have count : ∀ σ : V → Fin K, Proper G J σ → spare G J σ + 1 = d → ∀ x ∈ F,
      (∀ j ∈ J, j ≠ own x → Fits G J σ j) →
      (used G J σ \ F.image σ).card = K + 1 - d - F.card ∧ F.card + d ≤ K + 1 := by
    intro σ proper sp x xF rest
    have inj := (T.injOn_marked proper sp rest xF).2
    have sub : F.image σ ⊆ used G J σ := image_subset_image T.sub
    have le : (used G J σ).card ≤ K := (card_le_univ _).trans_eq (Fintype.card_fin K)
    have a := card_sdiff_add_card_eq_card sub
    rw [card_image_of_injOn inj] at a
    unfold spare at sp
    lia
  have served : ∀ σ : V → Fin K, Proper G J σ → spare G J σ + 1 = d → ∀ x ∈ F,
      (∀ j ∈ J, j ≠ own x → Fits G J σ j) → ∀ C ∈ open' G J F own d,
      ∃ c ∈ used G J σ \ F.image σ, ∃ v ∈ branch G J C, Usable G J σ c v := by
    intro σ _ sp x xF rest C hC
    obtain ⟨r, np⟩ := mem_filter.mp hC
    obtain ⟨CJ, new⟩ := mem_sdiff.mp r
    unfold Protected at np
    rw [not_or] at np
    exact T.serve B sp np.1 (rest C CJ fun e => new (e ▸ mem_image_of_mem _ xF))
  by_cases w2 : 2 ≤ K + 1 - d - F.card
  · exact T.false_of_w_two B stuck hK w2 count served
  -- otherwise exactly one color has no marked connector
  have two := T.two_open B stuck
  obtain ⟨σ, proper, sp, rest, -⟩ := T.loose y yF
  have supply : (open' G J F own d).card ≤ 2 * (used G J σ \ F.image σ).card := by
    have cover : open' G J F own d ⊆ (used G J σ \ F.image σ).biUnion fun c =>
        (open' G J F own d).filter fun C => ∃ v ∈ branch G J C, Usable G J σ c v := by
      intro C hC
      obtain ⟨c, hc, h⟩ := served σ proper sp y yF rest C hC
      exact mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨hC, h⟩⟩
    refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun c hc => Forest.served_le_two B hc _ (fun C hC => ?_)
      fun C hC => (mem_filter.mp hC).2
    exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hC).1).1).1
  rw [(count σ proper sp y yF rest).1] at supply
  exact T.false_of_w_one B stuck (by lia) (by lia) count served

/-- **Traceability through chromatic number ten.** A vertex-critical graph with no induced
`P₃ + 3P₁` which cannot be colored with `K ≤ 9` colors, and whose independence number is at
least five, has a spanning path. -/
theorem exists_spanning_path_of_le_nine (hF : Free G) (hG : Critical G K) (hK : K ≤ 9)
    {I : Finset V} (hI : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y)
    (hmax : ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) → A.card ≤ I.card)
    (h5 : 5 ≤ I.card) : ∃ l, IsPath G l ∧ ∀ v, v ∈ l := by
  classical
  refine exists_spanning_path hF hG hI hmax h5 ?_
  by_contra h
  have MI : MaxIndep G I := by
    refine ⟨hI, fun v hv => by_contra fun h => ?_⟩
    push Not at h
    have := hmax (insert v I) fun x hx y hy => by
      rcases mem_insert.mp hx with h1 | h1 <;> rcases mem_insert.mp hy with h2 | h2
      · rw [h1, h2]; exact G.irrefl
      · rw [h1]; exact h y h2
      · rw [h2]; exact fun e => h x h1 e.symm
      · exact hI x h1 y h2
    rw [card_insert_of_notMem hv] at this
    lia
  obtain ⟨d, B⟩ := exists_bad (K := K) hF hG MI h5 (by lia)
  exact B.false_of_le_nine hK

end PathPerfectThreeIsolates
