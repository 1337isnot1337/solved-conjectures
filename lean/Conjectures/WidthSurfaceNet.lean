import Conjectures.WidthSurfaceChain
import Conjectures.WidthSurfaceTorus
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count

/-!
# Boundary walks with bookkeeping

Vertices are pairs `(t, i)`, where `t` is the number of the path that introduced the vertex. Along
the two operations we keep track of the genus, of the number of visits to each vertex, and of a
corner between two paths at each hub.
-/

namespace WidthSurface

open List

/-- Vertices of the boundary walks. -/
abbrev Pt := ℕ × ℕ

/-- The path number `t` of length `n` from `a` to `b`. -/
def pth (a b : Pt) (t n i : ℕ) : Pt := if i = 0 then a else if i < n then (t, i) else b

theorem pth_zero (a b : Pt) (t n : ℕ) : pth a b t n 0 = a := rfl

theorem pth_last (a b : Pt) (t : ℕ) {n : ℕ} (h : 0 < n) : pth a b t n n = b := by
  simp [pth, h.ne']

theorem pth_inner (a b : Pt) (t : ℕ) {n i : ℕ} (h : 0 < i) (h' : i < n) :
    pth a b t n i = (t, i) := by simp [pth, h.ne', h']

/-- The interior vertices of a path. -/
def inn {X : Type*} (f : ℕ → X) (n : ℕ) : List X := (range (n - 1)).map fun i => f (i + 1)

section
variable {X : Type*} {f : ℕ → X} {n : ℕ}

theorem mem_inn {x : X} : x ∈ inn f n ↔ ∃ i, 0 < i ∧ i < n ∧ x = f i := by
  simp only [inn, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i + 1, by omega, by omega, rfl⟩
  · rintro ⟨i, h1, h2, rfl⟩; exact ⟨i - 1, by omega, by congr 1; omega⟩

theorem length_inn : (inn f n).length = n - 1 := by simp [inn]

theorem nodup_inn {W : List (X × X)} (hf : Fresh W f n) : (inn f n).Nodup := by
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj e
  rw [List.mem_range] at hi hj
  have := hf.inj (i := i + 1) (j := j + 1) (by omega) (by omega) (by omega) (by omega) e
  omega

theorem fw_fst (h : 0 < n) : (fw f n).map Prod.fst = f 0 :: inn f n := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [fw, inn, List.range_succ_eq_map, Function.comp_def]

theorem bw_fst (h : 0 < n) : ((bw f n).map Prod.fst).Perm (f n :: inn f n) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [bw, List.map_reverse]
  refine (List.reverse_perm _).trans ?_
  simp only [fw, inn, List.map_map, List.range_succ, List.map_append, Nat.add_sub_cancel]
  exact List.perm_append_singleton _ _

theorem card_new [DecidableEq X] {R O I : List X} (hI : I.Nodup) (hd : ∀ x ∈ I, x ∉ O)
    (h : ∀ x, x ∈ R ↔ x ∈ O ∨ x ∈ I) : R.toFinset.card = O.toFinset.card + I.length := by
  have : R.toFinset = O.toFinset ∪ I.toFinset := by ext x; simp [h]
  rw [this, Finset.card_union_of_disjoint, List.toFinset_card_of_nodup hI]
  rw [Finset.disjoint_left]
  intro x h1 h2
  exact hd x (List.mem_toFinset.1 h2) (List.mem_toFinset.1 h1)

end

/-- Edges between hubs that have been added. -/
def Has (P : List (Pt × Pt)) (x y : Pt) : Prop := (x, y) ∈ P ∨ (y, x) ∈ P

/-- A boundary walk `W` of genus `g` with hubs `H`, base point `z`, edges `P` between hubs and
paths `C`. -/
structure Net (r : ℕ) (H : Pt → Prop) (z : Pt) (P : List (Pt × Pt)) (C : Set ((ℕ → Pt) × ℕ))
    (W : List (Pt × Pt)) (t g v : ℕ) : Prop where
  ring : Ring W
  chains : Chains r H C
  three : ∀ {c}, c ∈ C → 3 ≤ c.2
  six : ∀ {c}, c ∈ C → c.1 0 ≠ z ∨ c.1 c.2 ≠ z → 6 ≤ c.2
  pos : 0 < t
  hubId : ∀ {x}, H x → x.1 = 0
  pathId : ∀ {c}, c ∈ C → ∀ {i}, 0 < i → i < c.2 → (c.1 i).1 < t
  base : H z
  dart : ∀ {x y}, (x, y) ∈ W → Link (Has P) C x y
  done : ∀ {x y}, (x, y) ∈ P → (x, y) ∈ W
  ends : ∀ {x y}, (x, y) ∈ P → H x ∧ H y ∧ x ≠ z ∧ y ≠ z ∧ x ≠ y
  count : W.length + 2 = 2 * (W.map Prod.fst).toFinset.card + 4 * g
  free : ∀ {u}, H u → u ≠ z → ∃ a b, Cyc W (a, u) (u, b) ∧ ¬ H a ∧ ¬ H b
  corner : ∀ {a u b}, Cyc W (a, u) (u, b) → ¬ (H a ∧ H b)
  visit : ∀ x, x ≠ z → Even ((W.map Prod.fst).count x) ∧
    (W.map Prod.fst).count x ≤ 2 + 2 * P.countP fun p => p.1 = x ∨ p.2 = x
  visitBase : (W.map Prod.fst).count z = v

/-- Add a path to a set of paths. -/
theorem Chains.insert {r t n : ℕ} {H : Pt → Prop} {C : Set ((ℕ → Pt) × ℕ)} (hC : Chains r H C)
    (ht : 0 < t) (hH : ∀ {x}, H x → x.1 = 0)
    (hid : ∀ {c}, c ∈ C → ∀ {i}, 0 < i → i < c.2 → (c.1 i).1 < t) {a b : Pt} (ha : H a) (hb : H b)
    (hr : r ≤ n) (hn : 0 < n) : Chains r H (insert (pth a b t n, n) C) where
  ends {c} hc := by
    rcases hc with rfl | hc
    · exact ⟨ha, by simpa only [pth_last a b t hn] using hb⟩
    · exact hC.ends hc
  inner {c} hc i h1 h2 := by
    rcases hc with rfl | hc
    · intro h
      have := hH h
      simp only [pth_inner a b t h1 h2] at this
      omega
    · exact hC.inner hc h1 h2
  uniq {c c'} hc hc' i j h1 h2 h3 h4 e := by
    rcases hc with rfl | hc <;> rcases hc' with rfl | hc'
    · simp only [pth_inner a b t h1 h2, pth_inner a b t h3 h4] at e
      exact ⟨rfl, congrArg Prod.snd e⟩
    · have := hid hc' h3 h4
      simp only [pth_inner a b t h1 h2] at e
      rw [← e] at this
      exact absurd this (lt_irrefl _)
    · have := hid hc h1 h2
      simp only [pth_inner a b t h3 h4] at e
      rw [e] at this
      exact absurd this (lt_irrefl _)
    · exact hC.uniq hc hc' h1 h2 h3 h4 e
  long {c} hc := by
    rcases hc with rfl | hc
    · exact hr
    · exact hC.long hc

theorem Link.mono {X : Type*} {E E' : X → X → Prop} {C C' : Set ((ℕ → X) × ℕ)}
    (h : ∀ {x y}, E x y → E' x y) (h' : C ⊆ C') {x y : X} (hl : Link E C x y) : Link E' C' x y := by
  rcases hl with h1 | ⟨c, hc, h1⟩
  · exact .inl (h h1)
  · exact .inr ⟨c, h' hc, h1⟩

namespace Net

variable {r : ℕ} {H : Pt → Prop} {z : Pt} {P : List (Pt × Pt)} {C : Set ((ℕ → Pt) × ℕ)}
  {W : List (Pt × Pt)} {t g v : ℕ}

theorem id_lt (h : Net r H z P C W t g v) {x y : Pt} (hd : (x, y) ∈ W) : x.1 < t := by
  have hH : ∀ {x}, H x → x.1 < t := fun hx => by rw [h.hubId hx]; exact h.pos
  have hC : ∀ {c}, c ∈ C → ∀ {i}, i ≤ c.2 → (c.1 i).1 < t := by
    intro c hc i hi
    rcases (by omega : i = 0 ∨ i = c.2 ∨ (0 < i ∧ i < c.2)) with rfl | rfl | ⟨h1, h2⟩
    · exact hH (h.chains.ends hc).1
    · exact hH (h.chains.ends hc).2
    · exact h.pathId hc h1 h2
  rcases h.dart hd with (h1 | h1) | ⟨c, hc, i, hi, ⟨e, _⟩ | ⟨e, _⟩⟩
  · exact hH (h.ends h1).1
  · exact hH (h.ends h1).2.1
  · rw [e]; exact hC hc hi.le
  · rw [e]; exact hC hc hi

theorem fresh (h : Net r H z P C W t g v) {a b : Pt} {t' n : ℕ} (ht : t ≤ t') (hn : 2 ≤ n)
    (ha : H a) (hb : H b) : Fresh W (pth a b t' n) n where
  two := hn
  inj {i j} hi hj h1 h2 e := by
    have := h.pos
    rw [pth_inner a b t' h1 h2] at e
    rcases (by omega : j = 0 ∨ j = n ∨ (0 < j ∧ j < n)) with rfl | rfl | ⟨h3, h4⟩
    · rw [pth_zero] at e; have := h.hubId ha; rw [← e] at this; simp only at this; omega
    · rw [pth_last a b t' (by omega)] at e
      have := h.hubId hb; rw [← e] at this; simp only at this; omega
    · rw [pth_inner a b t' h3 h4] at e; exact congrArg Prod.snd e
  new {i b'} h1 h2 hd := by
    rw [pth_inner a b t' h1 h2] at hd
    have := h.id_lt hd
    simp only at this
    omega

theorem loop (h : Net r H z P C W t g v) {t' n : ℕ} (ht : t ≤ t') (hn : 3 ≤ n) :
    Loop W z (pth z z t' n) n where
  toFresh := h.fresh ht (by omega) h.base h.base
  three := hn
  zero := rfl
  last := pth_last z z t' (by omega)

theorem hub_dart (h : Net r H z P C W t g v) {x y : Pt} (hd : (x, y) ∈ W) (hx : H x) (hy : H y) :
    Has P x y := by
  rcases h.dart hd with h1 | ⟨c, hc, i, hi, e⟩
  · exact h1
  · have h3 := h.three hc
    exfalso
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact h.chains.inner hc (i := 1) (by omega) (by omega) (e2 ▸ hy)
      · exact h.chains.inner hc (i := 1) (by omega) (by omega) (e1 ▸ hx)
    · rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact h.chains.inner hc h0 hi (e1 ▸ hx)
      · exact h.chains.inner hc h0 hi (e2 ▸ hy)

theorem rot (h : Net r H z P C W t g v) {W' : List (Pt × Pt)} (e : W ~r W') :
    Net r H z P C W' t g v := by
  have hp : (W.map Prod.fst).Perm (W'.map Prod.fst) := e.perm.map _
  exact { h with
    ring := h.ring.rot e
    dart := fun hd => h.dart (e.mem_iff.2 hd)
    done := fun hd => e.mem_iff.1 (h.done hd)
    count := by rw [← List.toFinset_eq_of_perm _ _ hp, ← e.perm.length_eq]; exact h.count
    free := fun h1 h2 => by
      obtain ⟨a, b, hc, h3⟩ := h.free h1 h2
      exact ⟨a, b, (cyc_rot e _ _).1 hc, h3⟩
    corner := fun hc => h.corner ((cyc_rot e _ _).2 hc)
    visit := fun x hx => by rw [← hp.count_eq]; exact h.visit x hx
    visitBase := by rw [← hp.count_eq]; exact h.visitBase }

/-- Add an edge between two hubs together with a parallel path. -/
theorem ear (h : Net r H z P C W t g v) {u a : Pt} (hu : H u) (ha : H a) (uz : u ≠ z) (az : a ≠ z)
    (ua : u ≠ a) (hP : ¬ Has P u a) {n : ℕ} (hr : r ≤ n) (h6 : 6 ≤ n) :
    ∃ W', Net r H z ((u, a) :: P) (insert (pth u a t n, n) C) W' (t + 1) (g + 1) v ∧
      ∀ {x y}, Cyc W (x, z) (z, y) → Cyc W' (x, z) (z, y) := by
  obtain ⟨x, y, hc, hx, hy⟩ := h.free hu uz
  obtain ⟨s, q, hc', hs, hq⟩ := h.free ha az
  obtain ⟨A, B, hW, h1, h2, h3, h4⟩ := hc.cut₂ hc' fun e => ua (congrArg Prod.fst e)
  have h' := h.rot hW
  have hf := h'.fresh (t' := t) (n := n) le_rfl (by omega) hu ha
  have fn : pth u a t n n = a := pth_last u a t (by omega)
  have ni : ∀ {i}, 0 < i → i < n → ¬ H (pth u a t n i) := by
    intro i i0 i1 hi
    have := h.hubId hi
    rw [pth_inner u a t i0 i1] at this
    have := h.pos
    simp only at *; omega
  have hua : (u, a) ∉ A ++ B := fun hd => hP (h'.hub_dart hd hu ha)
  have hR := h'.ring.ear hf (by rwa [fn]) (by rwa [fn]) (x := x) (y := y) (s := s) (t := q)
    h1 (by rwa [fn]) (by rwa [fn]) h4
  have old := @cyc_old Pt A B x y s q u a h1 h2 h3 h4
  have new := @cyc_ear Pt A B (pth u a t n) n x y s q (by omega) h1 (by rwa [fn]) (by rwa [fn]) h4
  have keep : ∀ {b w c}, w ≠ u → w ≠ a → Cyc W (b, w) (w, c) →
      Cyc (WidthSurface.ear A B (pth u a t n) n) (b, w) (w, c) := by
    intro b w c wu wa hc
    rcases old.1 ((cyc_rot hW _ _).1 hc) with hc | ⟨e, _⟩ | ⟨e, _⟩
    · exact new.2 (.inl hc)
    · exact absurd (congrArg Prod.snd e) wa
    · exact absurd (congrArg Prod.snd e) wu
  have hp : ((WidthSurface.ear A B (pth u a t n) n).map Prod.fst).Perm
      ((A ++ B).map Prod.fst ++ (u :: u :: a :: a ::
        (inn (pth u a t n) n ++ inn (pth u a t n) n))) := by
    have b1 := bw_fst (f := pth u a t n) (n := n) (by omega)
    rw [List.perm_iff_count]
    intro d
    have b2 := b1.count_eq d
    simp only [WidthSurface.ear, List.map_append, List.map_cons, fw_fst (show 0 < n by omega),
      List.count_append, List.count_cons, List.map_nil, List.count_nil, fn, pth_zero] at b2 ⊢
    omega
  have hmu : u ∈ (A ++ B).map Prod.fst :=
    List.mem_map.2 ⟨(u, y), List.mem_append_left _ (List.mem_of_head? h1), rfl⟩
  have hma : a ∈ (A ++ B).map Prod.fst :=
    List.mem_map.2 ⟨(a, q), List.mem_append_right _ (List.mem_of_head? h3), rfl⟩
  have hnew : ∀ w ∈ inn (pth u a t n) n, w ∉ (A ++ B).map Prod.fst := by
    intro w hw hw'
    obtain ⟨i, i0, i1, rfl⟩ := mem_inn.1 hw
    obtain ⟨⟨b, c⟩, hd, e⟩ := List.mem_map.1 hw'
    simp only at e
    subst e
    exact hf.new i0 i1 hd
  have cnt : ∀ w, ((WidthSurface.ear A B (pth u a t n) n).map Prod.fst).count w =
      ((A ++ B).map Prod.fst).count w + 2 * (inn (pth u a t n) n).count w +
        2 * (if u = w then 1 else 0) + 2 * (if a = w then 1 else 0) := by
    intro w
    rw [hp.count_eq]
    simp only [List.count_append, List.count_cons, beq_iff_eq]
    omega
  refine ⟨_, ⟨hR, ?_, ?_, ?_, by omega, h.hubId, ?_, h.base, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun hc => keep uz.symm az.symm hc⟩
  · exact h.chains.insert h.pos h.hubId h.pathId hu ha hr (by omega)
  · rintro c (rfl | hc)
    · change 3 ≤ n; omega
    · exact h.three hc
  · rintro c (rfl | hc) hz
    · exact h6
    · exact h.six hc hz
  · rintro c (rfl | hc) i i0 i1
    · simp only [pth_inner u a t i0 i1]; omega
    · exact (h.pathId hc i0 i1).trans (Nat.lt_succ_self t)
  · intro x y hd
    rcases mem_ear.1 hd with hd | ⟨i, hi, e⟩ | ⟨i, hi, e⟩ | e | e
    · exact (h'.dart hd).mono (fun hh => hh.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))
        (Set.subset_insert _ _)
    · exact .inr ⟨_, Set.mem_insert _ _, i, hi,
        .inl ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
    · exact .inr ⟨_, Set.mem_insert _ _, i, hi,
        .inr ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
    · rw [fn, pth_zero] at e; exact .inl (.inl (e ▸ List.mem_cons_self))
    · rw [fn, pth_zero] at e
      cases e
      exact .inl (.inr List.mem_cons_self)
  · intro x y hd
    rw [mem_ear]
    rcases List.mem_cons.1 hd with e | hd
    · rw [fn, pth_zero]; exact .inr (.inr (.inr (.inl e)))
    · exact .inl (h'.done hd)
  · intro x y hd
    rcases List.mem_cons.1 hd with e | hd
    · cases e; exact ⟨hu, ha, uz, az, ua⟩
    · exact h.ends hd
  · have c1 := card_new (nodup_inn hf) hnew (R := (WidthSurface.ear A B (pth u a t n) n).map
      Prod.fst) (by
        intro w
        rw [hp.mem_iff]
        simp only [List.mem_append, List.mem_cons]
        constructor
        · rintro (hw | rfl | rfl | rfl | rfl | hw | hw)
          · exact .inl hw
          · exact .inl hmu
          · exact .inl hmu
          · exact .inl hma
          · exact .inl hma
          · exact .inr hw
          · exact .inr hw
        · rintro (hw | hw)
          · exact .inl hw
          · exact .inr (.inr (.inr (.inr (.inr (.inl hw))))))
    have c2 := h'.count
    rw [c1, length_ear, length_inn]
    omega
  · intro w hw wz
    by_cases wu : w = u
    · subst wu
      exact ⟨pth w a t n 1, y, new.2 (by simp [pth_zero]), ni (by omega) (by omega), hy⟩
    by_cases wa : w = a
    · subst wa
      exact ⟨pth u w t n (n - 1), q, new.2 (by simp [fn]), ni (by omega) (by omega), hq⟩
    obtain ⟨b, c, hc, hb⟩ := h.free hw wz
    exact ⟨b, c, keep wu wa hc, hb⟩
  · intro b w c hc
    rcases new.1 hc with hc | ⟨i, hi, e, e'⟩ | ⟨i, hi, e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ |
      ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
    · exact h'.corner (old.2 (.inl hc))
    all_goals cases e; cases e'; rintro ⟨e1, e2⟩
    · rcases Nat.eq_zero_or_pos i with rfl | i0
      · exact ni (i := 2) (by omega) (by omega) e2
      · exact ni i0 (by omega) e1
    · rcases Nat.eq_zero_or_pos i with rfl | i0
      · exact ni (i := 2) (by omega) (by omega) e1
      · exact ni i0 (by omega) e2
    · exact hq e2
    · exact hx e1
    · exact ni (by omega) (by omega) e2
    · exact hy e2
    · exact hs e1
    · exact ni (by omega) (by omega) e2
  · intro w wz
    obtain ⟨e1, e2⟩ := h'.visit w wz
    rw [cnt w]
    refine ⟨((e1.add (even_two_mul _)).add (even_two_mul _)).add (even_two_mul _), ?_⟩
    rw [List.countP_cons]
    by_cases hi : w ∈ inn (pth u a t n) n
    · have c0 := List.count_eq_zero_of_not_mem (hnew w hi)
      have c1 := List.count_eq_one_of_mem (nodup_inn hf) hi
      have c2 : u ≠ w := fun e => hnew w hi (e ▸ hmu)
      have c3 : a ≠ w := fun e => hnew w hi (e ▸ hma)
      rw [c0, c1, ite_eq_right c2, ite_eq_right c3]
      omega
    · rw [List.count_eq_zero_of_not_mem hi]
      by_cases c2 : u = w
      · have c3 : a ≠ w := fun e => ua (c2.trans e.symm)
        simp only [c2, c3, ite_true, ite_false, true_or, decide_true]
        omega
      · by_cases c3 : a = w
        · simp only [c2, c3, ite_true, ite_false, or_true, decide_true]
          omega
        · simp only [c2, c3, ite_false]
          omega
  · have hz : z ∉ inn (pth u a t n) n := by
      intro hz
      obtain ⟨i, i0, i1, e⟩ := mem_inn.1 hz
      exact ni i0 i1 (e ▸ h.base)
    rw [cnt z, List.count_eq_zero_of_not_mem hz, ite_eq_right uz, ite_eq_right az, h'.visitBase]
    omega

end Net

end WidthSurface
