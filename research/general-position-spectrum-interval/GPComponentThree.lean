import GPComponentDefs

/-!
# A prescribed arc in every largest general position triple

Give two chosen vertices rank zero and all remaining clique vertices
distinct positive ranks. Consecutive ranks point forward and every
larger jump points backward. The two rank-zero vertices and the vertex
at rank three witness the score.
-/

namespace GPInterval.Rank.Pair
open Finset
open scoped Classical

variable {V : Type*} {U D : Arcs V} {X : Finset V} {p a d : V} {r : V → ℕ}

private theorem double_start [DecidableEq V] (hd : d ∈ X) (ha : a ∈ X) (da : d ≠ a) :
    ∃ r : V → ℕ, r d = 0 ∧ r a = 0 ∧
      (∀ x ∈ X, r x < X.card - 1) ∧
      (∀ j < X.card - 1, ∃ x ∈ X, r x = j) ∧
      ∀ x ∈ X, ∀ y ∈ X, r x = r y → x ≠ y →
        (x = d ∧ y = a) ∨ (x = a ∧ y = d) := by
  let Y := (X.erase d).erase a
  have size : Y.card + 2 = X.card := by
    unfold Y
    have := card_erase_add_one hd
    have := card_erase_add_one (mem_erase.mpr ⟨da.symm, ha⟩ : a ∈ X.erase d)
    omega
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe Y)
  let r (x : V) := if h : x ∈ Y then (e ⟨x,h⟩).val + 1 else 0
  have onY (x : V) (hx : x ∈ Y) : r x = (e ⟨x,hx⟩).val + 1 := dite_eq_left hx
  have rd : r d = 0 := dite_eq_right (by simp [Y])
  have ra : r a = 0 := dite_eq_right (by simp [Y])
  refine ⟨r, rd, ra, ?_, ?_, ?_⟩
  · intro x _
    by_cases h : x ∈ Y
    · rw [onY x h]
      have := (e ⟨x,h⟩).isLt
      omega
    rw [show r x = 0 from dite_eq_right h]
    omega
  · intro j hj
    cases j with
    | zero => exact ⟨d, hd, rd⟩
    | succ j =>
      obtain ⟨⟨x,hx⟩, eq⟩ := e.surjective ⟨j, by omega⟩
      refine ⟨x, mem_of_mem_erase (mem_of_mem_erase hx), ?_⟩
      rw [onY x hx, eq]
  intro x hx y hy eq ne
  by_cases h : x ∈ Y
  · rw [onY x h] at eq
    by_cases k : y ∈ Y
    · rw [onY y k] at eq
      exact (ne (congrArg Subtype.val (e.injective (Fin.ext (Nat.add_right_cancel eq))))).elim
    rw [show r y = 0 from dite_eq_right k] at eq
    omega
  by_cases k : y ∈ Y
  · rw [show r x = 0 from dite_eq_right h, onY y k] at eq
    omega
  have ends (z : V) (hz : z ∈ X) (out : z ∉ Y) : z = d ∨ z = a := by
    by_cases zd : z = d
    · exact .inl zd
    exact .inr (by_contra fun za => out (mem_erase.mpr ⟨za, mem_erase.mpr ⟨zd, hz⟩⟩))
  rcases ends x hx h with rfl | rfl <;> rcases ends y hy k with rfl | rfl <;> simp_all

private theorem advance {m : ℕ} {x y : V} (step : ∀ u v, D u v → r v ≤ r u + 1)
    (w : Walk D m x y) : r y ≤ r x + m := by
  induction m generalizing x with
  | zero => rw [show x = y from w, add_zero]
  | succ m ih =>
    obtain ⟨v, edge, tail⟩ := w
    have := step x v edge
    have := ih tail
    omega

private theorem triple_general [DecidableEq V] {z : V}
    (rank : Ranked (restricted D X) X r (X.card - 1))
    (back : ∀ x ∈ X, ∀ y ∈ X, r y + 2 ≤ r x → D x y)
    (hd : d ∈ X) (ha : a ∈ X) (hz : z ∈ X) (rd : r d = 0) (ra : r a = 0)
    (rz : r z = 3) : General (restricted D X) {d,a,z} := by
  have step (u v : V) (e : restricted D X u v) : r v ≤ r u + 1 :=
    (rank.step u v e.2.2 e).2
  have small (u : V) (hu : u ∈ ({d,a,z} : Finset V)) (uz : u ≠ z) :
      u ∈ X ∧ r u = 0 := by
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨hd, rd⟩
    · exact ⟨ha, ra⟩
    exact (uz rfl).elim
  have bound := rank.lt z hz
  obtain ⟨b, hb, rb⟩ := rank.onto 1 (by omega)
  obtain ⟨c, hc, rc⟩ := rank.onto 2 (by omega)
  have route (u : V) (hu : u ∈ X) (ru : r u = 0) (v : V) (hv : v ∈ X)
      (rv : r v = 0 ∨ r v = 3) : Walk (restricted D X) 3 u v := by
    refine ⟨b, rank.next _ hu _ hb (by omega), c, rank.next _ hb _ hc (by omega), v, ?_, rfl⟩
    rcases rv with h | h
    · exact ⟨back c hc v hv (by omega), hc, hv⟩
    exact rank.next _ hc _ hv (by omega)
  rintro x hx y hy w hw xy yw xw ⟨i, j, left, right, short⟩
  have hi : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; exact xy left)
  have hj : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; exact yw right)
  by_cases xz : x = z
  · subst x
    obtain ⟨hwX, rw⟩ := small w hw xw.symm
    exact short 1 (by omega) ⟨w, ⟨back z hz w hwX (by omega), hz, hwX⟩, rfl⟩
  obtain ⟨hxX, rx⟩ := small x hx xz
  by_cases wz : w = z
  · subst w
    obtain ⟨_, ry⟩ := small y hy yw
    have := advance step right
    exact short 3 (by omega) (route x hxX rx z hz (.inr rz))
  obtain ⟨hwX, rw⟩ := small w hw wz
  have yz : y = z := by
    by_contra yz
    have pair (u : V) (hu : u ∈ ({d,a,z} : Finset V)) (ne : u ≠ z) :
        u ∈ ({d,a} : Finset V) := by simpa [ne] using hu
    exact (not_lt_of_ge card_le_two) (two_lt_card_iff.mpr
      ⟨x, y, w, pair x hx xz, pair y hy yz, pair w hw wz, xy, xw, yw⟩)
  subst y
  have := advance step left
  exact short 3 (by omega) (route x hxX rx w hwX (.inl rw))

private theorem triple_upper [DecidableEq V]
    (rank : Ranked (restricted D X) X r (X.card - 1))
    (ties : ∀ x ∈ X, ∀ y ∈ X, r x = r y → x ≠ y →
      (x = d ∧ y = a) ∨ (x = a ∧ y = d))
    (S : Finset V) (sub : S ⊆ X) (gen : General (restricted D X) S) :
    S.card ≤ 3 ∧ (S.card = 3 → d ∈ S ∧ a ∈ S) := by
  have without (T : Finset V) (st : T ⊆ S) (out : d ∉ T ∨ a ∉ T) : T.card ≤ 2 := by
    have tx := st.trans sub
    refine rank_count _ T r 1 (fun x hx y hy z hz => gen x (st hx) y (st hy) z (st hz)) ?_ ?_
    · intro x hx y hy z hz
      exact ranked_between _ _ _ _ rank (tx hx) (tx hy) (tx hz)
    intro j
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨h, e⟩ := mem_filter.mp hx
    obtain ⟨k, f⟩ := mem_filter.mp hy
    by_contra ne
    rcases ties x (tx h) y (tx k) (e.trans f.symm) ne with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact out.elim (fun o => o h) (fun o => o k)
    exact out.elim (fun o => o k) (fun o => o h)
  by_cases both : d ∈ S ∧ a ∈ S
  · have := without (S.erase d) (erase_subset _ _) (.inl (notMem_erase _ _))
    have := card_erase_add_one both.1
    exact ⟨by omega, fun _ => both⟩
  have out : d ∉ S ∨ a ∉ S := not_and_or.mp both
  have := without S (Subset.refl _) out
  exact ⟨by omega, by omega⟩

/-- On a clique of order at least five, orient a non-neighbour of p
towards a neighbour so every largest general position set contains both. -/
theorem loss_three [Fintype V] [DecidableEq V]
    (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cl : Clique U X) (mix : Mixed U p X) (big : 5 ≤ X.card) :
    ∃ D, Orients U D ∧ scoreOn D X = 3 ∧ Loss U D p X := by
  obtain ⟨⟨a, ha, ap⟩, d, hd, dp⟩ := mix
  have da : d ≠ a := by rintro rfl; exact dp ap
  obtain ⟨r, rd, ra, lt, onto, ties⟩ := double_start hd ha da
  obtain ⟨L, ol⟩ := simple_orientation U sym loopless
  let E : Arcs V := fun x y =>
    if x ∈ X ∧ y ∈ X then r x + 1 = r y ∨ r y + 2 ≤ r x ∨ x = d ∧ y = a
    else L x y
  have inside (x : V) (hx : x ∈ X) (y : V) (hy : y ∈ X) :
      E x y ↔ r x + 1 = r y ∨ r y + 2 ≤ r x ∨ x = d ∧ y = a := by
    simp only [E, ite_eq_left (And.intro hx hy)]
  have oe : Orients U E := by
    intro x y
    by_cases h : x ∈ X ∧ y ∈ X
    · rw [inside x h.1 y h.2, inside y h.2 x h.1]
      refine ⟨fun uv => cl x h.1 y h.2 ?_, ?_, ?_⟩
      · rintro rfl
        rcases uv with e | e | ⟨e,f⟩
        · omega
        · omega
        exact da (e.symm.trans f)
      · grind
      intro edge
      have ne : x ≠ y := by rintro rfl; exact loopless x edge
      by_cases eq : r x = r y
      · exact (ties x h.1 y h.2 eq ne).imp (fun a => .inr (.inr a))
          (fun a => .inr (.inr a.symm))
      omega
    have h' : ¬ (y ∈ X ∧ x ∈ X) := fun h' => h h'.symm
    simpa only [E, ite_eq_right h, ite_eq_right h'] using ol x y
  have rank : Ranked (restricted E X) X r (X.card - 1) := by
    refine ⟨lt, onto, ?_, ?_⟩
    · exact fun x hx y hy step => ⟨(inside x hx y hy).mpr (.inl step), hx, hy⟩
    intro x y hy edge
    refine ⟨edge.2.1, ?_⟩
    rcases (inside x edge.2.1 y hy).mp edge.1 with e | e | ⟨rfl,rfl⟩ <;> omega
  have back (x : V) (hx : x ∈ X) (y : V) (hy : y ∈ X) (h : r y + 2 ≤ r x) :
      E x y := (inside x hx y hy).mpr (.inr (.inl h))
  have score : scoreOn E X = 3 := by
    obtain ⟨S, sub, gen, size⟩ := scoreOn_max E X
    have high := (triple_upper rank ties S sub gen).1
    obtain ⟨z, hz, rz⟩ := onto 3 (by omega)
    have dz : d ≠ z := by rintro rfl; omega
    have az : a ≠ z := by rintro rfl; omega
    have low := scoreOn_bound E X {d,a,z} (by simp [insert_subset_iff, hd, ha, hz])
      (triple_general rank back hd ha hz rd ra rz)
    simp [da, dz, az] at low
    omega
  refine ⟨E, oe, score, ?_⟩
  intro T sub gen size
  obtain ⟨h, k⟩ := (triple_upper rank ties T sub gen).2 (size.trans score)
  exact ⟨d, h, a, k, dp, ap, (inside d hd a ha).mpr (.inr (.inr ⟨rfl,rfl⟩))⟩

end GPInterval.Rank.Pair
