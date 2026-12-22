import Conjectures.WidthSurfaceNet
import Conjectures.WidthSurfaceRing
import Conjectures.WidthSurfaceColor

/-!
# Colors along a boundary walk
-/

namespace WidthSurface

namespace Net

variable {r : ℕ} {H : Pt → Prop} {z : Pt} {P : List (Pt × Pt)} {C : Set ((ℕ → Pt) × ℕ)}
  {U : List (Pt × Pt)} {t g v : ℕ}

theorem has_hub (h : Net r H z P C U t g v) {x y : Pt} (hp : Has P x y) :
    H x ∧ H y ∧ x ≠ z ∧ y ≠ z := by
  rcases hp with hp | hp
  · obtain ⟨a, b, c, d, _⟩ := h.ends hp; exact ⟨a, b, c, d⟩
  · obtain ⟨a, b, c, d, _⟩ := h.ends hp; exact ⟨b, a, d, c⟩

/-- An interior vertex of a path has two neighbors. -/
theorem nbr (h : Net r H z P C U t g v) {b : Pt} {c : (ℕ → Pt) × ℕ} (hc : c ∈ C) {i : ℕ}
    (i0 : 0 < i) (i1 : i < c.2) (hd : (b, c.1 i) ∈ U) : b = c.1 (i + 1) ∨ b = c.1 (i - 1) := by
  rcases h.dart hd with hp | ⟨c', hc', j, hj, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
  · exact absurd (h.has_hub hp).2.1 (h.chains.inner hc i0 i1)
  · have : j + 1 < c'.2 := by
      rcases (by omega : j + 1 = c'.2 ∨ j + 1 < c'.2) with h1 | h1
      · refine absurd ?_ (h.chains.inner hc i0 i1)
        rw [e2, h1]; exact (h.chains.ends hc').2
      · exact h1
    obtain ⟨rfl, rfl⟩ := h.chains.uniq hc hc' i0 i1 (Nat.succ_pos j) this e2
    exact .inr e1
  · have : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | h1
      · refine absurd ?_ (h.chains.inner hc i0 i1)
        rw [e2]; exact (h.chains.ends hc').1
      · exact h1
    obtain ⟨rfl, rfl⟩ := h.chains.uniq hc hc' i0 i1 this hj e2
    exact .inl e1

/-- Colors of the hubs extend to a good coloring of the boundary walk. -/
theorem good (h : Net r H z P C U t g v) {L : ℤ} (hU : (U.length : ℤ) = 6 * L) (hL : 3 ≤ L)
    {k : ℕ} (hk : 5 ≤ k) (ch : Pt → ℕ) (cz : ch z = 0) (ck : ∀ x, ch x < k)
    (cP : ∀ {x y}, (x, y) ∈ P → ch x ≠ ch y)
    (cor : ∀ i, Corner L i → ∃ c ∈ C, ∃ c' ∈ C, c.1 0 = z ∧ c'.1 0 = z ∧
      WidthSurface.dart U L hU hL i = (z, c.1 1) ∧
      WidthSurface.dart U L hU hL (i - 1) = (c'.1 1, z)) :
    ∃ col : Pt → ℕ, (∀ x, H x → col x = ch x) ∧ (h.ring.wall hU hL).Good col k := by
  obtain ⟨col, c1, c2⟩ := h.chains.exists_color ch
  have side : ∀ c ∈ C, 6 ≤ c.2 ∨ (ch (c.1 0) = 0 ∧ ch (c.1 c.2) = 0) := by
    intro c hc
    by_cases a : c.1 0 = z
    · by_cases b : c.1 c.2 = z
      · right; rw [a, b]; exact ⟨cz, cz⟩
      · exact .inl (h.six hc (.inr b))
    · exact .inl (h.six hc (.inl a))
  have lt : ∀ {x y}, (x, y) ∈ U → col x < k := by
    intro x y hd
    rcases h.dart hd with hp | ⟨c, hc, i, hi, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · rw [c1 x (h.has_hub hp).1]; exact ck x
    · rw [c2 c hc i hi.le]; exact tone_lt hk (ck _) (ck _)
    · rw [c2 c hc _ hi]; exact tone_lt hk (ck _) (ck _)
  have step : ∀ {x y}, (x, y) ∈ U → col x ≠ col y ∧ (Has P x y ∨ col x < 2 ∨ col y < 2) := by
    intro x y hd
    rcases h.dart hd with hp | ⟨c, hc, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨?_, .inl hp⟩
      rw [c1 x (h.has_hub hp).1, c1 y (h.has_hub hp).2.1]
      rcases hp with hp | hp
      · exact cP hp
      · exact (cP hp).symm
    · rw [c2 c hc i hi.le, c2 c hc _ hi]
      exact ⟨tone_ne (h.three hc) (side c hc) hi, .inr (tone_two (h.three hc) (side c hc) hi)⟩
    · rw [c2 c hc i hi.le, c2 c hc _ hi]
      exact ⟨(tone_ne (h.three hc) (side c hc) hi).symm,
        .inr (tone_two (h.three hc) (side c hc) hi).symm⟩
  have two : ∀ {a x y}, Cyc U (a, x) (x, y) → Has P x y →
      col a < 2 ∧ ∀ b, Cyc U (b, a) (a, x) → col b < 2 := by
    intro a x y hc hp
    obtain ⟨hx, hy, xz, _⟩ := h.has_hub hp
    have ha : ¬ H a := fun ha => h.corner hc ⟨ha, hy⟩
    rcases h.dart hc.mem.1 with hp' | ⟨c, hc', i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact absurd (h.has_hub hp').1 ha
    · have e : i + 1 = c.2 := by
        by_contra e
        exact h.chains.inner hc' (Nat.succ_pos i) (by omega) hx
      have h6 := h.six hc' (.inr (e ▸ xz))
      obtain ⟨-, -, t1, t2⟩ := tone_end (a := ch (c.1 0)) (b := ch (c.1 c.2)) h6
      refine ⟨?_, fun b hb => ?_⟩
      · rw [c2 c hc' i hi.le, show i = c.2 - 1 by omega]; exact t1
      · rcases h.nbr hc' (by omega) hi hb.mem.1 with rfl | rfl
        · exact absurd rfl (h.ring.norev hb)
        · rw [c2 c hc' _ (by omega), show i - 1 = c.2 - 2 by omega]; exact t2
    · have e : i = 0 := by
        by_contra e
        exact h.chains.inner hc' (by omega) hi hx
      subst e
      have h6 := h.six hc' (.inl xz)
      obtain ⟨t1, t2, -, -⟩ := tone_end (a := ch (c.1 0)) (b := ch (c.1 c.2)) h6
      refine ⟨?_, fun b hb => ?_⟩
      · rw [c2 c hc' _ hi]; exact t1
      · rcases h.nbr hc' (i := 1) (by omega) (by omega) hb.mem.1 with rfl | rfl
        · rw [c2 c hc' _ (by omega)]; exact t2
        · exact absurd rfl (h.ring.norev hb)
  have wd := h.ring.wall_dart hU hL
  have mem : ∀ i, ((h.ring.wall hU hL).w i, (h.ring.wall hU hL).w (i + 1)) ∈ U := fun i => by
    rw [← wd i]; exact dart_mem hU hL i
  have cy : ∀ i, Cyc U ((h.ring.wall hU hL).w (i - 1), (h.ring.wall hU hL).w i)
      ((h.ring.wall hU hL).w i, (h.ring.wall hU hL).w (i + 1)) := by
    intro i
    have := (cyc_iff hU hL).2 ⟨i - 1, rfl, rfl⟩
    rw [wd, wd, sub_add_cancel] at this
    exact this
  refine ⟨col, c1, fun i => lt (mem i), fun i => (step (mem i)).1, fun i h1 h2 => ?_,
    fun i hi => ?_⟩
  · have hp : Has P _ _ := (step (mem i)).2.resolve_right (by omega)
    obtain ⟨t1, t2⟩ := two (cy i) hp
    refine ⟨t1, t2 _ ?_⟩
    have := cy (i - 1)
    rwa [sub_add_cancel, sub_sub, one_add_one_eq_two] at this
  · obtain ⟨c, hc, c', hc', e1, e2, e3, e4⟩ := cor i hi
    rw [wd] at e3 e4
    have w0 : (h.ring.wall hU hL).w i = z := congrArg Prod.fst e3
    have w1 : (h.ring.wall hU hL).w (i + 1) = c.1 1 := congrArg Prod.snd e3
    have w2 : (h.ring.wall hU hL).w (i - 1) = c'.1 1 := congrArg Prod.fst e4
    have l3 := h.three hc
    have l3' := h.three hc'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [w0, c1 z h.base, cz]; omega
    · rw [w2, c2 c' hc' 1 (by omega), e2, cz, tone_one l3']; omega
    · rw [w1, c2 c hc 1 (by omega), e1, cz, tone_one l3]; omega
    · rintro ⟨h1, h2⟩
      have m2 := mem (i + 2)
      rw [add_assoc] at m2
      have hp : Has P _ _ := (step m2).2.resolve_right (by
        change ¬ (col ((h.ring.wall hU hL).w (i + 2)) < 2 ∨
          col ((h.ring.wall hU hL).w (i + 3)) < 2)
        omega)
      have hh := (h.has_hub hp).1
      have m1 := h.ring.symm (mem (i + 1))
      rw [w1, add_assoc] at m1
      rcases h.nbr hc (i := 1) (by omega) (by omega) m1 with e | e
      · exact h.chains.inner hc (i := 2) (by omega) (by omega) (e ▸ hh)
      · exact (h.ring.wall hU hL).norev i (w0.trans (e1.symm.trans e.symm))

end Net

end WidthSurface
