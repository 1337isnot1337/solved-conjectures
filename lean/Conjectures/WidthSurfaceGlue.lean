import Conjectures.WidthSurfaceFill

/-!
# The glued surface is a triangulation
-/

namespace WidthSurface

open Relation

theorem rot_reach {u v : ℤ × ℤ} (hu : Unit6 u) (hv : Unit6 v) : ∃ k : ℕ, rot^[k] u = v := by
  have h1 : ∀ v, Unit6 v → ∃ k : ℕ, rot^[k] (1, 0) = v := by
    rintro v (h | h | h | h | h | h) <;> subst h
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  have h2 : ∃ k : ℕ, rot^[k] u = (1, 0) := by
    rcases hu with h | h | h | h | h | h <;> subst h
    exacts [⟨0, rfl⟩, ⟨5, rfl⟩, ⟨4, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩]
  obtain ⟨k, hk⟩ := h2
  obtain ⟨m, hm⟩ := h1 v hv
  exact ⟨m + k, by rw [Function.iterate_add_apply, hk, hm]⟩

namespace Wall

variable {V : Type*} {L : ℤ} (W : Wall V L)

/-- Faces of the glued surface: images of positively oriented lattice triangles. -/
def Face (a b c : V ⊕ (ℤ × ℤ)) : Prop :=
  ∃ p u, Flag L p u ∧ W.pt p = a ∧ W.pt (p + u) = b ∧ W.pt (p + rot u) = c

theorem Face.rotate {a b c : V ⊕ (ℤ × ℤ)} (h : W.Face a b c) : W.Face b c a := by
  obtain ⟨p, u, hf, ha, hb, hc⟩ := h
  obtain ⟨h1, h2, h3⟩ := hf.next
  exact ⟨p + u, rot (rot u), h1, hb, by rw [h2, hc], by rw [h3, ha]⟩

/-- A directed edge of the surface comes from a single flag. -/
theorem flag_unique {p q u v : ℤ × ℤ} (h : Flag L p u) (h' : Flag L q v)
    (e1 : W.pt p = W.pt q) (e2 : W.pt (p + u) = W.pt (q + v)) : p = q ∧ u = v := by
  have hL := W.three
  have h2 : ∀ {a b : ℤ × ℤ}, Unit6 a → Unit6 b → Hex 2 (a - b) := by
    intro a b ha hb
    have := ha.hex.add hb.neg.hex
    rwa [← sub_eq_add_neg] at this
  -- once the first points agree, so do the steps
  have key : p = q → u = v := by
    rintro rfl
    have := W.pt_near h.2.2.1 h'.2.2.1 (by
      rw [add_sub_add_left_eq_sub]; exact h2 h'.1 h.1) e2
    exact add_left_cancel this
  suffices p = q from ⟨this, key this⟩
  have key' : p + u = q + v → p = q := by
    intro e
    refine W.pt_near h.2.1 h'.2.1 ?_ e1
    have : q - p = u - v := by
      rw [sub_eq_sub_iff_add_eq_add, ← e, add_comm]
    rw [this]; exact h2 h.1 h'.1
  rcases W.cases h.2.1 with ⟨_, a1⟩ | ⟨i, h0, h1, rfl, a1⟩ <;>
    rcases W.cases h'.2.1 with ⟨_, a2⟩ | ⟨j, h2, h3, rfl, a2⟩ <;> rw [a1, a2] at e1
  · exact Sum.inr_injective e1
  · cases e1
  · cases e1
  · rcases W.cases h.2.2.1 with ⟨_, b1⟩ | ⟨i', c0, c1, c2, b1⟩ <;>
      rcases W.cases h'.2.2.1 with ⟨_, b2⟩ | ⟨j', d0, d1, d2, b2⟩ <;> rw [b1, b2] at e2
    · exact key' (Sum.inr_injective e2)
    · cases e2
    · cases e2
    · have n1 : ¬ Hex (L - 1) (per L i + u) := c2 ▸ (per_rim c0 c1).2
      have n2 : ¬ Hex (L - 1) (per L j + v) := d2 ▸ (per_rim d0 d1).2
      have f1 := h.eq_dir (by omega) h0 h1 n1
      have f2 := h'.eq_dir (by omega) h2 h3 n2
      rw [f1, ← per_succ h0 h1, W.pt_per' (by omega) (by omega)] at b1
      rw [f2, ← per_succ h2 h3, W.pt_per' (by omega) (by omega)] at b2
      rw [← b1, ← b2] at e2
      rw [W.inj h0 h1 h2 h3 (Sum.inl_injective e1) (Sum.inl_injective e2)]

/-- Adjacency in the glued surface. -/
def Ad (a b : V ⊕ (ℤ × ℤ)) : Prop := ∃ c, W.Face a b c

theorem Ad.of_edge {p u : ℤ × ℤ} (hu : Unit6 u) (hp : Hex L p) (hq : Hex L (p + u)) :
    W.Ad (W.pt p) (W.pt (p + u)) := by
  have hL := W.three
  rcases flag_or (by omega) hu hp hq with h | ⟨i, h0, h1, e1, e2⟩
  · exact ⟨_, p, u, h, rfl, rfl, rfl⟩
  · rw [e2, e1, W.pt_per h0 h1, W.pt_per' (by omega) (by omega)]
    obtain ⟨j, j1, j2⟩ := W.symm i
    obtain ⟨k, k0, k1, k2⟩ := W.rep j
    have k3 := k2 0
    rw [add_zero, add_zero] at k3
    refine ⟨_, per L k, dir L k, flag_dir k0 k1, ?_, ?_, rfl⟩
    · rw [W.pt_per k0 k1, ← k3, j1]
    · rw [← per_succ k0 k1, W.pt_per' (by omega) (by omega), ← k2 1, j2]

theorem Ad.symm {a b : V ⊕ (ℤ × ℤ)} (h : W.Ad a b) : W.Ad b a := by
  obtain ⟨c, p, u, hf, rfl, rfl, -⟩ := h
  have := Ad.of_edge W hf.1.neg hf.2.2.1 (by rw [add_neg_cancel_right]; exact hf.2.1)
  rwa [add_neg_cancel_right] at this

theorem Ad.ne {a b : V ⊕ (ℤ × ℤ)} (h : W.Ad a b) : a ≠ b := by
  obtain ⟨c, p, u, hf, rfl, rfl, -⟩ := h
  intro e
  have := W.pt_near hf.2.1 hf.2.2.1 (by
    rw [add_sub_cancel_left]; exact hf.1.hex.mono (by omega)) e
  exact hf.1.ne_zero (left_eq_add.1 this)

/-- From a perimeter point, the faces lead from the next perimeter vertex through every other
neighbor to the previous one. -/
theorem corner {i : ℤ} (h0 : 0 ≤ i) (h1 : i < 6 * L) {u : ℤ × ℤ} (hu : Unit6 u)
    (hq : Hex L (per L i + u)) :
    ReflTransGen (W.Face (.inl (W.w i))) (.inl (W.w (i + 1))) (W.pt (per L i + u)) ∧
      ReflTransGen (W.Face (.inl (W.w i))) (W.pt (per L i + u)) (.inl (W.w (i - 1))) := by
  have hL := W.three
  have a0 : W.pt (per L i + dir L i) = .inl (W.w (i + 1)) := by
    rw [← per_succ h0 h1, W.pt_per' (by omega) (by omega)]
  have hF := flag_dir h0 h1
  have s1 : W.Face (.inl (W.w i)) (W.pt (per L i + dir L i)) (W.pt (per L i + rot (dir L i))) :=
    ⟨_, _, hF, W.pt_per h0 h1, rfl, rfl⟩
  have s2 : W.Face (.inl (W.w i)) (W.pt (per L i + rot (dir L i)))
      (W.pt (per L i + rot (rot (dir L i)))) :=
    ⟨_, _, ⟨hF.1.rot, hF.2.1, hF.2.2.2, per_in2 h0 h1⟩, W.pt_per h0 h1, rfl, rfl⟩
  have last : W.pt (per L i + if Corner L i then rot (rot (dir L i)) else -dir L i) =
      .inl (W.w (i - 1)) := by
    rw [← per_pred h0 h1]
    split_ifs with h
    · rw [W.pt_per (by omega) (by omega), h, ← W.period (0 - 1)]
      congr 2; ring
    · rw [W.pt_per (by omega) (by omega)]
  rw [← a0, ← last]
  by_cases hc : Corner L i
  · rw [ite_eq_left hc]
    have hne : u ≠ -dir L i := by
      rintro rfl
      exact (per_in3 h0 h1).1 (by rwa [sub_eq_add_neg]) hc
    rcases per_only h0 h1 hu hq with rfl | rfl | rfl | h
    · exact ⟨.refl, .head s1 (.single s2)⟩
    · exact ⟨.single s1, .single s2⟩
    · exact ⟨.head s1 (.single s2), .refl⟩
    · exact absurd h hne
  · rw [ite_eq_right hc]
    have s3 : W.Face (.inl (W.w i)) (W.pt (per L i + rot (rot (dir L i))))
        (W.pt (per L i + -dir L i)) := by
      refine ⟨_, _, ⟨hF.1.rot.rot, hF.2.1, per_in2 h0 h1, ?_⟩, W.pt_per h0 h1, rfl, ?_⟩
      · rw [rot_three, ← sub_eq_add_neg]; exact (per_in3 h0 h1).2 hc
      · rw [rot_three]
    rcases per_only h0 h1 hu hq with rfl | rfl | rfl | rfl
    · exact ⟨.refl, .head s1 (.head s2 (.single s3))⟩
    · exact ⟨.single s1, .head s2 (.single s3)⟩
    · exact ⟨.head s1 (.single s2), .single s3⟩
    · exact ⟨.head s1 (.head s2 (.single s3)), .refl⟩

/-- The faces around a boundary vertex form a single cycle. -/
theorem link_inl {i j : ℤ} (h : W.w i = W.w j) :
    ReflTransGen (W.Face (.inl (W.w i))) (.inl (W.w (i + 1))) (.inl (W.w (j + 1))) := by
  have := W.link i j h
  generalize W.w (j + 1) = b at this
  induction this with
  | refl => exact .refl
  | tail _ hs ih =>
    refine ih.trans ?_
    obtain ⟨k, k1, rfl, rfl⟩ := hs
    obtain ⟨m, m0, m1, m2⟩ := W.rep k
    have e0 := m2 0
    rw [add_zero, add_zero] at e0
    have hq := (flag_dir m0 m1)
    have := (W.corner m0 m1 hq.1 hq.2.2.1)
    have := this.1.trans this.2
    rwa [← m2, ← e0, k1, sub_eq_add_neg, ← m2, ← sub_eq_add_neg] at this

theorem face_link {x a b : V ⊕ (ℤ × ℤ)} (ha : W.Ad x a) (hb : W.Ad x b) :
    ReflTransGen (W.Face x) a b := by
  have hL := W.three
  obtain ⟨_, p, u, hf, rfl, rfl, -⟩ := ha
  obtain ⟨_, q, v, hg, e, rfl, -⟩ := hb
  rcases W.cases hf.2.1 with ⟨hp, a1⟩ | ⟨i, h0, h1, rfl, a1⟩ <;>
    rcases W.cases hg.2.1 with ⟨hq, a2⟩ | ⟨j, h2, h3, rfl, a2⟩ <;> rw [a1, a2] at e
  · cases Sum.inr_injective e
    obtain ⟨k, rfl⟩ := rot_reach hf.1 hg.1
    have inn : ∀ {e : ℤ × ℤ}, Unit6 e → Hex L (p + e) := by
      intro e he
      have := hp.add he.hex
      rwa [sub_add_cancel] at this
    have : ∀ k : ℕ, Unit6 (rot^[k] u) ∧
        ReflTransGen (W.Face (W.pt p)) (W.pt (p + u)) (W.pt (p + rot^[k] u)) := by
      intro k
      induction k with
      | zero => exact ⟨hf.1, .refl⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨ih.1.rot, ih.2.tail ⟨p, _, ⟨ih.1, hf.2.1, inn ih.1, inn ih.1.rot⟩, rfl, rfl, rfl⟩⟩
    exact (this k).2
  · cases e
  · cases e
  · have e := Sum.inl_injective e
    rw [a1]
    have r1 := (W.corner h0 h1 hf.1 hf.2.2.1).2
    have r2 := (W.corner h2 h3 hg.1 hg.2.2.1).1
    rw [e] at r2
    obtain ⟨m, m1, m2⟩ := W.symm (i - 1)
    rw [sub_add_cancel] at m1
    have r3 := W.link_inl (i := m) (j := j) (by rw [m1, ← e])
    rw [m2, m1] at r3
    exact r1.trans (r3.trans r2)

/-- Vertices of the glued surface. -/
def Vert : Type _ := {x : V ⊕ (ℤ × ℤ) // ∃ p, Hex L p ∧ W.pt p = x}

theorem conn (n : ℕ) : ∀ p, Hex n p → Hex L p →
    ReflTransGen W.Ad (.inr 0) (W.pt p) := by
  have hL := W.three
  induction n with
  | zero =>
    intro p hp _
    have : p = 0 := by
      obtain ⟨x, y⟩ := p
      simp only [Hex, Prod.mk_eq_zero] at *; omega
    rw [this, W.pt_inner (by simp [Hex]; omega)]
  | succ n ih =>
    intro p hp hpL
    by_cases h : Hex n p
    · exact ih p h hpL
    have : ∃ u, Unit6 u ∧ Hex n (p + u) ∧ Hex L (p + u) := by
      obtain ⟨x, y⟩ := p
      simp only [Hex] at hp h hpL
      push_cast at hp
      by_cases c1 : x = n + 1 ∧ -n ≤ y
      · exact ⟨(-1, 0), by simp [Unit6], by simp [Hex]; omega, by simp [Hex]; omega⟩
      by_cases c2 : x + y = n + 1 ∧ 0 < y
      · exact ⟨(0, -1), by simp [Unit6], by simp [Hex]; omega, by simp [Hex]; omega⟩
      by_cases c3 : y = n + 1
      · exact ⟨(1, -1), by simp [Unit6], by simp [Hex]; omega, by simp [Hex]; omega⟩
      by_cases c4 : x = -(n + 1)
      · exact ⟨(1, 0), by simp [Unit6], by simp [Hex]; omega, by simp [Hex]; omega⟩
      by_cases c5 : x + y = -(n + 1)
      · exact ⟨(0, 1), by simp [Unit6], by simp [Hex]; omega, by simp [Hex]; omega⟩
      · exact ⟨(-1, 1), by simp [Unit6], by simp [Hex]; omega, by simp [Hex]; omega⟩
    obtain ⟨u, hu, h1, h2⟩ := this
    have a := Ad.of_edge W hu hpL h2
    exact (ih _ h1 h2).tail a.symm

/-- The triangulation obtained by filling the walk with the hexagon. -/
def surface : Triangulation W.Vert where
  graph :=
    { Adj := fun a b => W.Ad a.1 b.1
      symm := ⟨fun _ _ h => Ad.symm W h⟩
      loopless := ⟨fun _ h => Ad.ne W h rfl⟩ }
  face a b c := W.Face a.1 b.1 c.1
  rotate h := h.rotate
  adj_iff {a b} := by
    refine ⟨?_, fun ⟨c, h⟩ => ⟨c.1, h⟩⟩
    rintro ⟨c, p, u, hf, h1, h2, h3⟩
    exact ⟨⟨c, _, hf.2.2.2, h3⟩, p, u, hf, h1, h2, h3⟩
  unique {a b c d} := by
    rintro ⟨p, u, hf, h1, h2, h3⟩ ⟨q, v, hg, h4, h5, h6⟩
    obtain ⟨rfl, rfl⟩ := W.flag_unique hf hg (h1.trans h4.symm) (h2.trans h5.symm)
    exact Subtype.ext (h3.symm.trans h6)
  link {v a b} ha hb := by
    have h := W.face_link ha hb
    obtain ⟨a, ha'⟩ := a
    obtain ⟨b, hb'⟩ := b
    change ReflTransGen _ a b at h
    clear hb
    induction h with
    | refl => exact .refl
    | @tail c d _ hs ih =>
      have hc : ∃ p, Hex L p ∧ W.pt p = c := by
        obtain ⟨p, u, hf, -, e, -⟩ := hs
        exact ⟨_, hf.2.2.1, e⟩
      exact (ih hc).tail hs
  connected := by
    have hL := W.three
    have h0 : ∃ p, Hex L p ∧ W.pt p = .inr 0 :=
      ⟨0, by simp [Hex]; omega, W.pt_inner (by simp [Hex]; omega)⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨_, h0⟩, ?_⟩
    rintro ⟨x, p, hp, rfl⟩
    have h := W.conn L.toNat p (by rwa [Int.toNat_of_nonneg (by omega)]) hp
    have gen : ∀ y (hy : ∃ p, Hex L p ∧ W.pt p = y), ReflTransGen W.Ad (.inr 0) y →
        SimpleGraph.Reachable (V := W.Vert)
          { Adj := fun a b => W.Ad a.1 b.1
            symm := ⟨fun _ _ h => Ad.symm W h⟩
            loopless := ⟨fun _ h => Ad.ne W h rfl⟩ } ⟨_, h0⟩ ⟨y, hy⟩ := by
      intro y hy hr
      induction hr with
      | refl => exact SimpleGraph.Reachable.refl _
      | @tail c d _ hs ih =>
        have hc : ∃ p, Hex L p ∧ W.pt p = c := by
          obtain ⟨_, p, u, hf, e, -⟩ := hs
          exact ⟨_, hf.2.1, e⟩
        refine (ih hc).trans (SimpleGraph.Adj.reachable ?_)
        exact hs
    exact gen _ _ h

end Wall
end WidthSurface
