import Conjectures.Asides.Xkcd2529Lift

/-! # Reversibility, height gain and persistence of disjoint zigzags -/

namespace MarbleWalk.Bridges

variable {w : Path} {p q : Interval} {i : ℕ}

theorem Zig.gain (h : Zig w p) (hw : Valid w) :
    (tip (liftZ w p)).2 = (tip w).2 + 2*(span w p:ℤ) := by
  rw [← (h.walk hw).yend,len_lift,h.last h.le le_rfl,hw.yend,h.span_eq]

theorem Zig.arch (h : Zig w p) (hw : Arch w) : Arch (liftZ w p) := by
  have hv := h.walk hw.1
  refine ⟨hv,?_,?_⟩
  · intro x hx e
    obtain ⟨k,hk,rfl⟩ := hv.time hx
    rw [len_lift] at hk
    have hp : 0 < k := Nat.pos_of_ne_zero fun he => e (he ▸ hv.zero)
    exact (hw.low hp hk).trans_le (h.bounds hk).1
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := hv.time hx
    rw [len_lift] at hk
    rw [h.gain hw.1,h.span_eq]
    exact (h.bounds hk).2.trans (add_le_add (hw.high _) le_rfl)

theorem Zig.renew (h : Zig w p) : p.1 ∈ Bridges.renew (liftZ w p) :=
  mem_renew.mpr ⟨by rw [len_lift]; exact h.lt.trans_le h.le,h.head_cut⟩

theorem Zig.undo (h : Zig w p) (hw : Valid w) : liftZ (liftZ w p) p = w := by
  have e (i : ℕ) (hi : i ≤ len w) : lifted (liftZ w p) p i = pos w i := by
    apply Prod.ext
    · change (pos (liftZ w p) i).1 = _
      rw [pos_lift _ hi]; rfl
    · change raised (liftZ w p) p i = y w i
      rw [raised,h.first le_rfl,h.last le_rfl h.le,y_lift _ hi,raised]
      split_ifs <;> omega
  conv => rhs; rw [← trace_eq hw]
  rw [liftZ,len_lift,trace,trace]
  exact congrArg List.ofFn (funext fun i => e _ (Nat.sub_le _ _))

theorem Zig.keep (h : Zig w p) (g : Zig w q) (ne : p ≠ q) : Zig (liftZ w p) q := by
  have hp := h.lt
  have hq := g.lt
  have hq' := g.le
  rcases h.sep g ne with h₁|h₂
  · refine ⟨g.lt,by rw [len_lift]; exact g.le,?_,?_,?_,?_⟩
    · intro k hk
      rw [h.last h₁.le (by omega)]
      exact (h.bounds (by omega : k ≤ len w)).2.trans (add_le_add (g.peak k hk) le_rfl)
    · intro k hk hk'
      rw [h.last (by omega : p.2 ≤ k) (by omega),h.last h₁.le (by omega)]
      exact add_lt_add_left (g.down k hk hk') _
    · intro k hk hk'
      rw [len_lift] at hk'
      rw [h.last (by omega : p.2 ≤ k) hk',h.last (by omega : p.2 ≤ q.2) g.le]
      exact add_le_add (g.valley k hk hk') le_rfl
    · intro k hk hk'
      rw [len_lift] at hk'
      rw [h.last (by omega : p.2 ≤ k) hk',h.last (by omega : p.2 ≤ q.2) g.le]
      exact add_lt_add_left (g.up k hk hk') _
  · refine ⟨g.lt,by rw [len_lift]; exact g.le,?_,?_,?_,?_⟩
    · intro k hk
      rw [h.first (by omega : k ≤ p.1),h.first (by omega : q.1 ≤ p.1)]
      exact g.peak k hk
    · intro k hk hk'
      rw [h.first (by omega : k ≤ p.1),h.first (by omega : q.1 ≤ p.1)]
      exact g.down k hk hk'
    · intro k hk hk'
      rw [len_lift] at hk'
      rw [h.first h₂.le]
      exact (g.valley k hk hk').trans (h.bounds hk').1
    · intro k hk hk'
      rw [len_lift] at hk'
      rw [h.first h₂.le]
      exact (g.up k hk hk').trans_le (h.bounds hk').1

theorem Zig.same_span (h : Zig w p) (g : Zig w q) (ne : p ≠ q) :
    span (liftZ w p) q = span w q := by
  have hq := g.lt
  have hq' := g.le
  unfold span
  rcases h.sep g ne with h₁|h₂
  · rw [h.last h₁.le (by omega),h.last (by omega : p.2 ≤ q.2) g.le]
    omega
  · rw [h.first (by omega : q.1 ≤ p.1),h.first h₂.le]

end MarbleWalk.Bridges
