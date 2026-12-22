import Conjectures.Asides.Xkcd2529Trace

/-! # Unfolding a single zigzag -/

namespace MarbleWalk.Bridges

def raised (w : Path) (p : Interval) (i : ℕ) :=
  if i ≤ p.1 then y w i else if i ≤ p.2 then 2*y w p.1 - y w i
  else y w i + 2*(y w p.1 - y w p.2)

def lifted (w : Path) (p : Interval) (i : ℕ) : Point := ((pos w i).1,raised w p i)
def liftZ (w : Path) (p : Interval) := trace (len w) (lifted w p)

variable {w : Path} {p : Interval} {i j : ℕ}

@[simp] theorem len_lift (w : Path) (p : Interval) : len (liftZ w p) = len w := len_trace _ _

theorem pos_lift (p : Interval) (hi : i ≤ len w) : pos (liftZ w p) i = lifted w p i :=
  pos_trace _ hi

theorem y_lift (p : Interval) (hi : i ≤ len w) : y (liftZ w p) i = raised w p i := by
  rw [y,pos_lift p hi]; rfl

theorem Zig.first (h : Zig w p) (hi : i ≤ p.1) : y (liftZ w p) i = y w i := by
  rw [y_lift p (hi.trans (h.lt.le.trans h.le)),raised,ite_eq_left hi]

theorem Zig.last (h : Zig w p) (hi : p.2 ≤ i) (hi' : i ≤ len w) :
    y (liftZ w p) i = y w i + 2*(y w p.1 - y w p.2) := by
  have := h.lt
  rw [y_lift p hi',raised]
  split_ifs <;> try omega
  rw [show i = p.2 by omega]
  ring

theorem Zig.bounds (h : Zig w p) (hi : i ≤ len w) :
    y w i ≤ y (liftZ w p) i ∧ y (liftZ w p) i ≤ y w i + 2*(y w p.1 - y w p.2) := by
  have := h.down _ h.lt le_rfl
  rw [y_lift p hi,raised]
  split
  · omega
  split
  · rename_i hl hu
    have h₁ := h.down _ (by omega : p.1 < i) hu
    have h₂ := h.valley i (by omega) hi
    omega
  · omega

theorem Zig.head_cut (h : Zig w p) : Cut (liftZ w p) p.1 := by
  have he := h.lt.trans_le h.le
  refine ⟨by rw [len_lift]; omega,?_,?_⟩
  · intro k hk
    rw [h.first hk,h.first le_rfl]
    exact h.peak k hk
  · intro k hk hk'
    rw [len_lift] at hk'
    rw [h.first le_rfl,y_lift _ hk',raised,ite_eq_right hk.not_ge]
    split
    · rename_i hn
      have := h.down k hk hn
      omega
    · rename_i hn
      have := h.up k (by omega) hk'
      have := h.down _ h.lt le_rfl
      omega

theorem Zig.tail_cut (h : Zig w p) : Cut (liftZ w p) p.2 := by
  have := h.down _ h.lt le_rfl
  refine ⟨by rw [len_lift]; exact h.le,?_,?_⟩
  · intro k hk
    rw [h.last le_rfl h.le,y_lift _ (hk.trans h.le),raised,ite_eq_left hk]
    split
    · rename_i hh
      have := h.peak k hh
      omega
    · have := h.valley k (by omega) (hk.trans h.le)
      omega
  · intro k hk hk'
    rw [len_lift] at hk'
    rw [h.last le_rfl h.le,h.last hk.le hk']
    exact add_lt_add_left (h.up k hk hk') _

theorem Zig.walk (h : Zig w p) (hw : Valid w) : Valid (liftZ w p) := by
  have hp := h.lt
  refine trace_valid ?_ ?_ ?_
  · simp [lifted,raised,y,hw.zero,origin]
  · intro k hk
    have e := hw.adj hk
    have hy : raised w p (k+1) - raised w p k = y w (k+1) - y w k ∨
        raised w p (k+1) - raised w p k = -(y w (k+1) - y w k) := by
      unfold raised
      split_ifs <;> try omega
      all_goals
        first
        | rw [show p.1 = k by omega]; omega
        | rw [show p.2 = k by omega]; omega
    simp only [Adj,lifted] at e ⊢
    rcases hy with hy|hy
    · rw [hy]; exact e
    · rw [hy,Int.natAbs_neg]; exact e
  · intro i j hij hj he
    have hi := hij.le.trans hj
    have eq : y (liftZ w p) i = y (liftZ w p) j := by
      rw [y,y,pos_lift p hi,pos_lift p hj,he]
    have same (k : ℕ) (hc : Cut (liftZ w p) k) : i ≤ k ↔ j ≤ k := by
      refine ⟨fun e => le_of_not_gt (fun g => ?_),fun e => hij.le.trans e⟩
      exact (hc.right j g (by rw [len_lift]; exact hj)).not_ge (eq ▸ hc.left i e)
    have h₁ := same _ h.head_cut
    have h₂ := same _ h.tail_cut
    have eq' : pos w i = pos w j := by
      simp only [lifted,Prod.mk.injEq,raised] at he
      apply Prod.ext he.1
      change y w i = y w j
      rw [if_congr h₁ rfl rfl,if_congr h₂ rfl rfl] at he
      split_ifs at he <;> omega
    exact hij.ne (hw.inj hi hj eq')

end MarbleWalk.Bridges
