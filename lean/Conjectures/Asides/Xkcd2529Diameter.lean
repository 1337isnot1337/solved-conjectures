import Conjectures.Asides.Xkcd2529Join
import Conjectures.Asides.Xkcd2529Transfer
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Union

/-! # A deterministic comparison with the maximum-norm diameter -/

namespace MarbleWalk

def dist (p q : Point) : ℕ :=
  max (p.1 - q.1).natAbs (p.2 - q.2).natAbs

def diameter (w : Path) := w.toFinset.sup fun p => w.toFinset.sup (dist p)

theorem le_diameter {w : Path} {p q : Point} (hp : p ∈ w) (hq : q ∈ w) :
    dist p q ≤ diameter w :=
  (Finset.le_sup (f := dist p) (List.mem_toFinset.mpr hq)).trans
    (Finset.le_sup (f := fun r => w.toFinset.sup (dist r)) (List.mem_toFinset.mpr hp))

theorem range_card {s : Finset Point} {d : ℕ} (f : Point → ℤ)
    (h : ∀ p ∈ s, ∀ q ∈ s, f p - f q ≤ d) : (s.image f).card ≤ d + 1 := by
  by_cases hs : s.Nonempty
  · obtain ⟨q,hq,minq⟩ := s.exists_min_image f hs
    have e : s.image f ⊆ Finset.Icc (f q) (f q + d) := by
      intro v hv
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_Icc.mpr ⟨minq p hp, by have := h p hp q hq; omega⟩
    apply (Finset.card_le_card e).trans
    rw [Int.card_Icc]
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem Line.injective_coordinate (l : Line) :
    (∀ p q, l.On p → l.On q → p.1 = q.1 → p = q) ∨
    (∀ p q, l.On p → l.On q → p.2 = q.2 → p = q) := by
  rcases l.proper with ha|hb
  · right
    intro p q hp hq hy
    have h := hp.trans hq.symm
    rw [hy] at h
    exact Prod.ext (Int.cast_inj.mp (mul_left_cancel₀ ha (add_right_cancel h))) hy
  · left
    intro p q hp hq hx
    have h := hp.trans hq.symm
    rw [hx] at h
    exact Prod.ext hx (Int.cast_inj.mp (mul_left_cancel₀ hb (add_left_cancel h)))

theorem Line.trace_bound {s : Finset Point} {d : ℕ} (l : Line)
    (h : ∀ p ∈ s, ∀ q ∈ s, dist p q ≤ d) : (l.trace s).card ≤ d + 1 := by
  have coord (f : Point → ℤ) (hinj : ∀ p q, l.On p → l.On q → f p = f q → p = q)
      (hd : ∀ p q, f p - f q ≤ dist p q) : (l.trace s).card ≤ d + 1 := by
    have hf : Set.InjOn f ↑(l.trace s) :=
      fun p hp q hq => hinj p q (mem_trace.mp hp).2 (mem_trace.mp hq).2
    rw [← Finset.card_image_iff.mpr hf]
    exact range_card f fun p hp q hq =>
      (hd p q).trans (Int.ofNat_le.mpr (h p (mem_trace.mp hp).1 q (mem_trace.mp hq).1))
  rcases l.injective_coordinate with hx | hy
  · exact coord Prod.fst hx (by intros; unfold dist; omega)
  · exact coord Prod.snd hy (by intros; unfold dist; omega)

theorem columns_bound (s : Finset Point) : s.card ≤ score s * (s.image Prod.fst).card := by
  refine Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst)
    (fun _ h => Finset.mem_image_of_mem _ h) _ ?_
  intro x _
  refine le_trans (Finset.card_le_card ?_) ((Line.vertical x).trace_le_score s)
  intro p hp
  simpa [Line.vertical, Line.On] using hp

theorem beads_subset {N k : ℕ} (hN : 0 < N) {w : Path} (hw : SAW (N*k) w)
    {p : Point} (hp : p ∈ beads N k w) : p ∈ w :=
  (marks_sublist hN hw.1).subset (List.mem_toFinset.mp hp)

theorem diameter_bounds {N k : ℕ} (hN : 0 < N) {w : Path} (hw : SAW (N*k) w) :
    k ≤ maximum N k w * (diameter w + 1) ∧ maximum N k w ≤ diameter w + 1 := by
  have close : ∀ p ∈ beads N k w, ∀ q ∈ beads N k w, dist p q ≤ diameter w :=
    fun _ hp _ hq => le_diameter (beads_subset hN hw hp) (beads_subset hN hw hq)
  constructor
  · have hr : ((beads N k w).image Prod.fst).card ≤ diameter w + 1 := by
      apply range_card
      intro p hp q hq
      have := close p hp q hq
      unfold dist at this
      omega
    exact (beads_card hN hw).ge.trans ((columns_bound _).trans (Nat.mul_le_mul_left _ hr))
  · obtain ⟨l,hl⟩ := (score_spec (beads N k w)).2
    exact hl.ge.trans (l.trace_bound close)

end MarbleWalk
