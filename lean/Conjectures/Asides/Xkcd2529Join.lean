import Conjectures.Asides.Xkcd2529Walk
import Mathlib.Data.List.Chain
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Int.Defs

/-! # Cutting, translating and reversing square-lattice walks -/

namespace MarbleWalk

theorem origin_zero : origin = (0 : Point) := rfl

def tip (a : Path) : Point := a.headD origin

def shift (p : Point) (a : Path) : Path := a.map (p + ·)

def turn (a : Path) : Path := shift (-tip a) a.reverse

/-- Follow a first, then a translated copy of b, omitting the repeated joint. -/
def join (a b : Path) : Path := shift (tip a) b.dropLast ++ a

theorem Adj.symm {p q : Point} (h : Adj p q) : Adj q p := by
  unfold Adj at *
  omega

theorem Adj.shift {p q : Point} (v : Point) (h : Adj p q) : Adj (v + p) (v + q) := by
  simp [Adj] at h ⊢
  omega

theorem fromOrigin_iff (a : Path) :
    FromOrigin a ↔ a.IsChain Adj ∧ a.getLast? = some origin := by
  induction a with
  | nil => simp [FromOrigin]
  | cons p a ih =>
    cases a with
    | nil => simp [FromOrigin]
    | cons q t =>
      rw [FromOrigin, ih, List.isChain_cons_cons, and_assoc]
      exact and_congr ⟨Adj.symm, Adj.symm⟩ Iff.rfl

theorem saw_iff {n : ℕ} {a : Path} :
    SAW n a ↔ a.length = n + 1 ∧ a.IsChain Adj ∧ a.getLast? = some origin ∧ a.Nodup := by
  simp only [SAW, fromOrigin_iff, and_assoc]

namespace SAW
variable {n : ℕ} {a : Path}

theorem chain (h : SAW n a) : a.IsChain Adj := (saw_iff.mp h).2.1
theorem last (h : SAW n a) : a.getLast? = some origin := (saw_iff.mp h).2.2.1

theorem first (h : SAW n a) : a.head? = some (tip a) := by
  cases a with
  | nil => have := h.1; simp at this
  | cons p a => rfl

theorem recover (h : SAW n a) : a.dropLast ++ [origin] = a := by
  obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.mp h.last
  simp

theorem body_length (h : SAW n a) : a.dropLast.length = n := by
  simp [h.1]

theorem no_origin (h : SAW n a) : origin ∉ a.dropLast := by
  have hn := h.2.2
  rw [← h.recover, List.nodup_append] at hn
  exact fun ho => hn.2.2 _ ho _ (by simp) rfl

end SAW

@[simp] theorem shift_length (v : Point) (a : Path) : (shift v a).length = a.length := by
  simp [shift]

@[simp] theorem shift_nodup (v : Point) (a : Path) : (shift v a).Nodup ↔ a.Nodup :=
  List.nodup_map_iff (fun _ _ h => add_left_cancel h)

theorem shift_chain (v : Point) {a : Path} (h : a.IsChain Adj) : (shift v a).IsChain Adj :=
  (List.isChain_map _).mpr (h.imp (fun _ _ e => e.shift v))

@[simp] theorem shift_cancel (v : Point) (a : Path) : shift (-v) (shift v a) = a := by
  simp [shift, List.map_map, Function.comp_def]

theorem shift_injective (v : Point) : Function.Injective (shift v) :=
  (show Function.LeftInverse (shift (-v)) (shift v) from shift_cancel v).injective

theorem shift_mem {v p : Point} {a : Path} :
    p ∈ shift v a ↔ ∃ q ∈ a, v + q = p := List.mem_map

theorem SAW.turn_saw {n : ℕ} {a : Path} (h : SAW n a) : SAW n (turn a) := by
  apply saw_iff.mpr
  refine ⟨by simp [turn, h.1], shift_chain _ ?_, ?_, by simpa [turn] using h.2.2⟩
  · rw [List.isChain_reverse]
    exact h.chain.imp (fun _ _ e => e.symm)
  · simp [turn, shift, h.first, origin_zero]

theorem SAW.turn_tip {n : ℕ} {a : Path} (h : SAW n a) : tip (turn a) = -tip a := by
  simp [turn, tip, shift, h.last, origin_zero]

theorem SAW.turn_turn {n : ℕ} {a : Path} (h : SAW n a) : turn (turn a) = a := by
  rw [turn, h.turn_tip, turn]
  simp [shift, List.map_map, Function.comp_def]

private theorem chain_concat {p : Point} {a b : Path} (h : (b ++ [p]).IsChain Adj)
    (ha : a.IsChain Adj) (e : a.head? = some p) : (b ++ a).IsChain Adj := by
  obtain ⟨hb, _, he⟩ := List.isChain_append.mp h
  apply hb.append ha
  simpa only [e, List.head?_cons] using he

theorem join_chain {n m : ℕ} {a b : Path} (ha : SAW n a) (hb : SAW m b) :
    FromOrigin (join a b) := by
  apply (fromOrigin_iff _).mpr
  refine ⟨chain_concat ?_ ha.chain ha.first, ?_⟩
  · have h := shift_chain (tip a) hb.chain
    rw [← hb.recover] at h
    simpa [shift, origin_zero] using h
  · simp [join, ha.last]

theorem join_length {n m : ℕ} {a b : Path} (ha : SAW n a) (hb : SAW m b) :
    (join a b).length = n + m + 1 := by
  rw [join, List.length_append, shift_length, hb.body_length, ha.1]
  omega

theorem join_saw_iff {n m : ℕ} {a b : Path} (ha : SAW n a) (hb : SAW m b) :
    SAW (n + m) (join a b) ↔ ∀ x ∈ shift (tip a) b.dropLast, x ∉ a := by
  have h : b.dropLast.Nodup := by
    have := hb.2.2
    rw [← hb.recover] at this
    exact this.of_append_left
  rw [SAW, and_iff_right (join_length ha hb), and_iff_right (join_chain ha hb),
    join, List.nodup_append, shift_nodup, and_iff_right h, and_iff_right ha.2.2]
  exact ⟨fun h x hx hxa => h x hx x hxa rfl, fun h x hx y hy e => h x hx (e.symm ▸ hy)⟩

theorem join_injective {m : ℕ} {a b c d : Path} (hb : SAW m b) (hd : SAW m d)
    (e : join a b = join c d) : a = c ∧ b = d := by
  have cut (u v : Path) (hv : SAW m v) : (join u v).drop m = u := by
    have len : (shift (tip u) v.dropLast).length = m := (shift_length _ _).trans hv.body_length
    rw [join, ← len, List.drop_left]
  have h : a = c := by rw [← cut a b hb, e, cut c d hd]
  subst c
  have t := shift_injective (tip a) (List.append_cancel_right e)
  exact ⟨rfl, by rw [← hb.recover, ← hd.recover, t]⟩


/-- Cut after n chronological steps and recenter the remaining m steps. -/
theorem cut {n m : ℕ} {w : Path} (hw : SAW (n + m) w) :
    ∃ a b, SAW n a ∧ SAW m b ∧ join a b = w := by
  obtain ⟨u, p, t, rfl, hu⟩ : ∃ u p t, w = u ++ p :: t ∧ u.length = m := by
    have h : m < w.length := by have := hw.1; omega
    exact ⟨w.take m, w[m], w.drop (m+1), by rw [← List.drop_eq_getElem_cons h,
      List.take_append_drop], by simp [List.length_take, h.le]⟩
  have hp : (u ++ [p]).IsChain Adj := by
    obtain ⟨h, _, e⟩ := List.isChain_append.mp hw.chain
    exact h.append (by simp) e
  have hn : (u ++ [p]).Nodup := by
    obtain ⟨h, _, e⟩ := List.nodup_append.mp hw.2.2
    rw [List.nodup_append]
    exact ⟨h, by simp, by simpa using (show ∀ q ∈ u, q ≠ p from
      fun q hq => e q hq p (by simp))⟩
  refine ⟨p :: t, shift (-p) (u ++ [p]), saw_iff.mpr ⟨?_, (List.isChain_append.mp hw.chain).2.1,
    ?_, hw.2.2.of_append_right⟩, saw_iff.mpr ⟨?_, shift_chain _ hp, ?_, ?_⟩, ?_⟩
  · have := hw.1
    rw [List.length_append, hu] at this
    omega
  · simpa using hw.last
  · simp [hu]
  · simp [shift, origin_zero]
  · exact (shift_nodup _ _).mpr hn
  · have e : (shift (-p) (u ++ [p])).dropLast = shift (-p) u := by simp [shift]
    rw [join, e]
    change shift p (shift (-p) u) ++ p :: t = _
    rw [show shift p (shift (-p) u) = u by simpa using shift_cancel (-p) u]

end MarbleWalk
