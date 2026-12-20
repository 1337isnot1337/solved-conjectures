import Conjectures.MubayiReplace

/-! A group of eight positions. One is a switch and the remaining
seven support the next layer of decisions. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

def fan (s : Tree) (f : Fin 7 → Tree) : Tree :=
  .node (.node (.node s (f 0)) (.node (f 1) (f 2)))
    (.node (.node (f 3) (f 4)) (.node (f 5) (f 6)))

variable {s t : Tree} {f h : Fin 7 → Tree} {d e : ℝ}

theorem fan_lower (hs : Lower s t d) (hf : ∀ i, Lower (f i) (h i) e)
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    Lower (fan s f) (fan t h) (P^3*(d + 7*e)) := by
  have pos : 0 < P := by norm_num [P]
  have l := (hs.pair (hf 0) hd he).pair ((hf 1).pair (hf 2) he he)
    (by positivity) (by positivity)
  have r := ((hf 3).pair (hf 4) he he).pair ((hf 5).pair (hf 6) he he)
    (by positivity) (by positivity)
  unfold fan
  convert l.pair r (by positivity) (by positivity) using 1
  ring

theorem fan_raise (hs : Raise s t d) {b : Fin 7 → ℝ}
    (hf : ∀ i, Raise (f i) (h i) (b i)) (hd : 0 ≤ d) (hb : ∀ i, 0 ≤ b i) :
    Raise (fan s f) (fan t h) (Q^3*(d + ∑ i, b i)) := by
  have pos : 0 < Q := by norm_num [Q]
  have pp (i j : Fin 7) := (hf i).pair (hf j) (hb i) (hb j)
  have bd (i j : Fin 7) := mul_nonneg pos.le (add_nonneg (hb i) (hb j))
  have l := (hs.pair (hf 0) hd (hb 0)).pair (pp 1 2) (mul_nonneg pos.le (add_nonneg hd (hb 0))) (bd 1 2)
  have r := (pp 3 4).pair (pp 5 6) (bd 3 4) (bd 5 6)
  unfold fan
  convert l.pair r (mul_nonneg pos.le (add_nonneg (mul_nonneg pos.le
    (add_nonneg hd (hb 0))) (bd 1 2))) (mul_nonneg pos.le (add_nonneg (bd 3 4) (bd 5 6))) using 1
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  norm_num
  ring

theorem fan_switch (hs : Raise s t d) (hd : 0 ≤ d) (f : Fin 7 → Tree) :
    Raise (fan s f) (fan t f) (Q^3*d) := by
  simpa using fan_raise hs (b:=fun _ => 0) (fun i => raise_same (f i)) hd (fun _ => le_rfl)

theorem fan_one {j : Fin 7} (same : ∀ i, i ≠ j → f i = h i) (change : Raise (f j) (h j) d)
    (hd : 0 ≤ d) (s : Tree) : Raise (fan s f) (fan s h) (Q^3*d) := by
  let b := fun i : Fin 7 => if i = j then d else 0
  have step (i : Fin 7) : Raise (f i) (h i) (b i) := by
    by_cases eq : i = j
    · simpa [b,eq] using change
    rw [same i eq]
    simpa [b,eq] using raise_same (h i)
  simpa [b] using fan_raise (raise_same s) step le_rfl (fun i => by unfold b; split <;> simp [hd])

end
end LiuMubayiNonjump.Canopy
