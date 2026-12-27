import GPPivotSplit
import GPPivotOmitBase

/-! # Placing the first omitted pivot after the remaining selected cells -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [DecidableEq V] {U D : Arcs V} {R : Finset V} {w : V}

/-- Reverse the positive cells. Separation ensures every two-edge path
in R lies on just one side of the partition. The two implications about
neighbours make the neighbourhood of w closed under predecessors. -/
private theorem reverse_cells (sym : ∀ x y, U x y ↔ U y x) (loopless : ∀ x, ¬ U x x)
    (o : Orients U D) (tr : TransitiveOn D R) (P : V → Prop) (L : V → ℕ)
    (lo : ∀ x ∈ R, L w ≤ L x)
    (sep : ∀ x ∈ R, ∀ y ∈ R, U x y → (P x ↔ P y))
    (neg : ∀ x ∈ R, ∀ y ∈ R, D x y → ¬ P x → ¬ P y →
      L y ≤ L x ∧ (U y w → U x w))
    (pos : ∀ x ∈ R, ∀ y ∈ R, D x y → P x → P y →
      L x ≤ L y ∧ (U x w → U y w)) :
    ∃ E, Orients U E ∧ TransitiveOn E (insert w R) ∧ (∀ x, ¬ E w x) ∧
      ∀ x ∈ insert w R, ∀ y ∈ insert w R, E x y → L y ≤ L x := by
  classical
  let A (x : V) := x ∈ R ∧ P x
  let F : Arcs V := fun x y => if A x ∧ A y then D y x else D x y
  have orient : Orients U F := by
    intro x y
    by_cases h : A x ∧ A y
    · simpa [F, h.1, h.2, Bip.rev] using Bip.orients_rev sym o x y
    simpa [F, h, show ¬ (A y ∧ A x) from fun g => h g.symm] using o x y
  have same (x) (hx : x ∈ R) (y) (hy : y ∈ R) (xy : F x y) : P x ↔ P y :=
    sep x hx y hy ((orient x y).1 xy)
  have trans : TransitiveOn F R := by
    intro x hx y hy z hz xy yz
    by_cases py : P y
    · have px := (same x hx y hy xy).mpr py
      have pz := (same y hy z hz yz).mp py
      simp only [F, A, hx, hy, hz, px, py, pz, and_self, ite_true] at xy yz ⊢
      exact tr z hz y hy x hx yz xy
    have px : ¬ P x := mt (same x hx y hy xy).mp py
    simp [F, A, px, py] at xy yz ⊢
    exact tr x hx y hy z hz xy yz
  have step (x) (hx : x ∈ R) (y) (hy : y ∈ R) (xy : F x y) :
      L y ≤ L x ∧ (U y w → U x w) := by
    by_cases px : P x
    · have py := (same x hx y hy xy).mp px
      exact pos y hy x hx (by simpa [F, A, hx, hy, px, py] using xy) py px
    have py : ¬ P y := mt (same x hx y hy xy).mpr px
    exact neg x hx y hy (by simpa [F, A, px] using xy) px py
  obtain ⟨E, oe, te, out, sink⟩ :=
    insert_sink sym loopless orient trans w (fun x hx _ y hy xy => (step x hx y hy xy).2)
  refine ⟨E, oe, te, sink, ?_⟩
  intro x hx y hy xy
  have xw : x ≠ w := fun h => sink y (h ▸ xy)
  have xr := (mem_insert.mp hx).resolve_left xw
  by_cases yw : y = w
  · exact yw.symm ▸ lo x xr
  have yr := (mem_insert.mp hy).resolve_left yw
  exact (step x xr y yr ((out x y xw yw).mpr xy)).1

variable [Fintype V] {J B N S : Finset V} {e : V} {r p base k : V → ℕ} {t : ℕ}

/-- Stop at the first omitted pivot w. On the negative cell, neighbours
of w precede its non-neighbours. The opposite order holds within each
positive cell, so reversing just those cells lets us add w as a sink. -/
theorem Chosen.pivot_sink (pick : Chosen U t J B e r k D S)
    (ctx : Exterior U t J B) (ord : PivotOrder U N p base k)
    (hw : w ∈ N) (wo : w ∉ S ∩ J) (sel : ∀ z, Past N p (p w) z → z ∈ S ∩ J)
    (L : V → ℕ)
    (lo : ∀ x ∈ remaining N p (p w) (S ∩ J), L w ≤ L x)
    (neg : ∀ x ∈ remaining N p (p w) (S ∩ J), ∀ y ∈ remaining N p (p w) (S ∩ J),
      D x y → ¬ Seen U N p (p w) x → ¬ Seen U N p (p w) y → L y ≤ L x)
    (pos : ∀ x ∈ remaining N p (p w) (S ∩ J), ∀ y ∈ remaining N p (p w) (S ∩ J),
      D x y → Seen U N p (p w) x → Seen U N p (p w) y → L x ≤ L y) :
    ∃ E, Orients U E ∧ TransitiveOn E (insert w (remaining N p (p w) (S ∩ J))) ∧
      (∀ x, ¬ E w x) ∧ ∀ x ∈ insert w (remaining N p (p w) (S ∩ J)),
        ∀ y ∈ insert w (remaining N p (p w) (S ∩ J)), E x y → L y ≤ L x := by
  let T := remaining N p (p w) (S ∩ J)
  have sub : T ⊆ S ∩ J := fun _ h => (mem_remaining.mp h).1
  have ne (x) (hx : x ∈ T) : w ≠ x := fun h => wo (h.symm ▸ sub hx)
  have tr : TransitiveOn D T := by
    intro x hx y hy z hz
    exact general_transitive pick.o pick.gen x (inter_subset_left (sub hx))
      y (inter_subset_left (sub hy)) z (inter_subset_left (sub hz))
  have sep := pick.split ctx ord sel (p w) le_rfl
  refine reverse_cells ctx.sym ctx.loopless pick.o tr (Seen U N p (p w)) L lo
    (fun x hx y hy xy => (sep x hx y hy xy).seen) ?_ ?_
  · intro x hx y hy xy nx ny
    refine ⟨neg x hx y hy xy nx ny, fun yw => (ctx.sym w x).mp ?_⟩
    by_contra miss
    have agree := sep y hy x hx ((ctx.sym x y).mp ((pick.o x y).1 xy))
    have lt := ord.neg w hw y x (mem_remaining.mp hy).2 (mem_remaining.mp hx).2
      (ne y hy) (ne x hx) agree ny ((ctx.sym y w).mp yw) miss
    exact lt.not_ge (pick.forward ctx (sub hx) (sub hy) xy)
  · intro x hx y hy xy px py
    refine ⟨pos x hx y hy xy px py, fun xw => (ctx.sym w y).mp ?_⟩
    by_contra miss
    have agree := sep x hx y hy ((pick.o x y).1 xy)
    have lt := ord.pos w hw x y (mem_remaining.mp hx).2 (mem_remaining.mp hy).2
      (ne x hx) (ne y hy) agree px ((ctx.sym x w).mp xw) miss
    exact lt.not_ge (pick.forward ctx (sub hx) (sub hy) xy)

end GPInterval.Rank.Pair.Top
