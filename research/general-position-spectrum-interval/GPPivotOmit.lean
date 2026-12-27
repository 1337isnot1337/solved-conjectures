import GPHamChoose
import GPPivotOmitOrder
import GPPivotCells
import GPPivotRestore

/-! # Restoring the first omitted pivot -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V}
  {J B N S : Finset V} {e w : V} {r k p L : V → ℕ} {t : ℕ}

/-- Append w as a sink and restore all preceding pivots. On the
positive cells and at every restored pivot the relevant labels are one.
The constant labelling also covers the upper count case. -/
private theorem put_back (ctx : Exterior U t J B) (pick : Chosen U t J B e r k D S)
    (po : PivotOrder U N p L k) (hw : w ∈ N) (out : w ∉ S ∩ J)
    (sel : ∀ z, Past N p (p w) z → z ∈ S ∩ J)
    (M : V → ℕ) (lo : ∀ x, 1 ≤ M x)
    (one : ∀ x ∈ insert w (S ∩ J), x ∈ N ∨ Seen U N p (p w) x → M x = 1)
    (down : ∀ x ∈ S ∩ J, ∀ y ∈ S ∩ J, D x y → M y ≤ M x) :
    ∃ E, Orients U E ∧ TransitiveOn E (insert w (S ∩ J)) ∧
      ∀ x ∈ insert w (S ∩ J), ∀ y ∈ insert w (S ∩ J), E x y → M y ≤ M x := by
  have min := one _ (mem_insert_self _ _) (.inl hw)
  have sub : remaining N p (p w) (S ∩ J) ⊆ S ∩ J :=
    fun _ hx => (mem_remaining.mp hx).1
  obtain ⟨E,o,tr,sink,mono⟩ := pick.pivot_sink ctx po hw out sel M
    (fun x _ => min.le.trans (lo x))
    (fun x hx y hy xy _ _ => down x (sub hx) y (sub hy) xy)
    (fun x hx y _ _ sx _ =>
      (one x (mem_insert_of_mem (sub hx)) (.inr sx)).le.trans (lo y))
  refine restore_sink ctx.sym po.inj sel (pick.split ctx po sel) out o tr sink mono ?_
  intro z hz y hy zy
  exact (one z (mem_insert_of_mem (sel z hz)) (.inl hz.1)).trans
    (one y hy (.inr ⟨z,hz,zy⟩)).symm

/-- If a pivot is missing, choose the first such w. Restoring it
contradicts capacity at the upper count, and gives entry from e at
the lower count. -/
theorem pivot_omit (ctx : Exterior U t J B) (ord : PathOrder U B r)
    (he : e ∈ B) (first : r e = 0) (pick : Chosen U t J B e r k D S)
    (nm : ∀ n, n ∈ N ↔ n ∈ J ∧ U e n) (h : Direct U B r L)
    (po : PivotOrder U N p L k) (outside : ∃ w ∈ N, w ∉ S ∩ J) : False := by
  obtain ⟨a,an,out⟩ := outside
  obtain ⟨w,hw,minimal⟩ := exists_min_image (N \ (S ∩ J)) p
    ⟨a,mem_sdiff.mpr ⟨an,out⟩⟩
  obtain ⟨wn,wo⟩ := mem_sdiff.mp hw
  have sel (z) (hz : Past N p (p w) z) : z ∈ S ∩ J := by
    by_contra miss
    exact hz.2.not_ge (minimal _ (mem_sdiff.mpr ⟨hz.1,miss⟩))
  have inc : insert w (S ∩ J) ⊆ J :=
    insert_subset ((nm w).mp wn).1 inter_subset_right
  have add := put_back ctx pick po wn wo sel
  have size := card_insert_of_notMem wo
  rcases pick.count ctx with many | ⟨few,es⟩
  · obtain ⟨_,o,tr,_⟩ := add (fun _ => 1) (fun _ => le_rfl)
      (fun _ _ _ => rfl) (fun _ _ _ _ _ => le_rfl)
    have := trans_bound o inc tr
    have := ctx.cap_eq
    omega
  have g : Omission U t J B N e w r k p L D S := ⟨ctx,he,es,pick,nm,po,wn,sel⟩
  let A := N \ insert w (S ∩ J)
  have one (x) (hx : x ∈ insert w (S ∩ J)) (seen : x ∈ N ∨ Seen U N p (p w) x) :
      effective U A L x = 1 := by
    apply effective_one h he first
    rcases mem_insert.mp hx with rfl | xs
    · exact ((nm _).mp wn).2
    exact seen.elim (fun xn => ((nm x).mp xn).2) (g.positive xs)
  obtain ⟨E,o,tr,mono⟩ := add _ (effective_pos h A) one
    (fun _ hx _ hy => g.monotone ord first h hx hy)
  refine entry_aux ctx ord he first inc (by omega) o tr h ?_ mono
  intro a ha
  obtain ⟨ha,miss⟩ := mem_sdiff.mp ha
  obtain ⟨aj,ea⟩ := (nm a).mp ha
  exact ⟨aj,miss,ea⟩

end GPInterval.Rank.Pair.Top
