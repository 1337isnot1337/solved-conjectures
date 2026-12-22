import Conjectures.Asides.Xkcd2529ManyZig

/-! # Unfolding every zigzag and recovering the original bridge -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

/-- Fix the same elimination order for encoding and decoding. -/
def restore : ℕ → Finset Interval → Path → Path
  | 0, _, w => w
  | k+1, S, w =>
    if h : S.Nonempty then
      let p := Classical.choose h
      liftZ (restore k (S.erase p) w) p
    else w

variable {w v : Path} {S : Finset Interval} {m : ℕ}

theorem unfold_set (hw : Arch w) (hs : S ⊆ zig w) (hm : S.card ≤ m) :
    ∃ v, Arch v ∧ len v = len w ∧
      (tip v).2 = (tip w).2 + 2*(↑(∑ p ∈ S, span w p):ℤ) ∧ restore m S v = w := by
  induction m generalizing w S with
  | zero =>
    have h₀ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    exact ⟨w,hw,rfl,by simp [h₀],rfl⟩
  | succ m ih =>
    by_cases h : S.Nonempty
    · let p := Classical.choose h
      have hp : p ∈ S := Classical.choose_spec h
      have g := mem_zig.mp (hs hp)
      have e : S.erase p ⊆ zig (liftZ w p) := by
        intro q hq
        obtain ⟨ne,hq⟩ := mem_erase.mp hq
        exact mem_zig.mpr (g.keep (mem_zig.mp (hs hq)) (Ne.symm ne))
      have he := card_erase_add_one hp
      obtain ⟨v,hv,hl,ht,hr⟩ := ih (g.arch hw) e (by omega)
      refine ⟨v,hv,hl.trans (len_lift _ _),?_,?_⟩
      · have es : (∑ q ∈ S.erase p, span (liftZ w p) q) = ∑ q ∈ S.erase p, span w q := by
          apply sum_congr rfl
          intro q hq
          obtain ⟨ne,hq⟩ := mem_erase.mp hq
          exact g.same_span (mem_zig.mp (hs hq)) (Ne.symm ne)
        rw [ht,es,g.gain hw.1,← add_sum_erase _ (span w) hp,Nat.cast_add]
        ring
      · rw [restore,dite_eq_left h]
        change liftZ (restore m (S.erase p) v) p = w
        rw [hr,g.undo hw.1]
    · have h₀ := not_nonempty_iff_eq_empty.mp h
      exact ⟨w,hw,rfl,by simp [h₀],by rw [restore,dite_eq_right h]⟩

def endpoints (w : Path) := ((zig w).image Prod.fst,(zig w).image Prod.snd)

private theorem end_min {p q : Interval} (h : Zig w p) (g : Zig v q) (he : p.1 = q.1)
    (e : (zig w).image Prod.snd = (zig v).image Prod.snd) : p.2 ≤ q.2 := by
  have hq : q.2 ∈ (zig w).image Prod.snd := e.symm ▸ mem_image.mpr ⟨q,mem_zig.mpr g,rfl⟩
  obtain ⟨r,hr,er⟩ := mem_image.mp hq
  by_cases ne : p = r
  · exact (ne ▸ er).le
  have hs := h.sep (mem_zig.mp hr) ne
  have := g.lt
  have := (mem_zig.mp hr).lt
  omega

theorem endpoints_inj (e : endpoints w = endpoints v) : zig w = zig v := by
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  have sub {x z : Path} (es : (zig x).image Prod.fst = (zig z).image Prod.fst)
      (et : (zig x).image Prod.snd = (zig z).image Prod.snd) : zig x ⊆ zig z := by
    intro p hp
    have hi : p.1 ∈ (zig z).image Prod.fst := es ▸ mem_image.mpr ⟨p,hp,rfl⟩
    obtain ⟨q,hq,eq⟩ := mem_image.mp hi
    have h := mem_zig.mp hp
    have g := mem_zig.mp hq
    have : p = q := Prod.ext eq.symm
      (le_antisymm (end_min h g eq.symm et) (end_min g h eq et.symm))
    exact this.symm ▸ hq
  exact Subset.antisymm (sub e₁ e₂) (sub e₁.symm e₂.symm)

theorem unfold_all (hw : Arch w) :
    ∃ v, Arch v ∧ len v = len w ∧
      3*(tip w).2 ≤ (tip v).2 + 2*(↑(renew w).card:ℤ) ∧ restore (len w) (zig w) v = w := by
  obtain ⟨v,hv,hl,ht,hr⟩ := unfold_set hw Subset.rfl (zig_card w)
  have := cover_height hw
  exact ⟨v,hv,hl,by omega,hr⟩

end
end MarbleWalk.Bridges
