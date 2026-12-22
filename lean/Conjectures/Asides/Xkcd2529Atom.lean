import Conjectures.Asides.Xkcd2529Cuts

/-! # First and last irreducible bridge -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

variable {a b c d w : Path} {i j : ℕ}

theorem empty_arch : Arch [origin] := by
  simp [Arch,Valid,len,SAW,FromOrigin,Bridge,Half,tip]

theorem Valid.trivial (hw : Valid w) (he : len w = 0) : w = [origin] := by
  have h := hw.walk
  rw [he,← mem_walks] at h
  simpa [walks] using h

theorem renew_zero (hw : Arch w) (hp : 0 < len w) : 0 ∈ renew w :=
  mem_renew.mpr ⟨hp,hw.start⟩

theorem Atom.first (h : Atom w) (hc : Cut w i) (hi : 0 < i) : len w ≤ i := by
  by_contra! hv
  have he := card_le_one.mp h.2.2.le 0 (renew_zero h.1 h.2.1) i (mem_renew.mpr ⟨hv,hc⟩)
  exact hi.ne he

theorem arch_atom (hw : Arch w) (hp : 0 < len w)
    (h : ∀ i, Cut w i → 0 < i → len w ≤ i) : Atom w := by
  refine ⟨hw,hp,le_antisymm (card_le_one.mpr ?_) (card_pos.mpr ⟨0,renew_zero hw hp⟩)⟩
  have zero (i : ℕ) (hi : i ∈ renew w) : i = 0 := by
    obtain ⟨hi,hc⟩ := mem_renew.mp hi
    exact Nat.eq_zero_of_not_pos fun g => hi.not_ge (h _ hc g)
  exact fun i hi j hj => (zero i hi).trans (zero j hj).symm

theorem first_atom (hw : Arch w) (hp : 0 < len w) :
    ∃ a b, Atom a ∧ Arch b ∧ join a b = w := by
  let S := (Icc 1 (len w)).filter (Cut w)
  have hs : S.Nonempty := ⟨len w,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,le_rfl⟩,hw.finish⟩⟩
  obtain ⟨hi,hc⟩ := mem_filter.mp (min'_mem S hs)
  obtain ⟨a,b,ha,hb,e,eq⟩ := arch_split hw hc
  refine ⟨a,b,arch_atom ha (by rw [e]; exact (mem_Icc.mp hi).1) ?_,hb,eq⟩
  intro i h hi'
  rw [e]
  apply min'_le
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hi',h.le.trans (e.le.trans hc.le)⟩,?_⟩
  rw [← eq]
  exact (cut_left ha hb h.le).mpr h

theorem last_atom (hw : Arch w) (hp : 0 < len w) :
    ∃ a b, Arch a ∧ Atom b ∧ join a b = w := by
  have hs : (renew w).Nonempty := ⟨0,renew_zero hw hp⟩
  obtain ⟨hi,hc⟩ := mem_renew.mp (max'_mem (renew w) hs)
  obtain ⟨a,b,ha,hb,e,eq⟩ := arch_split hw hc
  have hl : len a + len b = len w := (len_join ha.1 hb.1).symm.trans (congrArg len eq)
  refine ⟨a,b,ha,arch_atom hb (by omega) ?_,eq⟩
  intro i h hi'
  by_contra! hn
  have he : len a+i ∈ renew w := by
    refine mem_renew.mpr ⟨by omega,?_⟩
    rw [← eq]
    exact (cut_right ha hb h.le).mpr h
  have := le_max' _ _ he
  omega

private theorem earliest (ha : Atom a) (hb : Arch b)
    (hi : Cut (join a b) i) (hv : 0 < i) : len a ≤ i := by
  by_cases h : i ≤ len a
  · exact ha.first ((cut_left ha.1 hb h).mp hi) hv
  · omega

theorem atom_injective (ha : Atom a) (hb : Arch b) (hc : Atom c) (hd : Arch d)
    (e : join a b = join c d) : a = c ∧ b = d := by
  have h₁ := earliest ha hb (e.symm ▸ cut_join hc.1 hd) hc.2.1
  have h₂ := earliest hc hd (e ▸ cut_join ha.1 hb) ha.2.1
  have h := congrArg len e
  rw [len_join ha.1.1 hb.1,len_join hc.1.1 hd.1] at h
  have he : len d = len b := by omega
  exact join_injective hb.1.walk (he ▸ hd.1.walk) e

end
end MarbleWalk.Bridges
