import Conjectures.Asides.Xkcd2529Pad

/-! # Bending a bridge through a right angle

The sum of the coordinates separates the pieces. Their junction is
the unique maximum of the second coordinate minus the first.
-/

namespace MarbleWalk.Bridges

def plus (p : Point) := p.2 + p.1
def minus (p : Point) := p.2 - p.1
def Ramp (w : Path) :=
  Valid w ∧ (∀ p ∈ w, p ≠ origin → 0 < plus p) ∧ (∀ p ∈ w, plus p ≤ plus (tip w))

variable {a b c u v : Path} {p : Point}

theorem plus_add (p q : Point) : plus (p+q) = plus p + plus q := by
  simp only [plus,Prod.fst_add,Prod.snd_add]
  omega

theorem minus_add (p q : Point) : minus (p+q) = minus p + minus q := by
  simp only [minus,Prod.fst_add,Prod.snd_add]
  omega

theorem Gem.ramp (ha : Gem a) : Ramp a := by
  refine ⟨ha.arch.1,fun p hp e => (ha.front p hp e).1,fun p hp => ?_⟩
  by_cases e : p = tip a
  · rw [e]
  · exact (ha.back p hp e).1.le

theorem Gem.rotate (ha : Gem a) : Ramp (a.map cw) := by
  refine ⟨cw_sym.walk ha.arch.1,?_,?_⟩
  · intro p hp e
    obtain ⟨p,hp₁,rfl⟩ := List.mem_map.mp hp
    have h := (ha.front p hp₁ (fun he => e (he ▸ cw_sym.zero))).2
    simp only [origin] at h
    unfold plus cw
    dsimp
    omega
  · intro p hp
    obtain ⟨p,hp₁,rfl⟩ := List.mem_map.mp hp
    rw [tip_map ha.arch.1]
    by_cases e : p = tip a
    · rw [e]
    have h := (ha.back p hp₁ e).2
    simp only [plus,cw]
    omega

theorem Ramp.join (ha : Ramp a) (hb : Ramp b) : Ramp (MarbleWalk.join a b) := by
  have e : 0 ≤ plus (tip b) := by
    by_cases ht : tip b = origin
    · rw [ht]; exact le_rfl
    · exact (hb.2.1 _ hb.1.walk.has_tip ht).le
  have e' : 0 ≤ plus (tip a) := ha.2.2 origin ha.1.walk.has_origin
  refine ⟨valid ((join_saw_iff ha.1.walk hb.1.walk).mpr ?_),?_,?_⟩
  · intro p hp hpa
    obtain ⟨p,hp₁,rfl⟩ := shift_mem.mp hp
    have he : p ≠ origin := fun h => hb.1.walk.no_origin (h ▸ hp₁)
    have hq : p ∈ b := by rw [← hb.1.walk.recover]; exact List.mem_append_left _ hp₁
    have h := ha.2.2 _ hpa
    rw [plus_add] at h
    exact (lt_add_of_pos_right _ (hb.2.1 p hq he)).not_ge h
  · intro p hp ne
    rcases mem_join a hb.1.walk hp with h|⟨p,hp₁,he,rfl⟩
    · exact ha.2.1 p h ne
    · rw [plus_add]
      exact add_pos_of_nonneg_of_pos e' (hb.2.1 _ hp₁ he)
  · intro p hp
    rw [join_tip _ hb.1.walk,plus_add]
    rcases mem_join a hb.1.walk hp with h|⟨p,hp₁,_,rfl⟩
    · exact (ha.2.2 p h).trans (le_add_of_nonneg_right e)
    · rw [plus_add]
      exact add_le_add le_rfl (hb.2.2 _ hp₁)

def bend (a b : Path) := join a (b.map cw)

theorem pivot (ha : Gem a) (hb : Gem b) (hp : p ∈ bend a b) (e : p ≠ tip a) :
    minus p < minus (tip a) := by
  rcases mem_join a hb.rotate.1.walk hp with h|⟨q,hq,hne,rfl⟩
  · exact (ha.back p h e).2
  · obtain ⟨q,hq₁,rfl⟩ := List.mem_map.mp hq
    have g := hb.ramp.2.1 q hq₁ (fun h => hne (h ▸ cw_sym.zero))
    rw [minus_add]
    simp only [plus,minus,cw] at g ⊢
    omega

theorem bend_unique (ha : Gem a) (hb : Gem b) (hu : Gem u) (hv : Gem v)
    (e : bend a b = bend u v) : a = u ∧ b = v := by
  have he : tip a = tip u := by
    by_contra h
    have h₁ : tip a ∈ bend u v := by
      rw [← e]; exact List.mem_append_right _ ha.arch.1.walk.has_tip
    have h₂ : tip u ∈ bend a b := by
      rw [e]; exact List.mem_append_right _ hu.arch.1.walk.has_tip
    exact (pivot hu hv h₁ h).not_ge (pivot ha hb h₂ (Ne.symm h)).le
  have hl : len (bend a b) = len a + len b := by rw [bend,len_join ha.arch.1 hb.rotate.1,len_map]
  have hl' : len (bend a b) = len u + len v := by rw [e,bend,len_join hu.arch.1 hv.rotate.1,len_map]
  have hj : Valid (bend a b) := (ha.ramp.join hb.rotate).1
  have ht : len a = len u := by
    apply hj.inj (by omega) (by omega)
    rw [show pos (bend a b) (len a) = tip a from (pos_left ha.arch.1 hb.rotate.1 le_rfl).trans
      ha.arch.1.endpos,e,bend,pos_left hu.arch.1 hv.rotate.1 le_rfl,hu.arch.1.endpos]
    exact he
  have eq : len (v.map cw) = len (b.map cw) := by simp only [len_map]; omega
  obtain ⟨ha',hb'⟩ := join_injective hb.rotate.1.walk (eq ▸ hv.rotate.1.walk) e
  exact ⟨ha',cw_sym.inject hb'⟩

end MarbleWalk.Bridges
