import GPSourceChoice
import GPSourceReversal
import GPScatteredJoin
import GPGeoMoves

/-!
# Forcing a prescribed source on the terminal side

Fix the orientation of the exterior, with every crossing arc pointing
into H. If the exterior has score at most two and the full score is above
a missing value, any prescribed vertex of H can be made a source within H
while keeping the score above that value.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D E : Arcs V}
    {H S : Finset V} {e w : V} {t : ℕ}

/-- A sink move on the terminal side preserves every exterior arc. -/
private theorem terminal_sink (sym : ∀ u v, U u v ↔ U v u) (o : Orients U D)
    (closed : ∀ a ∈ H, ∀ b, D a b → b ∈ H) (g : General D S) (big : t < S.card)
    (hw : w ∈ S ∩ H) :
    ∃ E, Orients U E ∧ (∀ a b, b ∉ H → (E a b ↔ D a b)) ∧ t ≤ score E ∧
      Outside D E w ∧ ∀ a, ¬ E w a := by
  obtain ⟨ws,wh⟩ := mem_inter.mp hw
  obtain ⟨E,oe,out,src,gen⟩ := Track.make_source U (Bip.rev D) sym
    (Bip.orients_rev sym o) w S (Bip.general_rev g) ws
  have same : Outside D (Bip.rev E) w := fun a b aw bw => out b a bw aw
  refine ⟨Bip.rev E,Bip.orients_rev sym oe,?_,?_,same,src⟩
  · intro a b hb
    by_cases aw : a = w
    · subst a
      exact iff_of_false (src b) (fun arc => hb (closed w wh b arc))
    exact (same a b aw (fun eq => hb (eq.symm ▸ wh))).symm
  have := score_bound (Bip.rev E) _ (Bip.general_rev gen)
  have := card_erase_add_one ws
  omega

/-- For a fixed exterior of score at most two, preserve every arc touching
the exterior while making e a source inside H. -/
theorem source_force (sym : ∀ u v, U u v ↔ U v u) (miss : Bip.Missing U t)
    (o : Orients U D) (closed : ∀ a ∈ H, ∀ b, D a b → b ∈ H)
    (small : scoreOn D (univ \ H) ≤ 2) (high : t ≤ score D) (he : e ∈ H) :
    ∃ E, Orients U E ∧ (∀ a b, a ∉ H ∨ b ∉ H → (E a b ↔ D a b)) ∧
      t ≤ score E ∧ ∀ x ∈ H, U e x → E e x := by
  let P (E : Arcs V) := Orients U E ∧ (∀ a b, b ∉ H → (E a b ↔ D a b)) ∧ t ≤ score E
  have start : P D := ⟨o,fun _ _ _ => Iff.rfl,high⟩
  rcases source_choice H e P ⟨D,start⟩ (U := U) (fun _ h => h.1) with
    ⟨E,⟨oe,same,hi⟩,src⟩ | ⟨v,vh,E,⟨oe,same,hi⟩,ve,bad,protect⟩
  · refine ⟨E,oe,?_,hi,src⟩
    rintro a b (ha | hb)
    · exact ⟨fun h => ((o a b).2.2 ((oe a b).1 h)).resolve_right
        (fun k => (oe a b).2.1 h ((same b a ha).mpr k)),
        fun h => ((oe a b).2.2 ((o a b).1 h)).resolve_right
        (fun k => (o a b).2.1 h ((same b a ha).mp k))⟩
    exact same a b hb
  obtain ⟨S,g,size⟩ := score_max E
  have big : t < S.card := size.symm ▸ lt_of_le_of_ne hi (miss E oe).symm
  have stay (a) (ha : a ∈ H) (b) (edge : E a b) : b ∈ H := by
    by_contra hb
    exact hb (closed a ha b ((same a b hb).mp edge))
  have piece : SourcePiece D E (univ \ H) := by
    intro a b hb
    have bh := (mem_sdiff.mp hb).2
    rw [same a b bh]
    exact ⟨fun h => ⟨mem_sdiff.mpr ⟨mem_univ _,fun ah => bh (closed a ah b h)⟩,h⟩,And.right⟩
  have few : (S \ H).card ≤ 2 := by
    rw [show S \ H = S ∩ (univ \ H) by ext; simp]
    exact (piece.bound g).trans small
  have safe (w) (hw : w ∈ S ∩ H) (we : w ≠ e) :
      (∀ n, ¬ Walk E n w e ∧ ¬ Walk E n w v) ∧
      ∀ y, w ≠ y → e ≠ y → ¬ Between (Flip.reverse E v e) e w y := by
    obtain ⟨F,of',kept,scoreF,out,sink⟩ := terminal_sink sym oe stay g big hw
    exact protect w we F ⟨of',fun a b hb => (kept a b hb).trans (same a b hb),scoreF⟩ out sink
  apply False.elim
  refine bad ⟨Flip.orients oe sym ve,?_,source_reversal g big few stay vh
    (fun w hw we => (safe w hw we).1) (fun w hw y ew => (safe w hw ew.symm).2 y)⟩
  intro a b hb
  have be : b ≠ e := fun eq => hb (eq.symm ▸ he)
  have bv : b ≠ v := fun eq => hb (eq.symm ▸ vh)
  refine Iff.trans ?_ (same a b hb)
  exact ⟨fun h => (h.resolve_right fun k => bv k.2).1,fun h => Or.inl ⟨h,Or.inr be⟩⟩

/-- In the path case the same exterior ranks and all boundary directions
are retained. -/
theorem source_state (sym : ∀ u v, U u v ↔ U v u) (miss : Bip.Missing U t)
    (s : Bip.State U H D) (high : t ≤ score D) (he : e ∈ H) :
    ∃ E, Bip.State U H E ∧ (∀ a b, a ∉ H ∨ b ∉ H → (E a b ↔ D a b)) ∧
      t ≤ score E ∧ ∀ x ∈ H, U e x → E e x := by
  obtain ⟨r,ord,rank⟩ := s.rank
  obtain ⟨E,oe,same,hi,src⟩ :=
    source_force sym miss s.o (fun _ ha _ => s.closed ha) (path_score_le ord rank) high he
  exact ⟨E,geo_keep s oe (fun a b hb => same a b (Or.inr hb)),same,hi,src⟩

end GPInterval.Rank.Pair
