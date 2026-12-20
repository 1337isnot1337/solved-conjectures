import Conjectures.GrekosGrowthState

/-! Install an omission in the interval from H to N. The ordinary tail
resumes above N, so later operations use the same periodic set. -/

namespace GrekosOrderGrowth.Stage
noncomputable section

variable {s : Stage} {h l H N b : ℕ} {k : ℕ → ℕ} {S T : Set ℕ}

def cut (s : Stage) (T : Set ℕ) (H N : ℕ) : Stage :=
  {s with R := N, A := {x | (x < H ∧ x ∈ s.A) ∨ x ∈ T ∨ (N < x ∧ x ∈ s.P)}}

namespace Valid
variable (a : s.Valid h k) (g : Gap s.P S T h l s.m s.R b H N)
include a g

theorem below {x : ℕ} (hx : x < H) :
    x ∈ (s.cut T H N).A ↔ x ∈ s.A := by
  constructor
  · rintro (⟨_,hx'⟩|hx'|⟨hn,_⟩)
    · exact hx'
    · exact (a.tail x (g.sub hx').1).mpr (g.sub hx').2
    exact (not_lt.mpr g.last (hn.trans hx)).elim
  exact fun ha => .inl ⟨hx,ha⟩

theorem cut_extends : Extends s (s.cut T H N) :=
  ⟨(g.high.trans_le g.last).le,le_rfl,fun _ _ => rfl,
    fun _ hx => a.below g (hx.trans_lt g.high),fun _ hi hl => (not_lt.mpr hi hl).elim⟩

theorem cut_valid (hb0 : b ≤ s.R) (choice : ∀ J : Set ℕ, ∀ j ≥ h,
    (∀ i < s.count, i ∈ J → k i ≤ j) → b ∈ s.live J ∨ l ≤ j) :
    (s.cut T H N).Valid h k := by
  let t := s.cut T H N
  have ext : s.Extends t := a.cut_extends g
  have sub : t.A ⊆ s.A := by
    rintro x (⟨_,hx⟩|hx|⟨hn,hx⟩)
    · exact hx
    · exact (a.tail x (g.sub hx).1).mpr (g.sub hx).2
    exact (a.tail x (ext.cutoff.trans_lt hn)).mpr hx
  change t.Valid h k
  have hz := (ext.same 0 (Nat.zero_le _)).mpr a.zero
  refine ⟨a.ord,?_,hz,?_,a.distinct,fun x hx => a.partition x (sub hx),a.separated,?_⟩
  · intro x hx
    exact ⟨fun h => (a.tail x (ext.cutoff.trans_lt hx)).mp (sub h),
      fun h => .inr (.inr ⟨hx,h⟩)⟩
  · intro i hi
    obtain ⟨h1,h2,h3,h4⟩ := a.marks i hi
    exact ⟨h1,h2.trans ext.cutoff,(ext.same _ h2).mpr h3,h4⟩
  intro J j hj hi n
  rcases lt_or_ge n H with hn|hn
  · exact (a.cover J j hj hi n).restrict
      (fun _ hx h => ⟨(a.below g (hx.trans_lt hn)).mpr h.1,h.2⟩)
  have hT : T ⊆ t.live J :=
    fun x hx => ⟨.inr (.inl hx),a.unmarked (g.sub hx).1 J⟩
  have ht : 0 ∈ t.live J := (ext.fixed J (Nat.zero_le _)).mpr (a.zero_live J)
  rcases choice J j hj hi with h|h
  · have hb : b ∈ t.live J := (ext.fixed J hb0).mpr h
    exact ((g.base n hn).map_set (Set.insert_subset hb hT)).longer ht hj
  exact ((g.extra n hn).map_set hT).longer ht h

omit a in
theorem cut_omission {J : Set ℕ} (hs : s.live J ⊆ S) :
    ¬ Rep ((s.cut T H N).live J) (l-1) N := by
  intro r
  apply g.omission
  apply r.restrict
  intro x hx hx'
  rcases hx'.1 with ⟨hl,ha⟩|ht|⟨hg,_⟩
  · exact .inl ⟨hl,hs ⟨ha,hx'.2⟩⟩
  · exact .inr ht
  exact (not_lt.mpr hx hg).elim

end Valid
end
end GrekosOrderGrowth.Stage
