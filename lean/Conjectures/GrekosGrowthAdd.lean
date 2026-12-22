import Conjectures.GrekosGrowthState

/-! Introducing a new mark preserves all old representations below
the block. Beyond the block, use ordinary terms alone. -/

namespace GrekosOrderGrowth.Stage
noncomputable section

variable {s : Stage} {h X M b : ℕ} {k : ℕ → ℕ} {Q : Set ℕ}

def addMark (s : Stage) (Q : Set ℕ) (M b : ℕ) : Stage :=
  ⟨b,M,s.count+1,{x | (x ≤ s.R ∧ x ∈ s.A) ∨ (s.R < x ∧ x ∈ Q) ∨ x = b},Q,
    fun i => if i = s.count then b else s.b i⟩

theorem add_extends (d : NewBlock s.P Q h s.m s.R X M b) :
    s.Extends (s.addMark Q M b) := by
  have hb := d.high.trans_le d.mark
  refine ⟨hb.le,Nat.le_succ _,fun i hi => ite_eq_right hi.ne,?_,?_⟩
  · intro x hx
    change ((x ≤ s.R ∧ x ∈ s.A) ∨ (s.R < x ∧ x ∈ Q) ∨ x = b) ↔ _
    simp [hx,not_lt.mpr hx,(hx.trans_lt hb).ne]
  intro i hi hl
  have e : i = s.count := le_antisymm (Nat.le_of_lt_succ hl) hi
  simpa [addMark,e] using hb

theorem add_valid (a : s.Valid h k) (d : NewBlock s.P Q h s.m s.R X M b) :
    (s.addMark Q M b).Valid h k := by
  let t := s.addMark Q M b
  have e : s.Extends t := add_extends d
  have hb := d.high.trans_le d.mark
  have at_b : t.b s.count = b := by simp [t,addMark]
  have old (i) (hi : i < s.count) : t.b i = s.b i := e.marks i hi
  change t.Valid h k
  refine ⟨d.ordinary,?_,(e.same _ (Nat.zero_le _)).mpr a.zero,?_,?_,?_,?_,?_⟩
  · intro x hx
    change b < x at hx
    simp [t,addMark,not_le.mpr (hb.trans hx),hb.trans hx,hx.ne']
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
    · obtain ⟨hp,hr,ha,hn⟩ := a.marks i h'
      rw [old i h']
      exact ⟨hp,hr.trans e.cutoff,(e.same _ hr).mpr ha,fun h => hn (d.sub h)⟩
    rw [at_b]
    exact ⟨(Nat.zero_le _).trans_lt hb,le_rfl,.inr (.inr rfl),d.strict⟩
  · intro i j hij hj
    have hi := hij.trans_le (Nat.le_of_lt_succ hj)
    rw [old i hi]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h'|rfl
    · rw [old j h']
      exact a.distinct _ _ hij h'
    rw [at_b]
    exact (a.marks _ hi).2.1.trans_lt hb
  · intro x hx
    rcases hx with ⟨hr,hx⟩|⟨_,hQ⟩|rfl
    · rcases a.partition x hx with hx|⟨j,hj,h⟩
      · exact .inl (d.before x (hr.trans_lt d.high) hx)
      exact .inr ⟨j,hj.trans (Nat.lt_succ_self _),(old j hj).trans h⟩
    · exact .inl hQ
    exact .inr ⟨s.count,Nat.lt_succ_self _,at_b⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
    · rw [old i h']
      apply (a.separated i h').shrink _ d.multiple
      rintro x (hx|⟨j,hj,hne,rfl⟩)
      · exact .inl (d.sub hx)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
      · exact .inr ⟨j,hj,hne,(old j hj).symm⟩
      rw [at_b]
      exact .inl d.good
    rw [at_b]
    apply d.sep.shrink _ (dvd_refl _)
    rintro x (hx|⟨j,hj,hne,rfl⟩)
    · exact .inr hx
    have hj' := lt_of_le_of_ne (Nat.le_of_lt_succ hj) hne
    rw [old j hj']
    exact .inl (a.marks j hj').2.1
  intro J l hl hc n
  rcases lt_or_ge n X with hn|hn
  · apply (a.cover J l hl (fun i hi => hc i (hi.trans (Nat.lt_succ_self _))) n).restrict
    intro x hx hx'
    have hlx := hx.trans_lt hn
    constructor
    · rcases le_or_gt x s.R with hr|hr
      · exact (e.same _ hr).mpr hx'.1
      exact .inr (.inl ⟨hr,d.before x hlx ((a.tail _ hr).mp hx'.1)⟩)
    intro i hi hi'
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
    · rw [old i h']
      exact hx'.2 i h' hi'
    rw [at_b]
    exact (hlx.trans_le d.mark).ne'
  have hz : 0 ∈ t.live J := by
    refine ⟨(e.same _ (Nat.zero_le _)).mpr a.zero,?_⟩
    intro i hi _
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
    · rw [old i h']
      exact (a.marks _ h').1.ne'
    rw [at_b]
    exact (Nat.zero_le _ |>.trans_lt hb).ne'
  refine Rep.longer ((d.cover n hn).map_set ?_) hz hl
  rintro x ⟨hr,hx⟩
  refine ⟨.inr (.inl ⟨hr,hx⟩),?_⟩
  intro i hi _
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
  · rw [old i h']
    exact ((a.marks _ h').2.1.trans_lt hr).ne
  rw [at_b]
  exact fun he => d.strict (he.symm ▸ hx)

end
end GrekosOrderGrowth.Stage
