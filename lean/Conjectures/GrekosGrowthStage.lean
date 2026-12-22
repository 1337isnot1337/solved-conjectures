import Conjectures.GrekosGrowthAdd
import Conjectures.GrekosGrowthOmission

/-! At each new stage force a gap at every current mark, then one
more gap before any deletion. Every gap is beyond the old cutoff. -/

namespace GrekosOrderGrowth
noncomputable section

def BlockSupply (h : ℕ) : Prop :=
  ∀ {P : Set ℕ} {m : ℕ}, Ordinary P h m → ∀ R : ℕ,
    ∃ Q X M b, NewBlock P Q h m R X M b

def GapSupply (h : ℕ) : Prop :=
  ∀ {P S : Set ℕ} {m l b R : ℕ}, Ordinary P h m → P ⊆ S → h ≤ l → l ≤ 2*h-2 →
    b ≤ R → (l=h ∧ b=0) ∨ Separated S h m b → ∃ T H N, Gap P S T h l m R b H N

namespace Stage

def Missing (s : Stage) (J : Set ℕ) (l R : ℕ) : Prop :=
  ∃ n > R, n ≤ s.R ∧ ¬ Rep (s.live J) (l-1) n

variable {s t : Stage} {h j R : ℕ} {k : ℕ → ℕ} {J : Set ℕ}

theorem Missing.persist (m : s.Missing J j R) (e : s.Extends t) : t.Missing J j R := by
  obtain ⟨n,hn,hx,hm⟩ := m
  exact ⟨n,hn,hx.trans e.cutoff,fun r => hm
    (r.restrict fun _ hy => (e.fixed J (hy.trans hx)).mp)⟩

theorem Valid.keep (a : s.Valid h k) (hi : j < s.count) (hJ : j ∉ J) :
    s.b j ∈ s.live J := by
  refine ⟨(a.marks j hi).2.2.1,?_⟩
  intro i hi' h
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact (a.distinct i j hij hi).ne
  · exact (hJ h).elim
  exact (a.distinct j i hji hi').ne'

theorem Valid.single (a : s.Valid h k) (supply : GapSupply h)
    (hj : j < s.count) (hk : h ≤ k j ∧ k j ≤ 2*h-2) :
    ∃ t, t.Valid h k ∧ s.Extends t ∧ t.count = s.count ∧ t.Missing {j} (k j) s.R := by
  have hb := (a.marks j hj).2.1
  obtain ⟨T,H,N,g⟩ := supply a.ord (show s.P ⊆ s.rest j from fun _ hx => .inl hx)
    hk.1 hk.2 hb (.inr (a.separated j hj))
  refine ⟨s.cut T H N,a.cut_valid g hb ?_,a.cut_extends g,rfl,N,
    g.high.trans_le g.last,le_rfl,Valid.cut_omission g (a.live_subset j hj)⟩
  intro J l _ hi
  by_cases h : j ∈ J
  · exact .inr (hi j hj h)
  exact .inl (a.keep hj h)

theorem Valid.all_marks (a : s.Valid h k) (supply : GapSupply h)
    (hk : ∀ i, h ≤ k i ∧ k i ≤ 2*h-2) (j : ℕ) (hj : j ≤ s.count) :
    ∃ t, t.Valid h k ∧ s.Extends t ∧ t.count = s.count ∧
      ∀ i < j, t.Missing {i} (k i) s.R := by
  induction j with
  | zero => exact ⟨s,a,.refl _,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ j ih =>
    obtain ⟨u,b,e,c,m⟩ := ih (by omega)
    obtain ⟨t,v,f,o,N,hn,ht,hg⟩ := b.single supply (by omega : j < u.count) (hk j)
    refine ⟨t,v,e.trans f,o.trans c,?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hx|rfl
    · exact (m i hx).persist f
    exact ⟨N,e.cutoff.trans_lt hn,ht,hg⟩

structure Later (s t : Stage) (h : ℕ) (k : ℕ → ℕ) : Prop extends s.Extends t where
  step : t.count = s.count+1
  grow : s.R < t.R
  marks_miss : ∀ i < t.count, t.Missing {i} (k i) s.R
  basic : t.Missing ∅ h s.R

theorem Valid.later (a : s.Valid h k) (block : BlockSupply h) (supply : GapSupply h)
    (hh : 3 ≤ h) (hk : ∀ i, h ≤ k i ∧ k i ≤ 2*h-2) :
    ∃ t, t.Valid h k ∧ Later s t h k := by
  obtain ⟨Q,X,M,b,d⟩ := block a.ord s.R
  have e := add_extends d
  obtain ⟨u,v,f,c,g⟩ := (add_valid a d).all_marks supply hk (s.count+1) le_rfl
  obtain ⟨T,H,N,w⟩ := supply v.ord (Set.subset_univ _) le_rfl (by omega)
    (Nat.zero_le u.R) (.inl ⟨rfl,rfl⟩)
  have r := e.trans f
  have y : (u.cut T H N).Valid h k :=
    v.cut_valid w (Nat.zero_le _) (fun _ _ hl _ => .inr hl)
  refine ⟨_,y,⟨r.trans (v.cut_extends w),c,r.cutoff.trans_lt (w.high.trans_le w.last),?_,
    N,r.cutoff.trans_lt (w.high.trans_le w.last),le_rfl,
    Valid.cut_omission w (Set.subset_univ _)⟩⟩
  intro i hi
  have hi' : i < s.count+1 := hi.trans_eq c
  obtain ⟨n,hn,hl,hm⟩ := (g i hi').persist (v.cut_extends w)
  exact ⟨n,e.cutoff.trans_lt hn,hl,hm⟩

end Stage
end
end GrekosOrderGrowth
