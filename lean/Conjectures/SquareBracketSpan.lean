import Conjectures.SquareBracketRuns

/-! Realize a finite interval of oscillations with a common lower endpoint restriction. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

namespace Frame
variable [OrderBot I] [WellFoundedLT I] [WellFoundedLT K] (d : Frame I K)
variable {A S : Set K} {δ a b : K} {l : ℕ}

lemma advance_one (hd : d.Nice A S δ) (h : d.Valid A S δ l a b) (c : Bool) :
    let L := d.lows δ b
    ∃ a' b' W, d.Valid A S δ l a' b' ∧
      (∀ z, d.vals z (d.lows δ b') = d.vals a' (d.lows δ b') → d.vals z L = d.vals a L) ∧
      d.word a' b' (d.lows δ b') = d.word a b L ++ W ∧ W ≠ [] ∧ ∀ v ∈ W, v = c := by
  intro L
  obtain ⟨a',b',U,hv,ha,hb,he,hU,hc⟩ := d.extend hd h c
  refine ⟨a',b',d.word a' b' U,hv,?_,?_,by simpa [word] using hU,?_⟩
  · intro z hz
    refine Eq.trans ?_ ha
    apply List.map_inj_left.mpr
    intro x hx
    exact val_eq hz x (by rw [he];exact List.mem_append_left _ hx)
  · rw [he,← d.word_congr ha hb]
    exact List.map_append
  · intro v hv'
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv'
    exact hc x hx

variable {n : ℕ}

lemma advance (hd : d.Nice A S δ) (h : d.Valid A S δ l a b)
    (hr : Ready (d.word a b (d.lows δ b)) n) :
    ∃ a' b', d.Valid A S δ l a' b' ∧ Ready (d.word a' b' (d.lows δ b')) (n+1) ∧
      ∀ z, d.vals z (d.lows δ b') = d.vals a' (d.lows δ b') →
        d.vals z (d.lows δ b) = d.vals a (d.lows δ b) := by
  obtain ⟨x,y,W,hxy,hp,he,hw,h₁⟩ := d.advance_one hd h true
  obtain ⟨x',y',W',hv,hp',he',hw',h₂⟩ := d.advance_one hd hxy false
  refine ⟨x',y',hv,?_,fun z hz => hp z (hp' z hz)⟩
  rw [he',he,List.append_assoc]
  exact hr.plus (pair_ready hw hw' h₁ h₂)

lemma start (hd : d.Nice A S δ) (h : d.Valid A S δ l b b) :
    ∃ x y, d.Valid A S δ l x y ∧ Ready (d.word x y (d.lows δ y)) 1 := by
  obtain ⟨x,y,W,hxy,_,he,hw,h₁⟩ := d.advance_one hd h false
  refine ⟨x,y,hxy,?_⟩
  rw [he]
  apply pair_ready _ hw _ h₁
  · simpa [word] using d.nonempty h.2.2.1
  · intro v hv
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
    simp [bit]

def Captures (A S : Set K) (δ : K) (l n : ℕ) (z : K) (q : K) : Prop :=
  ∃ y ∈ A, δ < y ∧ Target S l (d.tr δ y ++ [δ]) ∧
    (∀ x ∈ d.lows δ y, x ≤ q) ∧ (∀ x, q < x → x < δ → d.rank y x = d.rank δ x) ∧
    Ready (d.word z y (d.lows δ y)) (1+n)

lemma Captures.mono {d : Frame I K} {z q q' : K} (h : d.Captures A S δ l n z q)
    (hh : q ≤ q') : d.Captures A S δ l n z q' := by
  obtain ⟨y,hy,hy',ht,h₁,h₂,h₃⟩ := h
  exact ⟨y,hy,hy',ht,fun _ hx => (h₁ _ hx).trans hh,
    fun _ hx => h₂ _ (hh.trans_lt hx),h₃⟩

lemma capture (hd : d.Nice A S δ) (h : d.Valid A S δ l a b)
    (hr : Ready (d.word a b (d.lows δ b)) (1+n)) :
    ∃ q < δ, ∀ z, d.vals z (d.lows δ b) = d.vals a (d.lows δ b) →
      d.Captures A S δ l n z q := by
  obtain ⟨g,hg,hg'⟩ := d.coincide hd.tall h.2.2.2.1.le
  obtain ⟨q,hq,hq',hl⟩ := listBound (d.lows_lt hd.tall h.2.2.2.1.le) hg
  refine ⟨q,hq,fun z hz => ⟨b,h.2.1,h.2.2.2.1,h.2.2.2.2,hl,
    fun _ hx => hg' _ (hq'.trans_lt hx),?_⟩⟩
  rwa [d.word_congr (b := b) hz rfl]

theorem span (hd : d.Nice A S δ) (h : d.Valid A S δ l b b) (m : ℕ) :
    ∃ a' y, d.Valid A S δ l a' y ∧ Ready (d.word a' y (d.lows δ y)) (1+m) ∧
    ∃ q < δ, ∀ z, d.vals z (d.lows δ y) = d.vals a' (d.lows δ y) →
      ∀ j ≤ m, d.Captures A S δ l j z q := by
  induction m with
  | zero =>
    obtain ⟨x,y,hv,hr⟩ := d.start hd h
    obtain ⟨q,hq,hc⟩ := d.capture (n := 0) hd hv hr
    exact ⟨x,y,hv,hr,q,hq,fun z hz j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ hc z hz⟩
  | succ m ih =>
    obtain ⟨x,y,hv,hr,q,hq,hcap⟩ := ih
    obtain ⟨x',y',hv',hr',hp⟩ := d.advance hd hv hr
    obtain ⟨r,hr'',hc⟩ := d.capture (n := m+1) hd hv' hr'
    refine ⟨x',y',hv',hr',max q r,max_lt hq hr'',fun z hz j hj => ?_⟩
    rcases hj.eq_or_lt with rfl|h'
    · exact (hc z hz).mono (le_max_right _ _)
    · exact (hcap z (hp z hz) j (Nat.le_of_lt_succ h')).mono (le_max_left _ _)

end Frame

end
end SquareBracket
