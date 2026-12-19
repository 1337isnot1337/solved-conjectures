import Conjectures.SquareBracketSelection

/-! Extend the lower trace by a nonempty block of equal or unequal ranks. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

namespace Frame
variable [OrderBot I] [WellFoundedLT I] [WellFoundedLT K] (d : Frame I K)
variable {A S : Set K} {δ a b : K} {l : ℕ}

theorem lift_values {g : K} (hg : Tall I g) (hf : Reflects (d.liftTest A) g)
    (ha : a ∈ A) (h : g < a) {L : List K} (hL : ∀ x ∈ L, x < g)
    (y : K) (i : I) :
    ∃ z ∈ A, y < z ∧ d.vals z L = d.vals a L ∧ ∀ x, g ≤ x → x ≤ y → i < d.rank z x := by
  obtain ⟨u,hu,he⟩ := d.coincide hg h.le
  obtain ⟨v,hv,hv'⟩ := d.high hg i
  obtain ⟨w,hw,h₁,h₂⟩ := listBound hL (max_lt hu hv)
  have hm := hf w hw w le_rfl L h₂ (d.vals a L) [] i 0
  have hw' : g ∈ d.liftTest A w w L (d.vals a L) [] i 0 := by
    refine ⟨a,ha,h.le,rfl,fun x hx hx' => ?_⟩
    rw [he x (((le_max_left _ _).trans h₁).trans_lt hx) hx']
    exact hv' x ((le_max_right _ _).trans (h₁.trans hx.le)) hx'
  obtain ⟨q,⟨z,hz,hqz,eq,hx⟩,hyq⟩ := (hm g hw' le_rfl).2 y
  exact ⟨z,hz,hyq.trans_le hqz,eq,fun x hx' hx'' =>
    hx x (hw.trans_le hx') (hx''.trans_lt hyq)⟩

def Valid (A S : Set K) (δ : K) (l : ℕ) (a b : K) : Prop :=
  a ∈ A ∧ b ∈ A ∧ δ < a ∧ δ < b ∧ Target S l (d.tr δ b ++ [δ])

def bit (a b x : K) := decide (d.rank a x = d.rank b x)
def word (a b : K) (L : List K) := L.map (d.bit a b)

lemma word_congr {L : List K} {a' b' : K} (ha : d.vals a' L = d.vals a L)
    (hb : d.vals b' L = d.vals b L) : d.word a' b' L = d.word a b L := by
  exact List.map_inj_left.mpr fun x hx => by unfold bit; rw [val_eq ha _ hx,val_eq hb _ hx]

lemma repeat_point (hd : d.Nice A S δ) (h : d.Valid A S δ l a b) :
    let L := d.lows δ b
    ∃ g < δ, (∀ x ∈ L, x < g) ∧ Tall I g ∧ Reflects (d.liftTest A) g ∧
      ∃ a' b' U, d.Valid A S δ l a' b' ∧ d.vals a' L = d.vals a L ∧
        d.vals b' L = d.vals b L ∧ d.lows δ b' = L ++ U ∧ U ≠ [] ∧
        ∀ x ∈ U, g ≤ x ∧ x < δ ∧ d.rank a' x = d.rank b' x := by
  intro L
  obtain ⟨ha,hb,hda,hdb,ht⟩ := h
  obtain ⟨p,hp,hp'⟩ := d.coincide hd.tall hda.le
  obtain ⟨q,hq,hq'⟩ := d.coincide hd.tall hdb.le
  obtain ⟨u,hu,hu',hL⟩ := listBound (d.lows_lt hd.tall hdb.le) (max_lt hp hq)
  obtain ⟨g,hg,hg',hg₁,hg₂⟩ := hd.many _ hu
  have hLg : ∀ x ∈ L, x < g := fun _ hx => (hL _ hx).trans_lt hg'
  refine ⟨g,hg,hLg,hg₁,hg₂,?_⟩
  obtain ⟨y,hy,hy'⟩ := d.above hd.tall hg
  let k := max g y
  have hk : k < δ := max_lt hg hy
  have hgk : g ≤ k := le_max_left _ _
  let F := d.repeatTest A S k g L (d.vals a L) (d.vals b L) ⊥ l
  have hδ : δ ∈ F := by
    refine ⟨a,ha,b,hb,hda,hdb,rfl,rfl,rfl,ht,
      fun x hx => hy' x ((le_max_right _ _).trans_lt hx),?_⟩
    intro x hx hx'
    have hmax := hu'.trans_lt (hg'.trans_le hx)
    exact (hp' _ ((max_lt_iff.mp hmax).1) hx').trans (hq' _ ((max_lt_iff.mp hmax).2) hx').symm
  have hm : Mirrors δ F := hd.grow k hk g hgk L (fun _ hx => (hLg _ hx).le.trans hgk) _ _ _ _
  obtain ⟨z,⟨a',ha',b',hb',h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩,hz⟩ := (hm _ hδ le_rfl).2 δ
  have he : g ≤ d.low δ z := h₇ _ hk hz
  have hL' : ∀ x ∈ d.lows z b', x < δ ∧ x < d.low δ z := by
    rw [h₅]
    exact fun x hx => ⟨(hLg _ hx).trans hg,(hLg _ hx).trans_le he⟩
  obtain ⟨ht',hl'⟩ := d.split hz h₂.le hL'
  have hT : Target S l (d.tr δ b' ++ [δ]) := by
    rw [ht',(d.formulas hz).1,List.append_assoc,List.cons_append]
    exact h₆.endpt _
  refine ⟨a',b',d.lows δ z,⟨ha',hb',hz.trans h₁,hz.trans h₂,hT⟩,h₃,h₄,
    by rw [hl',h₅],d.nonempty hz,?_⟩
  intro x hx
  have hx' := he.trans (d.above_low hz x hx)
  have hx'' := d.lows_lt hd.tall hz.le x hx
  exact ⟨hx',hx'',h₈ _ hx' (hx''.trans hz)⟩

lemma extend (hd : d.Nice A S δ) (h : d.Valid A S δ l a b) (c : Bool) :
    let L := d.lows δ b
    ∃ a' b' U, d.Valid A S δ l a' b' ∧ d.vals a' L = d.vals a L ∧
      d.vals b' L = d.vals b L ∧ d.lows δ b' = L ++ U ∧ U ≠ [] ∧
      ∀ x ∈ U, d.bit a' b' x = c := by
  intro L
  obtain ⟨g,hg,hL,ht,hf,a',b',U,hv,ha,hb,he,hU,hx⟩ := d.repeat_point hd h
  cases c with
  | true =>
    exact ⟨a',b',U,hv,ha,hb,he,hU,fun x hx' => decide_eq_true (hx x hx').2.2⟩
  | false =>
    obtain ⟨i,hi⟩ := listWeak (d.vals b' U)
    obtain ⟨z,hz,hδ,ha',hbig⟩ := d.lift_values ht hf h.1 (hg.trans h.2.2.1) hL δ i
    refine ⟨z,b',U,⟨hz,hv.2.1,hδ,hv.2.2.2⟩,ha',hb,he,hU,?_⟩
    intro x hx'
    have hh : d.rank b' x ≤ i := hi _ (List.mem_map_of_mem hx')
    exact decide_eq_false (ne_of_gt (hh.trans_lt
      (hbig x (hx _ hx').1 (hx _ hx').2.1.le)))

end Frame

end
end SquareBracket
