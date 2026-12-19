import Conjectures.SquareBracketSteps

/-! Upper and lower traces. Local coherence near points of large cofinality suffices. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

namespace Frame
variable [OrderBot I] [WellFoundedLT I] [WellFoundedLT K] (d : Frame I K)

def data (a : K) : K → List K × List K × I :=
  wellFounded_lt.fix fun b f =>
    if h : a < b then
      let r := f (d.step a b) (d.spec h).2.1
      (b :: r.1, d.low a b :: r.2.1.map (max (d.low a b)),max (d.idx a b) r.2.2)
    else ([],[],⊥)

def tr (a b : K) := (d.data a b).1
def lows (a b : K) := (d.data a b).2.1
def rank (b a : K) := (d.data a b).2.2

lemma formulas {a b : K} (h : a < b) :
    d.tr a b = b :: d.tr a (d.step a b) ∧
    d.lows a b = d.low a b :: (d.lows a (d.step a b)).map (max (d.low a b)) ∧
    d.rank b a = max (d.idx a b) (d.rank (d.step a b) a) := by
  have hd : d.data a b = (b :: d.tr a (d.step a b),
      d.low a b :: (d.lows a (d.step a b)).map (max (d.low a b)),
      max (d.idx a b) (d.rank (d.step a b) a)) := by
    conv_lhs => unfold data; rw [WellFounded.fix_eq,dite_eq_left h]
    rfl
  exact ⟨congrArg Prod.fst hd,congrArg (fun z => z.2.1) hd,congrArg (fun z => z.2.2) hd⟩

lemma zero (a : K) : d.tr a a = [] ∧ d.lows a a = [] := by
  have he : d.data a a = ([],[],⊥) := by
    conv_lhs => unfold data; rw [WellFounded.fix_eq,dite_eq_right (lt_irrefl a)]
  exact ⟨congrArg Prod.fst he,congrArg (fun z => z.2.1) he⟩

lemma nonempty {a b : K} (h : a < b) : d.lows a b ≠ [] := by
  rw [(d.formulas h).2.1]
  exact List.cons_ne_nil _ _

lemma above_low {a b : K} (h : a < b) : ∀ x ∈ d.lows a b, d.low a b ≤ x := by
  rw [(d.formulas h).2.1]
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hh
  · exact le_rfl
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hh
  exact le_max_left _ _

lemma lows_lt {δ b : K} (ht : Tall I δ) (hb : δ ≤ b) : ∀ x ∈ d.lows δ b, x < δ := by
  induction b using WellFounded.induction (wellFounded_lt : WellFounded ((· < ·) : K → K → Prop)) with
  | h b ih =>
    rcases hb.eq_or_lt with rfl|hb
    · simp [(d.zero _).2]
    rw [(d.formulas hb).2.1]
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hh
    · exact d.low_lt ht hb
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hh
    exact max_lt (d.low_lt ht hb) (ih _ (d.spec hb).2.1 (d.spec hb).1 y hy)

lemma split {a δ b : K} (ha : a < δ) (hb : δ ≤ b)
    (hl : ∀ x ∈ d.lows δ b, x < a ∧ x < d.low a δ) :
    d.tr a b = d.tr δ b ++ d.tr a δ ∧ d.lows a b = d.lows δ b ++ d.lows a δ := by
  induction b using WellFounded.induction (wellFounded_lt : WellFounded ((· < ·) : K → K → Prop)) with
  | h b ih =>
    rcases hb.eq_or_lt with rfl|hb
    · simp [(d.zero _).1,(d.zero _).2]
    rw [(d.formulas hb).2.1] at hl
    have he := hl _ List.mem_cons_self
    obtain ⟨hs,hlow⟩ := d.step_eq ha hb he.1
    have hsm : ∀ x ∈ d.lows δ (d.step δ b), x < a ∧ x < d.low a δ := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := hl (max (d.low δ b) x) (List.mem_cons_of_mem _ (List.mem_map_of_mem hx))
      exact ⟨(le_max_right _ _).trans_lt h₁,(le_max_right _ _).trans_lt h₂⟩
    obtain ⟨htr,hl'⟩ := ih _ (d.spec hb).2.1 (d.spec hb).1 hsm
    have m : (d.lows a δ).map (max (d.low δ b)) = d.lows a δ := by
      apply List.map_congr_left (g := id) (l := d.lows a δ) (fun x hx =>
        max_eq_right (he.2.le.trans (d.above_low ha x hx))) |>.trans
      exact List.map_id _
    rw [(d.formulas (ha.trans hb)).1,(d.formulas (ha.trans hb)).2.1,
      (d.formulas hb).1,(d.formulas hb).2.1,hs,hlow,htr,hl',List.map_append,m]
    exact ⟨rfl,rfl⟩

lemma high {δ : K} (ht : Tall I δ) (t : I) :
    ∃ g < δ, ∀ x, g ≤ x → x < δ → t < d.rank δ x := by
  obtain ⟨g,hg,he⟩ := d.approach ht t
  refine ⟨g,hg,fun x hx hx' => ?_⟩
  rw [(d.formulas hx').2.2]
  exact (he x hx hx').trans_le (le_max_left _ _)

lemma coincide {δ b : K} (ht : Tall I δ) (hb : δ ≤ b) :
    ∃ g < δ, ∀ x, g < x → x < δ → d.rank b x = d.rank δ x := by
  induction b using WellFounded.induction (wellFounded_lt : WellFounded ((· < ·) : K → K → Prop)) with
  | h b ih =>
    rcases hb.eq_or_lt with rfl|hb
    · obtain ⟨g,hg⟩ := ht.start d
      exact ⟨g,hg,fun _ _ _ => rfl⟩
    obtain ⟨g,hg,he⟩ := ih _ (d.spec hb).2.1 (d.spec hb).1
    obtain ⟨u,hu,h'⟩ := d.high ht (d.idx δ b)
    refine ⟨max g (max u (d.low δ b)),max_lt hg (max_lt hu (d.low_lt ht hb)),?_⟩
    intro x hx hδ
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hx
    obtain ⟨hx',hl⟩ := max_lt_iff.mp h₂
    have e := (d.step_eq hδ hb hl).1
    have e' : d.idx x b = d.idx δ b := congrArg (d.code b) e
    rw [(d.formulas (hδ.trans hb)).2.2,e,e',he x h₁ hδ,max_eq_right (h' _ hx'.le hδ).le]

end Frame

end
end SquareBracket
