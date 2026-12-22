import Conjectures.SquareBracketSpan

/-! The negative square-bracket theorem at successors of infinite regular cardinals.
This is a version of the walk and oscillation argument of A. Rinot and S. Todorčević,
Fundamenta Mathematicae 220 (2013), 119–128, DOI 10.4064/fm220-2-2.
We use closures under explicit witness functions and only the square conclusion. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

namespace Frame
variable [OrderBot I] [WellFoundedLT I] [WellFoundedLT K] (d : Frame I K)
variable {A S : Set K} {δ a b : K} {l : ℕ}
variable [OrderBot K]

def osc (a b : K) : ℕ := runs false (d.word a b (d.lows a b))
def select (a b : K) : K := (d.tr a b)[addr (d.osc a b)]?.getD ⊥

omit [OrderBot K] in
lemma lows_le {x b : K} (h : x < b) : ∀ u ∈ d.lows x b, u ≤ x := by
  induction b using WellFounded.induction
      (wellFounded_lt : WellFounded ((· < ·) : K → K → Prop)) with
  | h b ih =>
    have hv : d.low x b ≤ x := d.low_le fun _ hx => (d.early_lt h hx).le
    rw [(d.formulas h).2.1]
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
    apply max_le hv
    rcases (d.spec h).1.eq_or_lt with eq|lt
    · rw [← eq,(d.zero _).2] at hz
      contradiction
    exact ih _ (d.spec h).2.1 lt z hz

omit [OrderBot K] in
lemma choose_lower (hd : d.Nice A S δ) (h : d.Valid A S δ l a b) {q : K} (hq : q < δ) :
    ∃ x ∈ A, q < x ∧ x < δ ∧ q < d.low x δ ∧
      d.vals x (d.lows δ b) = d.vals a (d.lows δ b) := by
  obtain ⟨g,hg,hg'⟩ := hd.tall.raise d hq
  obtain ⟨u,hu,hu'⟩ := d.above hd.tall hg
  obtain ⟨v,hv,hle,hL⟩ := listBound (d.lows_lt hd.tall h.2.2.2.1.le) (max_lt hu hg)
  have hm := hd.pick v hv v le_rfl _ hL (d.vals a (d.lows δ b)) [] ⊥ 0
  obtain ⟨x,⟨hx,hx',he⟩,hx''⟩ := (hm a ⟨h.1,hv.trans h.2.2.1,rfl⟩ h.2.2.1.le).1
  obtain ⟨hu'',hg''⟩ := max_lt_iff.mp (hle.trans_lt hx')
  exact ⟨x,hx,hg'.trans hg'',hx'',hg'.trans_le (hu' _ hu'' hx''),he⟩

lemma realize {x q : K} (hx : q < x) (hx' : x < δ) (hq : q < d.low x δ)
    {j : ℕ} (h : d.Captures A S δ l j x q)
    (hj : addr (1+j+d.osc x δ) = l) :
    ∃ y ∈ A, x < y ∧ d.select x y ∈ S := by
  obtain ⟨y,hy,hy',ht,h₁,h₂,hr⟩ := h
  obtain ⟨he,he'⟩ := d.split hx' hy'.le (fun u hu =>
    ⟨(h₁ u hu).trans_lt hx,(h₁ u hu).trans_lt hq⟩)
  have hh : d.word x y (d.lows x δ) = d.word x δ (d.lows x δ) := by
    refine d.word_congr rfl (List.map_inj_left.mpr ?_)
    intro u hu
    have hu' := hq.trans_le (d.above_low hx' _ hu)
    have hle := d.lows_le hx' u hu
    exact h₂ u hu' (hle.trans_lt hx')
  have ho : d.osc x y = 1+j+d.osc x δ := by
    have heq : d.word x y (d.lows x y) =
        d.word x y (d.lows δ y) ++ d.word x y (d.lows x δ) := by
      rw [he'];exact List.map_append
    unfold osc
    rw [heq,hh,hr]
  refine ⟨y,hy,hx'.trans hy',?_⟩
  unfold select
  rw [ho,hj,he,(d.formulas hx').1]
  exact picked (ht.endpt _)

theorem hits (A : Set K) (ha : #A = #K) (hs : Often I S) :
    ∃ x ∈ A, ∃ y ∈ A, x < y ∧ d.select x y ∈ S := by
  obtain ⟨δ,hδ,hd⟩ := d.nice_exists hs A
  obtain ⟨b,hb,hb'⟩ := d.unbounded ha δ
  let l := (d.tr δ b).length
  have hv : d.Valid A S δ l b b :=
    ⟨hb,hb,hb',hb',d.tr δ b,[],δ,rfl,rfl,hδ⟩
  obtain ⟨a,y,h',_,q,hq,hcap⟩ := d.span hd hv (2^l*3)
  obtain ⟨x,hx,h₁,h₂,h₃,he⟩ := d.choose_lower hd h' hq
  obtain ⟨j,hj,hh⟩ := address l (d.osc x δ)
  exact ⟨x,hx,d.realize h₁ h₂ h₃ (hcap x he j hj) hh⟩

include d in
theorem strong : ∃ c : K → K → K, ∀ A : Set K, #A = #K → ∀ i,
    ∃ x ∈ A, ∃ y ∈ A, x < y ∧ c x y = i := by
  obtain ⟨p,hp⟩ := d.partition
  exact ⟨fun x y => p (d.select x y),fun A ha i => d.hits A ha (hp i)⟩

end Frame

theorem successor_regular (κ : Cardinal.{0}) (h : κ.IsRegular) :
    let X := (Order.succ κ).ord.ToType
    ∃ c : X → X → X, ∀ A : Set X, #A = #X → ∀ i,
      ∃ x ∈ A, ∃ y ∈ A, x < y ∧ c x y = i := by
  have hu : Nonempty κ.ord.ToType := mk_ne_zero_iff.mp (by rw [mk_ord_toType];exact h.pos.ne')
  have hv : Nonempty (Order.succ κ).ord.ToType := mk_ne_zero_iff.mp
    (by rw [mk_ord_toType];exact (h.pos.trans (Order.lt_succ _)).ne')
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let := WellFoundedLT.toOrderBot (Order.succ κ).ord.ToType
  exact (initial κ h).strong

end
end SquareBracket
