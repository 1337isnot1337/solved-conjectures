import Conjectures.UnavoidableScale
import Conjectures.UnavoidableUpper
import Conjectures.UnavoidableEstimates
import Conjectures.UnavoidableHosts
import Mathlib.Order.Lattice.Nat

/-! The dense range of the unavoidable hypergraph problem. The two
constants work simultaneously for every permitted edge count once the
order is sufficiently large. -/

namespace UnavoidableDense
open Finset Filter UnavoidableEstimates UnavoidablePartite
open scoped Classical
noncomputable section

variable {r n e h : ℕ}

/-- Copies are injective on vertices. Only edges must be preserved. -/
def Unavoidable (r n e : ℕ) {A : Type} (H : Finset (Finset A)) : Prop :=
  (∀ E ∈ H, E.card = r) ∧
  ∀ S : Finset (Finset (Fin n)), (∀ E ∈ S, E.card = r) → S.card = e →
    ∃ f : A ↪ Fin n, ∀ E ∈ H, E.map f ∈ S

/-- Edge counts of finite simple unavoidable hypergraphs. The definition
allows isolated vertices, including in the test hosts. -/
def sizes (r n e : ℕ) : Set ℕ :=
  {h | ∃ (A : Type) (_ : Fintype A) (H : Finset (Finset A)),
    H.card = h ∧ Unavoidable r n e H}

def un (r n e : ℕ) := sSup (sizes r n e)

theorem active (hh : h ∈ sizes r n e) :
    ∃ (A : Type) (_ : Fintype A) (H : Finset (Finset A)),
      H.card = h ∧ Unavoidable r n e H ∧ (∀ a : A, ∃ E ∈ H, a ∈ E) := by
  obtain ⟨A,inst,H,rfl,hu,hw⟩ := hh
  let p (a : A) := ∃ E ∈ H, a ∈ E
  let f := Function.Embedding.subtype p
  let F := fun E : Finset A => E.subtype p
  have left : ∀ E ∈ H, (F E).map f = E :=
    fun E hE => subtype_map_of_mem fun _ hx => ⟨E,hE,hx⟩
  have inj : Set.InjOn F H := by
    intro E he E' he' heq
    exact (left E he).symm.trans ((congrArg (Finset.map f) heq).trans (left E' he'))
  refine ⟨Subtype p,inferInstance,H.image F,card_image_of_injOn inj,⟨?_,?_⟩,?_⟩
  · intro E hE
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hE
    rw [← card_map (f:=f), left T hT, hu T hT]
  · intro S hS hcard
    obtain ⟨g,hg⟩ := hw S hS hcard
    refine ⟨f.trans g,?_⟩
    intro E hE
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hE
    rw [← Finset.map_map, left T hT]
    exact hg T hT
  · intro a
    obtain ⟨E,hE,ha⟩ := a.property
    exact ⟨F E,mem_image_of_mem F hE,mem_subtype.mpr ha⟩

theorem bounded (he : e ≤ n.choose r) : BddAbove (sizes r n e) := by
  refine ⟨e,?_⟩
  rintro _ ⟨A,inst,H,rfl,hu,hw⟩
  exact (UnavoidableUpper.count hu he hw).1

theorem vertex_bound {A : Type} [Fintype A] {H : Finset (Finset A)}
    (hr : 2 ≤ r) (hn : 2*r ≤ n) (he : e ≤ n.choose r) (he' : 0 < e)
    (hu : Unavoidable r n e H) (ha : ∀ a : A, ∃ E ∈ H, a ∈ E)
    {m b s : ℕ} (hm : 2*r ≤ m) (hs : 2*r ≤ s)
    (cm : Q r * e ≤ (m:ℝ)^r) (cb : Q r * e ≤ (b:ℝ)*(n:ℝ)^(r-1))
    (cs : 2*Q r * e ≤ (n:ℝ)*(s:ℝ)^(r-1)) :
    Fintype.card A ≤ min m (b*s) := by
  have base := UnavoidableHosts.clique_bound ha hu.2 le_rfl he
  have hh := hits (by omega) hn cb
  refine le_min ?_ ?_
  · rcases le_total m n with h|h
    · exact UnavoidableHosts.clique_bound ha hu.2 h (clique hm cm)
    · exact base.trans h
  have hb : 0 < b := by
    by_contra! h
    have hb0 : b = 0 := by omega
    rw [hb0,Nat.zero_mul] at hh
    exact (Nat.mul_pos (show 0 < n by omega) he').not_ge hh
  have hs' : 0 < s := by omega
  rcases le_total n b with h|h
  · exact (base.trans h).trans (Nat.le_mul_of_pos_right _ hs')
  rcases le_total n s with h'|h'
  · exact (base.trans h').trans (Nat.le_mul_of_pos_left _ hb)
  exact UnavoidableHosts.block_bound ha hu.2 (by omega) h hs' h' (blocks (by omega) hs h' cs) hh

/-- The conjectured two-sided estimate in the dense range, including
both fixed multiplicative constants at the ends of the range. -/
theorem dense (hr : 2 ≤ r) {c C ε : ℝ} (hc : 0 < c) (_hC : 0 < C) (hε : 0 < ε) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ᶠ n : ℕ in atTop, ∀ e : ℕ,
      c * (n:ℝ)^(r-1) ≤ e → (e:ℝ) ≤ C * (n:ℝ)^((r:ℝ)-ε) →
      L * target r n e ≤ (un r n e:ℝ) ∧ (un r n e:ℝ) ≤ U * target r n e := by
  obtain ⟨L,hL,lower⟩ := lower_bound hr hc
  obtain ⟨K,hK,scale⟩ := UnavoidableScale.scale_bound hr hc (one_le_Q r)
  have hd : 0 < ε/2 := by positivity
  refine ⟨L,K/(ε/2),hL,div_pos hK hd,?_⟩
  filter_upwards [density_gap (C:=C) r hε,eventually_ge_atTop (2*r),
    eventually_gt_atTop 1] with n gap hn hn'
  intro e lo hi
  have hgap := gap e hi
  have hnp : 0 < n := by omega
  have he' : 0 < e := by
    have : 0 < (e:ℝ) := lt_of_lt_of_le (by positivity) lo
    exact_mod_cast this
  have he : e ≤ n.choose r := by
    have hh : 1 ≤ (n:ℝ)^(ε/2) :=
      Real.one_le_rpow (by exact_mod_cast hn'.le) hd.le
    exact_mod_cast (le_mul_of_one_le_left (show 0 ≤ (e:ℝ) by positivity) hh).trans hgap
  obtain ⟨A,inst,H,_,hu,hsize,hw⟩ := lower n e hn' lo he
  have hex : H.card ∈ sizes r n e := ⟨A,inst,H,rfl,hu,hw⟩
  have hb := bounded he
  refine ⟨hsize.trans (Nat.cast_le.mpr (le_csSup hb hex)),?_⟩
  have attain : un r n e ∈ sizes r n e := Nat.sSup_mem ⟨_,hex⟩ hb
  obtain ⟨B,inst',G,hcard,hg,ha⟩ := active attain
  obtain ⟨m,b,s,hm,hs,cm,cb,cs,hmin⟩ := scale n e hn' lo
  have v := vertex_bound hr hn he he' hg ha hm hs cm cb cs
  have est := UnavoidableUpper.edge_bound hg.1 he hg.2 hn' he' hgap
  rw [hcard] at est
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm]
  exact est.trans ((Nat.cast_le.mpr v).trans hmin)

end
end UnavoidableDense
