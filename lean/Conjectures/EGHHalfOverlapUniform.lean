import Conjectures.EGHHalfOverlapBoxes

/-! Cinna Davis's rectangle proof of Erdős–Galvin–Hajnal Problem 11,
including the odd-width trimming in the existence range. -/

namespace EGHHalfOverlap
open Cardinal Set
open scoped Classical
noncomputable section

def Proper {V C : Type} (E : Set (Finset V)) (c : V → C) : Prop :=
  ∀ e ∈ E, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v

variable {I K V : Type} [LinearOrder I] [LinearOrder K] (d : SquareBracket.Frame I K)
variable (e : V ≃ K × I)

def Layer (F : K → K → Finset I) (B : K → K → Finset V) (n : ℕ) :=
  {P | ∃ x y, x < y ∧ (F x y).card = n ∧ B x y = P}

include d in
lemma layer_size {F : K → K → Finset I} (hF : Covers F)
    {B : K → K → Finset V} {r n : ℕ} (hn : n < r)
    (hb : ∀ x y, x < y → (F x y).card = n →
      B x y ⊆ box e x y (F x y) ∧ (B x y).card = r) :
    #(Layer F B n) = #K := by
  have hk : ℵ₀ ≤ #K := d.inf.trans (by rw [d.suc];exact Order.le_succ _)
  have hv : #V = #K := by
    rw [Cardinal.mk_congr e,mk_prod,lift_id,lift_id,mul_eq_max hk d.inf,max_eq_left]
    rw [d.suc]
    exact Order.le_succ _
  have : Infinite V := aleph0_le_mk_iff.mp (hk.trans_eq hv.symm)
  have hv' : #(Layer F B n) ≤ #K := (mk_set_le _).trans_eq ((mk_finset_of_infinite _).trans hv)
  apply hv'.antisymm
  by_contra! hl
  rw [d.suc,Order.lt_succ_iff] at hl
  choose x y hxy hs he using fun P : Layer F B n => P.property
  obtain ⟨q,hq⟩ := d.dominate hl x
  obtain ⟨_,hh⟩ := common_color d (C := Unit) (by
    simpa using one_lt_aleph0.trans_le d.inf) hF (fun _ => ())
  obtain ⟨u,v,hq',huv,hf,_⟩ := hh n q
  let P : Layer F B n := ⟨B u v,u,v,huv,hf,rfl⟩
  have hne : ¬(u = x P ∧ v = y P) := fun h => hq'.not_ge (h.1.trans_le (hq _).le)
  have h := overlap e huv (hxy P) hne (hb u v huv hf).1 (hb _ _ (hxy P) (hs P)).1
  rw [he] at h
  change (B u v ∩ B u v).card ≤ _ at h
  rw [Finset.inter_self,(hb u v huv hf).2,hf] at h
  exact hn.not_ge h

include d e in
theorem uniform {F : K → K → Finset I} (hF : Covers F)
    {r n : ℕ} (hr : 3 ≤ r) (hn : n < r) (h : r ≤ 2*n) :
    ∃ E : Set (Finset V), #E = #K ∧ (∀ P ∈ E, P.card = r) ∧
      (∀ P ∈ E, ∀ Q ∈ E, P ≠ Q → (P ∩ Q).card ≤ n) ∧
      (∃ c : V → I, Proper E c) ∧
      ∀ C : Type, #C < #I → ¬∃ c : V → C, Proper E c := by
  obtain ⟨B,hb⟩ := trim_exists e h F
  refine ⟨Layer F B n,layer_size d e hF hn hb,?_,?_,?_,?_⟩
  · rintro P ⟨x,y,hxy,hs,rfl⟩
    exact (hb _ _ hxy hs).2
  · rintro P ⟨x,y,hxy,hs,rfl⟩ Q ⟨u,v,huv,ht,rfl⟩ hne
    have hm : ¬(x = u ∧ y = v) := by rintro ⟨rfl,rfl⟩;exact hne rfl
    exact (overlap e hxy huv hm (hb _ _ hxy hs).1 (hb _ _ huv ht).1).trans_eq hs
  · refine ⟨fun p => (e p).2,?_⟩
    rintro P ⟨x,y,hxy,hs,rfl⟩
    exact proper_columns e hxy (hb _ _ hxy hs).1 (by rw [(hb _ _ hxy hs).2];exact hr)
  · rintro C hc ⟨f,hf⟩
    obtain ⟨c,hc'⟩ := common_color d hc hF (fun p => f (e.symm p))
    have : Nonempty K := mk_ne_zero_iff.mp (by
      rw [d.suc]
      exact (aleph0_pos.trans_le (d.inf.trans (Order.le_succ _))).ne')
    obtain ⟨x,y,_,hxy,hs,hh⟩ := hc' n (Classical.arbitrary K)
    have mono : ∀ p ∈ B x y, f p = c := by
      intro p hp
      obtain ⟨hx,hp'⟩ := (mem_box e).mp ((hb _ _ hxy hs).1 hp)
      obtain ⟨h₁,h₂⟩ := hh _ hp'
      rcases hx with ex|ey
      · rw [← ex] at h₁
        simpa using h₁
      · rw [← ey] at h₂
        simpa using h₂
    obtain ⟨p,hp,q,hq,hne⟩ := hf _ ⟨x,y,hxy,hs,rfl⟩
    exact hne ((mono _ hp).trans (mono _ hq).symm)

end
end EGHHalfOverlap
