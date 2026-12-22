import Conjectures.SquareBracketPartition

/-! Minimal steps chosen by local enumeration. Initial pieces of the enumeration have small size. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

namespace Frame
variable [OrderBot I] (d : Frame I K)

def small (b : K) (t : I) : Set K := {x | x < b ∧ d.code b x ≤ t}

lemma small_card (b : K) (t : I) : #(d.small b t) < #I := by
  let f : d.small b t → Iic t := fun x => ⟨d.code b x.val,x.property.2⟩
  exact (mk_le_of_injective (f := f) (fun x y he =>
    Subtype.ext (d.inj b x.property.1.le y.property.1.le
      (congrArg Subtype.val he)))).trans_lt (d.left t)

variable [WellFoundedLT I]

lemma stepExists (a b : K) (h : a < b) :
    ∃ x, a ≤ x ∧ x < b ∧ ∀ y, a ≤ y → y < b → d.code b x ≤ d.code b y := by
  obtain ⟨x,hx,hm⟩ := (InvImage.wf (d.code b) wellFounded_lt).has_min
    (Ico a b) ⟨a,mem_Ico.mpr ⟨le_rfl,h⟩⟩
  exact ⟨x,hx.1,hx.2,fun y hy hb => le_of_not_gt (hm y (mem_Ico.mpr ⟨hy,hb⟩))⟩

def step (a b : K) := if h : a < b then (d.stepExists a b h).choose else a
def idx (a b : K) := d.code b (d.step a b)

lemma spec {a b : K} (h : a < b) :
    a ≤ d.step a b ∧ d.step a b < b ∧ ∀ y, a ≤ y → y < b → d.idx a b ≤ d.code b y := by
  simp only [step,idx,dite_eq_left h]
  exact (d.stepExists a b h).choose_spec

def early (a b : K) : Set K := {x | x < b ∧ d.code b x < d.idx a b}

lemma early_lt {a b x : K} (hab : a < b) (hx : x ∈ d.early a b) : x < a :=
  lt_of_not_ge fun ha => hx.2.not_ge ((d.spec hab).2.2 _ ha hx.1)

variable [WellFoundedLT K]

lemma minExists {X : Type} [LinearOrder X] [WellFoundedLT X] (s : Set X)
    (h : ∃ z, ∀ x ∈ s, x ≤ z) : ∃ w, (∀ x ∈ s, x ≤ w) ∧ ∀ z, (∀ x ∈ s, x ≤ z) → w ≤ z := by
  obtain ⟨w,hw,hm⟩ := wellFounded_lt.has_min {z | ∀ x ∈ s, x ≤ z} h
  exact ⟨w,hw,fun z hz => le_of_not_gt (hm z hz)⟩

def low (a b : K) : K := (minExists (d.early a b)
  ⟨b,fun _ h => h.1.le⟩).choose

lemma le_low {x a b : K} (hx : x ∈ d.early a b) : x ≤ d.low a b :=
  (minExists (d.early a b) ⟨b,fun _ h => h.1.le⟩).choose_spec.1 _ hx

lemma low_le {a b z : K} (h : ∀ x ∈ d.early a b, x ≤ z) : d.low a b ≤ z :=
  (minExists (d.early a b) ⟨b,fun _ h => h.1.le⟩).choose_spec.2 _ h

lemma low_lt {δ b : K} (ht : Tall I δ) (h : δ < b) : d.low δ b < δ := by
  have hc : #(d.early δ b) < #I := (mk_le_mk_of_subset
    (show d.early δ b ⊆ d.small b (d.idx δ b) from fun _ hx => ⟨hx.1,hx.2.le⟩)).trans_lt
    (d.small_card _ _)
  obtain ⟨g,hg,hh⟩ := ht _ hc fun _ hx => d.early_lt h hx
  exact (d.low_le (fun _ hx => (hh _ hx).le)).trans_lt hg

lemma step_eq {a δ b : K} (ha : a < δ) (hb : δ < b) (hl : d.low δ b < a) :
    d.step a b = d.step δ b ∧ d.low a b = d.low δ b := by
  obtain ⟨h₁,h₂,h₃⟩ := d.spec hb
  obtain ⟨_,h₄,h₅⟩ := d.spec (ha.trans hb)
  have hi : d.idx a b = d.idx δ b := le_antisymm (h₅ _ (ha.le.trans h₁) h₂)
    (le_of_not_gt fun h => hl.not_ge
      ((d.spec (ha.trans hb)).1.trans (d.le_low ⟨h₄,h⟩)))
  have he : d.early a b = d.early δ b := by unfold early;rw [hi]
  exact ⟨d.inj b h₄.le h₂.le hi,
    le_antisymm (d.low_le fun _ hx => d.le_low (he ▸ hx))
      (d.low_le fun _ hx => d.le_low (he.symm ▸ hx))⟩

omit [WellFoundedLT K] in
lemma approach {δ : K} (ht : Tall I δ) (t : I) :
    ∃ g < δ, ∀ a, g ≤ a → a < δ → t < d.idx a δ := by
  obtain ⟨g,hg,he⟩ := ht _ (d.small_card δ t) fun _ h => h.1
  exact ⟨g,hg,fun _ ha ha' => lt_of_not_ge fun h =>
    (ha.trans (d.spec ha').1).not_gt (he _ ⟨(d.spec ha').2.1,h⟩)⟩

lemma above {δ g : K} (ht : Tall I δ) (hg : g < δ) :
    ∃ y < δ, ∀ a, y < a → a < δ → g ≤ d.low a δ := by
  obtain ⟨y,hy,he⟩ := d.approach ht (d.code δ g)
  exact ⟨y,hy,fun a ha ha' => d.le_low ⟨hg,he a ha.le ha'⟩⟩

end Frame

end
end SquareBracket
