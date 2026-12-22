import Conjectures.SquareBracketPartition

/-! Reflection for predicates with two ordinal bounds and finitely many parameters. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

def Mirrors (δ : K) (S : Set K) : Prop :=
  ∀ z ∈ S, δ ≤ z → (∃ x ∈ S, x < δ) ∧ (∀ y, ∃ x ∈ S, y < x)

abbrev Test (I K : Type) := K → K → List K → List I → List I → I → ℕ → Set K

def Reflects (F : Test I K) (δ : K) : Prop :=
  ∀ x < δ, ∀ g ≤ x, ∀ L : List K, (∀ a ∈ L, a ≤ x) →
    ∀ u v i n, Mirrors δ (F x g L u v i n)

namespace Frame
variable (d : Frame I K)

lemma some_bound [OrderBot K] (S : Set K) : ∃ b : K, ∀ δ, b < δ → Mirrors δ S := by
  by_cases h : S.Nonempty
  · obtain ⟨s,hs⟩ := h
    by_cases hu : ∀ y, ∃ x ∈ S, y < x
    · exact ⟨s,fun _ h _ _ _ => ⟨⟨s,hs,h⟩,hu⟩⟩
    push Not at hu
    obtain ⟨y,hy⟩ := hu
    exact ⟨y,fun _ h x hx h' => (h.not_ge (h'.trans (hy x hx))).elim⟩
  · exact ⟨⊥,fun _ _ x hx _ => (h ⟨x,hx⟩).elim⟩

abbrev Params (I : Type) := I × List I × List I × List I × I × ℕ

include d in
lemma param_small : #(Params I) ≤ #I := by
  have : Infinite I := aleph0_le_mk_iff.mp d.inf
  simp only [Params,mk_prod,lift_id,mk_list_eq_mk,mk_nat]
  repeat' first | exact le_rfl | exact d.inf | apply mul_le_of_le d.inf

variable [OrderBot I] [OrderBot K]

def decode (x : K) (p : I) : K :=
  if h : ∃ y ≤ x, d.code x y = p then h.choose else ⊥

lemma decode_code {x y : K} (h : y ≤ x) : d.decode x (d.code x y) = y := by
  have he : ∃ z ≤ x, d.code x z = d.code x y := ⟨y,h,rfl⟩
  rw [decode,dite_eq_left he]
  exact d.inj x he.choose_spec.1 h he.choose_spec.2

include d in
lemma reflector (F : Test I K) : ∃ f : K → K, ∀ δ, ClosedAt f δ → Reflects F δ := by
  choose b hb using (some_bound (K := K))
  let eval (x : K) (p : Params I) := b (F x (d.decode x p.1)
    (p.2.1.map (d.decode x)) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
  refine ⟨fun x => d.cap d.param_small (eval x),?_⟩
  intro δ hc x hx g hg L hL u v i n
  apply hb
  have hi := (d.lt_cap d.param_small (eval x) (d.code x g,
    L.map (d.code x),u,v,i,n)).trans (hc x hx)
  have he : (L.map (d.code x)).map (d.decode x) = L := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) (l := L)
      (fun a ha => d.decode_code (hL a ha))).trans (List.map_id _)
  simpa only [eval,d.decode_code hg,he] using hi

variable [WellFoundedLT K] [WellFoundedLT I]
include d in
lemma many_closed (F : Test I K) :
    ∃ f : K → K, ∀ δ, ClosedAt f δ →
      ∀ x < δ, ∃ y < δ, x < y ∧ Tall I y ∧ Reflects F y := by
  obtain ⟨f,hf⟩ := d.reflector F
  have h : ∀ x : K, ∃ y, x < y ∧ Tall I y ∧ Reflects F y := by
    intro x
    obtain ⟨δ,ht,hc⟩ := d.exists_closed (fun z => max x (f z))
    obtain ⟨z,hz⟩ := ht.start d
    exact ⟨δ,(le_max_left _ _).trans_lt (hc _ hz),ht,
      hf _ (fun _ hh => (le_max_right _ _).trans_lt (hc _ hh))⟩
  choose g hg using h
  exact ⟨g,fun _ hc x hx => ⟨g x,hc x hx,hg x⟩⟩

end Frame

end
end SquareBracket
