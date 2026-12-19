module

public import Conjectures.MajorityTournament.ReductionCode

/-!
# The three blocks of local vertices

The blocks consist of the vertices beaten only by y, only by x, or by both.
Each block has at most three elements, and can be ordered along a directed
path. This limits the number of orientations in the finite calculation.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament.Reduction
open Finset
open scoped Classical
variable {α : Type*}

structure Block (S : Finset α) (G : α → α → Prop) where
  entry : ℕ → α
  mem : ∀ i < S.card, entry i ∈ S
  inj : ∀ i < S.card, ∀ j < S.card, entry i = entry j → i = j
  path : ∀ i, i+1 < S.card → G (entry i) (entry (i+1))

theorem Block.covers {S : Finset α} {G : α → α → Prop} (b : Block S G) {z : α} (hz : z ∈ S) :
    ∃ i < S.card, b.entry i = z := by
  have hinj : Set.InjOn b.entry ↑(range S.card) := by
    intro i hi j hj
    exact b.inj i (mem_range.mp hi) j (mem_range.mp hj)
  have h : (range S.card).image b.entry = S := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact b.mem i (mem_range.mp hi)
    rw [card_image_of_injOn hinj,card_range]
  rw [← h] at hz
  obtain ⟨i,hi,e⟩ := mem_image.mp hz
  exact ⟨i,mem_range.mp hi,e⟩

theorem three_path_aux {S : Finset α} {G : α → α → Prop} (ht : Tournament S G)
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (e : S = {x,y,z}) (hg : G x y) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S = {a,b,c} ∧ G a b ∧ G b c := by
  by_cases h : G y z
  · exact ⟨x,y,z,hxy,hxz,hyz,e,hg,h⟩
  have hzy := (ht.pair z (by simp [e]) y (by simp [e]) hyz.symm).mpr h
  by_cases k : G x z
  · refine ⟨x,z,y,hxz,hxy,hyz.symm,?_,k,hzy⟩
    ext u
    simp [e, or_comm]
  have hzx := (ht.pair z (by simp [e]) x (by simp [e]) hxz.symm).mpr k
  refine ⟨z,x,y,hxz.symm,hyz.symm,hxy,?_,hzx,hg⟩
  ext u
  simp [e, or_comm, or_left_comm]

theorem three_path {S : Finset α} {G : α → α → Prop} (ht : Tournament S G)
    (h : S.card = 3) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S = {a,b,c} ∧ G a b ∧ G b c := by
  obtain ⟨x,y,z,hxy,hxz,hyz,e⟩ := card_eq_three.mp h
  by_cases hg : G x y
  · exact three_path_aux ht hxy hxz hyz e hg
  have hyx := (ht.pair y (by simp [e]) x (by simp [e]) hxy.symm).mpr hg
  exact three_path_aux ht hxy.symm hyz hxz (by rw [e,insert_comm]) hyx

theorem two_path {S : Finset α} {G : α → α → Prop} (ht : Tournament S G)
    (h : S.card = 2) :
    ∃ a b, a ≠ b ∧ S = {a,b} ∧ G a b := by
  obtain ⟨x,y,hxy,e⟩ := card_eq_two.mp h
  by_cases hg : G x y
  · exact ⟨x,y,hxy,e,hg⟩
  have hyx := (ht.pair y (by simp [e]) x (by simp [e]) hxy.symm).mpr hg
  refine ⟨y,x,hxy.symm,?_,hyx⟩
  ext u
  simp [e,or_comm]

theorem small_block {V S : Finset α} {G : α → α → Prop}
    (ht : Tournament V G) (sub : S ⊆ V) (d : S.card ≤ 3) (default : α) :
    Nonempty (Block S G) := by
  have ht' : Tournament S G :=
    ⟨fun x hx => ht.loopless x (sub hx),
     fun x hx y hy => ht.pair x (sub hx) y (sub hy)⟩
  have cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases cases with h|h|h|h
  · exact ⟨⟨fun _ => default,by omega,by omega,by omega⟩⟩
  · obtain ⟨a,e⟩ := card_eq_one.mp h
    exact ⟨⟨fun _ => a,by simp [e],by omega,by omega⟩⟩
  · obtain ⟨a,b,ne,e,hg⟩ := two_path ht' h
    refine ⟨⟨fun i => if i = 0 then a else b,?_,?_,?_⟩⟩
    · intro i _
      split <;> simp [e]
    · intro i hi j hj
      split <;> split <;> intro he <;> first | omega | exact (ne he).elim | exact (ne he.symm).elim
    intro i hi
    have eq : i = 0 := by omega
    simp [eq,hg]
  obtain ⟨a,b,c,hab,hac,hbc,e,hg,hk⟩ := three_path ht' h
  refine ⟨⟨fun i => if i = 0 then a else if i = 1 then b else c,?_,?_,?_⟩⟩
  · intro i _
    split_ifs <;> simp [e]
  · intro i hi j hj
    split_ifs <;> intro he <;> grind
  intro i hi
  have eq : i = 0 ∨ i = 1 := by omega
  rcases eq with eq|eq <;> simp [eq,hg,hk]

/-- W contains the vertices outside the distinguished pair. -/
structure Layout (W : Finset α) (G : α → α → Prop) (x y : α) (h : ℕ) where
  v : ℕ → α
  mem : ∀ i < width h, v i ∈ W
  inj : ∀ i < width h, ∀ j < width h, v i = v j → i = j
  typeX : ∀ i < width h, G (v i) x ↔ beatX h i = true
  typeY : ∀ i < width h, G (v i) y ↔ beatY h i = true
  covers : ∀ u ∈ W, G x u ∨ G y u → ∃ i < width h, v i = u
  paths : (h = 0 → G (v 0) (v 1) ∧ G (v 1) (v 2) ∧ G (v 3) (v 4)) ∧
          (h = 1 → G (v 0) (v 1)) ∧ (h = 2 → G (v 1) (v 2))

theorem Layout.pack {V W : Finset α} {G : α → α → Prop} {x y : α} {h : ℕ}
    (L : Layout W G x y h) (ht : Tournament V G) (hw : W ⊆ V) (hh : h ≤ 2) :
    ∃ a < 2 ^ tria (width h), ordered h a = true ∧
      ∀ i < width h, ∀ j < width h, G (L.v i) (L.v j) ↔ arc a i j = true := by
  obtain ⟨a,ha,e⟩ := pack_arc ht (fun i hi => hw (L.mem i hi)) L.inj
  refine ⟨a,ha,?_,e⟩
  have cases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · obtain ⟨h1,h2,h3⟩ := L.paths.1 rfl
    simp [ordered,(e 0 (by decide) 1 (by decide)).mp h1,
      (e 1 (by decide) 2 (by decide)).mp h2, (e 3 (by decide) 4 (by decide)).mp h3]
  · simpa [ordered] using (e 0 (by decide) 1 (by decide)).mp (L.paths.2.1 rfl)
  simpa [ordered] using (e 1 (by decide) 2 (by decide)).mp (L.paths.2.2 rfl)

end MajorityTournament.Reduction
