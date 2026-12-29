import WildThreePartition

/-!
# Lower bounds on the number of wild edges

Each pair of vertices has a colour joining the pair and hence missing
its cut. A successful set of wild edges must cross every such cut. In
particular there is at most one isolated vertex and each wild edge has
at most one endpoint of degree one. At odd order with as many colours
as vertices, a missing colour at each point excludes isolated vertices.
-/

namespace WildFour
open Finset

variable {V C : Type*} [DecidableEq V] {E : Finset (Finset V)}

private def wildDeg (E : Finset (Finset V)) (x : V) : ℕ :=
  (E.filter fun e => x ∈ e).card

/-- Count the incidences with S by edges. -/
private theorem degree_sum (S : Finset V) (k : ℕ)
    (cap : ∀ e ∈ E, (S.filter fun x => x ∈ e).card ≤ k) :
    ∑ x ∈ S, wildDeg E x ≤ E.card * k := by
  calc
    _ = ∑ x ∈ S, ∑ e ∈ E, if x ∈ e then 1 else 0 := by simp [wildDeg, sum_boole]
    _ = ∑ e ∈ E, (S.filter fun x => x ∈ e).card := by rw [sum_comm]; simp only [sum_boole, Nat.cast_id]
    _ ≤ _ := sum_le_card_nsmul E _ k cap

/-- Every nonisolated vertex needs two incidences except a leaf.
The leaf count is at most the number of wild edges. -/
private theorem lower_on (S : Finset V) (pos : ∀ x ∈ S, 0 < wildDeg E x)
    (edges : ∀ e ∈ E, e.card = 2)
    (pairs : ∀ P : Finset V, P.card = 2 → ∃ u ∈ P, ∃ v ∉ P, ({u,v} : Finset V) ∈ E) :
    2 * S.card ≤ 3 * E.card := by
  let L := S.filter fun x => wildDeg E x = 1
  have cap (e : Finset V) (he : e ∈ E) : (L.filter fun x => x ∈ e).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    by_contra ne
    obtain ⟨xl, xe⟩ := mem_filter.mp hx
    obtain ⟨yl, ye⟩ := mem_filter.mp hy
    have eq : ({x,y} : Finset V) = e := eq_of_subset_of_card_le
      (insert_subset xe (singleton_subset_iff.mpr ye)) (by rw [edges e he, card_pair ne])
    obtain ⟨u,hu,v,hv,uv⟩ := pairs e (edges e he)
    have ul : u ∈ L := by
      rw [← eq, mem_insert, mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact xl
      · exact yl
    have lone : (E.filter fun t => u ∈ t).card ≤ 1 := (mem_filter.mp ul).2.le
    have same : ({u,v} : Finset V) = e := card_le_one.mp lone _
      (mem_filter.mpr ⟨uv, mem_insert_self _ _⟩) _ (mem_filter.mpr ⟨he, hu⟩)
    exact hv (same ▸ (show v ∈ ({u,v} : Finset V) by simp))
  have leaves := degree_sum L 1 cap
  rw [sum_const_nat (fun x hx => (mem_filter.mp (show x ∈ L from hx)).2)] at leaves
  have all := degree_sum S 2 (E := E) fun e he =>
    (card_le_card (show (S.filter fun x => x ∈ e) ⊆ e from fun _ hx =>
      (mem_filter.mp hx).2)).trans (edges e he).le
  have demand : ∑ _x ∈ S, (2 : ℕ) ≤
      ∑ x ∈ S, (wildDeg E x + if wildDeg E x = 1 then 1 else 0) := by
    apply sum_le_sum
    intro x hx
    have := pos x hx
    split <;> omega
  rw [sum_add_distrib, sum_boole, Nat.cast_id, sum_const_nat (fun _ _ => rfl)] at demand
  change S.card * 2 ≤ _ + L.card at demand
  omega

variable [Fintype V]

theorem pair_cut_lower (edges : ∀ e ∈ E, e.card = 2)
    (pairs : ∀ P : Finset V, P.card = 2 → ∃ u ∈ P, ∃ v ∉ P, ({u,v} : Finset V) ∈ E) :
    2 * (Fintype.card V - 1) ≤ 3 * E.card := by
  let I := univ.filter fun x => wildDeg E x = 0
  have small : I.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨u, hu, v, _, huv⟩ := pairs _ (card_pair ne)
    have iso : u ∈ I := by
      rw [mem_insert, mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact hx
      · exact hy
    have pos : 0 < wildDeg E u := card_pos.mpr ⟨_, mem_filter.mpr ⟨huv, mem_insert_self _ _⟩⟩
    exact pos.ne' (mem_filter.mp iso).2
  have p (x : V) (hx : x ∈ Iᶜ) : 0 < wildDeg E x := Nat.pos_of_ne_zero fun he =>
    mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _, he⟩)
  have low := lower_on Iᶜ p edges pairs
  rw [card_compl] at low
  omega

private theorem pair_cross (col : V → V → C) (nv : 3 ≤ Fintype.card V)
    (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w)
    (win : ∀ c : C, ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      ∃ x ∈ A, ∃ y ∈ Aᶜ, col x y = c ∨ ({x,y} : Finset V) ∈ E)
    (P : Finset V) (sz : P.card = 2) : ∃ u ∈ P, ∃ v ∉ P, ({u,v} : Finset V) ∈ E := by
  have pos : P.Nonempty := card_pos.mp (by omega)
  have out : Pᶜ.Nonempty := card_pos.mp (by rw [card_compl]; omega)
  obtain ⟨x, y, ne, rfl⟩ := card_eq_two.mp sz
  obtain ⟨u, hu, v, hv, cut⟩ := win (col x y) _ pos out
  have uv : u ≠ v := fun he => mem_compl.mp hv (he ▸ hu)
  refine ⟨u, hu, v, mem_compl.mp hv, cut.resolve_left ?_⟩
  intro eq
  apply mem_compl.mp hv
  rw [mem_insert, mem_singleton] at hu ⊢
  rcases hu with rfl | rfl
  · exact .inr (inj _ _ _ uv ne eq)
  · exact .inl (inj _ _ _ uv ne.symm (eq.trans (sym _ _)))

/-- With at least as many colours as vertices, every vertex misses a colour. -/
theorem colour_lower [Fintype C] (col : V → V → C) (nv : 3 ≤ Fintype.card V)
    (nc : Fintype.card V ≤ Fintype.card C) (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w)
    (edges : ∀ e ∈ E, e.card = 2)
    (win : ∀ c : C, ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      ∃ x ∈ A, ∃ y ∈ Aᶜ, col x y = c ∨ ({x,y} : Finset V) ∈ E) :
    2 * Fintype.card V ≤ 3 * E.card := by
  classical
  rw [← card_univ]
  refine lower_on univ ?_ edges (pair_cross col nv sym inj win)
  intro x _
  have lt : ((univ.erase x).image (col x)).card < (univ : Finset C).card := by
    apply card_image_le.trans_lt
    rw [card_erase_of_mem (mem_univ _), card_univ, card_univ]
    omega
  obtain ⟨c, _, miss⟩ := exists_mem_notMem_of_card_lt_card lt
  have out : ({x} : Finset V)ᶜ.Nonempty := card_pos.mp (by rw [card_compl, card_singleton]; omega)
  obtain ⟨u, hu, v, hv, cut⟩ := win c _ (singleton_nonempty x) out
  obtain rfl := mem_singleton.mp hu
  have ne : v ≠ u := fun he => mem_compl.mp hv (mem_singleton.mpr he)
  have ew := cut.resolve_left (fun he => miss (mem_image.mpr
    ⟨v, mem_erase.mpr ⟨ne, mem_univ _⟩, he⟩))
  exact card_pos.mpr ⟨_, mem_filter.mpr ⟨ew, mem_insert_self _ _⟩⟩

/-- Lower bound in an ordinary colouring of the 21-vertex complete graph. -/
theorem colour_lower21 [Fintype C] (col : V → V → C) (nv : Fintype.card V = 21)
    (nc : Fintype.card C = 21) (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w)
    (edges : ∀ e ∈ E, e.card = 2)
    (win : ∀ c : C, ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      ∃ x ∈ A, ∃ y ∈ Aᶜ, col x y = c ∨ ({x,y} : Finset V) ∈ E) :
    14 ≤ E.card := by
  have := colour_lower col (by omega) (by omega) sym inj edges win
  omega

/-- Lower bound in an ordinary colouring of the 22-vertex complete graph. -/
theorem colour_lower22 [Fintype C] (col : V → V → C) (nv : Fintype.card V = 22)
    (_nc : Fintype.card C = 21) (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w)
    (edges : ∀ e ∈ E, e.card = 2)
    (win : ∀ c : C, ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      ∃ x ∈ A, ∃ y ∈ Aᶜ, col x y = c ∨ ({x,y} : Finset V) ∈ E) :
    14 ≤ E.card := by
  have := pair_cut_lower edges (pair_cross col (by omega) sym inj win)
  omega

namespace Factorization

variable (F : Factorization V C)

theorem full_lower (hv : 3 ≤ Fintype.card V)
    (edges : ∀ e ∈ E, e.card = 2)
    (win : ∀ c : C, ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      ∃ x ∈ A, ∃ y ∈ Aᶜ, F.mate c x = y ∨ ({x,y} : Finset V) ∈ E) :
    2 * (Fintype.card V - 1) ≤ 3 * E.card := by
  refine pair_cut_lower edges (pair_cross F.colour hv F.symm
    (fun _ _ _ => F.colour_inj) ?_)
  intro c A left right
  obtain ⟨x,hx,y,hy,cut⟩ := win c A left right
  have xy : x ≠ y := fun he => mem_compl.mp hy (he ▸ hx)
  exact ⟨x,hx,y,hy,cut.imp_left (F.edge c x y xy).mpr⟩

/-- An edge set winning on the ordinary vertices still crosses the required
cuts upon restoring the root. Thus the same degree bound applies. -/
theorem deleted_lower (z : V) (hv : 4 ≤ Fintype.card V)
    (edges : ∀ e ∈ E, e.card = 2 ∧ z ∉ e)
    (win : ∀ c : C, ∀ A : Finset V, z ∉ A → A.Nonempty → (univ.erase z \ A).Nonempty →
      ∃ x ∈ A, ∃ y ∈ univ.erase z \ A, F.mate c x = y ∨ ({x,y} : Finset V) ∈ E) :
    2 * (Fintype.card V - 1) ≤ 3 * E.card := by
  apply F.full_lower (by omega) (fun e he => (edges e he).1)
  intro c
  have away (A : Finset V) (za : z ∉ A) (pos : A.Nonempty) :
      ∃ x ∈ A, ∃ y ∈ Aᶜ, F.mate c x = y ∨ ({x,y} : Finset V) ∈ E := by
    by_cases h : F.mate c z ∈ A
    · exact ⟨_,h,z,mem_compl.mpr za,.inl (F.invol c z)⟩
    obtain ⟨x,hx,y,hy,cut⟩ := win c A za pos
      ⟨_, mem_sdiff.mpr ⟨mem_erase.mpr ⟨F.ne c z, mem_univ _⟩, h⟩⟩
    exact ⟨x,hx,y,mem_compl.mpr (mem_sdiff.mp hy).2,cut⟩
  intro A pos out
  by_cases za : z ∈ A
  · obtain ⟨x,hx,y,hy,cut⟩ := away Aᶜ (fun hz => mem_compl.mp hz za) out
    rw [compl_compl] at hy
    refine ⟨y,hy,x,hx,?_⟩
    rcases cut with rfl | edge
    · exact .inl (F.invol c x)
    · exact .inr (by rwa [pair_comm])
  exact away A za pos

variable {F} {z : V}

theorem Winning14.exact (win : F.Winning14 z) (hv : Fintype.card V = 22) :
    F.Winning14 z ∧ ∀ E : Finset (Finset V), (∀ e ∈ E, e.card = 2 ∧ z ∉ e) →
      (∀ c : C, ∀ A : Finset V, z ∉ A → A.Nonempty → (univ.erase z \ A).Nonempty →
        ∃ x ∈ A, ∃ y ∈ univ.erase z \ A, F.mate c x = y ∨ ({x,y} : Finset V) ∈ E) →
      14 ≤ E.card := by
  refine ⟨win, ?_⟩
  intro E edges cuts
  have := F.deleted_lower z (by omega) edges cuts
  omega

theorem FullWinning14.exact (win : F.FullWinning14) (hv : Fintype.card V = 22) :
    F.FullWinning14 ∧ ∀ E : Finset (Finset V), (∀ e ∈ E, e.card = 2) →
      (∀ c : C, ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
        ∃ x ∈ A, ∃ y ∈ Aᶜ, F.mate c x = y ∨ ({x,y} : Finset V) ∈ E) →
      14 ≤ E.card := by
  refine ⟨win, ?_⟩
  intro E edges cuts
  have := F.full_lower (by omega) edges cuts
  omega

end Factorization
end WildFour
