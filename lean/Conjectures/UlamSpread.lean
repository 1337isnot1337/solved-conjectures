import Conjectures.UlamPrune

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Duo
open Ulam.Embed
variable [DecidableEq V] {Q R A B : System V} {T : Finset V} {z : ℕ} {p : Equiv.Perm V} {x y : V}

omit [DecidableEq V] in
theorem place (p : Equiv.Perm V) (x : V) {T U : Finset V} (fresh : x ∉ T)
    (room : T.card < U.card) :
    ∃ q : Equiv.Perm V, q x ∈ U ∧ ∀ y ∈ T, q y = p y := by
  classical
  obtain ⟨a,ha,h⟩ := exists_mem_notMem_of_card_lt_card
    (show (T.map p.toEmbedding).card < U.card by rwa [card_map])
  refine ⟨p.trans (Equiv.swap (p x) a),by simpa using ha,?_⟩
  intro y hy
  exact Equiv.swap_apply_of_ne_of_ne (p.injective.ne (fun e => fresh (e ▸ hy)))
    (fun e => h (mem_map.mpr ⟨y,hy,e⟩))

theorem extra (q : Duo.Pairs Q) (lt : (supp F).card < (supp Q).card) :
    ∃ x y : V, x ∉ supp F ∧ x ≠ y ∧ ({x,y} : Finset V) ∈ Q := by
  obtain ⟨x,hx,n⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨e,he,h⟩ := mem_biUnion.mp hx
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp (q _ he)
  rcases mem_insert.mp h with rfl|w
  · exact ⟨_,_,n,ne,he⟩
  obtain rfl := mem_singleton.mp w
  exact ⟨_,_,n,ne.symm,by rwa [pair_comm]⟩

variable [Fintype V]

theorem around (r : Duo.Pairs R) (ne : R.Nonempty)
    (d : ∀ v ∈ supp R, T.card < degree R v) :
    T.card < (supp R).card := by
  obtain ⟨e,he⟩ := ne
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [r _ he]; decide)
  have b := d x (cover he hx)
  rw [← Embed.Pairs.nbr_card r] at b
  exact lt_of_lt_of_le b (card_le_card (fun y h =>
    cover (mem_nbr.mp h).2 (mem_insert_of_mem (mem_singleton_self _))))

theorem spread (r : Duo.Pairs R) (ne : R.Nonempty)
    (d : ∀ v ∈ supp R, (supp F).card < degree R v)
    (old : Carries p F R) (fresh : x ∉ supp F) (diff : x ≠ y) :
    ∃ q : Equiv.Perm V, Carries q (insert {x,y} F) R := by
  have first : ∃ f : Equiv.Perm V, f y ∈ supp R ∧ ∀ v ∈ supp F, f v = p v := by
    by_cases hy : y ∈ supp F
    · obtain ⟨e,he,m⟩ := mem_biUnion.mp hy
      exact ⟨p,cover (old _ he) (mem_map_of_mem _ m),fun _ _ => rfl⟩
    exact place p y hy (around r ne d)
  obtain ⟨f,hy,fix⟩ := first
  have room := d _ hy
  rw [← Embed.Pairs.nbr_card r] at room
  have free : x ∉ insert y (supp F) := fun h => (mem_insert.mp h).elim diff fresh
  have room' : (insert y (supp F)).card < (insert (f y) (nbr R (f y))).card := by
    rw [card_insert_of_notMem (show f y ∉ nbr R (f y) by simp [mem_nbr])]
    exact lt_of_le_of_lt (card_insert_le _ _) (by omega)
  obtain ⟨g,hg,keep⟩ := place f x free room'
  have e := keep y (mem_insert_self _ _)
  have adj := (mem_insert.mp hg).resolve_left (fun h => diff (g.injective (h.trans e.symm)))
  refine ⟨g,?_⟩
  intro a ha
  rcases mem_insert.mp ha with rfl|m
  · rw [map_insert,map_singleton,Equiv.coe_toEmbedding,e,pair_comm]
    exact (mem_nbr.mp adj).2
  rw [mapped a (fun v hv => (keep v (mem_insert_of_mem (cover m hv))).trans (fix v (cover m hv)))]
  exact old _ m

end Duo

end
end Ulam
