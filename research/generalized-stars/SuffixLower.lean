import SuffixObstruction

/-!
# An obstructing relation from a code

Use the code and free labels from the lower-bound construction in
small.md. A prefix of size i fixes the entire codeword. At the last
coordinate only the free label can vary.
-/

namespace Stars
open Finset

variable {A B : Type*} {r Q i : ℕ}

/-- Any i coordinates determine a codeword. -/
def Determines (C : Finset (Fin r → B)) (i : ℕ) : Prop :=
  ∀ S : Finset (Fin r), S.card = i → ∀ x ∈ C, ∀ y ∈ C, Agree S x y → x = y

/-- Encode a codeword and an independent label at every coordinate. -/
private def encode (e : B × Fin Q ↪ A) :
    ((Fin r → B) × (Fin r → Fin Q)) ↪ (Fin r → A) where
  toFun w k := e (w.1 k, w.2 k)
  inj' := by
    intro v w eq
    have point (k : Fin r) : (v.1 k,v.2 k) = (w.1 k,w.2 k) := e.injective (congrFun eq k)
    exact Prod.ext (funext fun k => congrArg Prod.fst (point k))
      (funext fun k => congrArg Prod.snd (point k))

private def tagged (C : Finset (Fin r → B)) (e : B × Fin Q ↪ A) :
    Finset (Fin r → A) :=
  (C ×ˢ univ).map (encode e)

variable [DecidableEq A]

private theorem tagged_support (C : Finset (Fin r → B)) (code : Determines C i)
    (e : B × Fin Q ↪ A) (S : Finset (Fin r)) (size : S.card = i)
    (y : Fin r) (x : Fin r → A) (hx : x ∈ tagged C e) :
    ((fiber (tagged C e) S x).image (fun z => z y)).card ≤ Q := by
  obtain ⟨⟨c,u⟩, hc, rfl⟩ := mem_map.mp hx
  let values := univ.image (fun j : Fin Q => e (c y, j))
  suffices sub : (fiber (tagged C e) S (encode e (c,u))).image (fun z => z y) ⊆ values by
    exact (card_le_card sub).trans (card_image_le.trans (by rw [card_univ, Fintype.card_fin]))
  intro v hv
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  obtain ⟨inR,eq⟩ := mem_fiber.mp hz
  obtain ⟨⟨b,w⟩, hb, rfl⟩ := mem_map.mp inR
  have same : c = b := by
    refine code S size c (mem_product.mp hc).1 b (mem_product.mp hb).1 ?_
    intro k hk
    have pair : (c k,u k) = (b k,w k) := e.injective (eq k hk)
    exact congrArg Prod.fst pair
  subst b
  exact mem_image.mpr ⟨w y, mem_univ _, rfl⟩

/-- At any active index i, use the final position r for the obstruction test.
The alphabet needs only enough room for a code symbol paired with one of
the D(i,r) free labels. -/
theorem lower_from_code (d : ℕ → ℕ) (i : ℕ) (lo : 1 ≤ i) (hi : i < r) (split : 1 < d i)
    (C : Finset (Fin r → B)) (code : Determines C i)
    (e : B × Fin (blockProduct d i r) ↪ A) :
    ∃ R : Finset (Fin r → A), Obstructing R d ∧ R.card = C.card * blockProduct d i r ^ r := by
  refine ⟨tagged C e, ?_, ?_⟩
  · intro l nd all
    have len : l.length = r := by
      rw [← List.toFinset_card_of_nodup nd, all, card_univ, Fintype.card_fin]
    have size : (l.take i).toFinset.card = i := by
      rw [List.toFinset_card_of_nodup (nd.sublist (List.take_sublist i l)), List.length_take,
        len, min_eq_left hi.le]
    have last : r - 1 < l.length := by omega
    exact ⟨i, r, lo, hi, by rw [Fintype.card_fin], split, l[r-1], List.getElem?_eq_getElem last,
      tagged_support C code e _ size _⟩
  · rw [tagged, card_map, card_product, card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]

/-- Keep the bound on each coordinate of every realized i-fiber,
without fixing the number Q of labels to a branching product. -/
theorem tagged_relation (C : Finset (Fin r → B)) (code : Determines C i)
    (e : B × Fin Q ↪ A) :
    ∃ R : Finset (Fin r → A), R.card = C.card * Q ^ r ∧
      ∀ S : Finset (Fin r), S.card = i → ∀ y : Fin r, ∀ x ∈ R,
        ((fiber R S x).image (fun z => z y)).card ≤ Q := by
  refine ⟨tagged C e, ?_, tagged_support C code e⟩
  rw [tagged, card_map, card_product, card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

end Stars
