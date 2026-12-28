import Conjectures.AlonTorusSpine.Defs
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Slicing the torus

Fixing the last `k` coordinates cuts `T(m, e + k)` into `m^k` copies of `T(m, e)`, and a vertex
spine meets each copy in a vertex spine of that copy (`slice_isSpine`). Hence
`m^(d-e) S₁(m, e) ≤ S₁(m, d)` for `e ≤ d` (`pow_mul_spineNumber_le`).
-/

namespace AlonTorusSpine

open SimpleGraph Finset

theorem append_injective {R : Type} {e k : ℕ} (r : Fin k → R) :
    Function.Injective fun x : Fin e → R => Fin.append x r := fun x y h => funext fun i => by
  simpa using congrFun h (Fin.castAdd k i)

/-- The embedding of the `e`-dimensional grid that puts `r` into the last `k` coordinates. -/
def appendHom {R : Type} [CommRing R] {e k : ℕ} (r : Fin k → R) :
    grid R e →g grid R (e + k) where
  toFun x := Fin.append x r
  map_rel' := by
    rintro x y ⟨hne, i, h1, h2⟩
    refine ⟨fun h => hne (append_injective r h), Fin.castAdd k i, by simpa using h1, ?_⟩
    intro j
    refine Fin.addCases (fun j hj => ?_) (fun j _ => by simp) j
    simpa using h2 j fun h => hj (by rw [h])

theorem appendHom_injective {R : Type} [CommRing R] {e k : ℕ} (r : Fin k → R) :
    Function.Injective (appendHom (e := e) r) := fun _ _ h => append_injective r h

theorem proj_append {m e k : ℕ} (x : Fin e → ℤ) (r : Fin k → ℤ) :
    proj m (Fin.append x r) = Fin.append (proj m x) (proj m r) := by
  ext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [proj]

/-- A vertex spine meets every slice in a vertex spine of the slice. -/
theorem slice_isSpine {m e k : ℕ} [NeZero m] {S : Finset (Fin (e + k) → ZMod m)}
    (hS : IsSpine m (e + k) S) (r : Fin k → ZMod m) :
    IsSpine m e (univ.filter fun x => Fin.append x r ∈ S) := by
  obtain ⟨s, rfl⟩ := proj_surjective m k r
  rintro a c hc ⟨x, y, w, hw, hne⟩
  obtain ⟨v, hv, hvS⟩ := hS _ (c.map (appendHom (proj m s)))
    (hc.map (appendHom_injective _)) ⟨_, _, w.map (appendHom s), by
      have h1 : ∀ u : Fin e → ℤ, proj m (appendHom s u) = appendHom (proj m s) (proj m u) :=
        fun u => proj_append u s
      unfold IsLift at hw ⊢
      rw [Walk.support_map, Walk.support_map, ← hw, List.map_map, List.map_map]
      exact List.map_congr_left fun u _ => h1 u, fun h => hne (appendHom_injective s h)⟩
  rw [Walk.support_map, List.mem_map] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  exact ⟨u, hu, Finset.mem_filter.2 ⟨mem_univ _, hvS⟩⟩

theorem pow_mul_spineNumber_le_add (m e k : ℕ) [NeZero m] :
    m ^ k * spineNumber m e ≤ spineNumber m (e + k) := by
  obtain ⟨S, hS, hcard⟩ := exists_minimal_spine m (e + k)
  rw [← hcard, card_eq_sum_card_fiberwise (f := fun x => fun j : Fin k => x (Fin.natAdd e j))
    (t := univ) (fun _ _ => mem_univ _)]
  have h1 : ∀ r ∈ (univ : Finset (Fin k → ZMod m)), spineNumber m e
      ≤ #(S.filter fun x => (fun j : Fin k => x (Fin.natAdd e j)) = r) := by
    intro r _
    refine (spineNumber_le (slice_isSpine hS r)).trans
      (card_le_card_of_injOn (fun x => Fin.append x r) ?_ ?_)
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      exact ⟨hx, funext fun j => by simp⟩
    · exact fun x _ y _ h => append_injective r h
  have h2 := card_nsmul_le_sum _ _ _ h1
  rwa [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul] at h2

/-- `m^(d-e) S₁(m, e) ≤ S₁(m, d)` for `e ≤ d`. -/
theorem pow_mul_spineNumber_le {m e d : ℕ} [NeZero m] (h : e ≤ d) :
    m ^ (d - e) * spineNumber m e ≤ spineNumber m d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using pow_mul_spineNumber_le_add m e k

end AlonTorusSpine
