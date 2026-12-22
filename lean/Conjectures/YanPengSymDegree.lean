import Conjectures.YanPengSymProjection

/-! Swapping the old vertex for the new one in every incident edge
injects the source star into the new star. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t q : ℕ}
  {G : Graph V} {F : Graph (Fin t)} {p p' : V → V} {W U e : Finset V} {x y : V}


theorem degree_restrict_add (onG : On G U) (x : V) :
    degree G x + (restrict G (U.erase x)).card = G.card := by
  have eq : restrict G (U.erase x) = G.filter fun e => x ∉ e := by
    ext e
    rw [mem_restrict,mem_filter]
    refine and_congr_right fun he => ⟨fun sub hx => notMem_erase _ _ (sub hx),?_⟩
    intro off z hz
    exact mem_erase.mpr ⟨fun h => off (h ▸ hz),onG _ he hz⟩
  rw [eq,degree,star,card_filter_add_card_filter_not]

theorem BL_move (hx : x ∈ U) (off : ¬ Covered G (p x) (p y))
    (move : p' x = p y) (eq : ∀ z, z ≠ x → p' z = p z) :
    degree (BL r U G p) y ≤ degree (BL r U G p') x := by
  let τ := (Equiv.swap x y).toEmbedding
  refine card_le_card_of_injOn (fun e => e.map τ) ?_ (map_injective τ).injOn
  intro e he
  obtain ⟨a,b⟩ := mem_star.mp he
  obtain ⟨sub,size,m⟩ := mem_BL.mp a
  have ne : ∀ z ∈ e, z ≠ x := by
    rintro z hz rfl
    exact off ⟨_,m,mem_image_of_mem _ hz,mem_image_of_mem _ b⟩
  have fixed : ∀ z ∈ e, z ≠ y → τ z = z :=
    fun z hz h => Equiv.swap_apply_of_ne_of_ne (ne z hz) h
  have swap : τ y = x := Equiv.swap_apply_right _ _
  refine mem_star.mpr ⟨mem_BL.mpr ⟨?_,(card_map _).trans size,?_⟩,
    mem_map.mpr ⟨y,b,swap⟩⟩
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hw
    by_cases h : z = y
    · rwa [h,swap]
    rw [fixed _ hz h]
    exact sub hz
  · have same : (e.map τ).image p' = e.image p := by
      rw [map_eq_image,image_image]
      apply image_congr
      intro z hz
      rw [Function.comp_apply]
      by_cases h : z = y
      · rwa [h,swap]
      rw [fixed _ hz h,eq _ (ne _ hz)]
    rwa [same]

theorem BL_gain (r : ℕ) (hx : x ∈ U) (off : ¬ Covered G (p x) (p y))
    (move : p' x = p y) (eq : ∀ z, z ≠ x → p' z = p z) :
    degree (BL r U G p) y + (BL r U G p).card ≤
      degree (BL r U G p) x + (BL r U G p').card := by
  have gain := BL_move (r := r) hx off move eq
  have old := degree_restrict_add (BL_on r U G p) x
  have new := degree_restrict_add (BL_on r U G p') x
  rw [restrict_BL (erase_subset _ _)] at old
  rw [restrict_BL (erase_subset _ _),BL_erase eq] at new
  omega

end
end YanPengSparsePerfection.Turan
