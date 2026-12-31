import WildDensityStates

/-! # At least 486 ways to plant a third isolated triple -/

noncomputable section
namespace WildExchange.Double.Density
open Finset WildFour
open scoped Classical

variable {V C : Type*} (F : Factorization V C) (Q : Layout V)

def hue (y : Port) := F.colour (Q none) (Q (some y))

theorem at_root (y : Port) : step F Q (hue F Q y) none = some y := by
  apply Q.symm_apply_eq.mpr
  exact (F.edge _ _ _ (Q.injective.ne (by simp))).mp rfl

def other (y u : Port) := (step F Q (hue F Q y) (some u)).getD y

theorem sides (p : Port) : p ≠ left p ∧ p ≠ right p ∧ left p ≠ right p :=
  (by decide +kernel : ∀ q, q ≠ left q ∧ q ≠ right q ∧ left q ≠ right q) p

/-- Each of the two points can also start in its intended position. -/
def donors (H : Finset Block) (y : Port) :=
  (insert (left y) (available H y)).filter fun u =>
    step F Q (hue F Q y) (some u) ∈ (insert (right y) (available H y)).image some

theorem partners (H : Finset Block) (y u : Port) (h : u ∈ donors F Q H y) :
    let v := other F Q y u
    u ∈ insert (left y) (available H y) ∧ v ∈ insert (right y) (available H y) ∧ u ≠ v ∧
      step F Q (hue F Q y) (some u) = some v := by
  obtain ⟨a,b⟩ := mem_filter.mp h
  obtain ⟨v,hv,e⟩ := mem_image.mp b
  have ne : u ≠ v := by
    intro he
    subst v
    exact F.ne _ _ (Q.symm_apply_eq.mp e.symm)
  have eq : other F Q y u = v := by simp [other,← e]
  rw [eq]
  exact ⟨a,hv,ne,e.symm⟩

theorem supply {H : Finset Block} (sz : H.card = 2) (y : Port) (off : y.1 ∉ H) :
    18 ≤ (donors F Q H y).card := by
  let R := available H y
  let M := step F Q (hue F Q y)
  let A := (insert (right y) R).image some
  let J := (insert (left y) R).image some
  let B := J.image M
  have inj : Function.Injective M := (show Function.Involutive M from twice F Q _).injective
  have cnt (p : Port) (h : p.1 = y.1) : ((insert p R).image some).card = 25 := by
    have n : p ∉ R := fun m => (available_iff.mp m).2 h.symm
    rw [card_image_of_injective _ (Option.some_injective _),card_insert_of_notMem n,
      show R.card = 24 from room_count sz off]
  have na : A.card = 25 := cnt _ rfl
  have nb : B.card = 25 := (card_image_of_injective _ inj).trans (cnt _ rfl)
  have noneA : none ∉ A := by simp [A]
  have noneJ : none ∉ J := by simp [J]
  have yA : some y ∉ A := by simp [A,R,available,(sides y).2.1]
  have yJ : some y ∉ J := by simp [J,R,available,(sides y).1]
  have rev : M (some y) = none := by
    rw [← at_root F Q y]
    exact twice F Q _ _
  have all : A ∪ B ⊆ ((univ.erase none).erase (some y)) := by
    intro i h
    have k : i ≠ some y ∧ i ≠ none := by
      rcases mem_union.mp h with a|b
      · exact ⟨fun e => yA (e ▸ a),fun e => noneA (e ▸ a)⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp b
      exact ⟨fun e => noneJ (inj (e.trans (at_root F Q y).symm) ▸ hj),
        fun e => yJ (inj (e.trans rev.symm) ▸ hj)⟩
    exact mem_erase.mpr ⟨k.1,mem_erase.mpr ⟨k.2,mem_univ _⟩⟩
  have hi : (A ∪ B).card ≤ 32 :=
    (card_le_card all).trans ((by decide +kernel :
      ∀ p : Port, ((univ.erase none).erase (some p)).card ≤ 32) y)
  have low : A ∩ B ⊆ (donors F Q H y).image (fun u => M (some u)) := by
    intro i h
    obtain ⟨a,b⟩ := mem_inter.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp b
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,a⟩,rfl⟩
  have eq := card_union_add_card_inter A B
  have d := (card_le_card low).trans card_image_le
  omega

def plans (w : Entry V) :=
  band (ports (zone w.2)ᶜ) (donors F w.1 (zone w.2))

theorem plans_count {g : Guard} (m : g ∈ marks F Q) : 486 ≤ (plans F (Q,g)).card := by
  rw [plans,size]
  have h := (marked m).1
  have x := sum_le_sum (s := ports (zone g)ᶜ) fun y hy =>
    supply F Q h y (mem_compl.mp ((at_port _ _).mp hy))
  rw [sum_const,Nat.nsmul_eq_mul,free_count h] at x
  exact x

def first (y u : Port) : Move := (left y,u)

def last (y v : Port) : Move := (right y,v)

theorem plant {y u v : Port} (a : u = left y ∨ y.1 ≠ u.1)
    (b : v = right y ∨ y.1 ≠ v.1) (n : u ≠ v)
    (link : step F Q (hue F Q y) (some u) = some v) :
    frozen F (change (change Q (first y u)) (last y v)) y (hue F Q y) := by
  have yu : y ≠ u := a.elim (fun h => h.symm ▸ (sides y).1) (fun d e => d (congrArg Prod.fst e))
  have yv : y ≠ v := b.elim (fun h => h.symm ▸ (sides y).2.1) (fun d e => d (congrArg Prod.fst e))
  have lv : left y ≠ v := b.elim (fun h => h.symm ▸ (sides y).2.2)
    (fun d e => d (show (left y).1 = v.1 from congrArg Prod.fst e))
  let R := change (change Q (first y u)) (last y v)
  have zero : R none = Q none := (change_root _ _).trans (change_root _ _)
  have one : R (some y) = Q (some y) := by
    simp [R,change,first,last,Equiv.swap_apply_def,(sides y).1,(sides y).2.1,yu,yv]
  have two : R (some (left y)) = Q (some u) := by
    simp [R,change,first,last,Equiv.swap_apply_def,(sides y).2.2,lv]
  have three : R (some (right y)) = Q (some v) := by
    simp [R,change,first,last,Equiv.swap_apply_def,lv.symm,n.symm]
  constructor
  · apply R.symm_apply_eq.mpr
    rw [zero,one]
    exact Q.symm_apply_eq.mp (at_root F Q y)
  apply R.symm_apply_eq.mpr
  rw [two,three]
  exact Q.symm_apply_eq.mp link

end WildExchange.Double.Density
