import WildCycleBuild
import WildCycleObstruction
import Mathlib.GroupTheory.Perm.Fin

/-!
# Counting simultaneous repairs

The masks for the two-colour choices are already in binary.
The five permutations at zero give five base-three digits at
each of the three root mates. We can recover the entire plan
from the resulting partner maps.
-/

namespace WildExchange.Cycles.Build
open Finset WildFour Cyclic

private def word (a b c d e : Layer) :=
  a.val + 3*(b.val + 3*(c.val + 3*(d.val + 3*e.val)))

private def code (f : Fin 5 → Layer) : ℕ := word (f 0) (f 1) (f 2) (f 3) (f 4)

private theorem range_code (f : Fin 5 → Layer) : code f < 243 := by
  have h : ∀ a b c d e, word a b c d e < 243 := by decide +kernel
  exact h _ _ _ _ _

private theorem digit (f : Fin 5 → Layer) (k : Fin 5) :
    (⟨code f / 3^k.val % 3,Nat.mod_lt _ (by decide)⟩ : Layer) = f k := by
  have h : ∀ a b c d e (i : Fin 5),
      (⟨word a b c d e / 3^i.val % 3,Nat.mod_lt _ (by decide)⟩ : Layer) =
      (![a,b,c,d,e] : Fin 5 → Layer) i := by decide +kernel
  exact (h _ _ _ _ _ k).trans (by fin_cases k <;> rfl)

theorem fits (g : Plan) : Fits (palette g) := by
  intro p
  by_cases h : p.1 = 0
  · let f := fun i => g.2 i p.2 - p.2
    refine ⟨p,⟨code f,by simpa [choices,h] using range_code f⟩,?_⟩
    apply convert
    intro d hd
    by_cases z : d = 0
    · simp [useAt,encoded,z]
    have v : (turn d).val = d-1 := Nat.mod_eq_of_lt (by omega)
    have eq := digit f (turn d)
    rw [v] at eq
    simp only [useAt,encoded,ite_eq_right z,ite_eq_left h,eq,f]
    abel
  refine ⟨p,⟨(g.1 (tag p)).val,by simp [choices,h]⟩,?_⟩
  apply convert
  intro d _
  simp only [useAt,encoded,ite_eq_right h]
  split <;> try rfl
  split <;> rfl

private def point (p : Port) (i : Fin 5) : Point :=
  some (p.1 + ⟨i.val+1, by omega⟩,p.2)

private theorem offset : ∀ p i, locate p (point p i) = i.val+1 := by decide +kernel

private theorem recover {g h : Plan} (e : mate g = mate h) (p : Port) (i : Fin 5) :
    useAt g p (i.val+1) = useAt h p (i.val+1) := by
  have z := equal_shades e (point p i) p
  rwa [shade,shade,offset] at z

private theorem keys : ∀ k : Key, ∃ p : Port,
    tag p = k ∧ p.1 ≠ 0 ∧ peer p ≠ p := by decide +kernel

private theorem bits : ∀ a b : Fin 32, (∀ i : Fin 5, a.val.testBit i.val =
    b.val.testBit i.val) → a = b := by decide +kernel

theorem distinct : Function.Injective mate := by
  intro g h e
  apply Prod.ext
  · funext k
    obtain ⟨p,rfl,n,t⟩ := keys k
    apply bits
    intro i
    have u := recover e p i
    simp only [useAt,Nat.succ_ne_zero,ite_false,ite_eq_right n,Nat.add_sub_cancel] at u
    split at u <;> split at u <;> grind
  funext i
  apply Equiv.ext
  intro j
  have u := recover e (0,j) i
  have a : turn (i.val+1) = i := Fin.ext (by simp [turn])
  simpa [useAt,a] using u

theorem number : Fintype.card Plan = 2^75 * 6^5 := by
  simp only [Plan,Key,Layer,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_perm]
  decide +kernel

theorem all_plans (g : Plan) :
    Double.distance_two (palette g) result initial ∧
    HasWildNumber (palette g).colour 22 ∧
    HasWildNumber (fun x y => (palette g).colour (some x) (some y)) 22 :=
  ⟨optimal _ (fits g), sharp _ (fits g) (by simp [Port,Block])⟩

end WildExchange.Cycles.Build
