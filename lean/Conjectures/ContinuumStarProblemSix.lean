import Conjectures.ContinuumStarCodes

/-!
# Erdős–Galvin–Hajnal's continuum rainbow-star problem

For every finite odd-girth requirement we give a graph and one fixed
edge labeling. Some vertex sees every label in its own color, with as
many neighbors per label as there are vertices. The color type can be
any infinite type. The countable case gives Problem 6 without CH.
-/
namespace ContinuumStar
noncomputable section
open Cardinal
open scoped Classical

universe u

def Neighbors {C : Type u} (G : SimpleGraph (V C)) (l : Sym2 (V C) → P C)
    (a : V C → C) (x : V C) (b : P C) : Set (V C) :=
  {y | G.Adj x y ∧ a y = a x ∧ l s(x,y) = b}

theorem all_labels {C : Type u} [Infinite C] (f : (Code C × P C) ≃ P C)
    (s : ℕ) (a : V C → C) :
    ∃ x, ∀ b, #(Neighbors (graph C s) (label f s) a x b) = 2 ^ #C := by
  by_contra! h
  choose r hr using h
  obtain ⟨y,g,hg⟩ := profiles s a
  let z : Code C := fun c => (g c, r (g c))
  let v : P C → V C := fun p => (y,f (z,p))
  obtain ⟨c,e,he⟩ := many (fun p => a (v p))
  have hrep : Link s (g c).1 y ∧ a (g c) = c := by
    have hh := hg (f (z,e (fun _ => 0)))
    change Link s (g (a (v (e (fun _ => 0))))).1 y ∧
      a (g (a (v (e (fun _ => 0))))) = a (v (e (fun _ => 0))) at hh
    rwa [he] at hh
  let T := Neighbors (graph C s) (label f s) a (g c) (r (g c))
  have hm (p : P C) : v (e p) ∈ T := by
    refine ⟨Or.inl hrep.1, (he p).trans hrep.2.symm, ?_⟩
    exact (read f s (g c) y z (e p) hrep.1).trans (request_at g r c)
  let u := fun p => (⟨v (e p),hm p⟩ : T)
  have hi : Function.Injective u := by
    intro p q heq
    have hh : f (z,e p) = f (z,e q) := congrArg (fun t : T => t.val.2) heq
    exact e.injective (congrArg Prod.snd (f.injective hh))
  apply hr (g c)
  exact le_antisymm ((mk_set_le T).trans (vertex_card C).le)
    ((palette_card C).ge.trans (mk_le_of_injective hi))

/-- The same construction for every infinite color type C. -/
theorem arbitrary_infinite (C : Type u) [Infinite C] (n : ℕ) :
    ∃ (U L : Type u) (G : SimpleGraph U) (l : Sym2 U → L),
      #U = 2 ^ #C ∧ #L = 2 ^ #C ∧
      (∀ x (p : G.Walk x x) (k : ℕ), k ≤ n → p.length ≠ 2*k+1) ∧
      ∀ a : U → C, ∃ x, ∀ b : L,
        #({y | G.Adj x y ∧ a y = a x ∧ l s(x,y) = b} : Set U) = 2 ^ #C := by
  obtain ⟨f⟩ := codes C
  exact ⟨V C, P C, graph C (n+1), label f (n+1), vertex_card C, palette_card C,
    fun _ p _ hk => no_odd_walk p (Nat.lt_succ_of_le hk), all_labels f (n+1)⟩

/-- Problem 6 of Erdős, Galvin and Hajnal. Both the vertex set and the
palette have size continuum. The prohibition covers all closed odd walks
of the specified lengths, hence also all simple cycles of those lengths. -/
theorem problem_six (n : ℕ) :
    ∃ (U L : Type) (G : SimpleGraph U) (l : Sym2 U → L),
      #U = 𝔠 ∧ #L = 𝔠 ∧
      (∀ x (p : G.Walk x x) (k : ℕ), k ≤ n → p.length ≠ 2*k+1) ∧
      ∀ a : U → ℕ, ∃ x, ∀ b : L,
        #({y | G.Adj x y ∧ a y = a x ∧ l s(x,y) = b} : Set U) = 𝔠 := by
  simpa only [mk_nat, two_power_aleph0] using arbitrary_infinite ℕ n

end
end ContinuumStar
