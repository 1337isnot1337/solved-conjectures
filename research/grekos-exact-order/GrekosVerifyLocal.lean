import GrekosVerifyAssignment
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int

/-!
# Recovering all compatible assignments on one window

Local measurements are evaluated on words of the restricted length,
without access to any bit outside the query. A successful reconstruction
gives one global assignment and describes every possible local matching
as a permutation preserving the given headers.
-/

namespace GrekosVerify

open GrekosBinary

variable {ι : Type*} {k : ℕ} {S H : Finset ι} {f : Finset ι → ℕ}

/-- Restrict one full word to the requested bits. -/
def bits (S : Finset ι) (w : ι → Bool) : S → Bool := fun i => w i

/-- Read a smaller set of coordinates from an already decoded word. -/
def narrow (sub : H ⊆ S) (w : S → Bool) : H → Bool :=
  fun i => w ⟨i, sub i.property⟩

/-- Test readings of degree at most k using only the decoded bits. -/
def Measured (f : Finset ι → ℕ) (k : ℕ) (S : Finset ι) (U : Multiset (S → Bool)) : Prop :=
  ∀ (T : Finset ι) (sub : T ⊆ S), T.card ≤ k →
    (U.filter fun w => ∀ i ∈ T.attach, narrow sub w i = true).card = f T

private theorem compatible (U : Multiset (ι → Bool)) :
    Measured f k S (project U S) ↔ Fits f k S U := by
  have eq (T : Finset ι) (sub : T ⊆ S) :
      ((project U S).filter fun w => ∀ i ∈ T.attach, narrow sub w i = true).card =
        reading U T := by
    unfold project reading
    rw [Multiset.filter_map, Multiset.card_map]
    apply congrArg Multiset.card
    apply Multiset.filter_congr
    intro w _
    simp [narrow]
  unfold Measured Fits
  simp_rw [eq]

private theorem extends_words (U : Multiset (S → Bool)) :
    ∃ W : Multiset (ι → Bool), project W S = U := by
  classical
  let ext (w : S → Bool) (i : ι) := if h : i ∈ S then w ⟨i,h⟩ else false
  refine ⟨U.map ext, ?_⟩
  have eq : (fun (w : ι → Bool) (i : S) => w i) ∘ ext = id := by
    funext w i
    simp [ext]
  unfold project
  rw [Multiset.map_map, eq, Multiset.map_id]

private theorem measured_unique {U V : Multiset (S → Bool)}
    (empty : f ∅ = k) (a : Measured f k S U) (b : Measured f k S V) : U = V := by
  obtain ⟨W, rfl⟩ := extends_words U
  obtain ⟨Y, rfl⟩ := extends_words V
  have r := compatible W |>.mp a
  have t := compatible Y |>.mp b
  have card : W.card = k := by
    simpa only [reading_empty, empty] using r ∅ (Finset.empty_subset _) (by simp)
  exact project_unique card.le (fun T sub ht => (r T sub ht).trans (t T sub ht).symm)

private theorem project_bag (S : Finset ι) (x : Fin k → ι → Bool) :
    project (bag x) S = bag (bits S ∘ x) := by
  unfold project bag bits
  rw [Multiset.map_coe, List.map_ofFn]

/-- Matching the global readings implies all the restricted readings. -/
theorem measured_bits {x : Fin k → ι → Bool}
    (reads : ∀ T : Finset ι, T.card ≤ k → reading (bag x) T = f T) (S : Finset ι) :
    Measured f k S (bag (bits S ∘ x)) := by
  rw [← project_bag, compatible]
  exact fun T _ hT => reads T hT

/-- Once the reconstructed bag has the requested header multiplicities,
every other matched decoding on a larger window is obtained from this
single assignment by permuting occurrences within their header classes. -/
theorem reconstruct {h : Fin k → H → Bool} (empty : f ∅ = k)
    (small : ∀ S : Finset ι, S.card ≤ 2*k-1 → ∃ U, Measured f k S U)
    (head : Measured f k H (bag h)) :
    ∃ x : Fin k → ι → Bool, bits H ∘ x = h ∧
      (∀ T : Finset ι, T.card ≤ k → reading (bag x) T = f T) ∧
      ∀ (S : Finset ι) (inside : H ⊆ S) (y : Fin k → S → Bool),
        Measured f k S (bag y) → narrow inside ∘ y = h →
        ∃ σ : Equiv.Perm (Fin k), h ∘ σ = h ∧ (bits S ∘ x) ∘ σ = y := by
  have lift (S : Finset ι) (hs : S.card ≤ k+k-1) : ∃ U, Fits f k S U := by
    obtain ⟨V, ok⟩ := small S (by omega)
    obtain ⟨W, rfl⟩ := extends_words V
    exact ⟨W, (compatible W).mp ok⟩
  obtain ⟨W, _, good, _⟩ := glue (le_refl k) empty.le lift
  have wm (S : Finset ι) : Measured f k S (project W S) :=
    (compatible W).mpr (fun T _ ht => good T ht)
  have labels : W.map (bits H) = bag h := measured_unique empty (wm H) head
  obtain ⟨x, rfl, hx⟩ := assign labels
  refine ⟨x, hx, good, ?_⟩
  intro S inside y mys ny
  have eq := measured_unique empty (wm S) mys
  rw [project_bag] at eq
  exact reassign eq (show narrow inside ∘ (bits S ∘ x) = h from hx) ny

private theorem step {s x y : ℤ} (nonneg : 0 ≤ s) (lt : x < y) : s*x+s ≤ s*y := by
  simpa only [Int.mul_add, Int.mul_one] using
    Int.mul_le_mul_of_nonneg_left (show x+1 ≤ y by omega) nonneg

/-- A monomial digit determines the reading and the outgoing carry.
With carry bound 100h and spacing 1000h it suffices to leave more
than 200h above the largest display in the radix. -/
theorem reading_unique {s Q b p d e c c' : ℤ} {r r' : ℕ}
    (gap : 2*b < s) (room : s*p + 2*b < Q)
    (cap : (r : ℤ) ≤ p) (cap' : (r' : ℤ) ≤ p)
    (left : |s*r+d-e-Q*c| ≤ b) (right : |s*r'+d-e-Q*c'| ≤ b) :
    r = r' ∧ c = c' := by
  obtain ⟨l₁, l₂⟩ := abs_le.mp left
  obtain ⟨r₁, r₂⟩ := abs_le.mp right
  have pos : 0 ≤ s := by omega
  have u := Int.mul_le_mul_of_nonneg_left cap pos
  have v := Int.mul_le_mul_of_nonneg_left cap' pos
  have a := Int.mul_nonneg pos (Int.natCast_nonneg r)
  have a' := Int.mul_nonneg pos (Int.natCast_nonneg r')
  have rad : 0 ≤ Q := by omega
  have same : c = c' := by
    rcases lt_trichotomy c c' with lt | eq | gt
    · have := step rad lt
      omega
    · exact eq
    · have := step rad gt
      omega
  subst c'
  refine ⟨?_, rfl⟩
  rcases lt_trichotomy (r : ℤ) (r' : ℤ) with lt | eq | gt
  · have := step pos lt
    omega
  · omega
  · have := step pos gt
    omega

end GrekosVerify
