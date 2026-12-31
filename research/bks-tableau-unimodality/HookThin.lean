import HookTails
import HookSign

/-!
# Unimodality when at most four cells lie off the first row or column

Apply the sign inequalities to the hook products with their first
row cancelled. A zero at the end of the shape has no cells.
-/

namespace HookAudit.Thin
open Sporadic Rows Cells Formula

private def parity (j : ℕ) : ℤ := if j%2 = 0 then 1 else 0

private theorem parity_ok : factors [2] parity = start := by
  funext k
  simp only [factors,diff,parity,start]
  split_ifs <;> omega

private theorem up2 (L : ℕ) (lo : 2 ≤ L) (odd : L%2 = 1) (f : Seq)
    (formula : factors [1,2] f = factors [L-1,L+2] start)
    (fin : Families.Polynomial f) : Unimodal (2*L-2) f := by
  apply positive formula fin (by simp) rfl (by simp; omega) parity_ok
  intro k hk le
  simp only [factors,diff,parity]
  split_ifs <;> omega

private theorem up11 (L : ℕ) (lo : 1 ≤ L) (f : Seq)
    (formula : factors [1,2] f = factors [L,L+1] start)
    (fin : Families.Polynomial f) : Unimodal (2*L-2) f := by
  apply positive formula fin (by simp) rfl (by simp; omega) parity_ok
  intro k hk le
  simp only [factors,diff,parity]
  split_ifs <;> omega

private theorem up1 (L : ℕ) (lo : 1 ≤ L) (f : Seq)
    (formula : factors [1] f = factors [L] start)
    (fin : Families.Polynomial f) : Unimodal (L-1) f := by
  apply positive formula fin (by simp) rfl (by simp; omega) (b := start) rfl
  intro k hk le
  simp only [factors,diff,start]
  split_ifs <;> omega

private theorem up0 (f : Seq) (_ : factors [] f = factors [] start)
    (_ : Families.Polynomial f) : Unimodal 0 f :=
  ⟨0,le_rfl,by intros; omega,by intros; omega⟩

theorem pad_nil (a : Shape) (r : ℕ) :
    diagram (a ++ List.replicate r 0) = diagram a := by
  ext p
  change (p.2 < width _ _) ↔ (p.2 < width _ _)
  unfold width
  by_cases short : p.1 < a.length
  · rw [List.getElem?_append_left short]
  rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by omega : a.length ≤ p.1)]
  simp [List.getElem?_replicate]
  split <;> simp

def found (L : ℕ) (t : Shape) :=
  t = [2,2] ∨ (L%2 = 0 ∧ (t = [2] ∨ t = [4] ∨ t = [2,1,1]))

private theorem cases4 (t : Shape) (small : t.sum ≤ 4) (pos : ∀ i ∈ t, 0 < i)
    (shape : t.Pairwise (· ≥ ·)) :
    t = [] ∨ t = [1] ∨ t = [2] ∨ t = [1,1] ∨
    t = [3] ∨ t = [2,1] ∨ t = [1,1,1] ∨ t = [4] ∨ t = [3,1] ∨
    t = [2,2] ∨ t = [2,1,1] ∨ t = [1,1,1,1] := by
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e,l⟩⟩⟩⟩⟩ <;>
    simp at small pos shape ⊢ <;> omega


private theorem ok (L : ℕ) (lo : 6 ≤ L) (t : Shape) (small : t.sum ≤ 4)
    (pos : ∀ i ∈ t, 0 < i) (shape : t.Pairwise (· ≥ ·)) (other : ¬found L t) :
    Unimodal (limit (L :: t)) (distribution (diagram (L :: t))) := by
  rcases cases4 t small pos shape with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine pass (D := 0) (N := []) (H := []) (by simp)
      (by decide) ?_ (by decide +kernel) (by simp) (by simp)
      (up0)
    rfl
  · refine pass (D := L-1) (N := [L]) (H := [1]) (by simp; omega)
      (by decide) ?_ (by decide +kernel) (by simp; omega) (by simp; omega)
      (up1 L (by omega))
    change [L+1-1] = _
    simp
  · have odd : L%2 = 1 := by simp [found] at other; omega
    have eq := pad_nil [L,2] 1
    rw [← eq]
    change Unimodal (limit (L :: [2,0])) (distribution (diagram (L :: [2,0])))
    refine pass (D := 2*L-2) (N := [L-1,L+2]) (H := [1,2]) (by simp; omega)
      (by decide) ?_ (by decide +kernel) (by simp; omega) (by simp; omega)
      (up2 L (by omega) odd)
    change [L+1-2,L+2-0] = _
    simp
  · refine pass (D := 2*L-2) (N := [L,L+1]) (H := [1,2]) (by simp; omega)
      (by decide) ?_ (by decide +kernel) (by simp; omega) (by simp; omega)
      (up11 L (by omega))
    change [L+1-1,L+2-1] = _
    simp
  · have eq := pad_nil [L,3] 2
    rw [← eq]
    change Unimodal (limit (L :: [3,0,0])) (distribution (diagram (L :: [3,0,0])))
    refine pass (D := 3*L-3) (N := [L-2,L+2,L+3]) (H := [1,3,2]) (by simp; omega)
      (by decide) ?_ (by decide +kernel) (by simp; omega) (by simp; omega)
      (up3 L (by omega))
    change [L+1-3,L+2-0,L+3-0] = _
    simp
  · have eq := pad_nil [L,2,1] 1
    rw [← eq]
    change Unimodal (limit (L :: [2,1,0])) (distribution (diagram (L :: [2,1,0])))
    refine pass (D := 3*L-2) (N := [L-1,L+1,L+3]) (H := [1,3,1]) (by simp; omega)
      (by decide) ?_ (by decide +kernel) (by simp; omega) (by simp; omega)
      (up21 L (by omega))
    change [L+1-2,L+2-1,L+3-0] = _
    simp
  · refine pass (D := 3*L-3) (N := [L,L+1,L+2]) (H := [1,3,2]) (by simp; omega)
      (by decide) ?_ (by decide +kernel) (by simp; omega) (by simp; omega)
      (up111 L (by omega))
    change [L+1-1,L+2-1,L+3-1] = _
    simp
  · have odd : L%2 = 1 := by simp [found] at other; omega
    have eq := pad_nil [L,4] 3
    rw [← eq]
    change Unimodal (limit (L :: [4,0,0,0])) (distribution (diagram (L :: [4,0,0,0])))
    refine pass (D := 4*L-4) (N := [L-3,L+2,L+3,L+4]) (H := [1,4,3,2]) (by simp; omega)
      (by decide) ?_ (by decide +kernel) (by simp; omega) (by simp; omega)
      (up4 L (by omega) odd)
    change [L+1-4,L+2-0,L+3-0,L+4-0] = _
    simp
  · have eq := pad_nil [L,3,1] 2
    rw [← eq]
    change Unimodal (limit (L :: [3,1,0,0])) (distribution (diagram (L :: [3,1,0,0])))
    refine pass (D := 4*L-2) (N := [L-2,L+1,L+3,L+4]) (H := [1,4,2,1]) (by simp; omega)
      (by decide) ?_ (by decide +kernel) (by simp; omega) (by simp; omega)
      (up31 L (by omega))
    change [L+1-3,L+2-1,L+3-0,L+4-0] = _
    simp
  · exact (other (Or.inl rfl)).elim
  · have odd : L%2 = 1 := by simp [found] at other; omega
    have eq := pad_nil [L,2,1,1] 1
    rw [← eq]
    change Unimodal (limit (L :: [2,1,1,0])) (distribution (diagram (L :: [2,1,1,0])))
    refine pass (D := 4*L-2) (N := [L-1,L+1,L+2,L+4]) (H := [1,4,2,1]) (by simp; omega)
      (by decide) ?_ (by decide +kernel) (by simp; omega) (by simp; omega)
      (up211 L (by omega) odd)
    change [L+1-2,L+2-1,L+3-1,L+4-0] = _
    simp
  · refine pass (D := 4*L-4) (N := [L,L+1,L+2,L+3]) (H := [1,4,3,2]) (by simp; omega)
      (by decide) ?_ (by decide +kernel) (by simp; omega) (by simp; omega)
      (up1111 L (by omega))
    change [L+1-1,L+2-1,L+3-1,L+4-1] = _
    simp

private theorem absent (L : ℕ) (lo : 6 ≤ L) (t : Shape) (bad : found L t) :
    ¬Unimodal (limit (L :: t)) (distribution (diagram (L :: t))) := by
  obtain ⟨n,m,h⟩ : ∃ n m : ℕ, L :: (t ++ List.replicate n 0) ∈
      [[2*m+4,2,0,0],[2*m+6,4,0,0],[2*m+2,2,1,1],[m+6,2,2,0]] := by
    rcases bad with rfl | ⟨even,rfl|rfl|rfl⟩
    · exact ⟨1,L-6,by simp; omega⟩
    · exact ⟨2,L/2-2,by simp; omega⟩
    · exact ⟨2,L/2-3,by simp; omega⟩
    · exact ⟨0,L/2-1,by simp; omega⟩
  have a := (exceptions.2.1 m _ h).1
  have b : limit ((L::t) ++ List.replicate n 0) = limit (L::t) := by
    simp [limit]
  change ¬Unimodal (limit ((L::t) ++ List.replicate n 0))
    (distribution (diagram ((L::t) ++ List.replicate n 0))) at a
  rwa [pad_nil,b] at a

theorem mirror (a : Shape) (p : a.Pairwise (· ≥ ·)) :
    Unimodal (limit a) (distribution (transposed (diagram a))) ↔
      Unimodal (limit a) (distribution (diagram a)) := by
  rw [original p,reflected p]
  constructor
  · intro h
    by_contra bad
    exact column_exception a bad h
  rintro ⟨i,l,inc,dec⟩
  have r (k : ℕ) (hk : k ≤ limit a) :
      columnCoefficients a k = coefficients a (limit a - k) := by
    rw [reflect a _ (by omega),show limit a - (limit a - k) = k by omega]
  refine ⟨limit a-i,by omega,?_,?_⟩
  · intro k hk mid
    rw [r _ (by omega),r _ (by omega),show limit a-(k-1)=limit a-k+1 by omega]
    exact dec (limit a-k+1) (by omega) (by omega)
  · intro k mid le
    rw [r _ (by omega),r _ (by omega),show limit a-(k-1)=limit a-k+1 by omega]
    exact inc (limit a-k+1) (by omega) (by omega)

/-- A three by three square, the tails (2,2) except at lengths
three and five, and the three even-length families. Includes the
small rectangles and the sporadic shape (4,2,2). -/
def listedTail (L : ℕ) (t : Shape) :=
  (L = 3 ∧ t = [3]) ∨ (t = [2,2] ∧ L ≠ 3 ∧ L ≠ 5) ∨
    (L%2 = 0 ∧ (t = [2] ∨ t = [4] ∨ t = [2,1,1]))

private theorem short_rows (L : ℕ) (lo : 1 ≤ L) (hi : L < 6)
    (t : Shape) (small : t.sum ≤ 4) (pos : ∀ i ∈ t, 0 < i)
    (shape : (L::t).Pairwise (· ≥ ·)) :
    Unimodal (limit (L :: t)) (distribution (diagram (L :: t))) ↔ ¬ listedTail L t := by
  rw [Formula.check shape (Limits.Range.small (by simp; omega))]
  have c := cases4 t small pos (List.pairwise_cons.mp shape).2
  have l : L=1 ∨ L=2 ∨ L=3 ∨ L=4 ∨ L=5 := by omega
  unfold listedTail
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases l with rfl|rfl|rfl|rfl|rfl <;> revert shape <;> decide +kernel

/-- Both directions of 8.1 for every partition with at most four
cells outside the first row or column, in all sizes. -/
theorem classification (L : ℕ) (lo : 1 ≤ L) (t : Shape) (small : t.sum ≤ 4)
    (pos : ∀ i ∈ t, 0 < i) (shape : (L::t).Pairwise (· ≥ ·)) :
    (Unimodal (limit (L :: t)) (distribution (diagram (L :: t))) ↔ ¬listedTail L t) ∧
    (Unimodal (limit (L :: t)) (distribution (transposed (diagram (L :: t)))) ↔
      ¬listedTail L t) := by
  rw [mirror _ shape, and_self]
  by_cases big : 6 ≤ L
  · have same : listedTail L t ↔ found L t := by
      simp [listedTail,found,show L ≠ 3 by omega,show L ≠ 5 by omega]
    rw [same]
    exact ⟨fun u f => absent L big t f u,ok L big t small pos (List.pairwise_cons.mp shape).2⟩
  exact short_rows L lo (by omega) t small pos shape

end HookAudit.Thin
