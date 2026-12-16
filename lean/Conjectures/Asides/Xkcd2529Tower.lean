import Conjectures.Asides.Xkcd2529Exposure

/-! # The three vertical detours -/

namespace MarbleWalk.Detour

/-- Consecutive sites in a column, including both endpoints. -/
def up (x y : ℤ) : ℕ → Path
  | 0 => [(x,y)]
  | n+1 => (x,y) :: up x (y+1) n

@[simp] theorem up_head (x y : ℤ) (n : ℕ) : (up x y n).head? = some (x,y) := by
  cases n <;> rfl

@[simp] theorem up_length (x y : ℤ) (n : ℕ) : (up x y n).length = n+1 := by
  induction n generalizing y <;> simp [up, *]

@[simp] theorem up_last (x y : ℤ) (n : ℕ) : (up x y n).getLast? = some (x,y+n) := by
  induction n generalizing y with
  | zero => simp [up]
  | succ n ih =>
    change ([(x,y)] ++ up x (y+1) n).getLast? = _
    rw [List.getLast?_append, ih]
    simp
    omega

@[simp] theorem up_mem {p : Point} {x y : ℤ} {n : ℕ} :
    p ∈ up x y n ↔ p.1 = x ∧ y ≤ p.2 ∧ p.2 ≤ y+n := by
  rcases p with ⟨i,j⟩
  induction n generalizing y with
  | zero => simp [up]; omega
  | succ n ih => simp [up, ih]; omega

@[simp] theorem up_nodup (x y : ℤ) (n : ℕ) : (up x y n).Nodup := by
  induction n generalizing y with
  | zero => simp [up]
  | succ n ih =>
    rw [up,List.nodup_cons]
    exact ⟨fun e => by have h := (up_mem.mp e).2.1; simp at h, ih _⟩

@[simp] theorem up_chain (x y : ℤ) (n : ℕ) : (up x y n).IsChain Adj := by
  induction n generalizing y with
  | zero => simp [up]
  | succ n ih =>
    rw [up,List.isChain_cons]
    exact ⟨by simp [Adj], ih _⟩

@[simp] theorem down_chain (x y : ℤ) (n : ℕ) : (up x y n).reverse.IsChain Adj :=
  List.isChain_reverse.mpr ((up_chain x y n).imp fun _ _ h => h.symm)

def body (s : Kind) (x y d : ℤ) (r : ℕ) : Path :=
  match s with
  | .flat => up x (y+1) (r+1) ++ (up (x+d) (y+1) (r+1)).reverse
  | .stair => up x (y+1) (r+2) ++ (up (x+d) (y+2) (r+1)).reverse
  | .wrap => [(x+d,y+1)] ++ up x (y+1) (r+1) ++ (up (x+d) (y+2) r).reverse

def peak (s : Kind) (y : ℤ) (r : ℕ) : ℤ := y + r + 2 + delta s

theorem body_length (s : Kind) (x y d : ℤ) (r : ℕ) :
    (body s x y d r).length = (middle s x y d).length + 2 * (r+2) := by
  cases s <;> simp [body, middle] <;> omega

theorem body_ne_nil (s : Kind) (x y d : ℤ) (r : ℕ) : body s x y d r ≠ [] := by
  intro e
  have h := body_length s x y d r
  rw [e, List.length_nil] at h
  omega

theorem body_high (s : Kind) (x y d : ℤ) (r : ℕ) : (x,peak s y r) ∈ body s x y d r := by
  cases s <;> simp [body, peak, delta] <;> omega

theorem body_mem {s : Kind} {x y d : ℤ} {r : ℕ} {p : Point} (hp : p ∈ body s x y d r) :
    (p.1 = x ∧ y < p.2 ∧ p.2 ≤ peak s y r) ∨
    (p.1 = x+d ∧ y + delta s < p.2 ∧ p.2 ≤ peak s y r) := by
  rcases p with ⟨i,j⟩
  cases s <;> simp [body, peak, delta] at hp ⊢ <;> omega

theorem body_tall (s : Kind) (x y d : ℤ) (r : ℕ) : Tall (r+1) x (body s x y d r) := by
  have h (n : ℕ) (e : r ≤ n) : Tall (r+1) x (up x (y+1) n) :=
    ⟨_,List.infix_refl _,by simpa,fun _ hp => (up_mem.mp hp).1⟩
  cases s with
  | flat => exact (h (r+1) (by omega)).lift List.infix_append_left
  | stair => exact (h (r+2) (by omega)).lift List.infix_append_left
  | wrap => exact (h (r+1) (by omega)).lift (List.infix_append _ _ _)

theorem body_nodup (s : Kind) (x y d : ℤ) (r : ℕ) (hd : Sign d) : (body s x y d r).Nodup := by
  have sep (p q : ℤ) (m n : ℕ) :
      (up x p m ++ (up (x+d) q n).reverse).Nodup := by
    rw [List.nodup_append]
    refine ⟨up_nodup _ _ _,by simp,?_⟩
    intro a ha b hb e
    subst b
    have h₁ := (up_mem.mp ha).1
    have h₂ := (up_mem.mp (List.mem_reverse.mp hb)).1
    unfold Sign at hd
    omega
  cases s with
  | flat => exact sep _ _ _ _
  | stair => exact sep _ _ _ _
  | wrap =>
    rw [body, List.append_assoc, List.singleton_append, List.nodup_cons]
    refine ⟨?_,sep _ _ _ _⟩
    intro h
    simp at h
    unfold Sign at hd
    omega

private theorem bridge {a b : Path} {p q : Point} (ha : a.IsChain Adj) (hb : b.IsChain Adj)
    (e : a.getLast? = some p) (f : b.head? = some q) (hp : Adj p q) : (a ++ b).IsChain Adj :=
  ha.append hb (by simpa [e,f])

private theorem cap {x y d z : ℤ} {m n : ℕ} (hd : Sign d) (h : y + m = z + n) :
    (up x y m ++ (up (x+d) z n).reverse).IsChain Adj := by
  apply bridge (up_chain _ _ _) (down_chain _ _ _) (up_last _ _ _)
    ((List.head?_reverse).trans (up_last _ _ _))
  simp only [Adj, Sign] at hd ⊢
  omega

theorem body_chain (s : Kind) (x y d : ℤ) (r : ℕ) (hd : Sign d) :
    (segment (left s x y d) (right s x y d) (body s x y d r)).IsChain Adj := by
  have joinEnds (p q : Point) (u : Path) (hu : u.IsChain Adj) (v w : Point)
      (hv : u.head? = some v) (hw : u.getLast? = some w) (e : Adj p v) (f : Adj w q) :
      (segment p q u).IsChain Adj := by
    exact bridge (bridge (by simp) hu rfl hv e) (by simp)
      (by rw [List.getLast?_append,hw]; rfl) rfl f
  cases s with
  | flat =>
    refine joinEnds _ _ _ (cap hd (by omega)) (x,y+1) (x+d,y+1) ?_ ?_ ?_ ?_ <;>
      simp [body, List.head?_append, List.getLast?_append, left, right, Adj]
  | stair =>
    refine joinEnds _ _ _ (cap hd (by omega)) (x,y+1) (x+d,y+2) ?_ ?_ ?_ ?_ <;>
      simp [body, List.head?_append, List.getLast?_append, left, right, Adj]
  | wrap =>
    have step : ([(x+d,y+1)] ++ up x (y+1) (r+1) ++ (up (x+d) (y+2) r).reverse).IsChain Adj := by
      rw [List.append_assoc]
      refine bridge (q := (x,y+1)) (by simp) (cap hd (by omega)) rfl ?_ ?_
      · simp [List.head?_append]
      · unfold Sign at hd
        simp [Adj]
        omega
    refine joinEnds _ _ _ step (x+d,y+1) (x+d,y+2) rfl ?_ ?_ ?_
    · rw [body, List.getLast?_append, List.getLast?_reverse, up_head]
      rfl
    · simp [left, Adj]
      unfold Sign at hd
      omega
    · simp [right, Adj]
      unfold Sign at hd
      omega

end MarbleWalk.Detour
