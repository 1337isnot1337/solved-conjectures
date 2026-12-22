import Conjectures.StrongSixQuadratic

/-!
# A projection sensitive to an interior carry

A carry occurs in two adjacent digits. If its coefficient in a projected
row is nonzero, varying the carry produces b distinct values. The choices
for one parameter form a finite sample space including the auxiliary row.
-/

namespace StrongSixShift
open Finset Matrix
open scoped Classical
noncomputable section

variable {H K U F : Type} {A b h p n : ℕ}

/-- All choices for one parameter. A random table makes a separate
choice for each parameter and keeps it for every use of that parameter. -/
abbrev RowChoice (H U F : Type) (b h : ℕ) :=
  ((j : Option H) → Fin (blockLength h j - 1) → Fin b) × (U → F)

variable [Field F]

private theorem delta (c : Fin (n-1) → Fin b) (i : Fin (n-1)) (u v : Fin b) (r : ℕ) :
    (blockCarry (n := n) (Function.update c i u) r : F) -
      (blockCarry (n := n) (Function.update c i v) r : F) =
        if r = i.val+1 then (u.val : F) - v.val else 0 := by
  by_cases he : r = i.val+1
  · subst r
    have hi : i.val+1 < n := by omega
    simp [blockCarry,hi]
  rw [ite_eq_right he]
  unfold blockCarry
  split
  · next hr =>
    have hn : (⟨r-1,by omega⟩ : Fin (n-1)) ≠ i := by
      intro e
      have := congrArg Fin.val e
      simp only at this
      omega
    simp [Function.update_of_ne hn]
  · simp

private theorem block_difference (d : ℕ → ℤ) (l : Fin n → F) (c : Fin (n-1) → Fin b)
    (i : Fin (n-1)) (u v : Fin b) :
    (∑ t : Fin n, l t * (signed b d (blockCarry (n := n) (Function.update c i u)) t.val : F)) -
    (∑ t : Fin n, l t * (signed b d (blockCarry (n := n) (Function.update c i v)) t.val : F)) =
      ((b : F)*l ⟨i.val,by omega⟩ - l ⟨i.val+1,by omega⟩) * ((u.val : F)-v.val) := by
  let x := (⟨i.val,by omega⟩ : Fin n)
  let y := (⟨i.val+1,by omega⟩ : Fin n)
  let e (z : Fin b) := blockCarry (n := n) (Function.update c i z)
  have term (t : Fin n) :
      l t * (signed b d (e u) t.val : F) - l t * (signed b d (e v) t.val : F) =
        (if t = x then (b : F)*l t*((u.val : F)-v.val) else 0) -
        (if t = y then l t*((u.val : F)-v.val) else 0) := by
    calc
      _ = (b : F)*l t*((e u (t.val+1) : F)-e v (t.val+1)) -
          l t*((e u t.val : F)-e v t.val) := by
        simp only [signed,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
        ring
      _ = _ := by
        unfold e
        simp only [delta,Nat.succ_inj,Fin.ext_iff,x,y,mul_ite,mul_zero]
  rw [← sum_sub_distrib]
  refine (sum_congr rfl (fun t _ => term t)).trans ?_
  rw [sum_sub_distrib]
  simp [x,y,sub_mul]

private theorem cancel_update {J : Type} [Fintype J] [DecidableEq J] {B : J → Type}
    (f : ∀ j, B j → F) (x : ∀ j, B j) (j : J) (u v : B j)
    (eq : ∑ a, f a (Function.update x j u a) = ∑ a, f a (Function.update x j v a)) :
    f j u = f j v := by
  rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun a => f a
    (Function.update x j v a)) (mem_univ j),Function.update_self,Function.update_self] at eq
  have e : ∑ a ∈ univ.erase j, f a (Function.update x j u a) =
      ∑ a ∈ univ.erase j, f a (Function.update x j v a) := by
    refine sum_congr rfl fun a ha => ?_
    rw [Function.update_of_ne (mem_erase.mp ha).1,Function.update_of_ne (mem_erase.mp ha).1]
  rw [e] at eq
  exact add_right_cancel eq

variable [DecidableEq H]

/-- Replace one interior carry, leaving every other choice unchanged. -/
def setCarry (q : RowChoice H U F b h) (j : Option H) (i : Fin (blockLength h j - 1))
    (v : Fin b) : RowChoice H U F b h :=
  (Function.update q.1 j (Function.update (q.1 j) i v),q.2)

omit [Field F] in
private theorem replace (q : RowChoice H U F b h) (j : Option H)
    (i : Fin (blockLength h j - 1)) (u v : Fin b) :
    setCarry (setCarry q j i u) j i v = setCarry q j i v := by
  simp [setCarry]

omit [Field F] in
private theorem restore (q : RowChoice H U F b h) (j : Option H)
    (i : Fin (blockLength h j - 1)) : setCarry q j i (q.1 j i) = q := by
  simp [setCarry,Function.update_eq_self]

variable [Fintype H] [Fintype U]

/-- The row at z depends only on the choice made at z. -/
def slopeRow (z : H → Fin A) (q : RowChoice H U F b h) : Blocks H h ⊕ U → F :=
  slopeTable (fun _ => q.1) (fun _ => q.2) z

omit [DecidableEq H] [Fintype U] in
theorem table_entry (z : H → Fin A) (q : (H → Fin A) → RowChoice H U F b h) :
    slopeRow z (q z) = slopeTable (fun t => (q t).1) (fun t => (q t).2) z := rfl

/-- With all other choices fixed the projection is injective in a
carry whose coefficient is nonzero. -/
theorem carry_injective [CharP F p] (hb : b ≤ p)
    (L : Matrix K (Blocks H h ⊕ U) F) (k : K) (j : Option H)
    (i : Fin (blockLength h j - 1))
    (hne : L k (.inl ⟨j,⟨i.val+1,by omega⟩⟩) ≠ (b : F)*L k (.inl ⟨j,⟨i.val,by omega⟩⟩))
    (z : H → Fin A) (q : RowChoice H U F b h) :
    Function.Injective (fun v => L *ᵥ slopeRow z (setCarry q j i v)) := by
  intro u v eq
  let l (a : Option H) (t : Fin (blockLength h a)) := L k (.inl ⟨a,t⟩)
  let d (a : Option H) := ordinary b (encoded (coordinates z) a)
  let f (a : Option H) (c : Fin (blockLength h a - 1) → Fin b) :=
    ∑ t : Fin (blockLength h a), l a t * (signed b (d a)
      (blockCarry (n := blockLength h a) c) t.val : F)
  have he := congrFun eq k
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_sigma] at he
  have hh : f j (Function.update (q.1 j) i u) = f j (Function.update (q.1 j) i v) :=
    cancel_update f q.1 j _ _ (add_right_cancel he)
  have hd := (block_difference (d j) (l j) (q.1 j) i u v).symm.trans (sub_eq_zero.mpr hh)
  have hc := (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hne.symm)
  exact Fin.ext ((CharP.natCast_injOn_Iio F p) (u.isLt.trans_le hb) (v.isLt.trans_le hb)
    (sub_eq_zero.mp hc))

/-- For a fixed parameter and a given target, at most a 1/b fraction
of all row choices realize the target. The denominator counts both the
interior carries and the auxiliary entries, with no rank restriction. -/
theorem carry_probability [Fintype F] [CharP F p] (hb : b ≤ p)
    (L : Matrix K (Blocks H h ⊕ U) F) (hL : ¬ KillsCarries b L)
    (z : H → Fin A) (w : K → F) :
    (univ.filter fun q : RowChoice H U F b h => L *ᵥ slopeRow z q = w).card * b ≤
      Fintype.card (RowChoice H U F b h) := by
  unfold KillsCarries at hL
  push Not at hL
  obtain ⟨k,j,t,ht,hne⟩ := hL
  let i : Fin (blockLength h j - 1) := ⟨t,by omega⟩
  have inj := carry_injective hb L k j i hne z
  let G := univ.filter fun q : RowChoice H U F b h => L *ᵥ slopeRow z q = w
  have bound : (G ×ˢ (univ : Finset (Fin b))).card ≤
      (univ : Finset (RowChoice H U F b h)).card := by
    apply card_le_card_of_injOn (fun x => setCarry x.1 j i x.2) (fun _ _ => mem_univ _)
    rintro ⟨q,u⟩ hq ⟨r,v⟩ hr eq
    have hq' : L *ᵥ slopeRow z q = w := (mem_filter.mp (mem_product.mp hq).1).2
    have hr' : L *ᵥ slopeRow z r = w := (mem_filter.mp (mem_product.mp hr).1).2
    change setCarry q j i u = setCarry r j i v at eq
    have same (a : Fin b) : setCarry q j i a = setCarry r j i a := by
      rw [← replace q j i u a,eq,replace]
    have old : q.1 j i = r.1 j i := by
      apply inj q
      dsimp only
      rw [restore,same,restore,hq',hr']
    have orig : q = r := by
      have he := same (q.1 j i)
      rw [restore,old,restore] at he
      exact he
    have new := congrArg (fun x : RowChoice H U F b h => x.1 j i) eq
    simp only [setCarry,Function.update_self] at new
    exact Prod.ext orig new
  simpa only [card_product,card_univ,Fintype.card_fin] using bound

end
end StrongSixShift
