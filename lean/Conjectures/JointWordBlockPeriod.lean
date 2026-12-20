import Conjectures.JointWordBlockChoice

/-! A least positive period divides the length of the circular block.
A shorter period would therefore write the block as a proper power. -/

namespace FerayNonpower.Joint

open FreeGroup
open scoped Classical
noncomputable section

variable {α : Type} {b : List (α × Bool)} {f : ℕ → α × Bool}

theorem period_mod {d : ℕ} (h : Function.Periodic f d) (k : ℕ) : f (k % d) = f k := by
  have e := h.nat_mul (k / d) (k % d)
  rwa [Nat.cast_id, Nat.mul_comm, Nat.mod_add_div, eq_comm] at e

theorem repeat_prefix {d n : ℕ} (h : Function.Periodic f d) :
    (List.ofFn fun i : Fin (n*d) => f i) =
      (List.replicate n (List.ofFn fun i : Fin d => f i)).flatten := by
  rw [List.ofFn_mul, ← List.ofFn_const]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  change f (i.val*d+j.val) = f j.val
  rw [Nat.add_comm]
  simpa only [Nat.cast_id] using h.nat_mul i.val j.val

/-- Minimality against powers rules out any shorter positive period,
including periods which are not themselves divisors of the length. -/
theorem shortest_period (hp : 0 < b.length)
    (hmin : ∀ (v : List (α × Bool)) (n : ℕ), 0 < n → SameRoot (mk b) (mk v ^ n) →
      b.length ≤ v.length)
    (hb : ∀ k (hk : k < b.length), f k = b[k]) (hper : Function.Periodic f b.length)
    {d : ℕ} (hd : 0 < d) (h : Function.Periodic f d) : b.length ≤ d := by
  have ex : ∃ n, 0 < n ∧ Function.Periodic f n := ⟨d, hd, h⟩
  let p := Nat.find ex
  obtain ⟨hp',hfp⟩ : 0 < p ∧ Function.Periodic f p := Nat.find_spec ex
  have hr : Function.Periodic f (b.length % p) := by
    intro k
    rw [← period_mod hfp (k + _), Nat.add_mod_mod, period_mod hfp, hper]
  have hdiv : p ∣ b.length := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra hn
    exact (Nat.mod_lt _ hp').not_ge (Nat.find_min' ex ⟨Nat.pos_of_ne_zero hn,hr⟩)
  obtain ⟨n,hn⟩ := hdiv
  have hn' : 0 < n := Nat.pos_of_ne_zero (by intro e; apply hp.ne'; rw [hn,e,Nat.mul_zero])
  let v := List.ofFn fun i : Fin p => f i
  have he : b = (List.replicate n v).flatten := by
    unfold v
    rw [← repeat_prefix hfp]
    apply List.ext_getElem (by rw [List.length_ofFn, Nat.mul_comm, hn])
    intro i hi _
    rw [List.getElem_ofFn]
    exact (hb i hi).symm
  have hm := hmin v n hn' (by rw [pow_mk, ← he]; exact SameRoot.refl _)
  rw [show v.length = p from List.length_ofFn] at hm
  exact hm.trans (Nat.find_min' ex ⟨hd,h⟩)

theorem rotation_rigid (l : List (α × Bool)) (hp : 0 < l.length)
    (hm : ∀ (v : List (α × Bool)) (n : ℕ), 0 < n → SameRoot (mk l) (mk v ^ n) →
      l.length ≤ v.length)
    (i j : Fin l.length)
    (he : ∀ k < l.length, l[(i.val+k)%l.length]'(Nat.mod_lt _ hp) =
      l[(j.val+k)%l.length]'(Nat.mod_lt _ hp)) : i = j := by
  let g (n : ℕ) := l[n % l.length]'(Nat.mod_lt _ hp)
  have hper : Function.Periodic g l.length := by
    intro k
    simp [g]
  have hb (k : ℕ) (hk : k < l.length) : g k = l[k] := by simp [g,Nat.mod_eq_of_lt hk]
  have hshift (k : ℕ) : g (i.val + k) = g (j.val + k) := by
    simpa only [g,Nat.add_mod_mod] using he (k % l.length) (Nat.mod_lt _ hp)
  have haux (u v : Fin l.length) (huv : u < v) (hs : ∀ k, g (u.val+k) = g (v.val+k)) : False := by
    have hd : 0 < v.val - u.val := Nat.sub_pos_of_lt huv
    have hv : Function.Periodic g (v.val - u.val) := by
      intro k
      have ha := hs (l.length - u.val + k)
      rw [show u.val + (l.length - u.val + k) = k + l.length by omega,
        show v.val + (l.length - u.val + k) = k + (v.val - u.val) + l.length by omega,
        hper,hper] at ha
      exact ha.symm
    exact (show v.val - u.val < l.length by omega).not_ge (shortest_period hp hm hb hper hd hv)
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (haux i j hij hshift).elim
  · exact hij
  · exact (haux j i hij fun k => (hshift k).symm).elim

/-- A positive power, read cyclically, gives the very same infinite sequence.
Consequently no other spelling of that power by repetition has a shorter block. -/
theorem shortest_replication (hp : 0 < b.length)
    (hm : ∀ (v : List (α × Bool)) (n : ℕ), 0 < n → SameRoot (mk b) (mk v ^ n) →
      b.length ≤ v.length)
    {n m : ℕ} {v : List (α × Bool)} (hn : 0 < n)
    (he : (List.replicate n b).flatten = (List.replicate m v).flatten) :
    b.length ≤ v.length := by
  have hpos := Nat.mul_pos hn hp
  have hl : n * b.length = m * v.length := by
    simpa [List.length_flatten] using congrArg List.length he
  have hv : 0 < v.length := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at hl
    exact hpos.ne' hl
  let g (l : List (α × Bool)) (h : 0 < l.length) (k : ℕ) := l[k % l.length]'(Nat.mod_lt _ h)
  have hper (l : List (α × Bool)) (h : 0 < l.length) :
      Function.Periodic (g l h) l.length := by intro k; simp [g]
  have hg (l : List (α × Bool)) (h : 0 < l.length) (k : ℕ) (hk : k < l.length) :
      g l h k = l[k] := by simp [g,Nat.mod_eq_of_lt hk]
  have hr (l : List (α × Bool)) (h : 0 < l.length) (t : ℕ) :
      (List.replicate t l).flatten = List.ofFn fun i : Fin (t*l.length) => g l h i := by
    rw [repeat_prefix (hper l h)]
    have heq : (List.ofFn fun i : Fin l.length => g l h i) = l := by
      apply List.ext_getElem List.length_ofFn
      intro i _ hi
      rw [List.getElem_ofFn]
      exact hg l h i hi
    rw [heq]
  have hf : g b hp = g v hv := by
    rw [hr _ hp,hr _ hv] at he
    funext k
    have hp₁ : Function.Periodic (g b hp) (n*b.length) := by
      simpa only [Nat.cast_id] using (hper b hp).nat_mul n
    have hp₂ : Function.Periodic (g v hv) (n*b.length) := by
      rw [hl]
      simpa only [Nat.cast_id] using (hper v hv).nat_mul m
    rw [← period_mod hp₁ k, ← period_mod hp₂ k]
    rw [← hl] at he
    exact congrFun (List.ofFn_injective he) ⟨_,Nat.mod_lt _ hpos⟩
  exact shortest_period hp hm (hg _ hp) (hper _ hp) hv (by rw [hf]; exact hper _ hv)

end
end FerayNonpower.Joint
