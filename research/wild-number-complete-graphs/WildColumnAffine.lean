import WildColumnLayout

/-! # Pulling back the maps under an affine change of coordinates -/

namespace WildExchange.Pairs
open Finset Cyclic
open Fin.CommRing

abbrev Change := Fin 10 × Vector3

/-- Use every nonzero multiplier and three independent translations. -/
def line (g : Change) (k : Layer) : Equiv.Perm Block :=
  row (g.1,get g.2 k,0)

theorem formula (g : Change) (k : Layer) (i : Block) :
    line g k i = g.1.succ*i+get g.2 k := rfl

def rename (h : Layer) (g : Change) : Equiv.Perm Point where
  toFun
    | none => none
    | some (i,k) => some (line g k i,k+h)
  invFun
    | none => none
    | some (i,k) => some ((line g (k-h)).symm i,k-h)
  left_inv := by
    rintro (_|⟨i,k⟩)
    · rfl
    simp
  right_inv := by
    rintro (_|⟨i,k⟩)
    · rfl
    simp

theorem rename_some (h : Layer) (g : Change) (i k) :
    rename h g (some (i,k)) = some (line g k i,k+h) := rfl

def pull (h : Layer) (g : Change) (v : Vector3) :=
  tab fun k => (line g k).symm (get v (k+h))

theorem image_get (h : Layer) (g : Change) (v : Vector3) (k) :
    line g k (get (pull h g v) k) = get v (k+h) := by
  rw [pull,at_tab,Equiv.apply_symm_apply]

private theorem flip (g : Change) (k : Layer) (i z : Block) :
    line g k (reflect z i) = reflect (line g k z) (line g k i) := by
  simp only [formula,reflect]
  ring

private theorem across (g : Change) (u k : Layer) (i z r : Block) :
    line g k i-line g k z+line g u r = line g u (i-z+r) := by
  simp only [formula]
  ring

theorem transport (h : Layer) (g : Change) (j : Layer) (v : Vector3) (x : Point) :
    basic j v (rename h g x) =
      rename h g (basic (j-h) (pull h g v) x) := by
  have root : rename h g none = none := rfl
  rcases x with _|⟨i,k⟩
  · rw [root,basic,basic,rename_some,image_get,sub_add_cancel]
  rw [rename_some,basic,basic]
  by_cases e : k = j-h
  · subst k
    rw [sub_add_cancel,ite_eq_left rfl,ite_eq_left rfl]
    have same : line g (j-h) i = get v j ↔ i = get (pull h g v) (j-h) := by
      have e := (line g (j-h)).injective.eq_iff (a := i) (b := get (pull h g v) (j-h))
      rw [image_get,sub_add_cancel] at e
      exact e
    simp only [same]
    split
    · rfl
    rw [rename_some,flip,image_get,sub_add_cancel]
  have diff : k+h ≠ j := fun eq => e (eq_sub_iff_add_eq.mpr eq)
  rw [ite_eq_right diff,ite_eq_right e,rename_some]
  have change : 2*j-(k+h) = 2*(j-h)-k+h := by ring
  rw [change,← across,image_get,image_get]

theorem basic_pull (h : Layer) (g : Change) (j : Layer) (v : Vector3) :
    (fun p => (rename h g).symm (basic j v (rename h g p))) = basic (j-h) (pull h g v) := by
  funext p
  rw [transport,Equiv.symm_apply_apply]

/-- Normalize the pulled-back difference up to sign. -/
def next (r : Fin 10) (d : Fin 5) : Fin 5 :=
  let n := ((row (r,0,0)).symm (step d)).val
  ⟨((min n (11-n)-1)%5),Nat.mod_lt _ (by decide)⟩

private theorem directions : ∀ r : Fin 10, ∀ d : Fin 5, ∀ z : Block,
    (r.succ*z = step d ∨ r.succ*z = -step d) ↔
      (z = step (next r d) ∨ z = -step (next r d)) := by
  decide +kernel

def code (h : Layer) (v : Vector3) (d : Fin 5) (g : Change) : Trial :=
  (next g.1 d,pull h g v)

/-- Keep one extra bit since the five nonzero differences up to sign
each come from two of the ten multipliers. -/
def signedCode (h : Layer) (v : Vector3) (d : Fin 5) (g : Change) :=
  (decide (g.1.val < 5),code h v d g)

theorem injective (h : Layer) (v : Vector3) (d : Fin 5) :
    Function.Injective (signedCode h v d) := by
  intro g f e
  have one : ∀ r s : Fin 10, ∀ t : Fin 5,
      decide (r.val < 5) = decide (s.val < 5) → next r t = next s t → r = s := by
    decide +kernel
  have fst : g.1 = f.1 := one _ _ d (congrArg Prod.fst e)
    (congrArg (fun p : Bool × Trial => p.2.1) e)
  have snd : pull h g v = pull h f v := congrArg (fun p : Bool × Trial => p.2.2) e
  have equal (k) : get g.2 k = get f.2 k := by
    have a := image_get h g v k
    rw [snd,← image_get h f v k,formula,formula,fst] at a
    exact add_left_cancel a
  exact Prod.ext fst (Prod.ext (equal 0) (Prod.ext (equal 1) (equal 2)))

theorem switch_pull (h : Layer) (g : Change) (j l : Layer) (v : Vector3) (d : Fin 5) :
    (fun p => (rename h g).symm (switch j l v (step d) (rename h g p))) =
      switch (j-h) (l-h) (pull h g v) (step (next g.1 d)) := by
  funext p
  apply (rename h g).symm_apply_eq.mpr
  rcases p with _|⟨i,k⟩
  · exact transport h g j v none
  have eq : line g k i-get v (k+h) = g.1.succ*(i-get (pull h g v) k) := by
    rw [← image_get h g v k,formula,formula]
    ring
  rw [rename_some,switch,switch,eq]
  simp only [directions]
  split <;> rw [← rename_some,transport]

theorem partner_pull (r : Kind) (h : Layer) (g : Change) (j : Layer) (t : Trial) :
    (fun p => (rename h g).symm (partner r j t (rename h g p))) =
      partner r (j-h) (code h t.2 t.1 g) := by
  have e : j+1-h = j-h+1 := add_sub_right_comm j 1 h
  cases r
  · simp only [partner,switch_pull,e,code]
  · simp only [partner,switch_pull,e,code]
  · exact basic_pull h g j t.2

end WildExchange.Pairs
