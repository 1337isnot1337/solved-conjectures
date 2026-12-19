import Conjectures.PostageRecovery

namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

variable {n p H D : ℕ} {ℓ : Fin n → ℤ}

variable {x y : Word h T n}

variable {M : Moduli (Cell h T)}

omit [Fintype T] in
theorem lone_kind (hb : ¬ P.both (labels a)) (hi : gone P a i) :
    kind P a i = .assist (labels a) := by
  unfold gone at hi
  cases he : kind P a i <;> simp [he,hb] at hi ⊢
  exact hi

omit [Fintype T] in
theorem helper_gone (hb : ¬ P.both (labels a)) (i : Cell h T) :
    gone P a i ↔ i.2 = aux (labels a) := by
  refine ⟨fun h => (assist_iff.mp (lone_kind hb h)).1,?_⟩
  intro h
  have hu : kind P a i = .assist (labels a) :=
    assist_iff.mpr ⟨h,⟨size_labels a,hb⟩,inside _ _⟩
  simp [gone,hu]

omit [Fintype T] in
theorem help_lo (P : Pair T) (o : Fin h) (A : Finset T) (v : T) :
    help P o A v (low o) = if v = P.pivot A then 1 else 0 := by
  have h : ¬panel P o A (low o) := by
    rintro ⟨_,_,_,hx⟩
    simp [side,low] at hx
  unfold low at h
  simp [help,stripe,h,dot,low,side]

omit [Fintype T] in
theorem help_hi (P : Pair T) (o : Fin h) (hw : w ∈ A) (hn : w ≠ P.pivot A) (v : T) :
    help P o A v (side o A w) = if v = P.pivot A ∨ v = w then 1 else 0 := by
  have h : panel P o A (side o A w) := ⟨_,hw,hn,rfl⟩
  unfold side at h
  by_cases hv : v = P.pivot A <;> simp [help,stripe,h,dot,low,side,hv]

theorem Match.one (he : Match P o f ℓ M a x y)
    (ht : ∀ i, ¬gone P a i → digit x i = digit y i) (hi : gone P a i)
    (hr : signal P o f ℓ a x r i - signal P o f ℓ a y r i =
      ((digit x i).val:ℤ) - (digit y i).val)
    (hu : ∀ j, gone P a j → j ≠ i → signal P o f ℓ a x r j = signal P o f ℓ a y r j)
    (hn : n ≤ M.m r) : digit x i = digit y i := by
  let d : ℤ := ((digit x i).val:ℤ) - (digit y i).val
  have hd : (M.m r:ℤ) ∣ d := by
    have hh := he.rest ht r (fun j => if j = i then d else 0)
      (by
        intro j hj
        by_cases hij : j = i
        · subst j
          simpa only [ite_true] using hr
        simp [hu j hj hij,hij])
      (fun j hj => by simp [show j ≠ i from fun hh => hj (hh.symm ▸ hi)])
    simpa using hh
  have ha : |d| < (M.m r:ℤ) := by
    rw [abs_lt]
    unfold d
    constructor <;> omega
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  apply Fin.ext
  unfold d at hz
  omega

end
end Postage.Signed
