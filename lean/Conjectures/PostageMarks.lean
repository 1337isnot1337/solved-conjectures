import Conjectures.PostageTranslate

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

def mark (P : Pair T) (o : Fin h) (f : Data h T) (ℓ : Fin n → ℤ)
    (M : Moduli (Cell h T)) (v : T) (d : Digit T n) :=
  M.pack (fun r => ∑ t, read P o f ℓ v t (d t) r)

theorem mark_sum (a : Fin h ↪ T) (x : Word h T n) :
    (∑ i, mark P o f ℓ M (a i) (x i)) =
      M.pack (fun r => ∑ i, signal P o f ℓ a x r i) := by
  simp only [mark,Moduli.pack,mul_sum]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type,signal,digit]

theorem mark_inj (hs : Safe (fun a => screen P o a f) D H)
    (hf : Frame o M p D) (hn : n+H ≤ p) (hn' : n < p)
    (hd : Distinguish p ℓ) (a : Fin h ↪ T) (hx : Good x)
    (he : (M.volume:ℤ) ∣ (∑ i, mark P o f ℓ M (a i) (x i)) -
      (∑ i, mark P o f ℓ M (a i) (y i))) : x = y := by
  apply decode (a:=a) hs hf hn hn' hd _ hx
  let z : Cell h T → ℤ := fun r => ∑ i, signal P o f ℓ a x r i
  let w : Cell h T → ℤ := fun r => ∑ i, signal P o f ℓ a y r i
  rw [mark_sum,mark_sum] at he
  have h : M.pack z - M.pack w = M.pack (z-w) := by
    simp only [Moduli.pack,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [h] at he
  exact M.unpack _ he

abbrev Tail (T : Type) (n : ℕ) := Option (Finset T × Option T) → Fin n

def attach (x : Fin n) (u : Tail T n) : Digit T n
  | none => x
  | some t => u t

def join (T : Type) (n : ℕ) : Fin n × Tail T n ≃ Digit T n where
  toFun u := attach u.1 u.2
  invFun d := (d none,fun t => d (some t))
  left_inv _ := rfl
  right_inv d := by funext t;cases t <;> rfl

theorem symmetric (P : Pair T) (o : Fin h) (f : Data h T) (ℓ : Fin n → ℤ)
    (M : Moduli (Cell h T)) (x y : Fin n) (u v : Tail T n) :
    mark P o f ℓ M P.l (attach x u) - mark P o f ℓ M P.r (attach y v) =
    mark P o f ℓ M P.l (attach y u) - mark P o f ℓ M P.r (attach x v) := by
  unfold mark Moduli.pack
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hl : duty P h P.l none = .tag := tag_iff.mpr ⟨rfl,Or.inl rfl⟩
  have hr : duty P h P.r none = .tag := tag_iff.mpr ⟨rfl,Or.inr rfl⟩
  simp only [Fintype.sum_option,attach,read,hl,hr,orient,P.ne.symm,ite_true,ite_false]
  ring

end
end Postage.Signed
