import Definitions.Def_Prove2MeShramovJordan

open scoped Classical

open Prove2MeShramovJordan

theorem Prove2MeShramovJordan.cubic_bound (p J : ℕ) (hp : p.Prime) (hJ : 1 ≤ J) :
    ∃ C : ℕ, 1 ≤ C ∧ (J = 1 → C = 1) ∧
      ∀ (Γ : Type*) [Group Γ],
        (∀ H : Subgroup Γ, Finite H → Nat.Coprime (Nat.card H) p →
          ∃ A : Subgroup H, abelianSub A ∧ A.index ≤ J) →
        ∀ G : Subgroup Γ, Finite G →
          ∃ B : Subgroup G, B.Characteristic ∧ abelianSub B ∧
            Nat.Coprime (Nat.card B) p ∧
            B.index ≤ C * (p ^ (Nat.card G).factorization p)^3 := by sorry
