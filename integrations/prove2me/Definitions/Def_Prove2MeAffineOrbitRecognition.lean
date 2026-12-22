import Mathlib

namespace Prove2MeAffineOrbitRecognition

def affineBinary {K : Type*} [Field K] (e : (K × K) ≃ (K × K)) : Prop :=
  ∀ x y, e (x + y) + e 0 = e x + e y

def noQuad {K : Type*} [Field K] (S : Set (K × K)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
    x + y + z + w = 0 → x = y ∨ x = z ∨ x = w

end Prove2MeAffineOrbitRecognition
