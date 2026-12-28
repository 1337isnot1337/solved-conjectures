-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeGirthSix.Proof_literal_extremum.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeGirthSix

open Prove2MeGirthSix

namespace Prove2MeGirthSix.Proof_literal_extremum

structure Nd where
  e : ℕ
  A : List ℕ
  ob : List (ℕ × List ℕ)
  cs : List (List ℕ × ℕ × List ℕ)

def lev : ℕ → List Nd
  | 0 => [⟨0, [], [], [([], 0, [0])]⟩]
  | 1 => [⟨0, [0], [], [([], 0, [0, 1]),
     ([0], 1, [0, 1])]⟩]
  | 2 => [⟨0, [0, 0], [], [([], 0, [0, 1, 2]),
     ([0], 1, [0, 1, 2]),
     ([1], 1, [1, 0, 2]),
     ([1, 0], 2, [0, 1, 2])]⟩,
    ⟨1, [2, 1], [], [([], 1, [0, 2, 1]),
     ([0], 2, [1, 2, 0]),
     ([1], 2, [0, 2, 1])]⟩]
  | 3 => [⟨0, [0, 0, 0], [], [([], 0, [0, 1, 2, 3]),
     ([0], 1, [0, 1, 2, 3]),
     ([1], 1, [1, 0, 2, 3]),
     ([2], 1, [2, 0, 1, 3]),
     ([1, 0], 2, [0, 1, 2, 3]),
     ([2, 0], 2, [0, 2, 1, 3]),
     ([2, 1], 2, [1, 2, 0, 3])]⟩,
    ⟨1, [4, 0, 1], [], [([], 1, [0, 1, 3, 2]),
     ([0], 2, [2, 3, 1, 0]),
     ([1], 3, [0, 1, 2, 3]),
     ([2], 2, [0, 3, 1, 2]),
     ([1, 0], 4, [0, 1, 2, 3]),
     ([2, 1], 4, [3, 0, 1, 2])]⟩,
    ⟨2, [4, 4, 3], [], [([], 2, [0, 1, 3, 2]),
     ([0], 4, [0, 1, 3, 2]),
     ([1], 4, [1, 0, 3, 2]),
     ([2], 5, [0, 1, 2, 3])]⟩]
  | 4 => [⟨0, [0, 0, 0, 0], [], [([1, 0], 0, [0, 1, 2, 3, 4]),
     ([2, 0], 0, [0, 2, 1, 3, 4]),
     ([2, 1], 0, [1, 2, 0, 3, 4]),
     ([3, 0], 0, [0, 3, 1, 2, 4]),
     ([3, 1], 0, [1, 3, 0, 2, 4]),
     ([3, 2], 0, [2, 3, 0, 1, 4])]⟩,
    ⟨1, [8, 0, 0, 1], [], [([0], 0, [3, 4, 1, 2, 0]),
     ([1], 1, [0, 1, 2, 3, 4]),
     ([2], 1, [0, 2, 1, 3, 4]),
     ([3], 0, [0, 4, 1, 2, 3]),
     ([1, 0], 2, [0, 1, 2, 3, 4]),
     ([2, 0], 2, [0, 2, 1, 3, 4]),
     ([2, 1], 3, [0, 1, 2, 3, 4]),
     ([3, 1], 2, [4, 0, 2, 1, 3]),
     ([3, 2], 2, [4, 0, 1, 2, 3])]⟩,
    ⟨2, [8, 8, 0, 3], [], [([], 0, [0, 1, 2, 4, 3]),
     ([0], 2, [0, 1, 2, 4, 3]),
     ([1], 2, [1, 0, 2, 4, 3]),
     ([2], 3, [2, 0, 1, 4, 3]),
     ([3], 4, [0, 1, 2, 3, 4]),
     ([2, 0], 5, [0, 1, 2, 3, 4]),
     ([2, 1], 5, [1, 0, 2, 3, 4]),
     ([3, 2], 6, [0, 1, 2, 3, 4])]⟩,
    ⟨2, [4, 8, 1, 2], [], [([], 1, [0, 1, 4, 2, 3]),
     ([0], 3, [1, 2, 4, 3, 0]),
     ([1], 3, [0, 3, 4, 2, 1]),
     ([2], 3, [1, 0, 4, 3, 2]),
     ([3], 3, [0, 1, 4, 2, 3]),
     ([1, 0], 5, [4, 2, 3, 0, 1]),
     ([2, 1], 5, [4, 0, 3, 2, 1]),
     ([3, 0], 5, [4, 2, 1, 0, 3]),
     ([3, 2], 5, [4, 0, 1, 2, 3])]⟩,
    ⟨3, [12, 8, 1, 3], [], [([], 2, [0, 1, 4, 2, 3]),
     ([0], 6, [2, 4, 1, 0, 3]),
     ([1], 5, [3, 2, 4, 0, 1]),
     ([2], 5, [0, 4, 1, 2, 3]),
     ([3], 6, [1, 4, 2, 3, 0])]⟩,
    ⟨3, [4, 4, 11, 4], [], [([], 4, [0, 1, 4, 2, 3]),
     ([0], 6, [1, 3, 4, 2, 0]),
     ([1], 6, [0, 3, 4, 2, 1]),
     ([2], 7, [0, 1, 2, 3, 4]),
     ([3], 6, [0, 1, 4, 2, 3])]⟩]
  | 5 => [⟨2, [16, 16, 0, 0, 3], [], [([2, 0], 0, [0, 1, 2, 3, 4, 5]),
     ([2, 1], 0, [1, 0, 2, 3, 4, 5]),
     ([3, 0], 0, [0, 1, 3, 2, 4, 5]),
     ([3, 1], 0, [1, 0, 3, 2, 4, 5]),
     ([3, 2], 1, [0, 1, 2, 3, 4, 5]),
     ([4, 2], 2, [0, 1, 2, 3, 4, 5]),
     ([4, 3], 2, [0, 1, 3, 2, 4, 5])]⟩,
    ⟨2, [8, 16, 0, 1, 2], [], [([1, 0], 0, [5, 3, 4, 2, 0, 1]),
     ([2, 0], 3, [0, 1, 2, 3, 4, 5]),
     ([2, 1], 3, [1, 0, 2, 4, 3, 5]),
     ([3, 1], 0, [5, 0, 4, 2, 3, 1]),
     ([3, 2], 3, [5, 1, 0, 2, 4, 3]),
     ([4, 0], 0, [5, 3, 1, 2, 0, 4]),
     ([4, 2], 3, [5, 0, 1, 2, 3, 4]),
     ([4, 3], 0, [5, 0, 1, 2, 3, 4])]⟩,
    ⟨3, [24, 16, 0, 1, 3], [], [([0], 2, [3, 5, 1, 2, 0, 4]),
     ([1], 0, [4, 3, 5, 2, 0, 1]),
     ([2], 3, [0, 2, 1, 3, 5, 4]),
     ([3], 0, [0, 5, 1, 2, 3, 4]),
     ([4], 2, [1, 5, 3, 2, 4, 0]),
     ([2, 0], 4, [0, 1, 2, 3, 4, 5]),
     ([2, 1], 5, [0, 1, 2, 3, 4, 5]),
     ([3, 2], 5, [5, 0, 1, 2, 3, 4]),
     ([4, 2], 4, [4, 3, 2, 1, 0, 5])]⟩,
    ⟨3, [8, 16, 16, 1, 6], [], [([0], 1, [3, 5, 1, 2, 0, 4]),
     ([1], 3, [1, 0, 2, 5, 3, 4]),
     ([2], 3, [2, 0, 1, 5, 3, 4]),
     ([3], 1, [0, 5, 1, 2, 3, 4]),
     ([4], 6, [0, 1, 2, 3, 4, 5]),
     ([1, 0], 5, [0, 1, 2, 3, 5, 4]),
     ([2, 0], 5, [0, 2, 1, 3, 5, 4]),
     ([3, 1], 5, [4, 5, 0, 2, 1, 3]),
     ([3, 2], 5, [4, 5, 0, 1, 2, 3]),
     ([4, 0], 7, [0, 1, 2, 3, 4, 5]),
     ([4, 3], 7, [3, 1, 2, 0, 4, 5])]⟩,
    ⟨3, [8, 8, 0, 19, 8], [], [([0], 2, [1, 4, 5, 2, 3, 0]),
     ([1], 2, [0, 4, 5, 2, 3, 1]),
     ([2], 6, [2, 0, 1, 5, 3, 4]),
     ([3], 8, [0, 1, 2, 3, 4, 5]),
     ([4], 2, [0, 1, 5, 2, 3, 4]),
     ([2, 0], 7, [5, 1, 4, 2, 3, 0]),
     ([2, 1], 7, [5, 0, 4, 2, 3, 1]),
     ([3, 2], 9, [0, 1, 2, 3, 4, 5]),
     ([4, 2], 7, [5, 0, 1, 2, 3, 4])]⟩,
    ⟨4, [24, 8, 16, 3, 5], [], [([], 0, [0, 1, 2, 5, 3, 4]),
     ([0], 4, [0, 1, 2, 5, 3, 4]),
     ([1], 5, [1, 0, 2, 5, 3, 4]),
     ([2], 5, [2, 0, 1, 5, 4, 3]),
     ([3], 7, [4, 1, 5, 2, 3, 0]),
     ([4], 7, [3, 2, 5, 1, 4, 0]),
     ([2, 1], 10, [0, 1, 2, 3, 4, 5])]⟩,
    ⟨4, [8, 8, 16, 19, 12], [], [([], 2, [0, 1, 2, 5, 3, 4]),
     ([0], 4, [3, 5, 2, 1, 0, 4]),
     ([1], 4, [3, 5, 2, 0, 1, 4]),
     ([2], 7, [2, 0, 1, 5, 3, 4]),
     ([3], 9, [0, 1, 2, 3, 5, 4]),
     ([4], 11, [0, 1, 2, 3, 4, 5])]⟩,
    ⟨4, [4, 4, 27, 4, 4], [], [([], 8, [0, 1, 5, 2, 3, 4]),
     ([0], 9, [1, 3, 5, 2, 4, 0]),
     ([1], 9, [0, 3, 5, 2, 4, 1]),
     ([2], 12, [0, 1, 2, 3, 4, 5]),
     ([3], 9, [0, 1, 5, 2, 4, 3]),
     ([4], 9, [0, 1, 5, 2, 3, 4])]⟩]
  | 6 => [⟨4, [48, 16, 32, 0, 3, 5], [], [([2, 1], 0, [0, 1, 2, 3, 4, 5, 6]),
     ([3, 0], 1, [0, 1, 2, 3, 4, 5, 6]),
     ([3, 1], 2, [0, 1, 2, 3, 4, 5, 6]),
     ([3, 2], 2, [0, 2, 1, 3, 5, 4, 6]),
     ([4, 3], 3, [0, 1, 2, 3, 4, 5, 6]),
     ([5, 3], 3, [0, 2, 1, 3, 5, 4, 6])]⟩,
    ⟨4, [16, 16, 32, 32, 3, 12], [], [([2, 0], 2, [0, 2, 1, 3, 6, 4, 5]),
     ([2, 1], 2, [1, 2, 0, 3, 6, 4, 5]),
     ([3, 0], 2, [0, 3, 1, 2, 6, 4, 5]),
     ([3, 1], 2, [1, 3, 0, 2, 6, 4, 5]),
     ([4, 2], 4, [0, 1, 2, 3, 4, 5, 6]),
     ([4, 3], 4, [0, 1, 3, 2, 4, 5, 6]),
     ([5, 0], 4, [2, 3, 0, 1, 5, 4, 6]),
     ([5, 1], 4, [2, 3, 1, 0, 5, 4, 6]),
     ([5, 4], 5, [0, 1, 2, 3, 4, 5, 6])]⟩,
    ⟨4, [16, 16, 32, 0, 35, 20], [], [([3, 0], 3, [0, 1, 3, 2, 4, 6, 5]),
     ([3, 1], 3, [1, 0, 3, 2, 4, 6, 5]),
     ([3, 2], 4, [0, 1, 2, 3, 4, 6, 5]),
     ([4, 3], 6, [0, 1, 2, 3, 4, 5, 6]),
     ([5, 3], 7, [0, 1, 2, 3, 4, 5, 6])]⟩,
    ⟨4, [40, 16, 32, 1, 2, 5], [], [([1, 0], 3, [6, 3, 4, 2, 0, 1, 5]),
     ([2, 1], 2, [5, 6, 3, 4, 2, 0, 1]),
     ([3, 1], 2, [0, 6, 2, 4, 3, 5, 1]),
     ([4, 0], 3, [6, 3, 1, 2, 0, 4, 5]),
     ([4, 2], 2, [5, 6, 3, 1, 2, 0, 4]),
     ([4, 3], 2, [0, 6, 2, 1, 3, 5, 4]),
     ([5, 1], 3, [6, 2, 4, 3, 5, 1, 0]),
     ([5, 4], 3, [6, 2, 1, 3, 5, 4, 0])]⟩,
    ⟨5, [56, 16, 32, 1, 3, 5], [], [([0], 6, [3, 6, 1, 2, 0, 4, 5]),
     ([1], 3, [4, 3, 6, 2, 0, 1, 5]),
     ([2], 3, [5, 3, 6, 1, 0, 2, 4]),
     ([3], 1, [0, 6, 1, 2, 3, 4, 5]),
     ([4], 7, [1, 6, 3, 2, 4, 0, 5]),
     ([5], 7, [2, 6, 3, 1, 5, 0, 4]),
     ([2, 1], 8, [0, 1, 2, 3, 4, 5, 6])]⟩,
    ⟨5, [24, 48, 32, 1, 3, 6], [], [([0], 4, [3, 6, 1, 2, 0, 5, 4]),
     ([1], 3, [4, 6, 3, 2, 1, 0, 5]),
     ([2], 2, [4, 5, 3, 6, 1, 0, 2]),
     ([3], 2, [0, 1, 6, 2, 4, 3, 5]),
     ([4], 3, [1, 6, 2, 3, 4, 5, 0]),
     ([5], 4, [2, 6, 4, 3, 5, 0, 1]),
     ([2, 0], 8, [0, 1, 2, 3, 4, 6, 5]),
     ([3, 2], 9, [0, 1, 2, 3, 4, 5, 6]),
     ([5, 3], 8, [5, 3, 4, 2, 6, 1, 0])]⟩,
    ⟨4, [8, 16, 16, 1, 38, 16], [], [([1, 0], 4, [2, 5, 6, 3, 4, 0, 1]),
     ([2, 0], 4, [1, 5, 6, 3, 4, 0, 2]),
     ([3, 1], 4, [2, 5, 6, 0, 4, 3, 1]),
     ([3, 2], 4, [1, 5, 6, 0, 4, 3, 2]),
     ([4, 0], 10, [0, 1, 2, 3, 4, 5, 6]),
     ([4, 3], 10, [3, 1, 2, 0, 4, 5, 6]),
     ([5, 0], 4, [1, 2, 6, 3, 4, 0, 5]),
     ([5, 3], 4, [1, 2, 6, 0, 4, 3, 5])]⟩,
    ⟨5, [40, 16, 16, 1, 38, 17], [], [([0], 5, [3, 6, 1, 2, 0, 4, 5]),
     ([1], 3, [5, 2, 3, 6, 4, 0, 1]),
     ([2], 3, [5, 1, 3, 6, 4, 0, 2]),
     ([3], 4, [1, 2, 0, 6, 4, 3, 5]),
     ([4], 10, [0, 1, 2, 3, 4, 6, 5]),
     ([5], 7, [1, 2, 6, 3, 4, 5, 0]),
     ([3, 1], 8, [4, 0, 6, 2, 5, 1, 3]),
     ([3, 2], 8, [4, 0, 6, 1, 5, 2, 3])]⟩,
    ⟨4, [8, 8, 0, 51, 8, 8], [], [([2, 0], 10, [6, 1, 4, 2, 3, 5, 0]),
     ([2, 1], 10, [6, 0, 4, 2, 3, 5, 1]),
     ([3, 2], 11, [0, 1, 2, 3, 4, 5, 6]),
     ([4, 2], 10, [6, 0, 1, 2, 3, 5, 4]),
     ([5, 2], 10, [6, 0, 1, 2, 3, 4, 5])]⟩,
    ⟨5, [8, 8, 32, 51, 8, 12], [], [([0], 6, [1, 4, 6, 2, 3, 0, 5]),
     ([1], 6, [0, 4, 6, 2, 3, 1, 5]),
     ([2], 10, [2, 0, 1, 6, 3, 4, 5]),
     ([3], 11, [0, 1, 2, 3, 4, 6, 5]),
     ([4], 6, [0, 1, 6, 2, 3, 4, 5]),
     ([5], 12, [0, 1, 2, 3, 4, 5, 6])]⟩,
    ⟨6, [24, 40, 48, 3, 5, 6], [], [([], 0, [0, 1, 2, 6, 3, 4, 5]),
     ([0], 8, [0, 1, 2, 6, 3, 4, 5]),
     ([1], 8, [1, 0, 2, 6, 3, 5, 4]),
     ([2], 8, [2, 0, 1, 6, 4, 5, 3]),
     ([3], 8, [3, 4, 5, 6, 0, 1, 2]),
     ([4], 8, [4, 3, 5, 6, 0, 2, 1]),
     ([5], 8, [5, 3, 4, 6, 1, 2, 0])]⟩,
    ⟨5, [8, 8, 16, 19, 44, 16], [], [([0], 7, [2, 5, 1, 6, 4, 3, 0]),
     ([1], 7, [2, 5, 0, 6, 4, 3, 1]),
     ([2], 7, [0, 1, 5, 6, 3, 4, 2]),
     ([3], 12, [0, 1, 2, 3, 6, 4, 5]),
     ([4], 12, [2, 5, 0, 4, 6, 3, 1]),
     ([5], 7, [0, 1, 2, 6, 3, 4, 5])]⟩,
    ⟨5, [4, 4, 59, 4, 4, 4], [], [([0], 11, [1, 3, 6, 2, 4, 5, 0]),
     ([1], 11, [0, 3, 6, 2, 4, 5, 1]),
     ([2], 13, [0, 1, 2, 3, 4, 5, 6]),
     ([3], 11, [0, 1, 6, 2, 4, 5, 3]),
     ([4], 11, [0, 1, 6, 2, 3, 5, 4]),
     ([5], 11, [0, 1, 6, 2, 3, 4, 5])]⟩]
  | 7 => [⟨6, [48, 80, 96, 0, 3, 5, 6], [], [([3, 0], 0, [0, 1, 2, 3, 4, 5, 6, 7]),
     ([3, 1], 0, [1, 0, 2, 3, 4, 6, 5, 7]),
     ([3, 2], 0, [2, 0, 1, 3, 5, 6, 4, 7]),
     ([4, 3], 0, [4, 5, 6, 3, 0, 1, 2, 7]),
     ([5, 3], 0, [5, 4, 6, 3, 0, 2, 1, 7]),
     ([6, 3], 0, [6, 4, 5, 3, 1, 2, 0, 7])]⟩,
    ⟨6, [112, 16, 32, 64, 3, 5, 9], [], [([2, 1], 0, [0, 1, 2, 3, 4, 5, 7, 6]),
     ([3, 1], 0, [0, 1, 3, 2, 4, 6, 7, 5]),
     ([3, 2], 0, [0, 2, 3, 1, 5, 6, 7, 4])]⟩,
    ⟨6, [48, 80, 32, 64, 3, 5, 10], [], [([2, 1], 0, [1, 0, 2, 3, 4, 7, 5, 6]),
     ([3, 0], 0, [0, 1, 3, 2, 4, 7, 6, 5]),
     ([3, 2], 1, [0, 1, 2, 3, 4, 5, 6, 7]),
     ([5, 3], 2, [0, 1, 2, 3, 4, 5, 6, 7]),
     ([6, 2], 2, [1, 0, 3, 2, 4, 6, 5, 7]),
     ([6, 5], 3, [0, 1, 2, 3, 4, 5, 6, 7])]⟩,
    ⟨6, [48, 16, 32, 64, 67, 5, 24], [], [([2, 1], 0, [4, 5, 7, 3, 0, 1, 2, 6]),
     ([3, 2], 2, [0, 2, 1, 3, 5, 4, 7, 6]),
     ([5, 3], 3, [6, 7, 1, 2, 3, 4, 5, 0]),
     ([6, 2], 4, [0, 1, 2, 3, 4, 5, 6, 7])]⟩,
    ⟨6, [16, 16, 96, 32, 67, 12, 20], [], [([3, 0], 2, [0, 3, 1, 2, 7, 4, 5, 6]),
     ([3, 1], 2, [1, 3, 0, 2, 7, 4, 5, 6]),
     ([4, 3], 5, [0, 1, 2, 3, 4, 5, 6, 7]),
     ([5, 0], 6, [0, 1, 2, 3, 4, 5, 6, 7]),
     ([5, 1], 6, [1, 0, 2, 3, 4, 5, 6, 7])]⟩,
    ⟨6, [16, 16, 32, 32, 67, 76, 48], [], [([2, 0], 3, [0, 2, 1, 3, 7, 4, 5, 6]),
     ([2, 1], 3, [1, 2, 0, 3, 7, 4, 5, 6]),
     ([3, 0], 3, [0, 3, 1, 2, 7, 4, 5, 6]),
     ([3, 1], 3, [1, 3, 0, 2, 7, 4, 5, 6])]⟩,
    ⟨6, [16, 16, 32, 64, 99, 20, 24], [], [([3, 2], 5, [0, 1, 2, 3, 4, 7, 5, 6])]⟩,
    ⟨6, [16, 16, 32, 64, 35, 84, 40], [], [([3, 0], 4, [0, 1, 3, 2, 4, 7, 5, 6]),
     ([3, 1], 4, [1, 0, 3, 2, 4, 7, 5, 6])]⟩,
    ⟨7, [56, 80, 96, 1, 3, 5, 6], [], [([0], 5, [3, 7, 1, 2, 0, 6, 4, 5]),
     ([1], 3, [5, 6, 3, 7, 2, 0, 1, 4]),
     ([2], 3, [4, 6, 3, 7, 1, 0, 2, 5]),
     ([3], 0, [0, 1, 2, 7, 4, 5, 6, 3]),
     ([4], 4, [5, 3, 6, 7, 0, 2, 4, 1]),
     ([5], 4, [4, 3, 6, 7, 0, 1, 5, 2]),
     ([6], 6, [4, 3, 2, 7, 0, 6, 5, 1]),
     ([6, 3], 7, [0, 1, 2, 3, 4, 5, 6, 7])]⟩,
    ⟨7, [24, 48, 96, 65, 3, 6, 12], [], [([0], 2, [3, 2, 7, 1, 6, 0, 5, 4]),
     ([1], 2, [5, 6, 7, 0, 2, 1, 3, 4]),
     ([2], 2, [6, 0, 7, 1, 3, 2, 4, 5]),
     ([3], 2, [0, 1, 7, 2, 4, 3, 5, 6]),
     ([4], 2, [0, 6, 7, 5, 3, 4, 2, 1]),
     ([5], 2, [1, 0, 7, 6, 4, 5, 3, 2]),
     ([6], 2, [2, 1, 7, 0, 5, 6, 4, 3])]⟩,
    ⟨6, [72, 16, 16, 1, 102, 16, 17], [], [([3, 1], 5, [2, 5, 0, 7, 4, 3, 6, 1]),
     ([3, 2], 5, [1, 5, 0, 7, 4, 3, 6, 2]),
     ([5, 3], 5, [1, 2, 0, 7, 4, 3, 6, 5])]⟩,
    ⟨6, [8, 8, 64, 115, 8, 8, 12], [], []⟩,
    ⟨6, [8, 8, 32, 51, 8, 76, 32], [], []⟩,
    ⟨6, [4, 4, 123, 4, 4, 4, 4], [], []⟩]
  | 8 => [⟨8, [176, 80, 96, 128, 3, 5, 6, 9], [], [([3, 1], 0, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
     ([3, 2], 0, [0, 2, 1, 3, 5, 4, 6, 7, 8]),
     ([6, 3], 1, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
     ([7, 6], 2, [0, 1, 2, 3, 4, 5, 6, 7, 8])]⟩,
    ⟨8, [48, 80, 160, 192, 3, 5, 10, 12], [], [([2, 1], 0, [1, 2, 0, 3, 8, 4, 5, 6, 7]),
     ([3, 0], 0, [0, 3, 1, 2, 8, 4, 6, 5, 7]),
     ([6, 5], 0, [5, 6, 4, 7, 8, 0, 1, 2, 3]),
     ([7, 4], 0, [4, 7, 5, 6, 8, 0, 2, 1, 3])]⟩,
    ⟨8, [48, 80, 32, 192, 3, 133, 10, 40], [], [([2, 1], 1, [1, 0, 2, 3, 4, 8, 5, 6, 7]),
     ([6, 2], 1, [5, 8, 3, 4, 2, 7, 6, 0, 1])]⟩,
    ⟨8, [48, 80, 32, 64, 3, 133, 138, 96], [], [([2, 1], 2, [1, 0, 2, 3, 4, 8, 5, 6, 7]),
     ([3, 0], 2, [0, 1, 3, 2, 4, 8, 6, 5, 7]),
     ([3, 2], 0, [5, 6, 4, 8, 7, 0, 1, 2, 3])]⟩,
    ⟨8, [48, 16, 160, 64, 67, 5, 152, 68], [], [([2, 1], 2, [4, 5, 8, 3, 0, 1, 2, 6, 7]),
     ([5, 3], 2, [6, 2, 8, 1, 7, 3, 5, 4, 0])]⟩,
    ⟨8, [16, 16, 96, 160, 195, 12, 20, 24], [], [([5, 0], 3, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
     ([5, 1], 3, [1, 0, 2, 3, 4, 5, 6, 7, 8])]⟩,
    ⟨8, [144, 16, 96, 32, 67, 140, 20, 33], [], [([3, 1], 1, [5, 0, 6, 8, 7, 2, 4, 3, 1]),
     ([4, 3], 3, [0, 1, 2, 3, 4, 5, 6, 8, 7]),
     ([5, 1], 3, [2, 3, 0, 1, 5, 4, 7, 8, 6])]⟩,
    ⟨9, [56, 80, 96, 129, 3, 5, 134, 72], [], [([0], 3, [3, 8, 1, 2, 0, 6, 4, 5, 7]),
     ([1], 2, [6, 3, 5, 8, 7, 2, 0, 1, 4]),
     ([2], 2, [6, 3, 4, 8, 7, 1, 0, 2, 5]),
     ([3], 2, [0, 1, 2, 8, 4, 5, 6, 3, 7]),
     ([4], 2, [0, 7, 2, 8, 3, 5, 6, 4, 1]),
     ([5], 2, [0, 7, 1, 8, 3, 4, 6, 5, 2]),
     ([6], 3, [2, 8, 3, 4, 6, 0, 7, 1, 5]),
     ([7], 2, [6, 4, 5, 8, 1, 2, 0, 7, 3])]⟩]
  | 9 => [⟨10, [176, 336, 96, 384, 3, 5, 6, 9, 10], [], [([3, 2], 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
     ([7, 6], 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
     ([8, 5], 1, [0, 1, 3, 2, 4, 7, 8, 5, 6, 9])]⟩,
    ⟨10, [176, 80, 96, 384, 3, 5, 262, 9, 72], [], []⟩,
    ⟨10, [176, 80, 96, 128, 3, 5, 262, 265, 192], [], [([3, 1], 1, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8]),
     ([3, 2], 1, [0, 2, 1, 3, 5, 4, 6, 7, 9, 8])]⟩,
    ⟨10, [272, 16, 96, 160, 195, 268, 20, 24, 33], [], [([5, 1], 2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])]⟩]
  | 10 => [⟨12, [176, 336, 608, 896, 3, 5, 6, 9, 10, 12], [], [([7, 6], 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
     ([8, 5], 0, [0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10]),
     ([9, 4], 0, [0, 2, 3, 1, 5, 7, 9, 4, 6, 8, 10])]⟩,
    ⟨12, [176, 336, 96, 384, 3, 5, 518, 521, 10, 192], [], [([3, 2], 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
     ([8, 5], 0, [6, 5, 7, 8, 2, 9, 0, 1, 10, 3, 4])]⟩,
    ⟨12, [272, 528, 96, 160, 195, 780, 20, 24, 33, 34], [], []⟩]
  | 11 => [⟨14, [176, 336, 608, 896, 3, 5, 1030, 1033, 10, 12, 192], [], [([8, 5], 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
     ([9, 4], 0, [0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11])]⟩]
  | 12 => [⟨16, [176, 336, 608, 896, 3, 2053, 1030, 1033, 2058, 12, 192, 288], [], [([9, 4], 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]),
     ([11, 10], 0, [5, 7, 6, 8, 0, 2, 10, 11, 3, 1, 12, 9, 4])]⟩]
  | 13 => [⟨18, [176, 336, 608, 896, 4099, 2053, 1030, 1033, 2058, 4108, 192, 288, 528], [], [([11, 10], 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]),
     ([12, 10], 0, [0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 12, 11, 13]),
     ([12, 11], 0, [0, 3, 1, 2, 7, 4, 8, 5, 9, 6, 11, 12, 10, 13])]⟩]
  | 14 => [⟨20, [176, 336, 608, 896, 4099, 2053, 1030, 1033, 2058, 4108, 8384, 8480, 528, 3072], [], [([12, 10], 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]),
     ([12, 11], 0, [0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 11, 10, 12, 13, 14]),
     ([13, 4], 0, [6, 5, 7, 8, 2, 10, 0, 1, 11, 3, 4, 13, 9, 14, 12]),
     ([13, 9], 0, [5, 7, 8, 6, 0, 11, 3, 2, 10, 1, 9, 13, 4, 14, 12]),
     ([13, 12], 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])]⟩]
  | 15 => [⟨22, [176, 336, 608, 896, 4099, 2053, 1030, 1033, 2058, 4108, 24768, 8480, 16912, 3072, 5120], [], [([12, 11], 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
     ([13, 4], 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
     ([13, 9], 1, [2, 3, 0, 1, 9, 5, 7, 6, 8, 4, 10, 11, 12, 13, 14, 15]),
     ([14, 5], 1, [0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 12, 11, 14, 13, 15]),
     ([14, 8], 1, [1, 3, 0, 2, 8, 4, 7, 6, 9, 5, 10, 12, 11, 14, 13, 15])]⟩,
    ⟨22, [176, 336, 608, 896, 4099, 2053, 1030, 1033, 2058, 4108, 8384, 8480, 16912, 19456, 12288], [], []⟩]
  | 16 => [⟨24, [176, 336, 608, 896, 4099, 2053, 1030, 1033, 2058, 4108, 24768, 41248, 49680, 3072, 5120, 6144], [], []⟩,
    ⟨24, [176, 336, 608, 896, 36867, 2053, 1030, 1033, 2058, 4108, 24768, 8480, 16912, 35840, 5120, 8208], [], [([14, 5], 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]),
     ([14, 8], 0, [1, 0, 3, 2, 4, 8, 7, 6, 5, 9, 10, 11, 12, 13, 14, 15, 16]),
     ([15, 2], 0, [6, 5, 7, 8, 2, 10, 0, 1, 11, 3, 4, 13, 9, 15, 12, 16, 14]),
     ([15, 3], 0, [7, 6, 8, 5, 10, 3, 1, 0, 2, 11, 4, 9, 13, 12, 15, 14, 16])]⟩]
  | 17 => [⟨26, [176, 336, 608, 896, 36867, 67589, 1030, 1033, 2058, 4108, 24768, 8480, 16912, 35840, 70656, 8208, 16416], [(3, [0, 7])], [([16, 15], 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17])]⟩]
  | 18 => [⟨28, [176, 336, 608, 896, 36867, 67589, 1030, 1033, 2058, 4108, 24768, 8480, 16912, 35840, 70656, 139280, 147488, 98304], [(3, [0, 7])], [([17, 8], 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]),
     ([17, 9], 0, [0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 12, 11, 14, 13, 16, 15, 17, 18])]⟩]
  | 19 => [⟨30, [176, 336, 608, 896, 36867, 67589, 1030, 1033, 264202, 4108, 24768, 8480, 16912, 35840, 70656, 139280, 147488, 360448, 131328], [(9, [0, 3, 7]), (17, [11, 13, 15])], []⟩]
  | _ => []

def adjb (A : List ℕ) (i j : ℕ) : Bool := (A.getD i 0).testBit j

def nearC (A : List ℕ) (s i j : ℕ) : Prop :=
  adjb A i j = true ∨ (∃ k < s, adjb A i k = true ∧ adjb A k j = true) ∨
    ∃ k < s, adjb A i k = true ∧ ∃ l < s, adjb A k l = true ∧ adjb A l j = true

instance (A s i j) : Decidable (nearC A s i j) := by unfold nearC; infer_instance

def degb (A : List ℕ) (s i : ℕ) : ℕ := ((Finset.range s).filter (fun j => adjb A i j = true)).card

def closedC (A : List ℕ) (s i : ℕ) : Prop :=
  3 ≤ degb A s i ∧ ∃ j < s, adjb A i j = true ∧ 4 ≤ degb A s j

instance (A s i) : Decidable (closedC A s i) := by unfold closedC; infer_instance

def cntb (A : List ℕ) (s y : ℕ) (W : List ℕ) : ℕ :=
  ((Finset.range s).filter (fun j => adjb A y j = true ∧ j ∈ W)).card

def obsOK (A : List ℕ) (s u : ℕ) (W : List ℕ) : Prop :=
  W ≠ [] ∧ u ∉ W ∧ (∀ w ∈ W, w < s ∧ closedC A s w) ∧
    ∀ y < s, y ∈ W ∨ cntb A s y W = 0 ∨ 3 + cntb A s y W ≤ degb A s y + (if y = u then 1 else 0)

instance (A s u W) : Decidable (obsOK A s u W) := by unfold obsOK; infer_instance

def noext (N : Nd) (s i : ℕ) : Prop :=
  closedC N.A s i ∨ ∃ o ∈ N.ob, o.1 = i ∧ obsOK N.A s i o.2

instance (N s i) : Decidable (noext N s i) := by unfold noext; infer_instance

def newAdj (A : List ℕ) (s : ℕ) (L : List ℕ) (i j : ℕ) : Prop :=
  if i = s then j ∈ L else if j = s then i ∈ L else adjb A i j = true

instance (A s L i j) : Decidable (newAdj A s L i j) := by unfold newAdj; infer_instance

def certOK (A : List ℕ) (s : ℕ) (L : List ℕ) (C σ : List ℕ) : Prop :=
  ∀ i < s + 1, σ.getD i 0 < s + 1 ∧ ∀ j < s + 1, (σ.getD i 0 = σ.getD j 0 → i = j) ∧
    (adjb C i j = true ↔ newAdj A s L (σ.getD i 0) (σ.getD j 0))

instance (A s L C σ) : Decidable (certOK A s L C σ) := by unfold certOK; infer_instance

def chk (fl : Bool) (s : ℕ) (N : Nd) (L : List ℕ) : Prop :=
  (fl = true ∧ ∃ i ∈ L, noext N s i) ∨ N.e + L.length + 8 < 2 * (s + 1) ∨
    ∃ c ∈ N.cs, c.1 = L ∧ ∃ C ∈ (lev (s+1))[c.2.1]?.toList,
      C.e = N.e + L.length ∧ certOK N.A s L C.A c.2.2

instance (fl s N L) : Decidable (chk fl s N L) := by unfold chk; infer_instance

def levelOK (fl : Bool) (s : ℕ) : Prop :=
  ∀ N ∈ lev s, chk fl s N [] ∧ (∀ i < s, chk fl s N [i]) ∧
    ∀ i < s, ∀ j < i, nearC N.A s i j ∨ chk fl s N [i, j]

instance (fl s) : Decidable (levelOK fl s) := by unfold levelOK; infer_instance

theorem lev_lo : ∀ s < 9, levelOK false s := by decide +kernel

theorem lev_hi : ∀ s < 10, levelOK true (s + 9) := by decide +kernel

theorem lev9_e : ∀ N ∈ lev 9, N.e = 10 := by decide +kernel

def tripC (N : Nd) (s i j k : ℕ) : Prop :=
  nearC N.A s i j ∨ nearC N.A s i k ∨ nearC N.A s j k ∨ noext N s i ∨ noext N s j ∨ noext N s k ∨
    (s = 13 ∧ i + j + k = 33)

instance (N s i j k) : Decidable (tripC N s i j k) := by unfold tripC; infer_instance

theorem no_trip : ∀ s < 10, ∀ N ∈ lev (s + 9), ∀ i < s + 9, ∀ j < i, ∀ k < j,
    tripC N (s + 9) i j k := by decide +kernel

theorem lev19 : ∀ N ∈ lev 19, (∀ i < 19, i ∈ [4, 5, 8, 10, 18] ∨ noext N 19 i) ∧
    (∀ i ∈ [4, 5, 8, 10], 4 ≤ degb N.A 19 i ∧ ∀ j ∈ [4, 5, 8, 10], i ≠ j → nearC N.A 19 i j) ∧
    2 ≤ degb N.A 19 18 ∧ ∃ i ∈ [4, 5, 8, 10], adjb N.A 18 i = true := by decide +kernel

def hmap (p : Bool × ZMod 7) : ℕ :=
  (if p.1 then [4, 6, 13, 9, 5, 8, 7] else [0, 1, 10, 12, 2, 11, 3] : List ℕ).getD (ZMod.val p.2) 0

theorem hmap_lt : ∀ p, hmap p < 14 := by decide +kernel

theorem hmap_inj : ∀ p q, hmap p = hmap q → p = q := by decide +kernel

theorem hmap_same : ∀ N ∈ lev 13, ∀ b i j, ¬ newAdj N.A 13 [12, 11, 10] (hmap (b, i)) (hmap (b, j)) := by
  decide +kernel

theorem hmap_adj : ∀ N ∈ lev 13, ∀ i j, (newAdj N.A 13 [12, 11, 10] (hmap (false, i)) (hmap (true, j)) ↔
    (i - j = 0 ∨ i - j = 1 ∨ i - j = 3)) := by
  decide +kernel


structure G6 {V : Type} (G : SimpleGraph V) : Prop where
  c3 : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False
  c4 : ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False
  c5 : ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a → False

theorem g6_of_egirth {V : Type} (G : SimpleGraph V) (h : 6 ≤ G.egirth) : G6 G := by
  have h' := (SimpleGraph.le_egirth (n := 6)).1 h
  have c3 : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False := by
    intro a b c h1 h2 h3
    have := h' a (.cons h1 (.cons h2 (.cons h3 .nil))) (by
      have := h1.ne; have := h2.ne; have := h3.ne
      simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff]
      aesop)
    simp at this
    exact absurd this (by decide)
  refine ⟨c3, ?_, ?_⟩
  · intro a b c d hac hbd h1 h2 h3 h4
    have := h' a (.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))) (by
      have := h1.ne; have := h2.ne; have := h3.ne; have := h4.ne
      simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff]
      aesop)
    simp at this
    exact absurd this (by decide)
  · intro a b c d e h1 h2 h3 h4 h5
    have n1 : a ≠ c := by rintro rfl; exact c3 _ _ _ h3 h4 h5
    have n2 : b ≠ d := by rintro rfl; exact c3 _ _ _ h1 h4 h5
    have n3 : c ≠ e := by rintro rfl; exact c3 _ _ _ h1 h2 h5
    have n4 : d ≠ a := by rintro rfl; exact c3 _ _ _ h1 h2 h3
    have n5 : e ≠ b := by rintro rfl; exact c3 _ _ _ h2 h3 h4
    have := h' a (.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil))))) (by
      have := h1.ne; have := h2.ne; have := h3.ne; have := h4.ne; have := h5.ne
      simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff]
      aesop)
    simp at this
    exact absurd this (by decide)

theorem egirth_of_g6 {V : Type} (G : SimpleGraph V) (h : G6 G) : 6 ≤ G.egirth := by
  refine (SimpleGraph.le_egirth (n := 6)).2 ?_
  intro a w hw
  by_contra hlt
  have hl : w.length < 6 := by
    by_contra h6
    exact hlt (by exact_mod_cast (not_lt.1 h6))
  match w, hw, hl with
  | .nil, hw, _ => simp at hw
  | .cons h1 .nil, hw, _ => exact absurd h1 (by simp)
  | .cons h1 (.cons h2 .nil), hw, _ =>
      simp [SimpleGraph.Walk.cons_isCycle_iff] at hw
  | .cons h1 (.cons h2 (.cons h3 .nil)), hw, _ => exact h.c3 _ _ _ h1 h2 h3
  | .cons (v := b) h1 (.cons (v := c) h2 (.cons (v := d) h3 (.cons h4 .nil))), hw, _ =>
      have hw2 := hw
      simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff] at hw2
      refine h.c4 _ _ _ _ ?_ ?_ h1 h2 h3 h4
      · rintro rfl; tauto
      · rintro rfl; tauto
  | .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil)))), hw, _ =>
      exact h.c5 _ _ _ _ _ h1 h2 h3 h4 h5
  | .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 p))))), hw, hl =>
      simp at hl; omega

def Lit {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ (S : Finset V) (R : V → V → Prop), S.Nonempty →
    (∀ a b, R a b → G.Adj a b ∧ a ∈ S ∧ b ∈ S) → (∀ a b, R a b → R b a) →
    (∀ a ∈ S, ∃ F : Finset V, 3 ≤ F.card ∧ ∀ b ∈ F, R a b) →
    S = Finset.univ ∧ ∀ a b, G.Adj a b → R a b

theorem lit_of_adm {n : ℕ} (G : SimpleGraph (Fin n)) (h : LiteralAdmissible G) : Lit G := by
  intro S R hS hR hs hF
  by_contra hc
  apply h.2
  let H : G.Subgraph :=
    { verts := (S : Set (Fin n))
      Adj := R
      adj_sub := fun {a b} hab => (hR a b hab).1
      edge_vert := fun {a b} hab => (hR a b hab).2.1
      symm := ⟨fun a b hab => hs a b hab⟩ }
  refine ⟨H, ?_, hS, ?_⟩
  · intro hH
    apply hc
    constructor
    · have : H.verts = Set.univ := by rw [hH]; rfl
      exact Finset.coe_eq_univ.1 this
    · intro a b hab
      have : H.Adj a b := by rw [hH]; exact hab
      exact this
  · intro a ha
    obtain ⟨F, hF3, hFb⟩ := hF a ha
    calc 3 ≤ F.card := hF3
      _ = (F : Set (Fin n)).ncard := (Set.ncard_coe_finset F).symm
      _ ≤ _ := Set.ncard_le_ncard (fun b hb => hFb b hb) (Set.toFinite _)

theorem adm_iff {n : ℕ} (G : SimpleGraph (Fin n)) (h6 : G6 G)
    (h : ∀ H : G.Subgraph, H.verts.Nonempty → (∀ v ∈ H.verts, 3 ≤ (H.neighborSet v).ncard) → H = ⊤) :
    LiteralAdmissible G :=
  ⟨egirth_of_g6 G h6, fun ⟨H, h1, h2, h3⟩ => h1 (h H h2 h3)⟩


def dg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℕ :=
  (Finset.univ.filter (G.Adj x)).card

def dt {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) : ℕ :=
  (T.filter (G.Adj x)).card

structure Good {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  deg : ∀ x, 3 ≤ dg G x
  lit : Lit G

structure Cp {V : Type} (G : SimpleGraph V) (T : Finset V) (s : ℕ) (A : List ℕ) (v : ℕ → V) : Prop where
  card : T.card = s
  mem : ∀ i < s, v i ∈ T
  inj : ∀ i < s, ∀ j < s, v i = v j → i = j
  adj : ∀ i < s, ∀ j < s, (G.Adj (v i) (v j) ↔ adjb A i j = true)

theorem Cp.im {V : Type} [DecidableEq V] {G : SimpleGraph V} {T : Finset V} {s : ℕ} {A : List ℕ} {v : ℕ → V}
    (h : Cp G T s A v) : T = (Finset.range s).image v := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    exact h.mem i (Finset.mem_range.1 hi)
  · rw [Finset.card_image_of_injOn, h.card, Finset.card_range]
    intro i hi j hj hij
    exact h.inj i (by simpa using hi) j (by simpa using hj) hij

theorem Cp.surj {V : Type} [DecidableEq V] {G : SimpleGraph V} {T : Finset V} {s : ℕ} {A : List ℕ} {v : ℕ → V}
    (h : Cp G T s A v) {x : V} (hx : x ∈ T) : ∃ i < s, v i = x := by
  rw [h.im] at hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
  exact ⟨i, Finset.mem_range.1 hi, rfl⟩

theorem Cp.cnt {V : Type} [DecidableEq V] {G : SimpleGraph V} {T : Finset V} {s : ℕ} {A : List ℕ} {v : ℕ → V}
    (h : Cp G T s A v) (P : V → Prop) [DecidablePred P] :
    (T.filter P).card = ((Finset.range s).filter (fun i => P (v i))).card := by
  have : T.filter P = ((Finset.range s).filter (fun i => P (v i))).image v := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hx, hp⟩
      obtain ⟨i, hi, rfl⟩ := h.surj hx
      exact ⟨i, ⟨hi, hp⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hp⟩, rfl⟩
      exact ⟨h.mem i hi, hp⟩
  rw [this, Finset.card_image_of_injOn]
  intro i hi j hj hij
  simp at hi hj
  exact h.inj i hi.1 j hj.1 hij

theorem Cp.deg {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {s : ℕ}
    {A : List ℕ} {v : ℕ → V}
    (h : Cp G T s A v) {i : ℕ} (hi : i < s) : dt G T (v i) = degb A s i := by
  unfold dt degb
  rw [h.cnt]
  congr 1
  apply Finset.filter_congr
  intro j hj
  exact h.adj i hi j (Finset.mem_range.1 hj)

theorem dt_le_dg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) :
    dt G T x ≤ dg G x :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T))

theorem dt_lt_dg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (x z : V) (hz : z ∉ T) (h : G.Adj x z) : dt G T x + 1 ≤ dg G x := by
  unfold dt dg
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ (Finset.subset_univ T))]
  exact ⟨z, by simpa using h, by simp [hz]⟩

theorem edge_lem {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : Good G) {x y : V} (h : G.Adj x y) (hx : 4 ≤ dg G x) (hy : 4 ≤ dg G y) : False := by
  have := hG.lit Finset.univ (fun a b => G.Adj a b ∧ ¬(a = x ∧ b = y) ∧ ¬(a = y ∧ b = x))
    ⟨x, Finset.mem_univ x⟩ (fun a b hab => ⟨hab.1, Finset.mem_univ _, Finset.mem_univ _⟩)
    (fun a b hab => ⟨hab.1.symm, fun hh => hab.2.2 ⟨hh.2, hh.1⟩, fun hh => hab.2.1 ⟨hh.2, hh.1⟩⟩)
    (by
      intro a _
      have hne := h.ne
      by_cases hax : a = x
      · refine ⟨(Finset.univ.filter (G.Adj a)).erase y, ?_, ?_⟩
        · have := Finset.pred_card_le_card_erase (s := Finset.univ.filter (G.Adj a)) (a := y)
          unfold dg at hx; subst hax; omega
        · intro b hb
          simp at hb
          subst hax
          exact ⟨hb.2, fun hh => hb.1 hh.2, fun hh => hne hh.1⟩
      · by_cases hay : a = y
        · refine ⟨(Finset.univ.filter (G.Adj a)).erase x, ?_, ?_⟩
          · have := Finset.pred_card_le_card_erase (s := Finset.univ.filter (G.Adj a)) (a := x)
            unfold dg at hy; subst hay; omega
          · intro b hb
            simp at hb
            subst hay
            exact ⟨hb.2, fun hh => hne hh.1.symm, fun hh => hb.1 hh.2⟩
        · refine ⟨Finset.univ.filter (G.Adj a), hG.deg a, ?_⟩
          intro b hb
          simp at hb
          exact ⟨hb, fun hh => hax hh.1, fun hh => hay hh.1⟩)
  exact (this.2 x y h).2.1 ⟨rfl, rfl⟩

theorem closed_lem {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : Good G) {T : Finset V} {x y z : V} (h : G.Adj x y) (hx : 3 ≤ dt G T x) (hy : 4 ≤ dt G T y)
    (hz : z ∉ T) (hxz : G.Adj x z) : False :=
  edge_lem hG h (by have := dt_lt_dg G T x z hz hxz; omega) (by have := dt_le_dg G T y; omega)

theorem closed_sound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : Good G) {T : Finset V} {s : ℕ} {A : List ℕ} {v : ℕ → V} (h : Cp G T s A v) {i : ℕ} (hi : i < s)
    (hc : closedC A s i) {z : V} (hz : z ∉ T) (hiz : G.Adj (v i) z) : False := by
  obtain ⟨h3, j, hj, hij, h4⟩ := hc
  exact closed_lem hG ((h.adj i hi j hj).2 hij) (by rw [h.deg hi]; exact h3) (by rw [h.deg hj]; exact h4)
    hz hiz

theorem obs_sound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : Good G) {T : Finset V} {s : ℕ} {A : List ℕ} {v : ℕ → V} (h : Cp G T s A v) {u : ℕ} (hu : u < s)
    {W : List ℕ} (hc : obsOK A s u W) {z : V} (hz : z ∉ T) (hiz : G.Adj (v u) z) : False := by
  obtain ⟨hne, huW, hW, hy⟩ := hc
  let X : Finset V := ((Finset.range s).filter (fun j => j ∈ W)).image v
  have hX : ∀ i < s, (v i ∈ X ↔ i ∈ W) := by
    intro i hi
    simp only [X, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨j, ⟨hj, hjW⟩, hji⟩
      rw [← h.inj j hj i hi hji]; exact hjW
    · intro hiW; exact ⟨i, ⟨hi, hiW⟩, rfl⟩
  have hXT : ∀ x ∈ X, x ∈ T := by
    intro x hx
    simp only [X, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨j, ⟨hj, _⟩, rfl⟩ := hx
    exact h.mem j hj
  have := hG.lit (Finset.univ \ X) (fun a b => G.Adj a b ∧ a ∉ X ∧ b ∉ X)
    ⟨v u, by simp [hX u hu, huW]⟩ (fun a b hab => ⟨hab.1, by simp [hab.2.1], by simp [hab.2.2]⟩)
    (fun a b hab => ⟨hab.1.symm, hab.2.2, hab.2.1⟩)
    (by
      intro a ha
      have haX : a ∉ X := by simpa using ha
      refine ⟨(Finset.univ.filter (G.Adj a)) \ X, ?_, ?_⟩
      swap
      · intro b hb
        simp at hb
        exact ⟨hb.1, haX, hb.2⟩
      have h1 := Finset.card_sdiff_add_card_inter (Finset.univ.filter (G.Adj a)) X
      have h2 := hG.deg a
      unfold dg at h2
      by_cases haT : a ∈ T
      · obtain ⟨y, hys, rfl⟩ := h.surj haT
        have hyW : y ∉ W := fun hh => haX ((hX y hys).2 hh)
        have hcnt : ((Finset.univ.filter (G.Adj (v y))) ∩ X).card = cntb A s y W := by
          have e1 : (Finset.univ.filter (G.Adj (v y))) ∩ X
              = T.filter (fun b => G.Adj (v y) b ∧ b ∈ X) := by
            ext b
            simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨hXT b h2, h1, h2⟩
            · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
          rw [e1, h.cnt]
          unfold cntb
          congr 1
          apply Finset.filter_congr
          intro j hj
          have hj' := Finset.mem_range.1 hj
          rw [h.adj y hys j hj', hX j hj']
        rcases hy y hys with h3 | h3 | h3
        · exact absurd h3 hyW
        · omega
        · by_cases hyu : y = u
          · subst hyu
            have h4 := dt_lt_dg G T (v y) z hz hiz
            rw [h.deg hys] at h4
            unfold dg at h4
            simp at h3
            omega
          · have h4 := dt_le_dg G T (v y)
            rw [h.deg hys] at h4
            unfold dg at h4
            simp [hyu] at h3
            omega
      · have : (Finset.univ.filter (G.Adj a)) ∩ X = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro b hb
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          obtain ⟨w, hws, rfl⟩ := h.surj (hXT b hb.2)
          have hwW := (hX w hws).1 hb.2
          exact closed_sound hG h hws (hW w hwW).2 haT hb.1.symm
        rw [this] at h1
        simp at h1
        omega)
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil W hne
  have h5 : v w ∈ Finset.univ \ X := by rw [this.1]; exact Finset.mem_univ _
  simp [hX w (hW w hw).1, hw] at h5

theorem noext_sound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : Good G) {T : Finset V} {s : ℕ} {N : Nd} {v : ℕ → V} (h : Cp G T s N.A v) {i : ℕ} (hi : i < s)
    (hc : noext N s i) {z : V} (hz : z ∉ T) (hiz : G.Adj (v i) z) : False := by
  rcases hc with hc | ⟨o, _, rfl, hc⟩
  · exact closed_sound hG h hi hc hz hiz
  · exact obs_sound hG h hi hc hz hiz

theorem near_sound {V : Type} {G : SimpleGraph V}
    (hG : G6 G) {T : Finset V} {s : ℕ} {A : List ℕ} {v : ℕ → V} (h : Cp G T s A v) {i j : ℕ} (hi : i < s)
    (hj : j < s) (hij : i ≠ j) (hc : nearC A s i j) {z : V} (hz : z ∉ T) (hiz : G.Adj z (v i))
    (hjz : G.Adj z (v j)) : False := by
  rcases hc with hc | ⟨k, hk, h1, h2⟩ | ⟨k, hk, h1, l, hl, h2, h3⟩
  · exact hG.c3 _ _ _ hiz ((h.adj i hi j hj).2 hc) hjz.symm
  · refine hG.c4 z (v i) (v k) (v j) ?_ ?_ hiz ((h.adj i hi k hk).2 h1) ((h.adj k hk j hj).2 h2) hjz.symm
    · rintro rfl; exact hz (h.mem k hk)
    · intro hh; exact hij (h.inj i hi j hj hh)
  · exact hG.c5 _ _ _ _ _ hiz ((h.adj i hi k hk).2 h1) ((h.adj k hk l hl).2 h2) ((h.adj l hl j hj).2 h3)
      hjz.symm


def E2 {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : ℕ := ∑ x ∈ T, dt G T x

theorem E2_insert {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V)
    (hx : x ∉ T) : E2 G (insert x T) = E2 G T + 2 * dt G T x := by
  unfold E2
  rw [Finset.sum_insert hx]
  have h1 : dt G (insert x T) x = dt G T x := by
    unfold dt; rw [Finset.filter_insert]; simp
  have h2 : ∀ y ∈ T, dt G (insert x T) y = dt G T y + (if G.Adj x y then 1 else 0) := by
    intro y hy
    unfold dt
    rw [Finset.filter_insert]
    by_cases h : G.Adj x y
    · rw [if_pos h.symm, if_pos h, Finset.card_insert_of_notMem (by simp [hx])]
    · rw [if_neg (fun hh => h hh.symm), if_neg h]; rfl
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, h1]
  have h3 : ∑ y ∈ T, (if G.Adj x y then 1 else 0) = dt G T x := by
    unfold dt; rw [Finset.card_filter]
  rw [h3]; ring

theorem chk_sound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {fl : Bool} (hfl : fl = true → Good G) {T : Finset V} {s : ℕ} {N : Nd} {v : ℕ → V}
    (h : Cp G T s N.A v) {x : V} (hx : x ∉ T) (he : 2 * (s + 1) ≤ N.e + dt G T x + 8)
    (L : List ℕ) (hL : ∀ i ∈ L, i < s) (hLa : ∀ i < s, (G.Adj x (v i) ↔ i ∈ L)) (hLl : L.length = dt G T x)
    (hc : chk fl s N L) :
    ∃ C ∈ lev (s+1), C.e = N.e + dt G T x ∧ ∃ w, Cp G (insert x T) (s+1) C.A w := by
  rcases hc with ⟨h1, i, hi, h2⟩ | h1 | ⟨c, _, rfl, C, hC, hCe, hcert⟩
  · exact (noext_sound (hfl h1) h (hL i hi) h2 hx ((hLa i (hL i hi)).2 hi).symm).elim
  · omega
  · refine ⟨C, ?_, by rw [hCe, hLl], ?_⟩
    · rw [Option.mem_toList] at hC
      exact List.mem_of_getElem? hC
    · let u : ℕ → V := fun k => if k = s then x else v k
      have huT : ∀ k < s + 1, u k ∈ insert x T := by
        intro k hk
        by_cases hks : k = s
        · simp [u, hks]
        · simp only [u, hks, if_false]
          exact Finset.mem_insert_of_mem (h.mem k (by omega))
      have huinj : ∀ k < s + 1, ∀ l < s + 1, u k = u l → k = l := by
        intro k hk l hl hkl
        by_cases hks : k = s <;> by_cases hls : l = s
        · omega
        · simp only [u, hks, hls, if_true, if_false] at hkl
          exact (hx (hkl ▸ h.mem l (by omega))).elim
        · simp only [u, hks, hls, if_true, if_false] at hkl
          exact (hx (hkl ▸ h.mem k (by omega))).elim
        · simp only [u, hks, hls, if_false] at hkl
          exact h.inj k (by omega) l (by omega) hkl
      have huadj : ∀ k < s + 1, ∀ l < s + 1, (G.Adj (u k) (u l) ↔ newAdj N.A s c.1 k l) := by
        intro k hk l hl
        unfold newAdj
        by_cases hks : k = s <;> by_cases hls : l = s
        · subst hks; subst hls
          simp only [u, if_true, SimpleGraph.irrefl, false_iff]
          intro hh; exact absurd (hL _ hh) (lt_irrefl _)
        · simp only [u, hks, hls, if_true, if_false]
          exact hLa l (by omega)
        · simp only [u, hks, hls, if_true, if_false]
          rw [G.adj_comm]
          exact hLa k (by omega)
        · simp only [u, hks, hls, if_false]
          exact h.adj k (by omega) l (by omega)
      refine ⟨fun k => u (c.2.2.getD k 0), ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hx, h.card]
      · intro i hi; exact huT _ (hcert i hi).1
      · intro i hi j hj hij
        exact ((hcert i hi).2 j hj).1 (huinj _ (hcert i hi).1 _ (hcert j hj).1 hij)
      · intro i hi j hj
        rw [((hcert i hi).2 j hj).2]
        exact huadj _ (hcert i hi).1 _ (hcert j hj).1

theorem step {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (h6 : G6 G)
    {fl : Bool} (hfl : fl = true → Good G) {T : Finset V} {s : ℕ} {N : Nd} {v : ℕ → V}
    (hN : N ∈ lev s) (hl : levelOK fl s)
    (h : Cp G T s N.A v) {x : V} (hx : x ∉ T) (h2 : dt G T x ≤ 2) (he : 2 * (s + 1) ≤ N.e + dt G T x + 8) :
    ∃ C ∈ lev (s+1), C.e = N.e + dt G T x ∧ ∃ w, Cp G (insert x T) (s+1) C.A w := by
  obtain ⟨c0, c1, c2⟩ := hl N hN
  have hI : dt G T x = ((Finset.range s).filter (fun i => G.Adj x (v i))).card := h.cnt _
  have hmem : ∀ i, i ∈ (Finset.range s).filter (fun i => G.Adj x (v i)) ↔ i < s ∧ G.Adj x (v i) := by
    intro i; simp
  generalize (Finset.range s).filter (fun i => G.Adj x (v i)) = I at hI hmem
  have hcases : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 := by omega
  rcases hcases with h0 | h0 | h0
  · have := Finset.card_eq_zero.1 h0
    subst this
    refine chk_sound hfl h hx he [] (by simp) ?_ (by simp [hI]) c0
    intro i hi
    have := hmem i
    simp at this
    simp [this hi]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h0
    have hi := (hmem i).1 (by simp)
    refine chk_sound hfl h hx he [i] (by simpa using hi.1) ?_ (by simp [hI]) (c1 i hi.1)
    intro j hj
    have := hmem j
    simp only [Finset.mem_singleton] at this
    simp only [List.mem_singleton]
    tauto
  · have : ∃ i j, j < i ∧ I = {i, j} := by
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h0
      rcases lt_or_gt_of_ne hab with hh | hh
      · exact ⟨b, a, hh, Finset.pair_comm _ _⟩
      · exact ⟨a, b, hh, rfl⟩
    obtain ⟨i, j, hji, rfl⟩ := this
    have hi := (hmem i).1 (by simp)
    have hj := (hmem j).1 (by simp)
    rcases c2 i hi.1 j hji with hc | hc
    · exact (near_sound h6 h hi.1 hj.1 (by omega) hc hx hi.2 hj.2).elim
    refine chk_sound hfl h hx he [i, j] (by simp; exact ⟨hi.1, hj.1⟩) ?_ (by rw [hI, h0]; rfl) hc
    intro k hk
    have := hmem k
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto

def Dgn {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ T : Finset V, T.Nonempty → T ≠ Finset.univ → ∃ x ∈ T, dt G (T.erase x) x ≤ 2

theorem dt_erase {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) :
    dt G (T.erase x) x = dt G T x := by
  unfold dt
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.ne', h1⟩, h2⟩

theorem dgn_of_lit {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : Lit G) : Dgn G := by
  intro T hT hTu
  by_contra hc
  push Not at hc
  apply hTu
  refine (hG T (fun a b => G.Adj a b ∧ a ∈ T ∧ b ∈ T) hT (fun a b h => h) (fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩)
    ?_).1
  intro a ha
  refine ⟨T.filter (G.Adj a), ?_, ?_⟩
  · have := hc a ha
    rw [dt_erase] at this
    exact this
  · intro b hb
    rw [Finset.mem_filter] at hb
    exact ⟨hb.2, ha, hb.1⟩

def St {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) (T : Finset V) : Prop :=
  ∃ N ∈ lev s, 2 * N.e = E2 G T ∧ ∃ v, Cp G T s N.A v

theorem levelOK_all (s : ℕ) (hs : s < 19) : levelOK (decide (9 ≤ s)) s := by
  by_cases h : 9 ≤ s
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    simpa [h] using lev_hi k (by omega)
  · simpa [h] using lev_lo s (by omega)

theorem chain {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (h6 : G6 G)
    (hD : Dgn G) (s : ℕ) : s ≤ 19 → (9 < s → Good G) → ∀ T : Finset V, T.card = s → T ≠ Finset.univ →
    4 * s ≤ E2 G T + 16 → St G s T := by
  induction s with
  | zero =>
    intro _ _ T hT hTu _
    have := Finset.card_eq_zero.1 hT
    subst this
    have hV : Nonempty V := by
      by_contra hh
      rw [not_nonempty_iff] at hh
      exact hTu (Finset.eq_univ_of_forall (fun x => (hh.false x).elim))
    refine ⟨⟨0, [], [], [([], 0, [0])]⟩, by simp [lev], by simp [E2], fun _ => Classical.choice hV, ?_⟩
    exact ⟨rfl, by omega, by omega, by omega⟩
  | succ s ih =>
    intro hs hG T hT hTu he
    obtain ⟨x, hxT, hx2⟩ := hD T (Finset.card_pos.1 (by omega)) hTu
    have hx : x ∉ T.erase x := Finset.notMem_erase x T
    have hins : insert x (T.erase x) = T := Finset.insert_erase hxT
    have hE := E2_insert G (T.erase x) x hx
    rw [hins] at hE
    obtain ⟨N, hN, hNe, v, hv⟩ := ih (by omega) (fun h => hG (by omega)) (T.erase x)
      (by rw [Finset.card_erase_of_mem hxT]; omega)
      (fun h => hx (h ▸ Finset.mem_univ x)) (by omega)
    obtain ⟨C, hC, hCe, w, hw⟩ := step h6 (fun h => hG (by have := of_decide_eq_true h; omega)) hN
      (levelOK_all s (by omega)) hv hx hx2 (by omega)
    rw [hins] at hw
    exact ⟨C, hC, by omega, w, hw⟩

theorem bnd {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (h6 : G6 G)
    (hD : Dgn G) (s : ℕ) (hs : 9 ≤ s) : ∀ T : Finset V, T.card = s → T ≠ Finset.univ →
    E2 G T + 16 ≤ 4 * s := by
  induction s, hs using Nat.le_induction with
  | base =>
    intro T hT hTu
    by_contra hc
    obtain ⟨N, hN, hNe, _⟩ := chain h6 hD 9 (by omega) (by omega) T hT hTu (by omega)
    have := lev9_e N hN
    omega
  | succ s hs ih =>
    intro T hT hTu
    obtain ⟨x, hxT, hx2⟩ := hD T (Finset.card_pos.1 (by omega)) hTu
    have hx : x ∉ T.erase x := Finset.notMem_erase x T
    have hins : insert x (T.erase x) = T := Finset.insert_erase hxT
    have hE := E2_insert G (T.erase x) x hx
    rw [hins] at hE
    have := ih (T.erase x)
      (by rw [Finset.card_erase_of_mem hxT]; omega)
      (fun h => hx (h ▸ Finset.mem_univ x))
    omega


structure GInv {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) (S : Finset V) : Prop where
  xT : x ∈ T
  ST : S ⊆ T
  no : ∀ y ∈ T, y ∉ S → y ≠ x → ∀ z, z ∉ T → ¬ G.Adj z y
  nr : ∀ a ∈ S, ∀ b ∈ S, ∀ z, z ∉ T → G.Adj z a → G.Adj z b → a = b
  hi : ∀ a ∈ S, 4 ≤ dt G T a
  dx : 2 ≤ dt G T x
  ax : ∃ a ∈ S, G.Adj x a

theorem dt_mono {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {T U : Finset V} (h : T ⊆ U) (x : V) :
    dt G T x ≤ dt G U x := Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem inv_key {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset V} {x : V} {S : Finset V} (h : GInv G T x S) {z : V} (hz : z ∉ T) (h2 : 2 ≤ dt G T z) :
    G.Adj z x ∧ (∃ a ∈ S, G.Adj z a) ∧ dt G T z ≤ 2 := by
  have hsub : ∀ y ∈ T.filter (G.Adj z), y ∈ S ∨ y = x := by
    intro y hy
    rw [Finset.mem_filter] at hy
    by_contra hc
    push Not at hc
    exact h.no y hy.1 hc.1 hc.2 z hz hy.2
  have h1 : ((T.filter (G.Adj z)).erase x).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_erase] at ha hb
    have ha2 := (Finset.mem_filter.1 ha.2).2
    have hb2 := (Finset.mem_filter.1 hb.2).2
    exact h.nr a ((hsub a ha.2).resolve_right ha.1) b ((hsub b hb.2).resolve_right hb.1) z hz ha2 hb2
  unfold dt at h2 ⊢
  have h3 := Finset.pred_card_le_card_erase (s := T.filter (G.Adj z)) (a := x)
  refine ⟨?_, ?_, by omega⟩
  · by_contra hc
    rw [Finset.erase_eq_of_notMem (by simp [hc])] at h1
    omega
  · have : 0 < ((T.filter (G.Adj z)).erase x).card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.1 this
    rw [Finset.mem_erase] at ha
    exact ⟨a, (hsub a ha.2).resolve_right ha.1, (Finset.mem_filter.1 ha.2).2⟩

theorem inv_step {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : Good G) {T : Finset V} {x : V} {S : Finset V} (h : GInv G T x S) {z : V} (hz : z ∉ T)
    (h2 : 2 ≤ dt G T z) : GInv G (insert z T) z S := by
  obtain ⟨hzx, ⟨a, ha, hza⟩, _⟩ := inv_key h hz h2
  have hsub : T ⊆ insert z T := Finset.subset_insert z T
  refine ⟨Finset.mem_insert_self z T, h.ST.trans hsub, ?_, ?_, ?_, ?_, ⟨a, ha, hza⟩⟩
  · intro y hy hyS hyz w hw hwy
    have hwT : w ∉ T := fun hh => hw (hsub hh)
    have hyT : y ∈ T := (Finset.mem_insert.1 hy).resolve_left hyz
    by_cases hyx : y = x
    · subst hyx
      obtain ⟨b, hb, hyb⟩ := h.ax
      have h3 : dt G T y + 1 ≤ dt G (insert z T) y := by
        unfold dt
        rw [Finset.filter_insert, if_pos hzx.symm, Finset.card_insert_of_notMem (by simp [hz])]
      refine closed_lem hG (T := insert z T) hyb (by have := h.dx; omega) ?_ hw hwy.symm
      exact (h.hi b hb).trans (dt_mono G hsub b)
    · exact h.no y hyT hyS hyx w hwT hwy
  · intro b hb c hc w hw
    exact h.nr b hb c hc w (fun hh => hw (hsub hh))
  · intro b hb
    exact (h.hi b hb).trans (dt_mono G hsub b)
  · exact h2.trans (dt_mono G hsub z)

theorem inv19 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (h6 : G6 G)
    (hG : Good G) {T : Finset V} (h : St G 19 T) : ∃ x S, GInv G T x S := by
  obtain ⟨N, hN, _, v, hv⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := lev19 N hN
  have hlt : ∀ i ∈ [4, 5, 8, 10], i < 19 := by decide
  refine ⟨v 18, ([4, 5, 8, 10] : List ℕ).toFinset.image v, hv.mem 18 (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    simp only [Finset.mem_image, List.mem_toFinset] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    exact hv.mem i (hlt i hi)
  · intro y hy hyS hyx z hz hzy
    obtain ⟨i, hi, rfl⟩ := hv.surj hy
    rcases h1 i hi with h5 | h5
    · have : i ∈ [4, 5, 8, 10] ∨ i = 18 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h5 ⊢
        tauto
      rcases this with h5 | rfl
      · exact hyS (Finset.mem_image.2 ⟨i, List.mem_toFinset.2 h5, rfl⟩)
      · exact hyx rfl
    · exact noext_sound hG hv hi h5 hz hzy.symm
  · intro a ha b hb z hz hza hzb
    simp only [Finset.mem_image, List.mem_toFinset] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    by_contra hij
    have hij' : i ≠ j := fun h => hij (h ▸ rfl)
    exact near_sound h6 hv (hlt i hi) (hlt j hj) hij' ((h2 i hi).2 j hj hij') hz hza hzb
  · intro a ha
    simp only [Finset.mem_image, List.mem_toFinset] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    rw [hv.deg (hlt i hi)]
    exact (h2 i hi).1
  · rw [hv.deg (by omega)]; exact h3
  · obtain ⟨i, hi, h5⟩ := h4
    exact ⟨v i, Finset.mem_image.2 ⟨i, List.mem_toFinset.2 hi, rfl⟩,
      (hv.adj 18 (by omega) i (hlt i hi)).2 h5⟩

theorem chain2 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (h6 : G6 G)
    (hG : Good G) (s : ℕ) (hs : 19 ≤ s) : ∀ T : Finset V, T.card = s → T ≠ Finset.univ →
    4 * s ≤ E2 G T + 16 → ∃ x S, GInv G T x S := by
  have hD := dgn_of_lit G hG.lit
  induction s, hs using Nat.le_induction with
  | base =>
    intro T hT hTu he
    exact inv19 h6 hG (chain h6 hD 19 (by omega) (fun _ => hG) T hT hTu he)
  | succ s hs ih =>
    intro T hT hTu he
    obtain ⟨x, hxT, hx2⟩ := hD T (Finset.card_pos.1 (by omega)) hTu
    have hx : x ∉ T.erase x := Finset.notMem_erase x T
    have hins : insert x (T.erase x) = T := Finset.insert_erase hxT
    have hE := E2_insert G (T.erase x) x hx
    rw [hins] at hE
    have hc : (T.erase x).card = s := by rw [Finset.card_erase_of_mem hxT]; omega
    have hu : T.erase x ≠ Finset.univ := fun h => hx (h ▸ Finset.mem_univ x)
    have hb := bnd h6 hD s (by omega) (T.erase x) hc hu
    obtain ⟨y, S, hI⟩ := ih (T.erase x) hc hu (by omega)
    have := inv_step hG hI hx (by omega)
    rw [hins] at this
    exact ⟨x, S, this⟩

theorem card3 (I : Finset ℕ) (h : I.card = 3) : ∃ i j k, j < i ∧ k < j ∧ I = {i, j, k} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  all_goals first
    | exact ⟨a, b, c, by omega, by omega, by ext; simp⟩
    | exact ⟨a, c, b, by omega, by omega, by ext; simp; tauto⟩
    | exact ⟨b, a, c, by omega, by omega, by ext; simp; tauto⟩
    | exact ⟨b, c, a, by omega, by omega, by ext; simp; tauto⟩
    | exact ⟨c, a, b, by omega, by omega, by ext; simp; tauto⟩
    | exact ⟨c, b, a, by omega, by omega, by ext; simp; tauto⟩

theorem trip {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (h6 : G6 G)
    (hG : Good G) {T : Finset V} {s : ℕ} (hs : 9 ≤ s) (hs' : s < 19) (h : St G s T) {z : V} (hz : z ∉ T)
    (h3 : dt G T z = 3) :
    s = 13 ∧ ∃ N ∈ lev 13, ∃ v, Cp G T 13 N.A v ∧ ∀ i < 13, (G.Adj z (v i) ↔ i ∈ [12, 11, 10]) := by
  obtain ⟨N, hN, _, v, hv⟩ := h
  have hI : dt G T z = ((Finset.range s).filter (fun i => G.Adj z (v i))).card := hv.cnt _
  have hmem : ∀ i, i ∈ (Finset.range s).filter (fun i => G.Adj z (v i)) ↔ i < s ∧ G.Adj z (v i) := by
    intro i; simp
  generalize (Finset.range s).filter (fun i => G.Adj z (v i)) = I at hI hmem
  obtain ⟨i, j, k, hji, hkj, rfl⟩ := card3 I (by omega)
  have hi := (hmem i).1 (by simp)
  have hj := (hmem j).1 (by simp)
  have hk := (hmem k).1 (by simp)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rcases no_trip t (by omega) N hN i hi.1 j hji k hkj with h | h | h | h | h | h | ⟨h, h'⟩
  · exact (near_sound h6 hv hi.1 hj.1 (by omega) h hz hi.2 hj.2).elim
  · exact (near_sound h6 hv hi.1 hk.1 (by omega) h hz hi.2 hk.2).elim
  · exact (near_sound h6 hv hj.1 hk.1 (by omega) h hz hj.2 hk.2).elim
  · exact (noext_sound hG hv hi.1 h hz hi.2.symm).elim
  · exact (noext_sound hG hv hj.1 h hz hj.2.symm).elim
  · exact (noext_sound hG hv hk.1 h hz hk.2.symm).elim
  · obtain rfl : t = 4 := by omega
    obtain ⟨rfl, rfl, rfl⟩ : i = 12 ∧ j = 11 ∧ k = 10 := by omega
    refine ⟨rfl, N, hN, v, hv, ?_⟩
    intro l hl
    have := hmem l
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto

theorem dt_erase_univ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    dt G (Finset.univ.erase x) x = dg G x := dt_erase G _ x

theorem two_mul_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    E2 G Finset.univ = 2 * G.edgeSet.ncard := by
  rw [Set.ncard_eq_toFinset_card']
  have := G.sum_degrees_eq_twice_card_edges
  unfold SimpleGraph.edgeFinset at this
  rw [← this]
  unfold E2
  apply Finset.sum_congr rfl
  intro x _
  unfold dt
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext y; simp

theorem upper {n : ℕ} (hn : 10 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hA : LiteralAdmissible G)
    (z : Fin n) : E2 G Finset.univ + 20 ≤ 4 * n + 2 * dg G z ∧ E2 G Finset.univ =
      E2 G (Finset.univ.erase z) + 2 * dg G z := by
  have h6 := g6_of_egirth G hA.1
  have hL := lit_of_adm G hA
  have hD := dgn_of_lit G hL
  have hz : z ∉ Finset.univ.erase z := Finset.notMem_erase z _
  have h1 := E2_insert G _ z hz
  rw [Finset.insert_erase (Finset.mem_univ z), dt_erase_univ] at h1
  have h2 := bnd h6 hD (n - 1) (by omega) (Finset.univ.erase z)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ z)]; simp) (fun h => hz (by rw [h]; exact Finset.mem_univ z))
  exact ⟨by omega, h1⟩

theorem exists_low {n : ℕ} (hn : 10 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hA : LiteralAdmissible G) : ∃ z, dg G z ≤ 3 := by
  have hL := lit_of_adm G hA
  have hD := dgn_of_lit G hL
  let z : Fin n := ⟨0, by omega⟩
  have hz : z ∉ Finset.univ.erase z := Finset.notMem_erase z _
  obtain ⟨x, hx, hx2⟩ := hD (Finset.univ.erase z)
    (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem (Finset.mem_univ z)]; simp; omega))
    (fun h => hz (by rw [h]; exact Finset.mem_univ z))
  refine ⟨x, ?_⟩
  rw [dt_erase] at hx2
  have : dg G x ≤ dt G (Finset.univ.erase z) x + 1 := by
    unfold dg dt
    rw [Finset.filter_erase]
    have := Finset.pred_card_le_card_erase (s := Finset.univ.filter (G.Adj x)) (a := z)
    omega
  omega

theorem part1 {n : ℕ} (hn : 10 ≤ n) (G : SimpleGraph (Fin n)) (hA : LiteralAdmissible G) :
    G.edgeSet.ncard ≤ 2 * n - 7 := by
  classical
  obtain ⟨z, hz⟩ := exists_low hn G hA
  have h1 := (upper hn G hA z).1
  rw [two_mul_edges] at h1
  omega

theorem heawood_of {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : n = 14) {z : Fin n}
    {N : Nd} (hN : N ∈ lev 13) {v : ℕ → Fin n} (hv : Cp G (Finset.univ.erase z) 13 N.A v)
    (hz : ∀ i < 13, (G.Adj z (v i) ↔ i ∈ [12, 11, 10])) : IsHeawood G := by
  have hvz : ∀ i < 13, v i ≠ z := fun i hi => (Finset.mem_erase.1 (hv.mem i hi)).1
  let u : ℕ → Fin n := fun k => if k = 13 then z else v k
  have huinj : ∀ k < 14, ∀ l < 14, u k = u l → k = l := by
    intro k hk l hl hkl
    by_cases hks : k = 13 <;> by_cases hls : l = 13
    · omega
    · simp only [u, hks, hls, if_true, if_false] at hkl
      exact (hvz l (by omega) hkl.symm).elim
    · simp only [u, hks, hls, if_true, if_false] at hkl
      exact (hvz k (by omega) hkl).elim
    · simp only [u, hks, hls, if_false] at hkl
      exact hv.inj k (by omega) l (by omega) hkl
  have huadj : ∀ k < 14, ∀ l < 14, (G.Adj (u k) (u l) ↔ newAdj N.A 13 [12, 11, 10] k l) := by
    intro k hk l hl
    unfold newAdj
    by_cases hks : k = 13 <;> by_cases hls : l = 13
    · subst hks; subst hls
      simp [u]
    · simp only [u, hks, hls, if_true, if_false]
      exact hz l (by omega)
    · simp only [u, hks, hls, if_true, if_false]
      rw [G.adj_comm]
      exact hz k (by omega)
    · simp only [u, hks, hls, if_false]
      exact hv.adj k (by omega) l (by omega)
  have hinj : Function.Injective (fun p : Bool × ZMod 7 => u (hmap p)) := by
    intro p q hpq
    exact hmap_inj p q (huinj _ (hmap_lt p) _ (hmap_lt q) hpq)
  have hbij : Function.Bijective (fun p : Bool × ZMod 7 => u (hmap p)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    subst hn
    simp [ZMod.card]
  refine ⟨Equiv.ofBijective _ hbij, ?_, ?_⟩
  · intro b i j
    simp only [Equiv.ofBijective_apply]
    rw [huadj _ (hmap_lt _) _ (hmap_lt _)]
    exact hmap_same N hN b i j
  · intro i j
    simp only [Equiv.ofBijective_apply]
    rw [huadj _ (hmap_lt _) _ (hmap_lt _)]
    rw [hmap_adj N hN i j]
    simp

theorem part2 {n : ℕ} (hn : 10 ≤ n) (G : SimpleGraph (Fin n)) (hA : LiteralAdmissible G)
    (he : G.edgeSet.ncard = 2 * n - 7) : IsHeawood G := by
  classical
  have h6 := g6_of_egirth G hA.1
  have hL := lit_of_adm G hA
  have hD := dgn_of_lit G hL
  have hE := two_mul_edges G
  have hG : Good G := by
    refine ⟨fun x => ?_, hL⟩
    have := (upper hn G hA x).1
    omega
  obtain ⟨z, hz⟩ := exists_low hn G hA
  have hz3 : dg G z = 3 := le_antisymm hz (hG.deg z)
  have h1 := (upper hn G hA z).2
  have hzT : z ∉ Finset.univ.erase z := Finset.notMem_erase z _
  have hc : (Finset.univ.erase z).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z)]; simp
  have hu : Finset.univ.erase z ≠ Finset.univ := fun h => hzT (by rw [h]; exact Finset.mem_univ z)
  have hd : dt G (Finset.univ.erase z) z = 3 := by rw [dt_erase_univ, hz3]
  by_cases hs : 19 ≤ n - 1
  · obtain ⟨x, S, hI⟩ := chain2 h6 hG (n - 1) hs _ hc hu (by omega)
    have := (inv_key hI hzT (by omega)).2.2
    omega
  · have hst := chain h6 hD (n - 1) (by omega) (fun _ => hG) _ hc hu (by omega)
    obtain ⟨h13, N, hN, v, hv, hadj⟩ := trip h6 hG (by omega) (by omega) hst hzT hd
    exact heawood_of G (by omega) hN hv hadj


def lab (k : ℕ) : ℕ := if k % 4 = 0 then 5 else if k % 4 = 1 then 1 else if k % 4 = 2 then 13 else 3

def back (k : ℕ) : List ℕ :=
  if k < 14 then ([[], [], [], [], [0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [6, 7], [5, 8], [4, 9], [10, 11]] : List (List ℕ)).getD k [] else if k = 14 then [13, 4] else [k - 1, lab k]

def RR (i j : ℕ) : Prop := i ∈ back j ∨ j ∈ back i

instance (i j) : Decidable (RR i j) := by unfold RR; infer_instance

theorem RR_symm {i j : ℕ} (h : RR i j) : RR j i := Or.symm h

theorem back_big {k : ℕ} (h : 15 ≤ k) : back k = [k - 1, lab k] := by
  unfold back
  rw [if_neg (by omega), if_neg (by omega)]

theorem lab_lt (k : ℕ) : lab k < 14 := by
  unfold lab; split_ifs <;> omega

theorem back_small : ∀ k < 15, (∀ i ∈ back k, i < k) ∧ (back k).Nodup ∧ (back k).length ≤ 2 := by
  decide +kernel

theorem back_spec (k : ℕ) : (∀ i ∈ back k, i < k) ∧ (back k).Nodup ∧ (back k).length ≤ 2 := by
  by_cases h : k < 15
  · exact back_small k h
  · rw [back_big (by omega)]
    have := lab_lt k
    refine ⟨?_, ?_, by simp⟩
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      omega
    · simp; omega

theorem RR_lt {i j : ℕ} (h : RR i j) (hij : j ≤ i) : j ∈ back i ∧ j < i := by
  rcases h with h | h
  · have := (back_spec j).1 i h; omega
  · exact ⟨h, (back_spec i).1 j h⟩

theorem RR_irrefl (i : ℕ) : ¬ RR i i := fun h => absurd (RR_lt h le_rfl).2 (lt_irrefl _)

theorem RR_big {i j : ℕ} (hi : 15 ≤ i) (h : RR i j) (hij : j ≤ i) : j = i - 1 ∨ j = lab i := by
  have := (RR_lt h hij).1
  rw [back_big hi] at this
  simpa using this

def farR (k a b : ℕ) : Prop := ¬ RR a b ∧ ∀ m < k, RR a m → ¬ RR m b ∧ ∀ l < k, RR m l → ¬ RR l b

instance (k a b) : Decidable (farR k a b) := by unfold farR; infer_instance

theorem farR_symm {k a b : ℕ} (h : farR k a b) : farR k b a := by
  refine ⟨fun hh => h.1 (RR_symm hh), fun m hm h1 => ⟨fun h2 => (h.2 m hm (RR_symm h2)).1 (RR_symm h1), ?_⟩⟩
  intro l hl h2 h3
  exact (h.2 l hl (RR_symm h3)).2 m hm (RR_symm h2) (RR_symm h1)

theorem far_small : ∀ k < 18, ∀ a ∈ back k, ∀ b ∈ back k, a ≠ b → farR k a b := by decide +kernel

theorem lab_small : ∀ r < 4, lab r ≠ lab (r + 1) ∧ lab r ≠ lab (r + 2) ∧ lab r ≠ lab (r + 3) ∧
    ¬ RR (lab r) (lab (r + 1)) ∧ ¬ RR (lab r) (lab (r + 2)) ∧
    ∀ m < 15, RR (lab r) m → ¬ RR m (lab (r + 1)) := by decide +kernel

theorem lab_mod (k : ℕ) (t : ℕ) : lab (k + t) = lab (k % 4 + t) := by
  unfold lab
  have : (k + t) % 4 = (k % 4 + t) % 4 := by omega
  rw [this]

theorem lab_facts (r : ℕ) : lab r ≠ lab (r + 1) ∧ lab r ≠ lab (r + 2) ∧ lab r ≠ lab (r + 3) ∧
    ¬ RR (lab r) (lab (r + 1)) ∧ ¬ RR (lab r) (lab (r + 2)) ∧
    ∀ m < 15, RR (lab r) m → ¬ RR m (lab (r + 1)) := by
  have := lab_small (r % 4) (by omega)
  have h0 := lab_mod r 0
  simp only [Nat.add_zero] at h0
  rw [h0, lab_mod r 1, lab_mod r 2, lab_mod r 3]
  exact this

theorem lab_common (r m : ℕ) (h1 : RR (lab r) m) (h2 : RR m (lab (r + 1))) : False := by
  by_cases h : m < 15
  · exact (lab_facts r).2.2.2.2.2 m h h1 h2
  · have a1 := lab_lt r
    have a2 := lab_lt (r + 1)
    have b1 := RR_big (by omega) (RR_symm h1) (by omega)
    have b2 := RR_big (by omega) h2 (by omega)
    exact (lab_facts r).1 (by omega)

theorem far_big (k : ℕ) (hk : 18 ≤ k) : farR k (k - 1) (lab k) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have e1 : t + 18 - 1 = t + 17 := by omega
  rw [e1]
  have l0 := lab_lt (t + 18)
  have l1 := lab_lt (t + 17)
  have l2 := lab_lt (t + 16)
  have l3 := lab_lt (t + 15)
  have f1 := lab_facts (t + 17)
  have f2 := lab_facts (t + 16)
  have f3 := lab_facts (t + 15)
  refine ⟨?_, ?_⟩
  · intro h
    rcases RR_big (by omega) h (by omega) with h | h
    · omega
    · exact f1.1 h.symm
  · intro m hm h
    rcases RR_big (by omega) h (by omega) with rfl | rfl
    · refine ⟨?_, ?_⟩
      · intro h'
        rcases RR_big (by omega) h' (by omega) with h | h
        · omega
        · exact f2.2.1 h.symm
      · intro l hl h' h''
        by_cases hl' : l = t + 17
        · subst hl'
          rcases RR_big (by omega) h'' (by omega) with h | h
          · omega
          · exact f1.1 h.symm
        · rcases RR_big (by omega) h' (by omega) with rfl | rfl
          · rcases RR_big (by omega) h'' (by omega) with h | h
            · omega
            · exact f3.2.2.1 h.symm
          · exact f2.2.2.2.2.1 h''
    · exact ⟨f1.2.2.2.1, fun l _ h1 h2 => lab_common (t + 17) l h1 h2⟩

theorem far_all (k a b : ℕ) (ha : a ∈ back k) (hb : b ∈ back k) (hab : a ≠ b) : farR k a b := by
  by_cases h : k < 18
  · exact far_small k h a ha b hb hab
  · rw [back_big (by omega)] at ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    have := far_big k (by omega)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact this
    · exact farR_symm this
    · exact absurd rfl hab

theorem RR_ne {a b : ℕ} (h : RR a b) : a ≠ b := by rintro rfl; exact RR_irrefl _ h

theorem R3 (a b c : ℕ) (h1 : RR a b) (h2 : RR b c) (h3 : RR c a) : False := by
  have key : ∀ a b c, RR a b → RR b c → RR c a → b ≤ a → c ≤ a → False := by
    intro a b c h1 h2 h3 hb hc
    exact (far_all a b c (RR_lt h1 hb).1 (RR_lt (RR_symm h3) hc).1 (RR_ne h2)).1 h2
  rcases (by omega : (b ≤ a ∧ c ≤ a) ∨ (c ≤ b ∧ a ≤ b) ∨ (a ≤ c ∧ b ≤ c)) with h | h | h
  · exact key a b c h1 h2 h3 h.1 h.2
  · exact key b c a h2 h3 h1 h.1 h.2
  · exact key c a b h3 h1 h2 h.1 h.2

theorem R4 (a b c d : ℕ) (hac : a ≠ c) (hbd : b ≠ d) (h1 : RR a b) (h2 : RR b c) (h3 : RR c d) (h4 : RR d a) :
    False := by
  have key : ∀ a b c d, a ≠ c → b ≠ d → RR a b → RR b c → RR c d → RR d a → b ≤ a → c ≤ a → d ≤ a → False := by
    intro a b c d hac hbd h1 h2 h3 h4 hb hc hd
    exact ((far_all a b d (RR_lt h1 hb).1 (RR_lt (RR_symm h4) hd).1 hbd).2 c (by omega) h2).1 h3
  rcases (by omega : (b ≤ a ∧ c ≤ a ∧ d ≤ a) ∨ (c ≤ b ∧ d ≤ b ∧ a ≤ b) ∨ (d ≤ c ∧ a ≤ c ∧ b ≤ c) ∨
    (a ≤ d ∧ b ≤ d ∧ c ≤ d)) with h | h | h | h
  · exact key a b c d hac hbd h1 h2 h3 h4 h.1 h.2.1 h.2.2
  · exact key b c d a hbd hac.symm h2 h3 h4 h1 h.1 h.2.1 h.2.2
  · exact key c d a b hac.symm hbd.symm h3 h4 h1 h2 h.1 h.2.1 h.2.2
  · exact key d a b c hbd.symm hac h4 h1 h2 h3 h.1 h.2.1 h.2.2

theorem R5 (a b c d e : ℕ) (h1 : RR a b) (h2 : RR b c) (h3 : RR c d) (h4 : RR d e) (h5 : RR e a) : False := by
  have key : ∀ a b c d e, RR a b → RR b c → RR c d → RR d e → RR e a → b ≤ a → c ≤ a → d ≤ a → e ≤ a →
      False := by
    intro a b c d e h1 h2 h3 h4 h5 hb hc hd he
    have n1 : c ≠ a := by rintro rfl; exact R3 _ _ _ h3 h4 h5
    have n2 : d ≠ a := by rintro rfl; exact R3 _ _ _ h1 h2 h3
    have n3 : b ≠ e := by rintro rfl; exact R3 _ _ _ h2 h3 h4
    exact ((far_all a b e (RR_lt h1 hb).1 (RR_lt (RR_symm h5) he).1 n3).2 c (by omega) h2).2 d (by omega) h3 h4
  rcases (by omega : (b ≤ a ∧ c ≤ a ∧ d ≤ a ∧ e ≤ a) ∨ (c ≤ b ∧ d ≤ b ∧ e ≤ b ∧ a ≤ b) ∨
    (d ≤ c ∧ e ≤ c ∧ a ≤ c ∧ b ≤ c) ∨ (e ≤ d ∧ a ≤ d ∧ b ≤ d ∧ c ≤ d) ∨ (a ≤ e ∧ b ≤ e ∧ c ≤ e ∧ d ≤ e))
    with h | h | h | h | h
  · exact key a b c d e h1 h2 h3 h4 h5 h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact key b c d e a h2 h3 h4 h5 h1 h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact key c d e a b h3 h4 h5 h1 h2 h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact key d e a b c h4 h5 h1 h2 h3 h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact key e a b c d h5 h1 h2 h3 h4 h.1 h.2.1 h.2.2.1 h.2.2.2

def GG (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := RR i.val j.val
  symm := ⟨fun _ _ h => RR_symm h⟩
  loopless := ⟨fun i h => RR_irrefl i.val h⟩

instance (n : ℕ) : DecidableRel (GG n).Adj := fun i j => inferInstanceAs (Decidable (RR i.val j.val))

theorem GG_g6 (n : ℕ) : G6 (GG n) := by
  refine ⟨fun a b c h1 h2 h3 => R3 _ _ _ h1 h2 h3, fun a b c d hac hbd h1 h2 h3 h4 =>
    R4 a b c d (fun h => hac (Fin.ext h)) (fun h => hbd (Fin.ext h)) h1 h2 h3 h4,
    fun a b c d e h1 h2 h3 h4 h5 => R5 _ _ _ _ _ h1 h2 h3 h4 h5⟩

theorem GG_adm (n : ℕ) : LiteralAdmissible (GG n) := by
  classical
  refine adm_iff _ (GG_g6 n) ?_
  intro H hne h3
  exfalso
  have hne' : H.verts.toFinset.Nonempty := by simpa using hne
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image _ (fun i : Fin n => i.val) hne'
  have hz' : z ∈ H.verts := by simpa using hz
  have h4 := h3 z hz'
  have h5 : (Fin.val '' (H.neighborSet z)) ⊆ ((back z.val).toFinset : Set ℕ) := by
    rintro _ ⟨y, hy, rfl⟩
    have hy1 : H.Adj z y := hy
    have hy2 : y ∈ H.verts := H.edge_vert hy1.symm
    have hy3 := hmax y (by simpa using hy2)
    have hy4 : RR z.val y.val := H.adj_sub hy1
    simpa using (RR_lt hy4 hy3).1
  have h6 := Set.ncard_le_ncard h5 (Finset.finite_toSet _)
  rw [Set.ncard_image_of_injective _ Fin.val_injective, Set.ncard_coe_finset] at h6
  have h7 := List.toFinset_card_le (back z.val)
  have h8 := (back_spec z.val).2.2
  omega

theorem GG_E2 (n m : ℕ) (hm : m ≤ n) :
    E2 (GG n) (Finset.univ.filter (fun i : Fin n => i.val < m)) = 2 * ∑ j ∈ Finset.range m, (back j).length := by
  induction m with
  | zero => simp [E2]
  | succ m ih =>
    have hmn : m < n := by omega
    have hx : (⟨m, hmn⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.val < m) := by simp
    have h1 : Finset.univ.filter (fun i : Fin n => i.val < m + 1)
        = insert (⟨m, hmn⟩ : Fin n) (Finset.univ.filter (fun i : Fin n => i.val < m)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have h2 : dt (GG n) (Finset.univ.filter (fun i : Fin n => i.val < m)) ⟨m, hmn⟩ = (back m).length := by
      unfold dt
      rw [← List.toFinset_card_of_nodup (back_spec m).2.1,
        ← Finset.card_image_of_injective _ (Fin.val_injective (n := n))]
      congr 1
      ext j
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
        exact (RR_lt (i := m) hy2 (by omega)).1
      · intro hj
        have := (back_spec m).1 j hj
        exact ⟨⟨j, by omega⟩, ⟨this, Or.inr hj⟩, rfl⟩
    rw [h1, E2_insert _ _ _ hx, ih (by omega), h2, Finset.sum_range_succ]
    ring

theorem back_sum (n : ℕ) (hn : 14 ≤ n) : ∑ j ∈ Finset.range n, (back j).length + 8 = 2 * n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have : (back n).length = 2 := by
      by_cases h : n = 14
      · subst h; decide +kernel
      · rw [back_big (by omega)]; rfl
    omega

theorem part3 {n : ℕ} (hn : 15 ≤ n) : ∃ G : SimpleGraph (Fin n),
    LiteralAdmissible G ∧ G.edgeSet.ncard = 2 * n - 8 := by
  refine ⟨GG n, GG_adm n, ?_⟩
  have h1 := GG_E2 n n le_rfl
  have h2 := back_sum n (by omega)
  have h3 : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
    ext i; simp
  rw [h3, two_mul_edges] at h1
  omega


def hadj (p q : Bool × ZMod 7) : Prop :=
  (p.1 = false ∧ q.1 = true ∧ (p.2 - q.2 = 0 ∨ p.2 - q.2 = 1 ∨ p.2 - q.2 = 3)) ∨
  (p.1 = true ∧ q.1 = false ∧ (q.2 - p.2 = 0 ∨ q.2 - p.2 = 1 ∨ q.2 - p.2 = 3))

instance (p q) : Decidable (hadj p q) := by unfold hadj; infer_instance

theorem had3 : ∀ a b, hadj a b → ∀ c, hadj b c → ¬ hadj c a := by decide +kernel

theorem had4 : ∀ a b, hadj a b → ∀ c, hadj b c → a ≠ c → ∀ d, hadj c d → b ≠ d → ¬ hadj d a := by
  decide +kernel

theorem had5 : ∀ a b, hadj a b → ∀ c, hadj b c → ∀ d, hadj c d → ∀ e, hadj d e → ¬ hadj e a := by
  decide +kernel

theorem hdeg : ∀ p, (Finset.univ.filter (hadj p)).card = 3 := by decide +kernel

theorem hea {n : ℕ} (G : SimpleGraph (Fin n)) (h : IsHeawood G) :
    LiteralAdmissible G ∧ G.edgeSet.ncard = 2 * n - 7 := by
  classical
  obtain ⟨f, h0, h1⟩ := h
  have hn : n = 14 := by
    have := Fintype.card_congr f
    simp [ZMod.card] at this
    omega
  have ha : ∀ p q, G.Adj (f p) (f q) ↔ hadj p q := by
    rintro ⟨b, i⟩ ⟨c, j⟩
    cases b <;> cases c
    · simp [hadj, h0]
    · rw [h1]; simp [hadj]
    · rw [G.adj_comm, h1]; simp [hadj]
    · simp [hadj, h0]
  have h6 : G6 G := by
    constructor
    · intro a b c
      obtain ⟨a, rfl⟩ := f.surjective a
      obtain ⟨b, rfl⟩ := f.surjective b
      obtain ⟨c, rfl⟩ := f.surjective c
      simp only [ha]
      intro h1 h2 h3
      exact had3 a b h1 c h2 h3
    · intro a b c d hac hbd
      obtain ⟨a, rfl⟩ := f.surjective a
      obtain ⟨b, rfl⟩ := f.surjective b
      obtain ⟨c, rfl⟩ := f.surjective c
      obtain ⟨d, rfl⟩ := f.surjective d
      simp only [ha]
      intro h1 h2 h3 h4
      exact had4 a b h1 c h2 (fun h => hac (h ▸ rfl)) d h3 (fun h => hbd (h ▸ rfl)) h4
    · intro a b c d e
      obtain ⟨a, rfl⟩ := f.surjective a
      obtain ⟨b, rfl⟩ := f.surjective b
      obtain ⟨c, rfl⟩ := f.surjective c
      obtain ⟨d, rfl⟩ := f.surjective d
      obtain ⟨e, rfl⟩ := f.surjective e
      simp only [ha]
      intro h1 h2 h3 h4 h5
      exact had5 a b h1 c h2 d h3 e h4 h5
  have hd : ∀ x, dg G x = 3 := by
    intro x
    obtain ⟨p, rfl⟩ := f.surjective x
    rw [← hdeg p]
    unfold dg
    rw [← Finset.card_image_of_injective _ f.injective]
    congr 1
    ext y
    obtain ⟨q, rfl⟩ := f.surjective y
    simp [ha]
  refine ⟨adm_iff G h6 ?_, ?_⟩
  · intro H hne h3
    have hc : ∀ x ∈ H.verts, ∀ y, G.Adj x y → H.Adj x y := by
      intro x hx y hxy
      have e1 : H.neighborSet x ⊆ ((Finset.univ.filter (G.Adj x) : Finset (Fin n)) : Set (Fin n)) := by
        intro w hw
        have : G.Adj x w := H.adj_sub hw
        simpa using this
      have e2 := Set.eq_of_subset_of_ncard_le e1 (by
        rw [Set.ncard_coe_finset]
        have := hd x
        unfold dg at this
        rw [this]; exact h3 x hx) (Finset.finite_toSet _)
      have : y ∈ H.neighborSet x := by rw [e2]; simpa using hxy
      exact this
    have hc' : ∀ p q, hadj p q → f p ∈ H.verts → f q ∈ H.verts := fun p q hpq hp =>
      H.edge_vert (hc _ hp _ ((ha p q).2 hpq)).symm
    have s1 : ∀ i, f (false, i) ∈ H.verts → f (true, i) ∈ H.verts := fun i => hc' _ _ (by simp [hadj])
    have s2 : ∀ i, f (true, i) ∈ H.verts → f (false, i) ∈ H.verts := fun i => hc' _ _ (by simp [hadj])
    have s3 : ∀ i, f (true, i) ∈ H.verts → f (false, i + 1) ∈ H.verts := fun i => hc' _ _ (by simp [hadj])
    have s4 : ∃ i, f (false, i) ∈ H.verts := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨⟨b, i⟩, rfl⟩ := f.surjective x
      cases b
      · exact ⟨i, hx⟩
      · exact ⟨i, s2 i hx⟩
    obtain ⟨i, hi⟩ := s4
    have s5 : ∀ k : ℕ, f (false, i + (k : ZMod 7)) ∈ H.verts := by
      intro k
      induction k with
      | zero => simpa using hi
      | succ k ih =>
        have := s3 _ (s1 _ ih)
        rw [Nat.cast_succ, ← add_assoc]
        exact this
    have s6 : ∀ j, f (false, j) ∈ H.verts := by
      intro j
      have := s5 (ZMod.val (j - i))
      rw [ZMod.natCast_zmod_val] at this
      simpa using this
    have s7 : ∀ x, x ∈ H.verts := by
      intro x
      obtain ⟨⟨b, j⟩, rfl⟩ := f.surjective x
      cases b
      · exact s6 j
      · exact s1 j (s6 j)
    apply SimpleGraph.Subgraph.ext
    · ext x; simp [s7]
    · ext x y
      simp only [SimpleGraph.Subgraph.top_adj]
      exact ⟨fun h => H.adj_sub h, fun h => hc x (s7 x) y h⟩
  · have e1 := two_mul_edges G
    have e2 : E2 G Finset.univ = 3 * n := by
      unfold E2
      have e3 : ∀ x ∈ (Finset.univ : Finset (Fin n)), dt G Finset.univ x = 3 := fun x _ => hd x
      rw [Finset.sum_congr rfl e3]
      simp [mul_comm]
    omega

end Prove2MeGirthSix.Proof_literal_extremum

open Prove2MeGirthSix.Proof_literal_extremum

theorem Prove2MeGirthSix.literal_extremum (n : ℕ) (hn : 10 ≤ n) :
    (∀ G : SimpleGraph (Fin n), LiteralAdmissible G → G.edgeSet.ncard ≤ 2 * n - 7) ∧
    (∀ G : SimpleGraph (Fin n),
      (LiteralAdmissible G ∧ G.edgeSet.ncard = 2 * n - 7) ↔ IsHeawood G) ∧
    (15 ≤ n → ∃ G : SimpleGraph (Fin n),
      LiteralAdmissible G ∧ G.edgeSet.ncard = 2 * n - 8) := by
  exact ⟨fun G hG => part1 hn G hG, fun G => ⟨fun h => part2 hn G h.1 h.2, fun h => hea G h⟩,
    fun h => part3 h⟩
