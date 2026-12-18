# Lean formalization of the signed three-stamp theorem for h = 60k − 1

The module [`SignedThreeStamp`](../../lean/Conjectures/SignedThreeStamp.lean) formalizes the whole theorem in [PROOF.md](PROOF.md): the value of $M(h)$ for $h=60k-1$, $k\ge 1$, and the complete list of extremal sets in both cases. The Lean development was written in the repository and does not reuse the contributor's Lean 4.19 sources. It compiles under the pinned Lean 4.35.0 and Mathlib toolchain with `-DwarningAsError=true`. It contains no `sorry` and no custom axioms. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for every main theorem.

## Definitions

- `h • A` is Mathlib's pointwise $h$-fold sumset of a `Finset ℤ`, that is $hA$, the set of sums of exactly $h$ elements of $A$ with repetition.
- `Covers h A R` means $`\{0,1,\dots,R\}\subseteq hA`$, written as: every integer $n$ with $0\le n\le R$ lies in `h • A`.
- `IsRange h A R` means $\ell_h(A)=R$: $R$ is the greatest element of $`\{R' : \text{Covers } h\,A\,R'\}`$.
- `Admissible A` means $A$ has exactly three elements and contains a negative integer.
- `rangeValues h` is the set of all $R$ with `Covers h A R` for some admissible $A$. So `IsGreatest (rangeValues h) M` states $M(h)=M$, the maximum of $\ell_h(A)$ over admissible $A$.
- `stohrN h` is $\lfloor (h^2+6h+1)/4\rfloor$, computed with integer division. The lemma `stohrN_eq` proves it equals $900k^2+60k-1$ when $h=60k-1$.

## Main theorems

With $h=60k-1$, $k\ge 1$ (a natural number) and $N$ = `stohrN (60 * k - 1)`:

- `SignedThreeStamp.M_eq_of_not_seven_dvd`: if $7\nmid k$, then $M(h)=N-4$.
- `SignedThreeStamp.M_eq_of_seven_dvd`: if $7\mid k$, then $M(h)=N-6$.
- `SignedThreeStamp.extremal_iff_of_not_seven_dvd`: if $7\nmid k$, an admissible $A$ has $\ell_h(A)=N-4$ if and only if $`A=\{-3,4,30k-3\}`$.
- `SignedThreeStamp.extremal_iff_of_seven_dvd`: if $7\mid k$, an admissible $A$ has $\ell_h(A)=N-6$ if and only if $`A=\{-10k,10k+2,20k-1\}`$, or $11\nmid k$ and $`A=\{-5,6,30k-5\}`$.
- `SignedThreeStamp.main_theorem` bundles the four statements.

**Lean excerpt**

```lean
theorem main_theorem (k : ℕ) (hk : 0 < k) :
    (¬ 7 ∣ k →
      IsGreatest (rangeValues (60 * k - 1)) (stohrN (60 * k - 1) - 4) ∧
      ∀ A : Finset ℤ, Admissible A →
        (IsRange (60 * k - 1) A (stohrN (60 * k - 1) - 4) ↔ A = {-3, 4, 30 * (k : ℤ) - 3})) ∧
    (7 ∣ k →
      IsGreatest (rangeValues (60 * k - 1)) (stohrN (60 * k - 1) - 6) ∧
      ∀ A : Finset ℤ, Admissible A →
        (IsRange (60 * k - 1) A (stohrN (60 * k - 1) - 6) ↔
          A = {-(10 * (k : ℤ)), 10 * (k : ℤ) + 2, 20 * (k : ℤ) - 1} ∨
            (¬ 11 ∣ k ∧ A = {-5, 6, 30 * (k : ℤ) - 5})))
```

## Proof structure

- `mem_nsmul_three` and `mem_iff` characterize $hA$ for $`A=\{-q,x-q,y-q\}`$: $n\in hA$ exactly when $n+hq=sx+ty$ with $s,t\ge 0$ and $s+t\le h$. This is proved by induction on $h$ from Mathlib's definition of `h • A`.
- `covers_of_criterion` is part (i) of the interval criterion: if $\gcd(x,y)=1$ and $P\le hq$, then $[0,U-hq]\subseteq hA$.
- `criterion_of_covers` is part (ii): if $[0,R]\subseteq hA$ with $R\ge h+1$, then $\gcd(x,y)=1$, $P\le hq$ and $R+hq\le U$. Its pieces are `coprime_of_covers`, the pigeonhole bound `y_le_of_covers` ($y\le h+1$) and the residue argument `s_ge`.
- `classify` is the five-case analysis on $d=y-(30k+1)$ with $d^2+\delta\le 6$, including all coprimality exclusions.
- `normal_form` writes every admissible set as $`\{-q,x-q,y-q\}`$ with $q>0$ and $0<x<y$. `core` and `upper` combine these into the upper bound with the shape of every set attaining $R\ge N-6$, and `witness1`, `witness2` and `witness3` prove that the three surviving sets attain their values.

## Scope

The formalization covers exactly the theorem of PROOF.md: every $h\equiv 59\pmod{60}$, both values of $M(h)$ and the full classification of extremal sets. It does not cover the other residue classes of $h$ (the earlier AFTD results) or the extremal sets for $h\not\equiv 59\pmod{60}$, which the written result does not claim either.

[Lean source](../../lean/Conjectures/SignedThreeStamp.lean)
