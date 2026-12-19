# Lean formalization of the voter count and the fractional Helly order

The module `SampleCompressionVotes` formalizes the two theorems of the [written proof](PROOF.md). Write $r=2^d$ and $q=r-1$. All declarations live in the namespace `SampleCompressionVotes`. The build uses only `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` and no custom axiom. One published external theorem, the VC $\varepsilon$-net theorem, is not in Mathlib. It enters `voting_upper` and `majority_upper` as the explicit hypothesis `EpsNetTheorem`. Everything else is proved, including finite minimax, which is derived from Mathlib's Sion theorem.

**Status: partial Lean verification.** The intersection inequality, the sharp fractional Helly order, the voting lower bound and the majority lower bound are proved unconditionally. The voting upper bound and the majority upper bound are proved only conditionally on `EpsNetTheorem`, so the second main theorem is not fully kernel-verified until the $\varepsilon$-net theorem is formalized.

## Intersection inequality

`intersection_inequality` takes a finite ground type `X`, a finite indexed family `F : ι → Finset X` whose primal VC dimension (Mathlib's `Finset.vcDim` of the image) is at most $d$, and a probability vector `w` on the indices. It proves

```math
p^{2^r}\le (d+1)\,r\,\delta .
```

Here $p$ is the probability that $r$ independent draws have nonempty common intersection. It is written as a sum over all $r$-tuples of indices weighted by the product law. The quantity $\delta=\sup_x \Pr(x\in F_1)$ is a real `iSup`, which equals $0$ on an empty ground set. An indexed family with weights covers any law on the members of a family. `intersection_inequality_of_le` is the same statement with any $\delta\ge0$ that bounds every point probability.

The proof follows PROOF.md. `box_ge` is the repeated doubling with Jensen's inequality. The $2^{d+1}$ draws are indexed by positions and sides, with positions identified with $`\{0,1\}^d`$. The transversals `transv` select the draws with a one in each bit. Witnesses are chosen by `pick`, which depends only on the selected intersection. The lemma `indep` proves the independence used in the union bound. `no_incident_false` shows that success without incidents shatters $d+1$ witnesses.

**Lean excerpt**

```lean
theorem intersection_inequality (F : ι → Finset X) (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (d : ℕ) (hd : (Finset.univ.image F).vcDim ≤ d) :
    (∑ f : Fin (2 ^ d) → ι, (∏ j, w (f j)) *
        (if (Finset.univ.inf fun j => F (f j)).Nonempty then (1 : ℝ) else 0)) ^ (2 ^ (2 ^ d))
      ≤ (d + 1) * 2 ^ d * ⨆ x : X, ∑ i, w i * (if x ∈ F i then (1 : ℝ) else 0)
```

## Sharp fractional Helly order

`FracHellyOrderGen d k` is the source's definition of a universal fractional Helly order $k$. For each $\alpha>0$ there is $\beta>0$ such that, for every family of $n\ge k$ sets on an arbitrary type with primal VC dimension at most $d$ (`SetVCDimLE`), the following holds. If at least $\alpha\binom nk$ of the $k$-subsets of indices have nonempty intersection, then some point lies in at least $\beta n$ of the sets. `FracHellyOrder` is the same notion restricted to finite ground types and Mathlib's `vcDim`. In both definitions the ground type `X` ranges over `Type` (universe 0), not over every universe. This loses nothing mathematically: only the membership pattern of each point matters, and the patterns form a type in `Type`. The equivalence of the two notions is proved in `fracHellyOrderGen_of_finite`, which keeps one point per membership pattern as in the source, and in `fracHellyOrder_of_gen`.

* `frac_helly_explicit` proves order $r$ with the source's constant $`\beta=(\alpha\,r!/r^r)^{2^r}/((d+1)r)`$. It counts injective tuples (`count_good_tuples`) and uses $n^r\le\binom nr r^r$.
* `memb` is the sharpness example. Its ground set is the subsets of $[N]$, and set $i$ consists of the subsets of size at most $q$ that contain $i$. PROOF.md takes only the subsets of size at most $q$ as points. The extra points of size above $q$ lie in no set, so they are never in a shattered set and have depth $0$. `memb_vcDim_le` shows its VC dimension is at most $d$ for every $N$, and `memb_vcDim_eq` shows it is exactly $d$ when $N\ge 2^d$. `memb_inter_nonempty` shows that every $k\le q$ of the sets intersect, and `memb_depth` shows that every point has depth at most $q$.
* `fracHellyGen_order_sharp` (and `fracHelly_order_sharp` for finite ground sets) proves that `FracHellyOrderGen d (2 ^ d)` holds and that `FracHellyOrderGen d k` fails for every `k < 2 ^ d`.

## Voting problem

The class is an indexed family `c : C → Ω → Bool` on an arbitrary domain, with a strict well-order `lt` on `C` (`IsWellOrder`). Repeated concepts are allowed, which only generalizes the upper bound. The lower-bound class is shown to be injective. `VCDimLE c d` says that no finite set of more than $d$ inputs is shattered. `voting_lower` proves only `VCDimLE (membClass N d) d`, which is the hypothesis of the upper bound; the exact value $d$ is `memb_vcDim_eq`. `IsFirstExt lt c U ℓ i` says that `i` agrees with the labeling `ℓ` on the probes `U` and that no earlier concept does. `IsVoter` means first extension of some labeling of `U`. The labeling need not agree with the sample labels. `AdmissibleVote lt c U s V a` requires at most $s$ distinct voters with nonnegative weights summing to one. `voteErr` is the weight that disagrees with `y x`.

* `voting_upper` assumes `EpsNetTheorem`. For every $d$ and every $s\ge1$ there is $M$, chosen before the domain, the class, the order and the sample, with the following property. Every finite realizable sample has probes $U\subseteq S$ with $|U|\le M$ and an admissible vote whose error at every sample point is at most $\min(1,q/s)$. The proof uses finite minimax (`finite_minimax`, from `Sion.exists_isSaddlePointOn`), the intersection inequality applied to the law of error sets, and a union bound over the embeddings $[r]\hookrightarrow[s]$ (`marginal`). It also shows that a first representative stays first after probes are added.
* `voting_lower` is unconditional. For $d\ge1$, $s\ge1$ and any probe budget $M$, it gives $N\ge2^d$ such that the membership class `membClass N d` has VC dimension at most $d$ and distinct concepts. For **every** well-order of the class there is a realizable sample on which every admissible vote with at most $M$ probes has error at least $\min(1,q/s)$ at some sample point, for arbitrary real weights.
* `majority_upper` (assuming `EpsNetTheorem`) and `majority_lower` together give the voter count for a strict majority. The upper bound gives error below $1/2$ with $2^{d+1}-1$ voters. The lower bound shows that every $s\le 2^{d+1}-2$ leaves some point with error at least $1/2$.

**Lean excerpt**

```lean
theorem voting_upper (hnet : EpsNetTheorem.{u}) (d s : ℕ) (hs : 1 ≤ s) :
    ∃ M : ℕ, ∀ (Ω : Type u) (C : Type v) (lt : C → C → Prop) [IsWellOrder C lt]
      (c : C → Ω → Bool), VCDimLE c d → ∀ (S : Finset Ω) (y : Ω → Bool),
      (∃ i, ∀ x ∈ S, c i x = y x) →
      ∃ U ⊆ S, U.card ≤ M ∧ ∃ (V : Finset C) (a : C → ℝ), AdmissibleVote lt c U s V a ∧
        ∀ x ∈ S, voteErr c y V a x ≤ min 1 (((2 : ℝ) ^ d - 1) / s)
```

## Hypothesis and scope

`EpsNetTheorem` is the weak form of the [Haussler–Welzl $\varepsilon$-net theorem](https://doi.org/10.1007/BF02187876) used by the proof. For each $d$ and $\eta>0$ there is $m$ such that every finite set system of VC dimension at most $d$ with any probability law has a set of at most $m$ points meeting every member of mass at least $\eta$. The quantitative size $O((d/\eta)\log(2/\eta))$ is not needed and is not assumed.

The following parts are not formalized: the $\varepsilon$-net theorem itself, the message-size remark after the upper bound, and the proper one-point compression scheme in the Scope section. Neither of the last two is part of the main theorems. The open linear compression conjecture is not addressed.

[Lean source](../../lean/Conjectures/SampleCompressionVotes.lean)
