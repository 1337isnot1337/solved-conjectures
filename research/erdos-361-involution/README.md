# Erdős 361 past the half-density wall: an involution reduction and exact small-cutoff values

**Lean-verified core lemmas · exact-rational computational verification · no independent review**

[Lean proofs](Erdos361Involution.lean) · [Wall and Q3 verification](verify_erdos361_wall.py) · [Charging lemma and non-abelian neighbors](verify_q3_and_neighbors.py)

For a finite abelian group $`G`$, an element $`\nu\in G`$ and a cutoff $`d\in(0,1)`$, write $`V_G(\nu;d)`$ for the supremum of the $`G`$-averaged measure of an additive submonoid of $`[0,\infty)\times G`$ that avoids the point $`(1,\nu)`$, restricted to the window $`[0,d]\times G`$. The three extremal families below $`d=1/2`$ — the subgroup ray, the interval staircase and the prime staircase — give a piecewise-rational function $`B_G(\nu;d)`$ (the maximum of $`S(d)`$, $`d\,\delta_G(\nu)`$ and $`P_p(d)`$ over primes $`p\mid|G|`$ with $`\nu\notin pG`$). The question is what happens above $`d=1/2`$, where the window $`(1-d,d)`$ straddles the midpoint $`1/2`$ and the three families no longer apply directly.

## The involution reduction at $`d>1/2`$

The reflection $`\phi(z)=(1,\nu)-z`$ is a fixed-point-free involution on the stranded window $`W=((1-d,1/2)\cup(1/2,d))\times G`$: it pairs each point $`z=(s,g)`$ with $`\phi(z)=(1-s,\nu-g)`$, and the two points of every pair sum to $`(1,\nu)`$. An admissible monoid $`\Omega`$ avoiding $`(1,\nu)`$ can therefore contain at most one point from each pair, because both would force $`(1,\nu)\in\Omega`$. The fixed points of $`\phi`$ would satisfy $`2z=(1,\nu)`$, hence $`s=1/2`$ and $`2g=\nu`$; these lie on the midpoint column and are excluded from the open window. Since $`\phi`$ preserves the product measure, the pairing gives

```math
\mu_G(\Omega;d)\;\le\;\mu_G(\Omega;1-d)+(d-\tfrac12).
```

Taking the supremum over admissible $`\Omega`$ and applying the $`d<1/2`$ classification at cutoff $`1-d`$ yields the upper bound $`V_G(\nu;d)\le(d-\tfrac12)+B_G(\nu;1-d)`$.

The matching lower bound comes from an explicit construction. Let $`M`$ be any Borel additive submonoid avoiding $`(1,\nu)`$ whose measure at cutoff $`1-d`$ attains one of the three budget terms (the uncapped families are exactly such monoids). Form the reflected composite $`\Omega=\langle M\cup R\rangle`$ where

```math
R=\{(1-s,\nu-h):1-d\lt s<\tfrac12,\ (s,h)\notin M\}.
```

To see why the generated monoid still avoids $`(1,\nu)`$, consider any sum of its generators. With no summand from $`R`$, the sum lies in $`M`$. Two or more summands from $`R`$ already give first coordinate greater than one, since each exceeds $`1/2`$ and all other first coordinates are nonnegative. With exactly one reflected summand $`(1-s,\nu-h)`$, reaching the target would require the remaining summands to add to $`(s,h)`$. Their sum belongs to $`M`$ by closure, even for the empty sum. This contradicts the definition of $`R`$. The same coordinate bound shows that no new point is added at or below $`1-d`$.

Each mirror pair $`\{z,\phi(z)\}`$ contributes exactly one point to $`\Omega`$ — the low point if it lies in $`M`$, otherwise the reflected high point — so the paired window contributes exactly $`d-\tfrac12`$ and

```math
\mu_G(\Omega;d)=\mu_G(M;1-d)+(d-\tfrac12).
```

Both bounds match, giving the exact reduction

```math
V_G(\nu;d)=\Bigl(d-\tfrac12\Bigr)+B_G(\nu;1-d)\qquad\text{for every finite abelian }G,\ \nu\in G,\ \tfrac12\lt d<1.
```

The proposed bound rules out a larger value above $`d=1/2`$: every direct construction at cutoff $`d`$ (the ray, the staircases, the prime layers evaluated at $`d`$ rather than $`1-d`$) is dominated by the formula. The discrete analogue on the cylinder $`\{1,\dots,m\}\times G`$ with target $`(L,\nu)`$ satisfies the same reflection identity

```math
G_{\mathrm{cyl}}(\nu;m)=|G|\,\bigl(m-\lfloor L/2\rfloor\bigr)+G_{\mathrm{cyl}}(\nu;L-m-1)\qquad(L\ \text{odd}),
```

verified exactly by exhaustive search and branch-and-bound on small instances, with discretisation defect bounded by $`|G|`$ against the continuous formula scaled by $`L|G|`$.

The Lean development proves the combinatorial core: any finite universe closed under a fixed-point-free involution pairs up, so a subset meeting each pair at most once has at most half the universe's size; avoiding either of two perfect matchings already forces the half bound; and the constructive $`Q3`$ interval $`[\lfloor 2N/3\rfloor,N]`$ has no sublist summing to $`2N`$ when $`N\ge16`$, with exactly $`\lceil N/3\rceil+1`$ elements. All three theorems use only `propext`, `Classical.choice` and `Quot.sound`.

## Exact values at $`c=1/2`$ (Q3)

Let $`F_{1/2}(n)`$ be the largest size of a set $`A\subseteq\{1,\dots,\lfloor n/2\rfloor\}`$ with no subset summing to $`n`$. Exact branch-and-bound (incumbent seeded with the endpoint-restored band $`[\lceil(n-2)/3\rceil,n/2]`$) confirms

```math
F_{1/2}(n)=\lceil n/6\rceil+1\qquad\text{for every even }32\le n\le 96,
```

with the complete exception set below the threshold:

```math
\{2,12,16,18,22,24,30\},\quad\text{exact values }1,4,5,5,6,6,7.
```

The finite defect $`F_{1/2}(n)-n/6`$ collapses to a three-valued mod-6 pattern: $`1`$ when $`6\mid n`$, $`5/3`$ when $`n\equiv2\bmod6`$, $`4/3`$ when $`n\equiv4\bmod6`$. The left-shifted interval $`[\lceil(n-2)/3\rceil-1,n/2]`$ always fails — an explicit triple summing to $`n`$ exists for every even $`n`$ in range — and same-size shadow alternatives $`[a+1,n/2]\cup\{y\}`$ exist exactly when $`3a\ge n-1`$, a pattern depending only on $`n\bmod6`$.

The formula $`F_{1/2}(42)=8=42/6+1`$ gives $`F_{1/2}(42)/42=4/21<1/3`$. This finite calculation cannot settle an asymptotic claim. For the scaling comparison, $`(1/3+o(1))m`$ with $`m=n/2`$ becomes $`n/6+o(n)`$.

The upper bound reduces to a charging lemma: writing $`t=\lfloor2N/3\rfloor`$ and $`h=N-t`$, no $`A\subseteq[1,N]`$ with $`|A|\ge h+2`$ avoids $`2N`$. The naive closing inequalities fail — at $`N=17`$ the low set $`A_{\mathrm{lo}}=\{2,10,11\}`$ defeats them — so the lemma is verified by full branch-and-bound for $`N=24,\dots,30`$ (that is, $`n=48,\dots,60`$), where it holds exactly.

## Non-abelian neighbours

The reflection $`\phi(g)=g^{-1}\nu`$ on a non-abelian group is no longer an involution — $`\phi(\phi(g))=\nu^{-1}g\nu`$ equals $`g`$ only when $`g`$ commutes with $`\nu`$ — but the pair exclusivity $`z\cdot\phi(z)=(L,\nu)`$ survives, and the $`\phi`$-graph on $`\{1,\dots,L-1\}\times G`$ decomposes into even cycles for $`S_3`$, $`D_4`$ and $`Q_8`$. An independent set in an even cycle has at most half its vertices, so the half-density bound survives even when the involution does not. For two targets $`\{(1,\nu_1),(1,\nu_2)\}`$ on $`\mathbb{Z}/m\mathbb{Z}`$, the two-target maximum equals the single-target maximum on every small instance tested: the second target costs nothing beyond the first, consistent with the two matchings sharing the same pair structure. The discrete cylinder defect $`|G_{\mathrm{cyl}}-L|G|V_G|`$ stays within $`|G|`$ on all instances checked.

## Reproducibility

```bash
# Lean core lemmas (toolchain leanprover/lean4:v4.35.0)
lake build
lake env leanchecker --fresh Erdos361Involution

# Exact-rational wall + Q3 verification (9696 gates)
python3 -I -B verify_erdos361_wall.py

# Charging lemma + non-abelian neighbours (43 gates)
python3 -I -B verify_q3_and_neighbors.py
```

Both Python scripts use only the standard library, exact rational arithmetic, and explicit gate checks (no bare `assert`), producing identical output under `-I -B`, `-I -O -B` and `-I -B -W error`.

## Scope and credit

This is a Lean-verified set of core lemmas plus exact-rational computational verification, without independent review or external refereeing. The written reduction for finite abelian groups relies on the classification below half density and the measurability of the constructed sets. These steps still need independent review. The non-abelian observations are computational. The $`d>1/2`$ formula, the Q3 threshold and the charging lemma build on the framework of [arXiv:2612.28414v1](https://arxiv.org/abs/2612.28414v1) and the [integer-cutoff results](../erdos-361-critical/README.md). If you use this work, please credit the authors and cite [Cinna Davis’s project](https://itsdavis.com/) and this directory.
