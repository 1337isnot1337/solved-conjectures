# Alexandersson’s Schur positivity question in all degrees

## Statement and conventions

Let $\lambda,\nu$ be partitions of $n$. Let $f^\lambda$ denote the number of standard Young tableaux of shape $\lambda$. Write $b_\lambda(\mu)$ for the **unsigned** number of border-strip tableaux of shape $\lambda$ and weight $\mu$. As in [Alexandersson’s question](https://mathoverflow.net/questions/353150/schur-positive-expression-involving-border-strip-tableaux) and the [tableau definition](https://www.symmetricfunctions.com/borderStripTableaux.htm), add ribbons to the empty diagram in weakly decreasing order of length, with repetitions. A ribbon is a connected skew shape with no two-by-two square. Its height is one less than its number of rows.

**Theorem.** The symmetric function

```math
CF_\lambda=\sum_{\mu\vdash n} b_\lambda(\mu)\,p_\mu
```

is Schur-positive for every $\lambda$. In fact

```math
C_{\lambda,\nu}:=[s_\nu]CF_\lambda
\ \ge\ \tfrac13 f^\lambda f^\nu
\qquad(n\ge3).
```

**The constant is sharp.** At $\lambda=(2,2)$ and $\nu=(2,1,1)$ the nonzero contributions come from $1^4$, $(2,1,1)$ and $(2,2)$. They are $6,-2,-2$, respectively, so $C_{\lambda,\nu}=2$ while $f^\lambda f^\nu=2\cdot3=6$. In degree two both inputs give $p_1^2+p_2=2s_{(2)}$, explaining the lower endpoint for strict positivity. Degree one gives $s_{(1)}$.

There is one term per partition $\mu$, with no centralizer denominator. By the power-sum expansion and [Murnaghan–Nakayama](https://www.symmetricfunctions.com/murnaghanNakayama.htm),

```math
C_{\lambda,\nu}
=\sum_{\mu\vdash n}b_\lambda(\mu)\chi^\nu(\mu),
\qquad |\chi^\nu(\mu)|\le b_\nu(\mu)\le f^\nu.
```

Here $\chi^\nu$ is the ordinary irreducible character. The last inequality follows by fixing a standard refinement of each strip. The lengths recover the blocks of labels, so refinement is injective. The same argument works for skew shapes.

This is a computer-assisted proof. The [finite checks](VERIFICATION.md) use integers throughout. No asymptotic starting point is assumed.

## Induction on the last singleton

Write

```math
R_{\lambda,\nu}=\frac{C_{\lambda,\nu}}{f^\lambda f^\nu},\qquad
E_{\lambda,\nu}=
\frac{\displaystyle\sum_{\pi\vdash n,\ m_1(\pi)=0}
 b_\lambda(\pi)b_\nu(\pi)}{f^\lambda f^\nu}.
```

Call a partition with no parts of size one a derangement type. Here $m_1$ counts ones. Every other type ends in a singleton. Removing it from both diagrams shows that its contribution, summed over all such types and normalized, is precisely

```math
\sum_{\kappa\nearrow\lambda,\ \eta\nearrow\nu}
\frac{f^\kappa f^\eta}{f^\lambda f^\nu}R_{\kappa,\eta}.
```

Indeed the final character sign is positive for a single box, and every partition of $n-1$ has a unique extension by one final singleton. The arrows denote adding a box. The weights sum to one by standard tableau branching. Consequently

```math
R_{\lambda,\nu}\ \ge
\ \min_{\kappa\nearrow\lambda,\ \eta\nearrow\nu} R_{\kappa,\eta}
-E_{\lambda,\nu}.
\tag{1}
```

We will pay a summable cost in (1), except for pairs where we prove a uniform lower bound directly. This exception is essential. For instance $E$ counts all derangement types when both diagrams are rows.

For a diagram $\lambda$ put

```math
L_\lambda=\max(\lambda_1,\lambda'_1),\qquad
d=n-L_\lambda,\quad r=n-L_\nu,\quad M=d+r.
```

Thus $d$ is the smaller of the numbers of boxes off the first row and off the first column. Call it the defect of $\lambda$. Transposing leaves $b$ and $f$ unchanged. It twists the character by the sign, which we retain when estimating $C$ directly.

## Two tools for both estimates

### Deleting one bead

Place beads at $\lambda_i-i$ for all $i\ge1$, with zero parts appended. They start at $-1,-2,\ldots$. A ribbon addition of length $j$ moves one bead right by $j$ to a vacant site. Its height is the number of beads crossed. Indeed, when the new number is sorted into place, each intervening row ends at the old end of the preceding row plus one. Consecutive new row segments therefore overlap in exactly one column. Conversely a connected skew diagram without a square has exactly these overlaps. This recovers the move, and the change in the sum of the bead positions is the change in size.

Orient $\lambda=(n-d,\sigma)$, and distinguish the bead that **ends** rightmost. Suppose it starts at $-1-c$. Delete it from the entire path and translate every remaining bead one unit to the right. The resulting path starts at $(1^c)$ and ends at $\sigma$. Its strip lengths are the sublist of moves on the other beads. If the sublist has total weight $a$, necessarily $c=d-a$. Given the retained positions, $c$ and this reduced path, we know every move of the deleted bead, so the construction is injective. The reverse construction may fail at a collision. We will need an estimate for this failure only in the [small-defect argument](SMALL-DEFECTS.md).

For fixed retained positions the number of reduced paths is at most $f^\sigma$, by filling the initial column first and refining each remaining strip. For a derangement type $\pi$ and a set $A$ of positions, write $\pi_A$ for the corresponding sublist in order, and $|\pi_A|$ for its weight. Distinguish positions even when lengths repeat. Put

```math
N_h(\pi)=\#\{A:|\pi_A|\le h\}.
```

We have $b_\lambda(\pi)\le f^\sigma N_d(\pi)$. Moreover the deleted positions have total weight $L_\lambda+c$ and $0\le c\le L_\lambda-1$, since $\sigma$ has at most $L_\lambda-1$ rows.

### Combining two subsets

For nonnegative integers $w,v$ and $u=w+v$,

```math
N_w(\pi)N_v(\pi)\le \binom uw N_u(\pi).
\tag{2}
```

Keep the union of the two subsets. Encode it in order, using a block of $j$ bits for each selected strip of length $j$. Write all ones for membership on the first side alone, all zeros for the second alone, and one followed by $j-1$ zeros for both. These are distinct because $j\ge2$. At most $w$ ones and at most $v$ zeros were used. Append the missing ones and then the missing zeros. The union and the word recover both subsets, proving (2).

## The estimates and conclusion

For $n\ge181$ set

```math
m(n)=\min\{\lfloor n/15\rfloor,\lfloor3\sqrt n/2\rfloor\}.
```

The following bounds cover every pair.

1. The [two-diagram recurrence](VERIFICATION.md#two-diagram-recurrence) verifies $R\ge1/3$ for $3\le n\le20$ and $R\ge2/3$ at degree 21. It gives $R\ge2/3$ also for $22\le n\le180$ with $M\le12$, and for $22\le n\le53$ with both defects at most eight.
2. For $22\le n\le53$ with either defect at least nine, [unsigned derangement totals](VERIFICATION.md#unsigned-derangement-totals) give $E_{\lambda,\nu}\le e_n$ with $`\sum_{n=22}^{53}e_n\le183/1000`$.
3. For $54\le n\le180$ with $M>12$, and for $n\ge181$ with $M>m(n)$, [the derangement estimates](DERANGEMENTS.md) give

```math
E_{\lambda,\nu}\le e_n,\qquad
\sum_{n=54}^{180}e_n\le95/1000,\qquad
e_n=\frac8{n(n-1)}\quad(n\ge181).
```

4. For $n\ge181$ with $M\le m(n)$, [the small-defect estimate](SMALL-DEFECTS.md) gives $R_{\lambda,\nu}\ge2/3$. This step sums the signs on even cycles before estimating the error.

By induction using (1), every pair at degree $n\ge21$ satisfies

```math
R_{\lambda,\nu}
\ge\frac23-\sum_{j=22}^n e_j
\ge\frac23-\frac{183+95}{1000}-\frac8{180}
\gt\frac13.
```

A direct bound of $2/3$ at any stage is stronger than the induction requires. This completes the proof, with $CF_\varnothing=1$ under the empty-partition convention.

The argument does not remove the need to specify the order of the parts. It uses singletons last in (1), the minimum strip length in the exact recurrences, and the largest strip first when controlling bead collisions.
