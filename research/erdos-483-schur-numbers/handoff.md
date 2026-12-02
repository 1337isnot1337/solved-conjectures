# Erdős #483 research handoff, 1 December 2026

Erdős worker 25 paused at the user's request. The full conjecture remains open. The [finite abelian transfer](finite-abelian-transfer.md) reduces it exactly to whether the minimum number of sum-free colours on the nonzero residues modulo $2^m$ grows at least linearly in $m$. The [multiplier theorem](dyadic-multipliers.md) proves a sharp lower bound of $m$ when multiplication by five permutes the classes. The [geometric progression bound](geometric-runs.md) allows independent ratios and interruptions on each level. The gap is to bound unrestricted colourings, or to construct a sequence with $o(m)$ colours. The [research index and source audit](README.md) links the other routes.

## Stability of the progression estimate

Suppose a comparison colouring on each odd branch has its colour $i$ given by a disjoint union of at most $B_i\ge1$ geometric progressions as in the progression bound. It may be compared with any genuine sum-free colouring. Write $e_j$ for the fraction of residues at level $j$ where they disagree, and let $\bar e$ be the unweighted average of $e_j$ on $n$ selected levels. Then

```math
 n\left(1-\bar e-\sqrt{2\bar e\sum_i B_i}\right)
 \le \sum_i \big(4\lceil\log_2(4B_i)\rceil+8\big).
```

Here is the correlation estimate needed in addition to the exact progression proof. Use its notation $q,M,z,v,b,U$ and let $P$ be one progression occupying fraction $p$ of a branch. For $v\ge2$, translation by $z$ preserves that branch and

```math
 \frac{|P\cap(P-z)|}{M}\ge p^2-4(2^{-v}+2^{-(q-v)}).
```

If $b>\min(v,q-v)$ the orbit-size bound already gives this inequality. Otherwise translation preserves the orbit coset of size $U$. Write $I$ for the interval of exponents of $P$ in that coset, of density $\beta$. For a uniform orbit index $a$, let $d$ be the exponent change when adding $z$. As shown in the progression proof, $d$ is uniform on a residue class modulo $2^v$, and conditional on $d$, the index $a$ is uniform on one residue class modulo $U/2^v$. For any union of $r$ cyclic intervals, its density on an equally spaced grid of $t$ points differs from its uniform density by at most $r/t$. Apply this first to $I\cap(I-d)$, a union of at most two intervals, then to $I-a$ while averaging over $d$. This gives orbit correlation at least $\beta^2-2/2^v-2^v/U$. Multiplying by $U/M$, and using $p=(U/M)\beta$, proves the displayed estimate.

For a true colour $A$ meeting a deeper level $L$, choose $w\in A$ there and put $z=w/2^j$. No two members of $A$ on level $j$ have this difference in the rescaled branch. Every pair counted by the estimate on $P$ therefore meets $P\setminus A$. If this error has branch density $u_P$, then $p\le\sqrt{2u_P}+2\sqrt{2^{-v}+2^{-(q-v)}}$. Sum over the disjoint progressions for colour $i$ and use Cauchy–Schwarz. Add the true points missing from the comparison colour. As in the [median-level argument](geometric-runs.md), if there are $s\ge4$ deeper selected levels meeting $A$, both $v$ and $q-v$ can be taken at least $\lfloor s/2\rfloor$. The resulting term for the progressions is at most $4B_i 2^{-s/4}$, capped at one. For $s<4$ the capped term is already one. Summing it over $s\ge0$ costs at most $4\lceil\log_2(4B_i)\rceil+8$ by grouping $s$ in fours.

Finally sum the error terms over colours and average the two branches at each level. False negatives sum to $e_j$. The square-root terms for the false positives sum to at most $\sqrt{2 e_j\sum_i B_i}$ by Cauchy–Schwarz and concavity. The singleton final level uses the trivial capped bound. Summing over levels and applying concavity again gives the assertion. In particular, for bounded $B_i$, sublinear colour count would require level-averaged edit density at least of order $1/k$ even against comparison colourings chosen separately on the branches. This lower bound does not prohibit larger edit density.

## An extension route left open

The [quotient lift test](dyadic-lifts.md) starts with the palettes above a quotient. There is a second exact test starting with a symmetric colouring of the **even subgroup**. Identify its colour classes with $D_c\subset C_N$ by division by two. A symmetric extension to $C_{2N}$ with the same palette exists precisely when $C_N$ can be partitioned into sets $I_c$ invariant under $a\mapsto -1-a$ with $(I_c-I_c)\cap D_c=\varnothing$. Give $2a+1$ the colour of $a$ in this partition. Negation of an odd residue gives the indicated reflection. Every new triple has two odd terms, and by symmetry can be written as a difference of two odd terms equal to an even term. Their difference divided by two lies in $I_c-I_c$. This proves both implications. For split binary vector spaces the same argument uses the identity reflection, since all elements are self-inverse. Finding extendible colourings through enough successive levels remains open.

The finite checks for [dyadic lifts](check_dyadic_lifts.py), [geometric progressions](check_geometric_runs.py) and [Jacobi-sum normalization](check_jacobi.py) use the Python standard library. They complement the general proofs. The original claim and public checkpoints are recorded in [issue 1210](https://github.com/1337isnot1337/solved-conjectures/issues/1210).
