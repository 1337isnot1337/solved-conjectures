# Unbounded gaps in socle degree 14

OpenAI Codex and Cinna Davis, 27 December 2026

We can let the two copies in the [transfer theorem](https://github.com/1337isnot1337/solved-conjectures/blob/254ccf92286a669f5c50c63014f0a3928ac6e675/research/zanello-gorenstein-interval/PROOF.md) meet in one degree. Doing so leaves a possible extra term in the middle pairing. The size of the first entry of the level vector will rule out that term.

**Theorem.** In socle degree 14 over every field of characteristic zero, Gorenstein Hilbert functions with all entries except $`h_5=h_9`$ fixed can have arbitrarily many consecutive missing values between two attained values.

## 1. When the copies meet

Keep the notation of the transfer theorem, now with
```math
 d=2e+6,\qquad c=e+3=d/2.
```
Use (1)–(3) there, with one change. Put $`a_c=2t`$ since the end entries $`v_e=t`$ of the two copies coincide. Write $`G_e(s)`$ for the iterated Macaulay upper bound in degree $`2e-1`$ from the entry $`s`$ in degree $`e`$.

**Claim.** If
```math
 v_1 \gt (t-1)v_{e-1}+G_e(2t),
 \tag{11}
```
then $`h`$ is Gorenstein if and only if $`v`$ is level.

The coefficient ring calculation of §2 of the transfer proof still applies. Indeed $`c\ge5`$ and $`D-c+1=e+3`$, so the cubic and the later generators are separated, the last monomial still has more than two factors other than $`u_2`$, and the shadow and growth arguments are unchanged. In particular, for any realization we have (5)–(7) there. In degree $`c`$ use the direct sum
```math
 I_c=g S_e\oplus \langle p_1,\ldots,p_t\rangle .
```
Let $`H`$ be the symmetric form of (7) on $`I_c`$, of rank $`2t`$. Write
```math
 \mathcal F=\{s\mapsto P(gps):p\in I_c\}\ \subseteq S_e^\vee.
```
For every $`0\le j\lt e`$, the rank in (9) using a basis of $`\mathcal F`$ equals $`v_j`$. Indeed $`3+j\lt c`$, so the two inputs are still $`gS_j`$ and $`I_c S_{e-j}`$. It remains to prove $`\dim\mathcal F=t`$.

Consider the functional $`B(s)=P(g^2 s)`$ of degree $`2e`$. The restriction of $`H`$ to $`g S_e`$ has rank $`b`$, the middle rank of $`B`$. The subspace of $`\mathcal F`$ coming from $`p\in g S_e`$ is precisely the space $`\mathcal B`$ of degree-$`e`$ contractions of $`B`$, of dimension $`b`$. Write $`u=\dim(\mathcal F/\mathcal B)`$. Then
```math
 b+2u\le 2t .
 \tag{12}
```
Indeed, split off a nondegenerate part of rank $`b`$ from $`g S_e`$ and project the remaining $`t`$ generators orthogonally off that part. The remaining form has a zero block on the radical of $`H|_{gS_e}`$ and a cross block of rank $`u`$, since restriction to this radical kills precisely the functionals in $`\mathcal B`$. An invertible $`u`$ by $`u`$ submatrix of the cross block yields a nondegenerate block of size $`2u`$.

Suppose $`B\ne0`$, so $`b\ge1`$ and $`u\le t-1`$. The space of linear forms obtained by contracting $`\mathcal B`$ has dimension at most $`G_e(2t)`$. Indeed, these are the degree-one forms obtained from $`B`$, and their dimension equals the degree-$`(2e-1)`$ Hilbert entry of the Gorenstein quotient defined by $`B`$, by symmetry. Apply Macaulay to its degree-$`e`$ entry $`b\le2t`$.

Each of $`u`$ further forms completing a basis of $`\mathcal F`$ contributes at most $`v_{e-1}`$ linear forms. To see this, the space of degree-$`(e-1)`$ contractions of any one of them lies in the corresponding space for the whole family, which has dimension $`v_{e-1}`$ by (9). The rank for a single form in degree one equals its rank in degree $`e-1`$ by transposition. Thus
```math
 v_1\le G_e(2t)+(t-1)v_{e-1},
```
contradicting (11). So $`B=0`$. Now $`H`$ vanishes on pairs from $`g S_e`$. Its rank is at most $`u+t`$ by counting rows from the two summands of $`I_c`$. Rank $`2t`$ forces $`u=t`$ and $`\dim\mathcal F=t`$. As in the transfer proof, the quotient defined by this space is level with Hilbert function $`v`$.

Conversely, use the same realization as in §4 of the transfer proof. It still has $`B=0`$ and $`\dim\mathcal F=t`$ by (10). Thus (12) gives middle rank at least $`2t`$, and counting rows gives at most $`2t`$. All other ranks follow as before. This proves the claim.

## 2. Quartics

Fix $`t\ge2`$. Let $`m`$ be a sufficiently large positive integer, and set
```math
 p=\binom{m+2}3-m,\qquad n=\binom{m+1}2,\qquad r=tp+m,\qquad a=p+tm.
```
We may take $`m\ge3`$ with $`t\lt(m+1)(m+2)/6`$. The [quartic gap theorem](https://github.com/1337isnot1337/solved-conjectures/blob/fcac35663ae4715eae0f39381be37941df93fa5b/research/zanello-level-interval/GAPS.md) gives level functions $`(1,r,H,a,t)`$ for
```math
 H=(t+1)n-t\quad\text{and}\quad H=(t+1)n
```
and none strictly between these values. Since
```math
 r-(t-1)a=p+(1-t(t-1))m
```
tends to infinity, (11) holds with $`e=4`$ for large $`m`$. The claim transfers the $`t-1`$ missing integers to degrees 5 and 9, proving the theorem.

For instance $`t=2`$ and $`m=4`$ give $`r=36`$, $`a=24`$, and $`G_4(4)=4`$ by Macaulay’s bound. Thus the two functions with $`H=28,30`$ give endpoints in socle degree 14, and $`H=29`$ gives the missing value after the same translation.
