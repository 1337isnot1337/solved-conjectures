# A fourth-order certificate by hand

Write $`P(t)=\mathop{\mathrm{per}}((1-t)J+tA)/d_4`$, with $A$ doubly stochastic of order four, $J_{ij}=1/4$ and $d_4=4!/4^4$. Then throughout the half-interval,

```math
 P''(t)\ge\frac7{108}\|A-J\|_F^2 .
 \tag{1}
```

It suffices to work at the midpoint since replacing $A$ by $J+2t(A-J)$ scales both sides by $(2t)^2$ for positive $t$. Use continuity at zero. This also gives the fourth-order stability bound $`P(1)\ge1+(79/324)\|A-J\|_F^2`$, because $`P''(1/2)=3(P(1)-1)-2\|A-J\|_F^2/3`$ by the quartic expansion below.

## Invariants

Let $X=4(A-J)$, $b_{ij}=1+x_{ij}=4a_{ij}$. Define

```math
 T=\sum x_{ij}^2,\quad H=\sum x_{ij}^3,\quad Q=\sum x_{ij}^4,
 \quad V=\mathop{\mathrm{tr}}((XX^T)^2),\quad
 W=\tfrac12\left(\sum_i(\sum_j x_{ij}^2)^2+\sum_j(\sum_i x_{ij}^2)^2\right).
```

For $\sigma_k$ the sum of all subpermanents of $X$ of order $k$, we have $P(t)=\sum_{k=0}^4 t^k\sigma_k/(4)_k$, with falling factorials. The zero margins give $\sigma_1=0$, $\sigma_2=T/2$, $\sigma_3=2H/3$ and

```math
 24\sigma_4=3T^2+6V-36W+36Q .
```

Indeed impose distinct rows and columns by partition inclusion-exclusion on the four labeled edges. On either side only two pairs or a single block of four survive, with weights $1,-6$ respectively. The two pairings agree in three cases and differ in six. The same argument with two and three edges gives the lower coefficients. Therefore

```math
 192 P''(1/2)=16(T+H)+3(T^2+2V-12W+12Q).
 \tag{2}
```

## Four nonnegative terms

First $F=4(T+H)-W\ge0$. Each row sum of $b_{ij}x_{ij}$ is the row sum of $x_{ij}^2$. Its square is at most four times the corresponding sum of $b_{ij}x_{ij}^2$ by Cauchy–Schwarz. Average the row and column versions.

Next,

```math
 G=8(T+H)-T^2+2W
   =\frac12\sum_{i\ne k,\ j\ne l}b_{ij}b_{kl}(x_{ij}-x_{kl})^2\ge0.
```

For the equality, the sum of $b_{kl}$ away from row $i$ and column $j$ is $8+b_{ij}$, and the product term is computed by excluding the same row and column from the square of $\sum b_{ij}x_{ij}=T$.

For any matrix $Y$, let $\mathcal C(Y)$ subtract row and column averages and add back the grand average. Write $Y^{\circ2}$ for entrywise squaring. With $`Z=Q-W/2+T^2/16=\|\mathcal C(X^{\circ2})\|_F^2`$, centering gives

```math
 T+H+9 Z=\left\|3\mathcal C(X^{\circ2})+X/6\right\|_F^2+\frac{35}{36}T.
 \tag{3}
```

Finally put

```math
 U=\frac12\begin{pmatrix}
 1&1&1\\1&-1&-1\\-1&1&-1\\-1&-1&1
 \end{pmatrix},\quad C=U^TXU .
```

We claim

```math
 L=30V+19T^2-168W+144Q=36\|\mathcal C(C^{\circ2})\|_F^2 .
 \tag{4}
```

For symmetric $3\times3$ matrices $D$, summing the four squared quadratic forms of the rows of $U$ gives

```math
 \sum_i (UDU^T)_{ii}^2
 =\tfrac14\left((\mathop{\mathrm{tr}}D)^2+2\mathop{\mathrm{tr}}(D^2)-2\sum_a D_{aa}^2\right).
```

This follows by orthogonality of the three sign columns. The columns of $U$ are an orthonormal basis for the centered vectors and $X=UCU^T$. Apply the identity to $CC^T$ and $C^TC$ to obtain $W_C=T^2/2+V-2W$, using the same definitions with subscript $C$. For $D=zz^T$ the identity is $`\sum_i (Uz)_i^4=(3\|z\|^4-2\sum_a z_a^4)/4`$. Apply it first to the columns of $CU^T$, then to the rows of $C$. This gives

```math
 Q_C=\tfrac32\sum_a (CC^T)_{aa}^2 - 3\sum_j (X^TX)_{jj}^2+4Q
     =\tfrac34 T^2+\tfrac32 V-6W+4Q .
```

Substitute in $Q_C-2W_C/3+T^2/9$ to prove (4).

## Assembly

An exact identity from (2) is

```math
 3840P''(1/2)=26 F+25 G+4 L+16(T+H+9 Z).
```

The last term is at least $16\cdot35T/36$ by (3). Since $`T=16\|A-J\|_F^2`$, this proves (1). The [integer polynomial check](check_four.py) verifies the identities in the nine free entries.
