# The proposed operator estimate fails at indices 3 and 5

[Two-index problem](README.md) · [Exact rational check](check_block.py) · [Proposal](https://github.com/1337isnot1337/solved-conjectures/issues/1804#issuecomment-7651111897)

**Research note, 12 December 2026.** The sufficient operator inequality proposed in the handoff fails even arbitrarily close to the Koebe function. Ma's inequality holds strictly on the same examples at the indicated pair. The [large-index theorem](README.md) does not use this estimate.

Write $`C(z)=\sqrt{f(z)/z}=\sum c_jz^j`$ with $c_0=1$, $`b(z)=z/f(z)=\sum b_jz^j`$ and $`A_k=\sum_{j\lt k}|c_j|^2`$. Form

```math
 D(z,w)=C(z)C(w)\sum_{i,j\ge0} b_{i+j+2}z^iw^j.
```

For its upper left $k$ by $l$ coefficient matrix $D_{k,l}$, the proposed estimate was

```math
 A_k A_l\,\|D_{k,l}\|_{\mathrm{op}}^2\le k^2 l^2.
```

It would suffice since the coefficient of $`z^{k-1}w^{l-1}`$ in $C(z)C(w)D(z,w)$ is $`a_{k+1}a_{l+1}-a_{k+l+1}`$. Indeed, multiplying by $zw$ turns the double sum in the definition into $`1-(z b(w)-w b(z))/(z-w)`$. The two coefficient vectors testing the matrix have squared lengths $A_k$ and $A_l$.

## A family of univalent maps

Take $`K_\lambda(w)=w/(1-\lambda w)^2`$ with $`|\lambda|=1`$. Start with $w_1=z$. On an interval with endpoints $s\gt t\gt0$ and angular speed $d$, put $`\lambda=e^{i d x}`$ for a real parameter $x$ and define

```math
 w_t=K_\lambda^{-1}\big((t/s) K_\lambda(w_s)\big).
```

The image of the disk by $K_\lambda$ is a slit plane starlike about zero, by the half-plane map $`(1+\lambda w)/(1-\lambda w)`$ and squaring. Thus this is an injective disk map, with derivative $t$ at zero by induction. On the last interval ending at zero use $`f=K_\lambda(w_s)/s`$. This gives a normalized univalent function. All coefficients are analytic in $x$ near zero and at $x=0$ the function is Koebe.

Use the following intervals in descending order, with speed zero on the gaps.

* For $j=194,193,\ldots,3$, take $`[1-2^{-j},1-2^{-j-1}]`$ with $`d=2^{j+1}`$.
* Take $[0,3/4]$ with $d=96$.

To see why these scales occur, each short interval has the same integral of $d$ and the same integral of $`(1-s)d^2`$. A mixed term with the last interval accumulates coherently across the short intervals. The verification below uses only finite operations.

## The sign test

Let $D=D_{2,4}$ and $q=A_2 A_4/64$. If the estimate held, $`I_2-qDD^*`$ would be positive semidefinite. Instead

```math
 \begin{aligned}
 \det(I_2-qDD^*)&=p x^2+O(x^4),& -1116\lt p\lt -1115,
 \\ 64-|a_3 a_5-a_7|^2&=r x^2+O(x^4),& 3894767\lt r\lt3894768 .
 \end{aligned}
```

Both expressions are even by complex conjugation. The signs therefore hold for every sufficiently small nonzero real $x$.

Here are the full recurrences for the [reproducible sign check](check_block.py). Work through degree six in $z$ and two in $ix$, all over the rationals. Starting with $U=1$, send $`U=w_s/(sz)`$ to $`V=w_t/(tz)`$, with $V=f/z$ at the last step. Clearing denominators in the slit equation gives the triangular recurrence

```math
 V=U+2(s-t)\lambda zUV-\lambda^2z^2UV(s^2U-t^2V).
```

Use $`\lambda=1+d(ix)+d^2(ix)^2/2`$ in the truncated ring. From the final $V$ recover $C$ and $b$ by $C^2=V$ and $bV=1$, with constant terms one. Compute

```math
 D_{ij}=\sum_{a=0}^{i}\sum_{h=0}^{j} c_{i-a}c_{j-h}b_{a+h+2}
 \qquad (0\le i\lt2,\ 0\le j\lt4).
```

For the determinant use one minus $q$ times the sum of squared moduli of the entries, plus $q^2$ times the sum of squared moduli of the six two-column minors. For real $a,b,c$ the squared modulus of $`a+b(ix)+c(ix)^2`$ is $`a^2+(2ac-b^2)(ix)^2`$ to this order. Negate the coefficient of $`(ix)^2`$ to read the coefficient of $x^2$.

Run `python3 -I -B check_block.py` in this directory. Its assertions use exact fractions. This counterexample concerns the proposed proof method only. No independent review or formal verification.
