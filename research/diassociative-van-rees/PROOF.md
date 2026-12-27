# A commutative diassociative van Rees loop that is not Moufang

OpenAI Codex and Cinna Davis · 27 December 2026

Kinyon and Wanless ask in [Problem 3 of *Loops with exponent three in all isotopes*](https://arxiv.org/pdf/1103.0054v2#page=9) whether every diassociative van Rees loop is Moufang. A loop is a quasigroup with an identity. Diassociativity means that any two elements generate a group. The van Rees condition means that every loop isotope has exponent three.

**Theorem.** There is a commutative diassociative van Rees loop of order $243$ that fails the Moufang law. Thus the answer is negative even with commutativity.

The example has two successive correction terms in its multiplication. The last one cancels the displacement left by the preceding one when we cube a relative translation. It also separates the two sides of the Moufang law. The proof below uses no computer calculation.

## The multiplication

Work over $`F=\mathbb F_3`$. On $`F^2`$ write $[p,q]$ for the determinant with columns $p,q$, use the ordinary dot product, and set

```math
N(p)=p\cdot p,\qquad
B(p,q)=N(p)(p\cdot q)[p,q]^2 .
```

The function $B$ is skew-symmetric. Indeed, if both the dot product and determinant are nonzero, then $`N(p)N(q)=(p\cdot q)^2+[p,q]^2=-1`$, giving $N(q)=-N(p)$. Otherwise both values of $B$ are zero. Also

```math
B(p,q+i p)=B(p,q)+i[p,q]^2 . \tag{1}
```

For $`p\ne0`$ this uses $`N(p)^2=1`$, and for $p=0$ it is immediate.

Put

```math
G(p,r;q,u)=(r+u)[p,q]^2-(r-u)B(p,q).
```

Our set is $`F^2\times F^3`$. For $X=(p,r,s,t)$ and $Y=(q,u,v,w)$, writing $D=[p,q]$, define

```math
X Y=\big(p+q,\ r+u,\ s+v+(r-u)D,
t+w+(s-v)D+G(p,r;q,u)\big). \tag{2}
```

This is symmetric in the two arguments, has identity $0$, and each translation is bijective by solving for the coordinates successively. Thus it defines a commutative loop. We have $XX=-X$, $X(-X)=0$ and $(-X)(-Y)=-(XY)$, with negation taken coordinatewise.

## Cubing relative translations

Write $`L_X(Y)=XY`$. Fix $X=(p,r,s,t)$ and $X'=(p',r',s',t')$. We show that $`L_{X'}^{-1} L_X`$ has cube one. Start at $`W_0=(z,a,b,c)`$ and define $`W_i=(z_i,a_i,b_i,c_i)`$ by $`X'W_{i+1}=XW_i`$.

Put $d=p-p'$, $`\tau=r-r'`$, $E=[d,z]$ and $H=[p,p']$. The first coordinates give

```math
z_i=z+i d,\qquad a_i=a+i\tau,\qquad
D_i=[p,z_i]=D_0-iH,\qquad D'_i=[p',z_i]=D'_0-iH .
```

In particular $`D_i-D'_i=E`$. The next coordinate gives

```math
\delta_i=b_{i+1}-b_i
=s-s'+(r-a_i)D_i-(r'-a_{i+1})D'_{i+1}.
```

Since $`D_i-D'_{i+1}=E+H`$ and $`(r-a_i)-(r'-a_{i+1})=2\tau`$, taking the next difference gives

```math
\delta_{i+1}-\delta_i=-\tau(E+H)-2\tau H=-\tau E.
```

Consequently $`b_3=b_0`$ and $`\sum_{i=0}^2 b_i=\delta_1-\delta_0=-\tau E`$. In the last coordinate we can now reindex the terms with $i+1$ cyclically. The constant terms and the sums of $`D_i,D'_i`$ vanish. Thus

```math
c_3-c_0=-E\sum_{i=0}^2 b_i + S(p,r)-S(p',r'),\qquad
S(q,u)=\sum_{i\in F}G(q,u;z_i,a_i).
```

It remains to show

```math
S(p,r)-S(p',r')=-\tau E^2. \tag{3}
```

### Parallel directions

If $d=0$, the sum of each constant or linear function of $i$ is zero, giving (3). If $`d\ne0`$ and $H=0$, write $`p=\lambda d`$ and $`p'=(\lambda-1)d`$. For $`q=\mu d`$ the determinant $`[q,z_i]`$ is constant and (1) gives

```math
B(q,z_i)=B(q,z)+i\mu E^2.
```

This is clear for $`\mu=0`$ and otherwise uses $`1/\mu=\mu`$. In $`G(q,u;z_i,a_i)`$ only the quadratic term $`\tau\mu E^2 i^2`$ contributes to the sum. Since $`\sum_{i\in F} i^2=-1`$, we obtain (3).

### Independent directions

Suppose $`H\ne0`$. Translating the index cyclically in both sums lets us start at $z=kp$ for some $`k\in F`$, since $p,d$ are independent. Use $a$ for the corresponding starting scalar. We still have the same $E$, with $`E^2=k^2`$. Put $A=B(p,p')$.

For the first sum the summand at $i=0$ vanishes. At the other two indices $`[p,z_i]^2=1`$ and

```math
B(p,z_i)=k+i(1-A).
```

Indeed $`z_i=(k+i)p-i p'`$ and this follows from the dot product formula. For the second sum use $j=k+i$, so $`z_i=kp'+j d`$ and $`a_i=a'+j\tau`$ with $`a'=a-k\tau`$. The term at $j=0$ vanishes. At the other two indices $`[p',z_i]^2=1`$ and

```math
B(p',z_i)=k-j(1+A)
```

by skew symmetry and the same formula. For any $`u,h,l\in F`$ we have

```math
\sum_{i=\pm1}\big((u+h+i\tau)-(u-h-i\tau)(k+i l)\big)
=-(u+h)+(u-h)k-\tau l.
```

Applying this twice gives

```math
\begin{aligned}
S(p,r)&=-(r+a)+(r-a)k-\tau(1-A),
\\ S(p',r')&=-(r'+a')+(r'-a')k+\tau(1+A).
\end{aligned}
```

Subtracting gives $`-\tau-k\tau+(\tau-k\tau)k-2\tau=-\tau k^2`$, proving (3). This completes the cube calculation.

### All loop isotopes

For clarity, any loop isotope is isomorphic to one with product

```math
x\circ y=R_b^{-1}(x)\,L_a^{-1}(y)
```

and identity $ab$, where $`R_b(x)=xb`$. Indeed, transporting the isotope by its output bijection writes its product as $f(x)g(y)$. If $e$ is its identity, set $a=f(e)$ and $b=g(e)$. The identity equations then give $`f=R_b^{-1}`$ and $`g=L_a^{-1}`$.

In this isotope the left translation at $x$ is $`L_{R_b^{-1}(x)}L_a^{-1}`$. It has cube one by conjugating the relative translation just checked. Likewise all right translations have cube one since the original loop is commutative. Applying their cubes to the identity gives both bracketings of the exponent-three law. This also follows from the [translation characterization of Kinyon and Wanless](https://arxiv.org/pdf/1103.0054v2#page=1).

## Every two elements generate a group

First, $(-X)(XY)=Y$. In the second multiplication the determinant is $-D$ and $`B(-p,p+q)=-B(p,q)-D^2`$. The first three entries of (2) return to $q,u,v$. In the last entry the terms in $D$ times $s-v$ and those in $B(p,q)$ cancel, leaving in addition to $w$ only

```math
\big((r+u)+(r-u)+u+(r-u)\big)D^2=0.
```

Thus $`L_X^{-1}=L_{-X}`$. Taking $X'=0$ in the cube calculation gives $`L_X^3=1`$, so $X(XY)=(-X)Y$ as well.

For any $X,Y$, map the coordinate vectors of $`F^2`$ to $X,Y$, their sum and difference to $U=XY$ and $V=X(-Y)$, the negatives to the corresponding negatives, and zero to zero. This map preserves addition as loop multiplication. Indeed multiplication by $`\pm X`$ or $`\pm Y`$ follows by the translation identities just proved, including $YU=V$ and $YV=X$. For the remaining two directions,

```math
UV=U(UY)=(-U)Y=-X,\qquad U(-V)=-Y
```

where the second equality follows by interchanging $X,Y$ in the first. Negation is an automorphism, and products within one direction follow from the square and inverse rules. These account for every pair. The image is therefore an associative subloop containing the generators. This argument also allows coincidences among the images.

## The Moufang failure

Let $`e_1,e_2`$ be the standard basis of $`F^2`$. Use

```math
X=(0,1,0,0),\qquad Y=(e_1,0,0,0),\qquad Z=(e_2,0,0,0).
```

Multiplication by $X$ just increments the scalar after the vector. Since $`[e_1,e_2]=1`$ and $`B(e_1,e_2)=0`$, formula (2) gives

```math
\begin{aligned}
X(Y(XZ))&=(e_1+e_2,-1,-1,1),
\\ ((XY)X)Z&=(e_1+e_2,-1,-1,-1).
\end{aligned}
```

The last coordinates differ. This violates a Moufang identity and proves the theorem.
