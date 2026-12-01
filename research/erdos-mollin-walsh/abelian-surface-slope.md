# Recovering an even center from its abelian logarithm

**Partial theorem for Erdős #364.** On $C_A:t^3-t=A s^6$ let $B_A$ be the rational abelian surface complementary to the two rational elliptic quotients. For every fixed positive sixth-power-free $A$:

- If $B_A(\mathbb Q)$ has rank at most one, there is at most one nonzero rational $t$ with $v_2(t)>0$ and $(t,s)\in C_A(\mathbb Q)$. This applies to every possible positive center divisible by four, regardless of the ranks of the two elliptic quotients.
- For $M_A:Y^2=X^3-A$ and the fixed fields $L,F(\alpha)$ of the [sextic cover](sextic-cover.md), the rank difference between $M_A(L)$ and $M_A(F(\alpha))$ is **exactly** four times the rank of $B_A(\mathbb Q)$. Two distinct such center coordinates force a rank difference of at least eight.
- In surface rank one a single nontorsion rational class supplies local exclusion tests at every prime $p\ge5$ of $A$. The precise depth required at such a prime is recorded below.

## The rational factor and the exact rank identity

Use the automorphisms $\iota:s\mapsto-s$ and $\tau:s\mapsto\zeta_3s$ on $C_A$ and the induced maps on its Jacobian $J$. Let $B_A$ be the image of

```math
e=(1-\iota)(2-\tau-\tau^2):J\longrightarrow J.
```

This endomorphism is rational since $\tau+\tau^2$ is Galois invariant. It multiplies the part with primitive sixth-root character by six and kills the two other elliptic factors. The differential basis on that image pulls back, up to a common rational scale, to $w_0=dt/s^5$ and $`w_1=t\,dt/s^5`$. The previous explicit maps $f,g=\sigma f$ to $M_A$ induce an isogeny $B_{A,L}\to M_A^2$. We use the base point $(0,0)$, sent to infinity by both maps.

In fact $`\mathop{\mathrm{End}}^0_{\mathbb Q}(B_A)=\mathbb Q`$. Write $K=\mathbb Q(\zeta_3)$, $h=\sqrt3/\alpha$ with $\alpha^2=2\sqrt3-3$, and $r^2=\alpha$. In the ordered basis $w_0,w_1$ the two elliptic differentials have row matrix, up to a common scalar,

```math
D=\begin{pmatrix}1&-h\\i&ih\end{pmatrix}.
```

Indeed the first pullback is $r(w_0-hw_1)/(3A)$ and $\sigma$ sends $r$ to $ir$ and $h$ to $-h$. An endomorphism defined over $\mathbb Q$ has some rational matrix $`U=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)`$ on this basis. The isogeny and the complex multiplication of $M_A$ force $DUD^{-1}$ to have entries in $K$. Its real diagonal entries differ up to sign by $ch+b/h$, which must therefore be rational. Since $h^2=3+2\sqrt3$ has rational norm $-3$, $h$ has degree four. Hence $b=c=0$. The off-diagonal entries now force $i(a-d)\in K$, which gives $a=d$. Faithfulness of the differential representation in characteristic zero proves the asserted endomorphism algebra; in particular $B_A$ is simple over $\mathbb Q$.

For clarity, take the Weil restriction $`W=\mathop{\mathrm{Res}}_{L/\mathbb Q}M_A`$ and let $W^-$ be the identity component of the kernel of the trace to $`\mathop{\mathrm{Res}}_{F(\alpha)/\mathbb Q}M_A`$. This has dimension eight since the fields have degrees sixteen and eight. Over $L$ the four maps from $B_A$ given by $f,[\zeta_3]f,g,[\zeta_3]g$ are independent over $\mathbb Q$ as homomorphisms modulo their usual integral scaling: $f,g$ are an isogeny basis and $1,\zeta_3$ are independent. Each map is negated by $\sigma^2$. By the defining adjunction for Weil restriction they give four independent rational homomorphisms $B_A\to W^-$, since the conjugate sum is zero. By complete reducibility of abelian varieties and $`\mathop{\mathrm{End}}^0_{\mathbb Q}B_A=\mathbb Q`$, the multiplicity of $B_A$ in $W^-$ is at least four. The dimensions match, so $W^-\sim_{\mathbb Q} B_A^4$. On rational points tensored with $\mathbb Q$, the trace is surjective because it acts as doubling on the smaller field. This proves the exact rank identity.

## Two abelian logarithms on a residue disk

For a rational point $R$ consider the class $e[R-(0,0)]\in B_A(\mathbb Q)$. The finite branch points $R_a=(a,0)$, $a=0,1,-1$, differ by torsion since the divisor of $(t-a)/(t-b)$ is $6(R_a-R_b)$. Abelian logarithms therefore give the same integrals based at any $R_a$. In particular the ratio of the integrals of $w_1,w_0$ at $R$ is the ratio of the two coordinates of the logarithm of its surface class in the corresponding differential basis. An isogeny or the common scalar from $e$ does not change this ratio with coordinates chosen as above.

Take either $p=2,a=0$, or $p\ge5$ and $`a\in\{0,1,-1\}`$. On the disk $t\equiv a\pmod p$ put $v=t^3-t$ and let $T_a(v)$ be the inverse power series with constant term $a$. Its coefficients are in $\mathbb Z_p$ since $d_a=3a^2-1$ is a unit. Choose $c^6=A$ in a finite extension and write $u=cs$, so $u^6=v$. If $D_j$ and $N_j$ are the coefficients of $T'_a(v)$ and $T_a(v)T'_a(v)$, respectively, the desired ratio is

```math
H_a(v)=
\frac{\sum_{j\ge0} N_j v^j/(6j+1)}
     {\sum_{j\ge0} D_j v^j/(6j+1)}.
```

Indeed $`w_0=6c^5 T'_a(u^6)\,du`$, and $w_1=T_a(u^6)w_0$. Termwise integration supplies the factor $1/(6j+1)$ and a common prefactor $6c^5u$. This computes the abelian logarithms on the full open disk used here. One direct verification uses $f,g$ after scaling to $A=1$: on the fixed curve $Y^2=X^3-1$ their abscissae are $(t\pm1/\alpha)/u^2$. Both numerators are units throughout the disk, by the norm calculation in the [sextic-cover proof](sextic-cover.md), including at two for $a=0$. Both maps send its center to infinity and the disk into the formal group. Pulling back the convergent formal logarithm and differentiating gives the displayed primitives, with zero constant at its center. This also treats two, where the fixed short equation has bad reduction. For the more general method of applying abelian logarithms on twists after a local field extension, see [Stoll, §§5–6](https://arxiv.org/abs/math/0603557).

## Isometry at two

At $p=2$ all denominators $6j+1$ are units. The denominator series of $H_0$ has unit constant term $D_0=-1$, and $H_0$ is an integral power series with zero constant and linear coefficient $-1/7$. Consequently for distinct $v,v'\in2\mathbb Z_2$,

```math
v_2(H_0(v)-H_0(v'))=v_2(v-v').
```

The linear term contributes an odd unit to the divided difference and every higher term contributes an even integer. The map $t\mapsto t^3-t$ is itself an isometry on $2\mathbb Z_2$ by the same argument. Thus the logarithm slope determines $t$ uniquely on this entire rational disk. For $t\ne0$ there the first logarithm is nonzero, since $6c^5u\ne0$ and the denominator series is a unit. If the surface rank is at most one all rational logarithms lie on one line. Two different such $t$ give different lines and hence two independent rational surface classes. This proves the uniqueness assertion.

## Depth test at odd primes

Suppose $p\ge5$ divides $A$, with $e_p=v_p(A)$. A powerful center would satisfy $v=t^3-t\in p^2\mathbb Z_p$, $v_p(v)\equiv e_p\pmod6$. For each branch $a$ the ratio series on that smaller disk satisfies

```math
v_p(H_a(v)-a)=v_p(v)-v_p(7).
```

In fact with $v=p^2x$ the normalized expression $7d_a(H_a(p^2x)-a)/p^2$ is $x+pG(x)$ for a convergent restricted power series $G$ over $\mathbb Z_p$. To see this, its denominator before division is $D_0$ modulo $p$ as a power series. The numerator of $H_a-a$ starts with $D_0^2 v/7$, $D_0=1/d_a$. For $j\ge2$ one has $v_p(6j+1)\le j-1$, checking $j=2$ directly and using $5^{j-1}>6j+1$ for $j\ge3$. After the substitution and normalization all higher coefficients are divisible by $p$ and tend to zero. The valuation assertion follows since $G(0)=0$. The same divided-difference argument shows injectivity on each such disk, and different branches have distinct slopes modulo $p$.

In surface rank one, compute the slope $\lambda_p$ of any nontorsion rational surface class in these coordinates. Its logarithm is nonzero because the local logarithm has torsion kernel. A vertical line excludes a powerful center. Otherwise at every $p\ge5$ dividing $A$ the slope must reduce to some $`a\in\{0,1,-1\}`$ and the finite integer $v_p(\lambda_p-a)+v_p(7)$ must be at least two and congruent to $e_p$ modulo six. Failure at any prime excludes the whole twist. The rank and local tests do not yet eliminate the surviving twists.
