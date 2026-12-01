# Predicting the colour of a product

Let $p$ be prime and let $G=\mathbb F_p^\times$. Suppose $c$ partitions $G$ into $k$ sum-free classes. The [prime-field reduction](multiplicative-shifts.md) identifies an exponential bound for these colourings with the growth question in Erdős problem 483.

**Theorem.** Fix $0<\epsilon<1/12$. For every sum-free $A\subseteq G$ and nonempty $X,B\subseteq G$,

```math
\mathbb P_{x\in X,\ b\in B}(bx\in A)>1/3+\epsilon
\quad\Longrightarrow\quad
 |B| < C_\epsilon (p/|X|)^5 .
```

The inputs are independently uniform. Interchanging them shows that every such rectangle $X\times B$ has size at most $C'_\epsilon p^{5/3}$. The threshold $1/3$ is sharp in the limit. Take $X=B=G$ and the sum-free middle third $p/3<a<2p/3$. Its share of all products tends to $1/3$.

**Consequence for #483.** Even if the prediction rule is chosen separately for each multiplier $b$, there are at most $O_\epsilon(k^6)$ multipliers for which the colour of $x$ predicts the colour of $bx$ with probability greater than $1/3+\epsilon$. The rule may map several input colours to the same output. More generally the input can be any encoding with $m$ states, in which case the bound is $O_\epsilon(m^6)$, independently of the number of output colours.

## Smoothing a product distribution

Write $\alpha=|X|/p$ and let $\mu$ be the probability density of $bx$ relative to the uniform measure on the whole field. Thus $\mu(y)=\alpha^{-1}\mathbb E_{b\in B}1_X(y/b)$, with mean one and $\mu\le1/\alpha$. All additive Fourier transforms and convolutions use normalized counting measure. At each nonzero frequency $r$, the frequencies $br$ are distinct. Cauchy–Schwarz and Parseval give

```math
 |\widehat\mu(r)|\le (\alpha |B|)^{-1/2}=\delta.
```

Set $f=\mu 1_A$. Then $\mathbb Ef\le1$, $\sum_r|\widehat f(r)|^2\le1/\alpha$, and the weighted Schur count $T(f)=\mathbb E_{x,y}f(x)f(y)f(x+y)$ vanishes. We prove that $T(f)=0$ implies $\mathbb Ef\le1/3+\epsilon$ whenever $|B|\ge C_\epsilon\alpha^{-5}$. This uses the large-spectrum smoothing method in Fourier transference. [Prendiville, *Four variants of the Fourier-analytic transference principle*](https://arxiv.org/abs/1509.09200)

For $`S=\{r:|\widehat f(r)|\ge t\}`$, choose unit phases in a trigonometric sum $V$ on $S$ so that $t|S|\le\mathbb E f|V|$. Since $f\le\mu$, Cauchy–Schwarz and expansion of the square give

```math
 t^2 |S|^2\le \mathbb E \mu |V|^2\le |S|+\delta |S|^2 .
```

Consequently $|S|\le2/t^2$ for $t\ge u=\sqrt{2\delta}$. For $u\le\eta\le1$, this and Parseval give

```math
 \sum_{|\widehat f(r)|\le\eta}|\widehat f(r)|^3
 \le u/\alpha+8\eta.
```

Indeed the terms of size at most $u$ cost at most $u/\alpha$. For the others the contribution at the lower endpoint is at most $u^3(2/u^2)$, and the layer integral is at most $`\int_u^\eta 3t^2(2/t^2)\,dt`$. Taking $\eta=1$ also bounds the full cubic sum.

Let $S$ now denote the frequencies of modulus at least $\eta$ in the transform of $f$. For $0<s<1$, let $D$ consist of all $x$ such that $|1-e^{2\pi i rx/p}|\le s$ for all $r\in S$. Its density $\gamma$ is at least $L^{-|S|}$ for $L=\lceil 2\pi/s\rceil$. To see this, divide each phase circle into $L$ equal arcs. At least $p^2/L^{|S|}$ ordered pairs of points occupy the same box by Cauchy–Schwarz. Their differences belong to $D$ and each difference occurs in at most $p$ pairs.

Put $\sigma=1_D/\gamma$, $`K=\sigma*\sigma(-\cdot)`$ and $`h=f*K`$. Then $\widehat K=|\widehat\sigma|^2\in[0,1]$, and $\widehat K\ge(1-s)^2$ on $S$. Positivity and Fourier inversion give

```math
 0\le h\le\mu*K\le1+\delta/\gamma,\qquad \mathbb Eh=\mathbb Ef .
```

Here $\sum_r|\widehat\sigma(r)|^2=1/\gamma$. In the Fourier formula for $T(f)$ each cubic term is multiplied by $\widehat K(r)^3$ upon smoothing. Bounding the two parts of the spectrum separately gives

```math
 |T(h)-T(f)|\le u/\alpha+8\eta+6s(u/\alpha+8).
```

## The dense estimate and choice of constants

Suppose $\mathbb Eh>1/3+\epsilon$ and $h\le1+\epsilon/8$. The set $`Y=\{x:h(x)\ge\epsilon/8\}`$ has density at least $1/3+\epsilon/2$, by bounding $h$ on $Y$ and its complement. Let $t=\lfloor\epsilon p/4\rfloor$ and take $p\ge8/\epsilon$. Write $r_Y(z)$ for the number of ordered representations of $z$ as the sum of two elements of $Y$. Pollard's inequality, followed by subtracting at most $t$ for each $z\notin Y$, yields

```math
 \sum_{z\in Y}r_Y(z)
 \ge t\big(\min(p,2|Y|-t)-p+|Y|\big)
 \ge \epsilon^2 p^2/32 .
```

Indeed the expression in parentheses is the smaller of $|Y|$ and $3|Y|-t-p$, both at least $\epsilon p/4$. Thus $T(h)\ge d_\epsilon=(\epsilon/8)^3\epsilon^2/32$. [Pollard, *A Generalisation of the Theorem of Cauchy and Davenport*](https://doi.org/10.1112/jlms/s2-8.3.460)

Choose $\eta,s$ small enough that $8\eta+54s<d_\epsilon/2$. With these fixed, $\gamma\ge L^{-2/\eta^2}$ whenever $u\le\eta$. Under the hypothesis $|B|\ge C_\epsilon\alpha^{-5}$, we have $\delta\le C_\epsilon^{-1/2}\alpha^2$ and $u/\alpha\le\sqrt{2}C_\epsilon^{-1/4}$. Increase $C_\epsilon$ until $u\le\eta$, $u/\alpha<\min(1,d_\epsilon/2)$, $\delta/\gamma\le\epsilon/8$, and $p\ge8/\epsilon$ follows from $p>|B|$. The dense lower bound now contradicts $T(f)=0$. This proves the theorem. Applying it in both orders and multiplying gives the rectangle bound.

## Prediction and the remaining step

Fix an encoding $e:G\to[m]$. For an input cell $X$ of density $w=|X|/(p-1)$, at most $3/w$ target colours can occur on more than one third of a dilate $bX$, since each such class has more than $|X|/3$ elements. For each of those colours the theorem bounds the number of exceptional multipliers by $O_\epsilon(w^{-5})$, using threshold $1/3+\epsilon/3$. Thus at most $O_\epsilon(w^{-6})$ multipliers have any prediction on this cell exceeding that threshold.

Discard input cells with $w<\epsilon/(3m)$, of total mass at most $\epsilon/3$. For each multiplier with overall success exceeding $1/3+\epsilon$, the remaining exceptional cells have mass greater than $\epsilon/3$. Sum their masses over multipliers. Each retained cell is exceptional for at most $O_\epsilon(m^6)$ multipliers, and the cell masses sum to at most one. This proves the encoding bound.

There is also a two-party formulation. A binary protocol with a publicly reported output at each leaf partitions $G\times G$ into rectangles, one per leaf. If its success on uniform inputs exceeds $1/3+2\epsilon$, leaves of success greater than $1/3+\epsilon$ cover at least an $\epsilon$ fraction of the input pairs. Each has size $O_\epsilon(p^{5/3})$. There must be $\Omega_\epsilon(p^{1/3})$ leaves, requiring worst-case depth at least $(\log_2 p)/3-O_\epsilon(1)$. Fixing the random coins extends the argument to protocols with bounded worst-case depth and the same average success.

In particular, an $O(k)$-bit public-output protocol with fixed advantage above one third for a Schur-free colouring at each admissible prime would imply the exponential upper bound in #483. The argument provides the communication lower bound. Constructing a protocol from the additive constraint, or exhibiting a family with $k=o(\log p)$, remains open.
