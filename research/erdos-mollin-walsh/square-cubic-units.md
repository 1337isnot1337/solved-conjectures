# Which adjacent pairs have a square cubic unit?

**Partial theorem for Erdős #364.** For a positive integer $m$, put $K_m=\mathbb Q(\sqrt[3]{m/(m+1)})$ and $\eta_m=(\sqrt[3]{m+1}-\sqrt[3]m)^3$. There is no $n\ge2$ for which both $\eta_{n-1}$ and $\eta_n$ are squares in their respective unit groups. In fact the set $E$ of positive $m$ with square $\eta_m$ has counting function

```math
\#\{m\le X:m\in E\}=\frac{2\log X}{3\log(2+\sqrt3)}+O(1).
```

Successive elements $m<m'$ of $E$ satisfy $m'-m\gg\sqrt m$. The parametrization below determines the entire exceptional set.

## Recovering the square root from its trace

The real cubic unit $\eta_m$ has polynomial $(Z-1)^3+27m(m+1)Z$. This has one real root in $(0,1)$ and is irreducible by the rational root test. If $\eta_m=u^2$ in $K_m$, choose $u$ positive. Then $u$ is an integral unit with norm one. Write $`s=\mathop{\mathrm{Tr}}(u)`$ and $`q=\mathop{\mathrm{Tr}}(u^{-1})`$. Comparing traces of $u^2$ and $u^{-2}$ gives

```math
s^2-2q=3,\qquad q^2-2s=3+27m(m+1).
```

Thus $s$ is odd and elimination yields

```math
27(2m+1)^2=(s-2)^2\big((s+2)^2+2\big).
```

The positive rational $t=3(2m+1)/|s-2|$ satisfies $3t^2=(s+2)^2+2$. Its denominator in lowest terms has square dividing three, so $t$ is an integer. Conversely, suppose $s$ is odd and these equations have a positive integral $m$. Take $q=(s^2-3)/2$. A positive real root $u$ of $Z^3-sZ^2+qZ-1$ exists by the signs at zero and positive infinity. Squaring its three roots gives the monic cubic with coefficients $1,-3,3+27m(m+1),-1$. Hence $u^2=\eta_m$ by uniqueness of the real root. Since $\mathbb Q(u)$ contains the cubic $\mathbb Q(\eta_m)=K_m$ and has degree at most three, $u$ belongs to $K_m$. The constant term makes $u$ a unit.

## All parameters and their gaps

Set $(h_0,t_0)=(1,1)$ and

```math
h_{k+1}=2h_k+3t_k,\qquad t_{k+1}=h_k+2t_k.
```

These are all positive solutions of $h^2-3t^2=-2$. Reduction sends a solution with $t>1$ to $(2h-3t,2t-h)$, again positive and with smaller $t$. Indeed $t\ge3$ since $t=2$ gives no integral $h$, and then $3/2<h/t<2$ and $h>t$. All listed solutions have odd coordinates. The trace equations say precisely that $2m+1$ equals one of

```math
\frac{|h_k-4|t_k}{3},\qquad \frac{(h_k+4)t_k}{3},
```

where only odd integral values greater than one are used. At $h=1$ there are none, and $h=5$ gives only $m=4$. For $h\ge5$ the two possible numerators differ by $8t$. The lower numerator at the next index exceeds the upper one at this index by at least $(3h+6t-12)t>8t$, by the recurrence and $t'\ge2t$. Thus positive values of $m$ from distinct numerators increase by at least $8t/6\ge4$. Moreover $m\le(h+4)t/6\ll t^2$, proving the claimed gap.

For each $k\ge2$ the two numerators are odd and exceed three. As $3\nmid h_k$, exactly one is divisible by three if $3\nmid t_k$, and both are if $3\mid t_k$. Reducing the recurrence modulo three gives $h_k\equiv(-1)^k$ and $t_k\equiv(-1)^k(1-k)$, so two values occur exactly when $k\equiv1\pmod3$. Finally $h_k+t_k\sqrt3=(1+\sqrt3)(2+\sqrt3)^k$. Both corresponding $m$ are comparable to $(2+\sqrt3)^{2k}$ for $k\ge2$. Counting gives the asserted coefficient and a bounded endpoint error.

## Consequences for a powerful triple

Write $\eta_m=\epsilon_m^{j_m}$ with $\epsilon_m$ the positive fundamental unit below one. For every center the two indices cannot both be even. When neither adjacent integer is a cube, the difference-one theorem of Ljunggren gives $`j_m\in\{1,2\}`$. Thus if a hypothetical powerful triple has no cubes, at least one of its two adjacent units is fundamental. When a term of an adjacent pair is a cube, Nagell's three index-six exceptions give exactly the pairs beginning at $27,512,6859$. Their larger members $28,513,6860$ have the simple prime factors $7,19,5$, respectively. Consequently at any cube-adjacent powerful pair the index equals three. The full problem still includes pairs of fundamental units satisfying the simultaneous congruences. [Ljunggren, pp. 297–298](https://doi.org/10.7146/math.scand.a-10388) · [The local conditions](cubic-fundamental-units.md)

The trace elimination also gives $108m(m+1)=(s+1)^3(s-3)$. At a prime $p\ge5$ dividing $s-3$, its valuation in $m(m+1)$ is exactly its valuation in $s-3$, since $\gcd(s-3,s+1)\mid4$. Hence any exceptional powerful pair requires $s-3$ to have no simple prime factor above three. The Pell parametrization alone does not force such a factor.
