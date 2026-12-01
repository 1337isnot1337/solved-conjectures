# One step against two in prescribed congruence classes

Write $[s]$ for the image of a positive rational in the finite group $G$ from the [one-step theorem](one-step-closure.md). The function $c(u)=[\sigma(u)]$ is locally constant in the congruence topology. For a positive integer $A$, write
```math
C(A)=\{c(y): A\mid y,\ y\ge1\}.
```

**Partial theorem.** There is an absolute integer $B\ge1$ with the following property. If $B\mid m$ and $n\ge2$ is arbitrary, then for every modulus $M$ there are arbitrarily large $u\equiv m\pmod M$ and $v\equiv n\pmod M$ with
```math
\sigma(u)=\sigma^2(v).
```
Here and below both prescribed starts are at least 2. No assumption on prime pairs is needed. In particular, if any orbit component contains an entire congruence neighborhood of any multiple of $B$, that component is dense and every other component has empty interior. Any Hausdorff-valued orbit invariant that is continuous at a multiple of $B$ agrees there with its value at each of its continuity points. The integer $B$ is existential.

## Lifting an equality by one prime in a progression

More precisely, the conclusion about $u,v$ holds whenever $c(m)\in C(2\sigma(n))$. We can impose $n\mid v$, $\gcd(v/n,n)=1$, and even $\sigma(v/n)$. With these extra conditions the criterion is necessary as well. Without the parity condition, $c(m)\in C(\sigma(n))$ remains necessary for unrestricted approximation. Indeed, a sufficiently fine neighborhood of $n$ modulo $n^2$ ensures $v=nt$ with $t$ coprime to $n$, and a sufficiently fine neighborhood of $m$ ensures $c(u)=c(m)$. Thus $y=\sigma(v)$ is the required multiple, and $c(y)=c(u)$ follows from the exact meeting.

For sufficiency take $y=2d\sigma(n)$ with $c(y)=c(m)$. Choose a modulus $Q$ such that $x\equiv y\pmod Q$ implies $c(x)=c(y)$. Choose a prime $\ell\equiv1\pmod {QMn}$ and put $r=\ell^{d-1}$, choosing $\ell$ coprime to $n$. Then $r\equiv1\pmod M$, $\sigma(r)\equiv d\pmod Q$, and
```math
x=2\sigma(n)\sigma(r)\equiv y\pmod Q.
```
So $c(x)=c(m)$. The definition of $H$ gives $a,b\equiv1\pmod {Mmx}$ with $\sigma(a)/\sigma(b)=\sigma(x)/\sigma(m)$. In particular $\sigma(ma)=\sigma(xb)$.

Choose $z\equiv1\pmod M$, coprime to $m a x b$, such that $p=2bz-1$ is prime and coprime to $nr$. Such $z$ exist arbitrarily large. For a prime $q$ dividing $M$, the prescribed residue gives $2bz-1\equiv1\pmod q$. For each prime $q\mid m a x b$ outside $M$, choose a nonzero residue of $z$ with $2bz-1$ nonzero modulo $q$. If $q=2$ the odd residue works, and if $q>2$ there are at most two forbidden residues. The Chinese remainder theorem gives one progression $z=z_1+Nt$ satisfying these conditions, taking $N$ to contain exactly the primes required and to be a multiple of $M$. The corresponding progression for $p$ is reduced modulo $2bN$, so Dirichlet's theorem applies.

Set $u=maz$ and $v=nrp$. The input congruences hold since $a,r,z,p\equiv1\pmod M$. Coprimality gives
```math
\sigma(v)=\sigma(n)\sigma(r)(p+1)=xbz,\qquad
\sigma^2(v)=\sigma(xb)\sigma(z)=\sigma(ma)\sigma(z)=\sigma(u).
```
The multiplier $v/n=rp$ has even divisor sum. This is an exact equality of integers at the stated steps. There may be an earlier meeting for a given pair.

## A class of first coordinates that works against every second coordinate

The sets $C(A)$ take values among the subsets of a finite group and $C(A_1 A_2)\subseteq C(A_1)\cap C(A_2)$. Choose $B$ for which $|C(B)|$ is minimal. For every $A$ we then have $C(BA)=C(B)\subseteq C(A)$. Consequently every multiple $m$ of $B$ satisfies $c(m)\in C(2\sigma(n))$ for every $n$. This proves the theorem. It also identifies the common set of admissible first-coordinate labels as $C(B)=\bigcap_{A\ge1}C(A)$ when all positive divisibility requirements $A$ are imposed.

In fact these universal first coordinates and almost all sections of the relation can be classified exactly. Put
```math
S=\{m\ge2:c(m)\in C(B)\}.
```
Every $m\in S$ works for every second coordinate. Whenever $B\mid\sigma(n)$ we have $C(\sigma(n))=C(B)$ by minimality, so the necessity argument proves that membership in $S$ is also required at this $n$, even for unrestricted approximants. There exist such $n$, for instance any sufficiently large prime congruent to $-1$ modulo $B$. Thus $S$ consists of exactly the universal first coordinates. It is both open and closed in the congruence topology by local constancy of $c$.

For the density assertion, fix a full neighborhood of $m$ in the component and take any neighborhood of any $n$. The theorem gives a pair in the two neighborhoods with an actual common value. Thus the second neighborhood meets the same component. For the continuity assertion, take approximants at moduli $j!$. Orbit invariance makes their invariant values equal, and the Hausdorff property identifies the limits.

In particular, for almost every starting integer $t$, its first value $m=\sigma(t)$ is such a universal first coordinate. If $B>1$, the primes $p\equiv-1\pmod B$ have divergent reciprocal sum by Dirichlet's theorem on primes in progressions. For each fixed finite subset of these primes, the density of integers avoiding exact exponent one at all of them is $\prod_p(1-1/p+1/p^2)$ by the Chinese remainder theorem. Letting the subset grow proves that $B\mid\sigma(t)$ with density one. The assertion is immediate for $B=1$. Consequently, for a single set of second coordinates $n$ of density one, the entire set of approximable first coordinates equals $S$. A first coordinate outside $S$ works for at most a density-zero set of second coordinates.

The equality selects starts within each neighborhood. Applying it with $m=\sigma(t)$ allows the chosen first start to vary near $\sigma(t)$. Whether the prescribed orbits themselves meet is still [open](README.md).
