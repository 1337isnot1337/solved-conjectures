# Congruence closure of exact one-step meetings

Let $E$ be the relation $\sigma(u)=\sigma(v)$ on integers at least 2. Give these integers the congruence topology. Thus $(m,n)$ is in the closure of $E$ precisely when, for every modulus $M$, some $u\equiv m\pmod M$ and $v\equiv n\pmod M$ have **equal integer divisor sums**.

**Partial theorem.** There is a finite-index subgroup $H$ of the multiplicative group of positive rationals such that
```math
(m,n)\in\overline E
\quad\Longleftrightarrow\quad
\sigma(m)/\sigma(n)\in H .
```
The index is smaller than the absolute tuple size $K$ in Pollack's Proposition 1. The map $n\mapsto\sigma(n)H$ is locally constant. Thus the closure of the one-step meeting relation on the positive integer starts is itself an equivalence relation with fewer than $K$ classes. Each positive rational power $r^{(K-1)!}$ belongs to $H$.

## Ratios attainable with input factors equal to 1 modulo an arbitrary modulus

Define $H$ to consist of all positive rationals $r$ for which each modulus $M$ admits $a,b\ge1$ with
```math
a\equiv b\equiv1\pmod M,\qquad \sigma(a)/\sigma(b)=r .
```
One can impose avoidance of any additional finite list of primes by adjoining them to the modulus. The set $H$ contains 1 and is closed under reciprocals. To multiply two represented ratios, choose witnesses $a,b$ for the first one, then witnesses $a',b'$ for the second at modulus $Mab$. Multiplicativity gives the product ratio from $aa',bb'$. This proves the subgroup assertion.

To bound the index, take any $K$ distinct positive rationals and multiply them by a common denominator to obtain distinct positive integers $d_1,\ldots,d_K$. For each integer $j\ge2$, put $M=j!$ and consider the forms
```math
d_i M t-1,\qquad 1\le i\le K.
```
They are distinct and admissible since at $t=0$ their product is a unit modulo every prime. The prime-tuples theorem in the form used by Pollack gives two distinct indices $i,\ell$ for which both forms are prime at the same positive $t$. Denote these primes by $p,q$. Their divisor sums have exact ratio $d_i/d_\ell$. Both primes are $-1$ modulo $M$. Choose a third prime $z\equiv-1\pmod M$ different from both, by Dirichlet's theorem. Then $zp,zq$ are both 1 modulo $M$ and their divisor sums have the same ratio. A fixed ordered pair of indices recurs along unbounded $j$. Every prescribed modulus eventually divides $j!$, so $d_i/d_\ell\in H$ for that pair. Hence $K$ distinct cosets are impossible. The power assertion follows from Lagrange's theorem. [Pollack, *Remarks on fibers of the sum-of-divisors function*, Proposition 1 and the proof of Lemma 1](https://www.pollack-math.net/preimages-maier3.pdf#page=3)

## Recovering the exact closure

Write $G=\mathbb Q_{>0}^{\times}/H$ and denote the coset of $r$ by $[r]$. There is a single integer $D\ge1$ such that $[\sigma(a)]=[1]$ for every $a\equiv1\pmod D$. To prove this, suppose a coset $[r]$ is represented by some $\sigma(a)$ with $a\equiv1\pmod M$ for every modulus $M$. For each such $a$, the ratio $r/\sigma(a)$ belongs to $H$. Take witnesses $u,v$ for this ratio at modulus $Ma$. Then $au,v$ are 1 modulo $M$ and $\sigma(au)/\sigma(v)=r$. This proves $r\in H$. Every nonidentity coset therefore has an excluding modulus. Take their product for $D$, with empty product 1.

For fixed $m$ and $x\equiv m\pmod {m^2D}$, write $x=ma$ with $a\equiv1\pmod {mD}$. The factors are coprime, so $[\sigma(x)]=[\sigma(m)]$. This proves local constancy. Distinct cosets at $m,n$ give neighborhoods in which the divisor sums cannot agree.

Conversely suppose $\sigma(n)/\sigma(m)\in H$. For any $M$, take witnesses $a,b$ at modulus $Mmn$ for this ratio. Then $ma,nb$ represent the desired input residues and $\sigma(ma)=\sigma(nb)$ exactly. Multiplying both starts by the same fresh prime congruent to 1 modulo $M$ makes both starts arbitrarily large. This proves the characterization.

## What an obstruction would imply

The subgroup $H$ contains a positive integer in every prescribed residue class, even with extra congruences imposed simultaneously. Indeed fix $d\ge1$ and a modulus $M$. Take a prime $p\equiv1\pmod {MD}$. Then $p^{d-1}\equiv1\pmod D$, so $\sigma(p^{d-1})\in H$, while $\sigma(p^{d-1})\equiv d\pmod M$. This works at arbitrarily fine precision around every positive integer. Therefore any finite-valued multiplicative character that equals 1 on $H$ and is continuous at every positive integer equals 1 on every positive rational.

There is also an exact test using characters with no assumed continuity. A homomorphism $\chi$ from the positive rationals to a finite multiplicative group is 1 on $H$ if and only if there exists $D_0$ such that $\chi(\sigma(a))=1$ for every $a\equiv1\pmod {D_0}$. One direction uses the stabilizing modulus $D$. For the other, compute $\chi(r)$ from any two witnesses at modulus $D_0$ for $r\in H$.

On the integers coprime to $D_0$, this last condition forces $a\mapsto\chi(\sigma(a))$ to be a group character of the units modulo $D_0$. To see the dependence on the residue, take $u,v$ in the same unit class and choose $t$ in its inverse class, coprime to $uv$, by the Chinese remainder theorem. Then $\chi(\sigma(u))\chi(\sigma(t))=\chi(\sigma(v))\chi(\sigma(t))=1$. To multiply classes, take coprime representatives, again by the Chinese remainder theorem. Writing $\psi$ for this unit character, for every prime $p\nmid D_0$ and every $j\ge1$ we obtain

```math
\chi(1+p+\cdots+p^j)=\psi(p)^j,\qquad
\chi(1+p^j)=\psi(p)^j .
```

The second identity follows by dividing $\sigma(p^{2j-1})$ by $\sigma(p^{j-1})$. Conversely, because $G$ is finite abelian, a ratio $r$ lies outside $H$ precisely when some character satisfying the modulus test has $\chi(r)\ne1$. In particular the congruence-approximation question for starts 2 and 5 is exactly whether any such character can detect 2, since $\sigma(5)/\sigma(2)=2$.

## Consequences for the full orbit problem

At most $\lvert G\rvert$ distinct orbit components can each contain a full arithmetic progression. In fact, if two such components have progressions through $m,n$ with the same label, the closure theorem produces a one-step meeting between their progressions, so the components coincide.

Under Dickson's prime-tuples conjecture the argument with two forms shows $H=\mathbb Q_{>0}^{\times}$, so any two congruence neighborhoods contain actual starts with equal divisor sums. Even that assertion selects its two starts inside the neighborhoods. It leaves open whether the original prescribed starts ever meet. The unconditional theorem also leaves the index of $H$ undetermined. Elliott's work on products of shifted primes concerns related rational representations, where repetitions are allowed. Our definition additionally imposes input congruences at **every** modulus and uses actual divisor sums of the resulting integers. [Elliott, *The Multiplicative Group of Rationals Generated by the Shifted Primes*](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0886-01.pdf) · [Van Wijngaarden's conjecture](README.md)
