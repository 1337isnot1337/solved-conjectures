# A nonzero scalar coloring at every sufficiently large power of two

Let $`H(X)=X^eQ(X+X^{-1})`$ be a monic reciprocal irreducible noncyclotomic integer polynomial of degree $`d=2e`$, with $`m=\log M(H)`$. First remove any substitutions $`H(X)=H_0(X^2)`$. Each removal preserves irreducibility, reciprocity and Mahler measure and halves the degree. Below, $`H`$ and $`d`$ refer to the reduced polynomial and its degree.

There is an effective absolute constant $`C`$ such that every power of two $`n>Cd^3\log^5(2d)`$ admits an odd modulus $`b>1`$ and an integer $`a`$ with
```math
                          \log b\ \ge\ \frac{n m}{16e}.
```
The recurrence $`c_{j+2}=a c_{j+1}-c_j\pmod b`$ then gives at least $`b`$ distinct zero-sum words annihilated by $`H`$ in each reflection section at length $`n`$. The cycle length is uniform in the coefficients and the argument covers all reciprocal signatures.

## Bounding the nonsplit part across the tower

For $`n=2^k`$ with $`k\ge3`$ put $`z=\exp(2\pi i/n)`$, $`t=z+z^{-1}`$, $`O_k=\mathbb Z[t]`$ and $`L_k=\mathbb Q(t)`$. Let $`\Psi_n`$ be the minimal polynomial of $`t`$. Define
```math
         N_k=|\mathop{\mathrm{Res}}(Q,\Psi_n)|,\qquad
         R=|\mathop{\mathrm{Res}}(Q(T),Q(-T))|.
```
The polynomial $`Q`$ is irreducible. If $`Q(-T)=(-1)^eQ(T)`$ then $`H(-X)=H(X)`$, excluded by the substitution step. Thus $`R\ne0`$. The ring of integers of the real cyclotomic field is $`O_k`$, so $`N_k`$ is the order of $`O_k/Q(t)O_k`$. Let $`B_k`$ be the product of the orders of its local factors over $`2`$ and over odd primes that do not split completely in $`L_k`$. Then
```math
               B_k\mid R,\qquad \prod_{k\ge3}(B_k)_{\mathrm{odd}}\mid R .
```
Here $`(u)_{\mathrm{odd}}`$ is the largest odd divisor of $`u`$. In particular only finitely many levels have an odd nonsplit contribution.

Indeed $`\mathop{\mathrm{Gal}}(L_k/\mathbb Q)=(\mathbb Z/n)^\times/\{\pm1\}`$ is cyclic of order $`n/4`$. Its unique involution sends $`t`$ to $`-t`$ via $`z\mapsto-z`$. At an odd nonsplit prime its decomposition group contains the involution. At $`2`$ the prime is totally ramified. Thus $`Q(t)`$ and $`Q(-t)`$ have equal valuations at each of the prime ideals retained in $`B_k`$. The projection onto these local quotients kills both polynomials. Since $`O_k=\mathbb Z[t]`$, this product is a quotient of $`\mathbb Z[T]/(Q(T),Q(-T))`$, which has order $`R`$ by the determinant of multiplication by $`Q(-T)`$ modulo $`Q(T)`$. This proves the first divisibility.

For distinct levels, discard factors above $`2`$. The kernels in $`\mathbb Z[T]`$ of the maps to the remaining quotients are pairwise comaximal. A common maximal ideal would give the same trace in an algebraic closure of an odd residue field at both levels. The two lifts of the trace, roots of $`Z^2-tZ+1`$, are mutual inverses. They have exact order $`2^k`$ at level $`k`$ since the residue characteristic is odd. Distinct levels require distinct orders. The Chinese remainder theorem gives a surjection from the same ring of order $`R`$ onto the product for every finite collection of levels. This proves the second divisibility.

## Recovering scalar words from split primes

For an odd split prime $`p`$, the primitive traces are distinct simple roots of $`\Psi_n`$ modulo $`p`$ and lift to $`\mathbb Z_p`$. At most $`e`$ reduce to roots of $`Q`$. Let $`u_p`$ be the greatest valuation of $`Q`$ on those lifts, using zero if none contributes. Then
```math
            N_k/B_k\ \mid\ b^e,\qquad
            b=\prod_{p\ \mathrm{odd,\ split}}p^{u_p}.
```
Indeed the valuation of $`N_k`$ at $`p`$ is the sum of the valuations on those lifts. Select one maximizing lift at each contributing prime. The Chinese remainder theorem gives a single integer $`a`$ representing these lifts modulo the corresponding $`p^{u_p}`$. Hence $`b\mid Q(a)`$ and $`b\mid\Psi_n(a)`$. Each such prime $`p`$ satisfies $`p\equiv\pm1\bmod n`$.

In the free quadratic algebra over $`\mathbb Z/b`$ with $`Z^2-aZ+1=0`$, the unit $`Z`$ satisfies $`\Phi_n(Z)=Z^{n/4}\Psi_n(a)=0`$ and $`H(Z)=Z^eQ(a)=0`$. Thus $`Z^{n/2}=-1`$. Every recurrence word is periodic and cancels in pairs half a period apart. Indeed every pair of starting values is obtained by applying a linear functional to $`1,Z`$ in the free algebra. Initial pairs $`(2,a)`$ and $`(0,1)`$ give symmetric and antisymmetric words under $`j\mapsto-j`$, respectively. Each has $`b`$ distinct scalar multiples since $`b`$ is odd.

## An effective cycle length

Evaluating on the inverse pairs of roots gives $`|\mathop{\mathrm{Res}}(H(X),H(-X))|=R^2`$. Their product is separable with discriminant of absolute value at least $`R^4`$ by the product discriminant formula. The Vandermonde bound $`|\mathop{\mathrm{disc}}(F)|\le D^D M(F)^{2D-2}`$ for monic polynomials of degree $`D`$, applied with $`D=2d`$ and $`M(F)=M(H)^2`$, gives
```math
                    \log R\le\tfrac d2\log(2d)+(2d-1)m .
```
Also $`N_k^2=|\mathop{\mathrm{Res}}(H,\Phi_n)|`$. Stewart's estimate gives $`\log N_k\ge nm/8`$ at every power of two $`n>C_1d^3\log^5(2d)`$ with an effective absolute constant. In his proof, equation (3.1) with relative error $`1/2`$ bounds every exception by $`\varphi(n)/(2^{\omega(n)}\log(3n))\ll d^3\log^4(2d)`$. Here $`\varphi(n)=n/2`$ and $`\omega(n)=1`$. Inverting $`n/\log(3n)`$ gives the stated threshold. [Stewart, *Exceptional units and cyclic resultants, II*, Section 3](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/exceptional_units-5_0.pdf#page=5).

Dobrowolski's effective lower bound gives $`m\gg 1/\log^3(2d)`$. Enlarging the absolute constant makes $`\log R\le nm/16`$ throughout this range. The two divisibilities now give $`e\log b\ge\log N_k-\log R\ge nm/16`$, as claimed. The observed growth per site still depends on $`m/e`$. A positive degree-independent lower bound for $`m`$ remains open. [Dobrowolski's degree bound](https://doi.org/10.4064/aa-34-4-391-401).

## A linear obstruction to earlier detection

For infinitely many degrees $`d`$ there is an irreducible Salem polynomial $`H`$ of degree $`d`$ and measure below the plastic number for which every dyadic period $`2\le n\le d-4`$ has only the zero word. This holds on the entire zero-sum space over every modulus, so it also holds on both reflection sections.

Take $`D=16^j`$, $`j\ge1`$, $`d=D+4`$, $`f=X^3-X-1`$ and $`f^*=1-X^2-X^3`$. The Coxeter polynomial of type $`E_d`$ is
```math
 H(X)=\frac{X^{D+2}f(X)-f^*(X)}{X-1}
     =\Phi_5(X)+X^2 f(X)(1+X+\cdots+X^{D-1}).
```
Here $`d\equiv20\bmod30`$, so $`H`$ itself is irreducible Salem. Its exterior root lies below the real root $`\vartheta`$ of $`f`$. Indeed $`H(1)=5-D<0`$ and $`H(\vartheta)=\Phi_5(\vartheta)>0`$. The unique root outside the unit circle also excludes $`H(-X)=H(X)`$. [Gross, Hironaka and McMullen, Corollary 1.4](https://people.math.harvard.edu/~ctm/papers/home/text/papers/en/en.pdf#page=3).

For every $`n\mid D`$ with $`n>1`$, put $`A_n=(X^n-1)/(X-1)`$. The displayed identity gives $`H\equiv\Phi_5\bmod A_n`$. Its resultant with $`A_n`$ has absolute value one because the map $`z\mapsto z^5`$ permutes the nontrivial $`n`$th roots, so the product of $`(z^5-1)/(z-1)`$ over these roots is one. Thus $`H`$ has an integral inverse modulo $`A_n`$. The cyclic shift on any zero-sum word satisfies $`A_n=0`$, so the only such word killed by $`H`$ is zero. Every power of two up to $`D`$ divides $`D`$. In particular the earliest possible nonzero dyadic section on this sequence is at least $`2(d-4)`$.

The next dyadic length actually has exponentially many scalar words as $`j`$ grows. Set $`n=2D`$ and $`J=X^4-X^3-X^2-X+1`$. At a primitive $`n`$th root one has $`X^D=-1`$, so
```math
                  (X-1)H(X)=-(X+1)J(X)\pmod{\Phi_n(X)}.
```
The trace polynomial of $`J`$ is $`T^2-T-3`$. Its larger real root exceeds two and its other root lies strictly between minus two and two. This gives $`M(J)>1`$. To see irreducibility, the quadratic $`X^2-TX+1`$ has negative discriminant at the latter real place, so it cannot split over the real quadratic trace field. Apply the effective dyadic theorem to this fixed quartic. For its odd modulus $`b`$, both $`Z-1`$ and $`Z+1`$ are invertible in the quadratic algebra since $`\Phi_n(1)=\Phi_n(-1)=2`$. The same trace and modulus therefore annihilate $`H`$. Thus, for all sufficiently large $`j`$, the first nonzero dyadic period is **exactly** $`2(d-4)`$, and at least $`\exp((d-4)\log M(J)/16)`$ words already occur in each reflection section there.

[Exact checks for the divisibilities, recurrences and initial vanishing](verify_modular_trace_coloring_rate.gp).
