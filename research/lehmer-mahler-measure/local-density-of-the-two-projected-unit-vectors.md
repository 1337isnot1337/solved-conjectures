# Local density of the pair of projected axis units

The arithmetic Gram condition HM5 requires two projected quaternion vectors to admit a simultaneous completion in the marked binary norm lattice. At a finite prime of odd residue size $`q`$ with $`\Delta=t^2-4`$ a unit, the proportion of ordered quaternion residue pairs admitting such a binary completion is exactly
```math
 p_{\rm split}(q)=\frac12+\frac1q-\frac1{q^3}+\frac1{2q^4},
 \qquad
 p_{\rm inert}(q)=\frac12+\frac1{q^2}-\frac1{2q^4}.                   \tag{LC1}
```
The two cases refer to the Salem quadratic extension at that prime. The quaternion algebra splits at every finite prime in this construction. These are proportions in the full residue space, before imposing the real bounds on a short return. [Marked pair and integral completion HM5](how-much-covariance-a-quaternion-minimum-can-certify.md#an-arithmetic-restriction-on-the-two-projected-vectors).

## Counting binary completions in the residue field

Write $`k=\mathbb F_q`$, $`\chi`$ for its quadratic character with $`\chi(0)=0`$, and $`K=k[\sqrt\Delta]`$ for the quadratic étale algebra (equivalently $`k[Z]/(Z^2-\Delta)`$). The relative binary lattice and quaternion lattice are locally isometric to their maximal-order models. Since $`\Delta`$ is a unit, the binary order with basis $`1,\beta`$ is maximal here. Their residue forms are $`N:K\to k`$ and $`Q=\det:M_2(k)\to k`$, respectively. For quaternion residues $`b,c`$ write $`B(b,c)=Q(b+c)-Q(b)-Q(c)`$. They pass the test precisely if there exist $`x,y\in K`$ with
```math
 Nx=A=1-Q(b),\qquad Ny=C=1-Q(c),\qquad
 \mathop{\rm Tr}(\bar x y)=P=t-B(b,c).                                \tag{LC2}
```
For $`A\ne0`$, choose $`x`$ of norm $`A`$, using surjectivity of the multiplicative finite-field norm in the inert case and the product norm in the split case. Then $`z=\bar x y`$ must have trace $`P`$ and norm $`AC`$. An element with this trace and norm exists exactly when $`P^2-4AC\in\{0\}\cup\Delta(k^\times)^2`$. This follows by writing $`z=(P+v\sqrt\Delta)/2`$. Conversely $`y=z/\bar x`$ supplies a completion.

Put $`u=Q(b)`$ and $`Q_b(c)=B(b,c)^2+4A Q(c)`$. Direct expansion gives
```math
 P^2-4AC=Q_b(c-tb/2)+A\Delta.                                       \tag{LC3}
```
If $`A\ne0`$, the four-variable form $`Q_b`$ is nondegenerate of determinant character $`\epsilon=\chi(A)`$. Indeed write $`Q(c)=c^tGc`$ in four coordinates. The determinant of $`G`$ is a square since $`Q`$ is the orthogonal sum of two hyperbolic planes. The matrix of $`Q_b`$ is $`4AG+(2Gb)(2Gb)^t`$. The determinant lemma multiplies $`\det(4AG)`$ by $`1+u/A=1/A`$, giving the assertion.

Each fiber $`Q_b(c)=w`$ contains $`q^3-\epsilon q+1_{w=0}\epsilon q^2`$ vectors. To see the count, diagonalize and apply additive character orthogonality. For nontrivial $`\psi`$, the one-variable sum $`\sum_z\psi(az^2)`$ equals $`\chi(a)G`$ for $`a\ne0`$, where $`G=\sum_z\psi(z^2)`$. The invertible substitution $`(z-z',z+z')`$ gives $`|G|^2=q`$, and $`\bar G=\chi(-1)G`$ gives $`G^4=q^2`$. Thus every nonzero additive frequency has four-variable sum $`\epsilon q^2`$. Inversion yields the stated fiber sizes. The allowable set for the left side of LC3 has $`(q+1)/2`$ elements and contains $`A\Delta`$ exactly when $`\epsilon=1`$. The number of allowed $`c`$ at each such $`b`$ is consequently
```math
 \frac{(q+1)q^3+q^2-\epsilon q}{2}.                                 \tag{LC4}
```

For each nonzero $`u`$ there are $`q^3-q`$ matrices of determinant $`u`$, by choosing a nonzero first column and a second column with prescribed determinant. There are $`q^3+q^2-q`$ singular matrices by subtraction. In particular the sum of $`\chi(1-Q(b))`$ over $`Q(b)\ne1`$ is $`q^2`$ because the character sum over all field elements is zero and the determinant-zero fiber has $`q^2`$ extra matrices. Summing LC4 gives exactly $`(q^8+q^4)/2`$ accepted pairs with $`Q(b)\ne1`$.

For $`Q(b)=1`$ in the inert case, $`x=0`$ is forced, so the condition is $`B(b,c)=t`$. This has $`q^3`$ solutions in $`c`$, since the polar form is nondegenerate. Every resulting $`C`$ is a norm in $`K`$. In the split case every $`c`$ works. If $`P\ne0`$, take $`x=(1,0)`$ and $`y=(C/P,P)`$; if $`P=0`$, take $`x=0`$ and any $`y`$ of norm $`C`$. Adding these cases and dividing by $`q^8`$ gives LC1.

## Size of the saving from independent residue conditions

For a squarefree product $`\mathfrak m`$ of good primes, the Chinese remainder theorem on the actual two copies of the quaternion lattice makes the proportion of acceptable classes modulo $`\mathfrak m`$ exactly the product of LC1. Each factor is strictly greater than $`1/2`$. On a family with $`r=D^{1/d}\to\infty`$ and any fixed $`C_0>0`$, if $`N\mathfrak m\le D^{C_0}`$ this proportion is at least $`D^{-o(1)}`$. To prove this, for fixed $`Z>1`$ there are at most $`d\,\pi(Z)`$ prime ideals of norm at most $`Z`$. Among the other prime factors of $`\mathfrak m`$ there are at most $`C_0\log D/\log Z`$. Divide by $`\log D=d\log r`$ and let $`Z\to\infty`$. The number of factors is $`o(\log D)`$ uniformly at that fixed exponent $`C_0`$, proving the claim.

The obstruction persists at **arbitrary prime powers** supported on these good primes. Retain the first-level pairs for which $`A\ne0`$ and $`P^2-4AC`$ is a nonzero member of $`\Delta(k^\times)^2`$. Among the accepted pairs with $`A\ne0`$ subtract those with zero discriminant. At each such $`b`$ the zero-discriminant fiber has $`q^3-\epsilon q`$ elements, since $`-A\Delta\ne0`$ in LC3. The resulting first-level fraction is
```math
 p_{\rm reg}(q)=\frac12-\frac1q+\frac1{q^2}
                       -\frac1{2q^4}+\frac1{q^5}>\frac14
 \qquad(q\ge3).                                                       \tag{LC5}
```
Indeed the subtracted count is $`q^3(q^4-q^3+q)-q^3`$. For the inequality, $`1/2-1/q+1/q^2\ge5/18`$ and $`1/(2q^4)\le1/162`$. For **every lift** of a retained pair to the local ring of integers, the unit $`A=1-Q(b)`$ remains a binary norm. To see this, lift a residue solution to the norm equation and apply Hensel's lemma in one coordinate: its gradient at a unit solution is nonzero because the residue norm form is nondegenerate and the residue characteristic is odd. Also $`(P^2-4AC)/\Delta`$ stays a square unit by Hensel's lemma. The formula for $`z`$ in LC2 then gives an integral $`y=z/\bar x`$. Reducing proves completion at every power. The prime-power residue proportion is thus at least $`p_{\rm reg}(q)`$ uniformly in the exponent.

Consequently for every modulus supported on good primes with $`N\mathfrak m\le D^{C_0}`$, at least $`4^{-\omega(\mathfrak m)}=D^{-o(1)}`$ of all quaternion pairs modulo $`\mathfrak m`$ pass the binary completion test, where $`\omega`$ counts distinct prime divisors. A single product of local proportions at this modulus size cannot account for a saving $`D^{-\eta}`$ with fixed $`\eta>0`$. This concerns the fraction of residue classes. The integral pairs in the archimedean box may occupy those classes very unevenly. Counting those pairs or exploiting the equality of square classes globally would test a different source of saving.

An independent reader checked LC1–LC4 and the squarefree-modulus argument at SHA-256 5963b86e7bc3f9ca13fb4694fea60ece8e03d45975e97cca5f5eeb4dc0292bb4. As a separate arithmetic check, direct enumeration of realizable binary Gram triples and all quaternion pairs gave 3969 of 6561 pairs for the inert example at three. At five it gave 270625 of 390625 in the split example and 210625 of 390625 in the inert example. At seven the corresponding counts were 3690337 and 2998849 of 5764801. These counts agree with LC1.

The same reader checked LC5, Hensel lifting for all higher powers, and the bound for arbitrary good-supported moduli at SHA-256 2a3dd6e6cad0599e5570cd9794a3248b759f1ff6543cb5400f1ad03468d9c064.
