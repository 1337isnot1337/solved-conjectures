# Counting every perpendicular with the marked unit as common tangent

Let $`E/F`$ be a Salem extension with even trace degree $`d=[F:\mathbb Q]\ge2`$. Use the totally definite quaternion algebra $`B/F`$ split at every finite prime, and the principal oriented records $`\Lambda_i=O_E\perp M_i`$ at the full lattice level. The real quadratic space has hyperbolic dimension five. Fixing the spacelike vector $`1_E`$ leaves a hyperbolic four-space. At a fixed target count all marked incoming axes whose oriented binary parametrization sends $`1_E`$ to this same vector. Count the distinct feet in the four-space, including translates of the target axis, and omit the common origin. Write $`N_i(R)`$ for their number within distance $`R`$ and $`V_4(R)=2\pi^2\int_0^R\sinh^3 t\,dt`$. [Principal records and full-level marking](joint-binary-quaternion-packet.md). [The smaller congruence family](critical-volume-moment-of-principal-collars.md).

Set $`D=|\mathrm{disc}(F)|`$, $`y=\lambda-\lambda^{-1}`$, $`\delta=y^2`$ and $`\mathfrak r=\prod_{v_{\mathfrak p}(\delta)\ {\rm odd}}\mathfrak p`$. For every target separately, at fixed field,
```math
 \lim_{R\to\infty}\frac{N_i(R)}{V_4(R)}
 =c=\frac{3}{8\pi^2}\left(\frac{2\pi^2}{3}\right)^d D^{-2}
 \prod_{\mathfrak p\nmid\mathfrak r}(1+q_{\mathfrak p}^{-2})
 \prod_{\mathfrak p\mid\mathfrak r}\frac{2}{q_{\mathfrak p}^{2}},
 \qquad q_{\mathfrak p}=N\mathfrak p .                                  \tag{UT1}
```
Here the finite correction depends on the square class defining $`E/F`$. In particular it is invariant under replacing the generator of its trace-zero line. The [unit-marked endpoint operator](spectral-tail-of-the-unit-marked-perpendicular-count.md) determines how this intensity is distributed between the two labels.

## Exact integral parametrization

Let $`\mathfrak a=y O_E\cap F`$. An element $`h\in F`$ lies in this ideal exactly when $`h^2/\delta\in O_F`$, by integrality of $`h/y`$. Thus its valuation at every finite prime is $`\lceil v_{\mathfrak p}(\delta)/2\rceil`$ and $`\mathfrak a^2=(\delta)\mathfrak r`$. An isometric binary embedding fixing $`1_E`$ is necessarily of the form
```math
 f(x)=\left(x+k(x-\bar x),\ \frac{x-\bar x}{y}z\right),\qquad
 f(y)=w y+2z,\quad w=1+2k,\quad N_B(z)=\delta k(k+1).                 \tag{UT2}
```
Indeed its image of $`y`$ is perpendicular to $`1_E`$, and its binary projection is a multiple of $`y`$. The full polar adjoint of the quaternion block sends $`m`$ to $`-B_M(z,m)/y`$. Its integrality is equivalent to $`z\in\mathfrak a M_i`$ by polar unimodularity. The norm equation then gives $`k(k+1)\in\mathfrak r`$, and $`k`$ is integral since it satisfies the monic equation $`X^2+X-k(k+1)=0`$. Conversely these conditions ensure the binary block and its adjoint are integral. In the quaternion block, for each $`h\in\mathfrak a`$ the scalar $`h(x-\bar x)/y`$ belongs to $`O_E\cap F=O_F`$. This verifies the full integral embedding and adjoint, also above two.

The isometric split summand extends to an actual marked lattice as follows. Transport its rational quaternion complement by Witt cancellation. The finite complementary lattices are polar-unimodular by the two orthogonal decompositions of the target and rationally split. At each finite place a primitive isotropic vector paired to one splits off an integral hyperbolic plane by subtracting the norm of its partner times the first vector. Repeating in the complementary plane gives the required proper local type, with the determinant corrected by swapping a hyperbolic basis. A rational reflection in the complement can also correct the rational determinant. The primary sheet is preserved when $`w_0>1`$. [Completion at full level, including dyadic places](realized-rank-one-perpendiculars.md#completing-a-binary-embedding-to-a-marked-record).

The other embeddings satisfy $`|w_\sigma|<1`$, by positivity of the quaternion norm for $`z\ne0`$. The future unit vector on the line of $`f(y)`$ is the unique foot in this four-space, and its inner product with the target foot is $`-w_0`$. That point recovers $`f(y)`$ and therefore $`k,z`$. There is exactly one parametrization with specified future foot and $`f(1)=1`$. Thus all the vectors of norm $`\delta k(k+1)`$ in $`\mathfrak a M_i`$ are counted once, for $`0<k_0\le(\cosh R-1)/2`$, $`-1<k_\sigma<0`$ and $`\mathfrak r\mid(k(k+1))`$. Distinct centers at any target are separated by at least
```math
                   \mathop{\rm arcosh}\sqrt{1+4^d N\mathfrak r}.       \tag{UT3}
```
In fact every nonzero displacement has $`w_0^2-1=4k_0(k_0+1)\ge4^d N\mathfrak r`$, since $`|k_\sigma(k_\sigma+1)|\le1/4`$ and $`|N(k(k+1))|\ge N\mathfrak r`$. For the distance between two centers use either center as the new target, transporting by its marking fixing $`1_E`$. The same criterion then applies.

## The height limit, including the divisor tail

Put $`X=\cosh R`$ and $`\mathfrak n=(k(k+1))\mathfrak r^{-1}`$. At each fixed field the Brandt mean at this ideal content is $`m=\sigma_1(\mathfrak n)/M`$ with $`M=D^{3/2}\zeta_F(2)/(4\pi^2)^d`$. The pointwise difference between the actual count on any record and this mean is $`O_{F,\epsilon}((N\mathfrak n)^{1/2+\epsilon})`$, by the centered norm bound and the positive minimum mass of the finitely many atoms. The bounds $`N\mathfrak n\ll_F X^2`$ and $`O_F(X)`$ parameters give a total error $`O_{F,\epsilon}(X^{2+2\epsilon})`$, which is negligible for $`0<\epsilon<1/2`$. The parameter count follows also by taking differences of integral $`k`$: compact differences have absolute value at most one, forcing primary spacing at least one. [Exact mean and norm estimate with arbitrary ideal content](sphere-packing-in-binary-classes-of-small-effective-norm.md#the-determinant-ideal-in-the-quaternion-count).

Expand $`\sigma_1(\mathfrak n)=N\mathfrak n\sum_{\mathfrak l\mid\mathfrak n}(N\mathfrak l)^{-1}`$. For a fixed ideal $`\mathfrak l`$ the congruence $`k(k+1)=0\bmod\mathfrak r\mathfrak l`$ has $`h(\mathfrak r\mathfrak l)=2^{\omega(\mathfrak r\mathfrak l)}`$ residues, since zero and minus one are coprime roots at every prime power. Inside each residue the primary spacing of admissible $`k`$ is at least $`N(\mathfrak r\mathfrak l)`$ by the same difference argument. After division by $`X^3`$ the contribution of $`N\mathfrak l>T`$ is bounded by a field-dependent constant times
```math
 X^{-1}\sum_{N\mathfrak l\ll_F X^2}\frac{h(\mathfrak r\mathfrak l)}{N\mathfrak l}
 +\sum_{N\mathfrak l>T}\frac{h(\mathfrak r\mathfrak l)}{(N\mathfrak l)^2}.
```
The first term tends to zero by comparison with $`X^{-1+2\epsilon}\zeta_F(1+\epsilon)^2`$. The second tends to zero as $`T\to\infty`$. This justifies the exact limit through the entire divisor sum.

For fixed $`\mathfrak l`$, averaging $`w=1+2k`$ in each allowed residue gives Lebesgue density $`(2^d\sqrt D\,N(\mathfrak r\mathfrak l))^{-1}`$. Indeed the primary line is equidistributed on the embedding torus since every nonzero dual character has nonzero primary coordinate. Periodizing a smooth bump, approximating the compact box from both sides and partially summing in the primary variable gives the weighted limit. [Slab density proof](critical-volume-moment-of-principal-collars.md#lower-intensity-with-the-source-weight). Here
```math
 N\mathfrak n=\frac{(w_0^2-1)\prod_{\sigma\ne0}(1-w_\sigma^2)}
                     {4^dN\mathfrak r}.
```
The compact integrals give $`(4/3)^{d-1}`$. The primary integral up to $`X`$ is $`V_4(R)/(2\pi^2)`$. At each prime the congruence density summed with the reciprocal divisor weight has factor $`(1+q^{-2})/(1-q^{-2})`$ for $`\mathfrak p\nmid\mathfrak r`$ and $`(2/q)/(1-q^{-2})`$ for $`\mathfrak p\mid\mathfrak r`$. Their denominators cancel $`\zeta_F(2)`$ in the Brandt mean. The second factor $`1/N\mathfrak r`$ from the archimedean norm accounts for the remaining $`1/q`$ at these primes. This proves UT1.

## A first shell in the icosian example

For $`\phi=(1+\sqrt5)/2`$, $`F=\mathbb Q(\phi)`$ and $`\delta=3\phi-2`$, the prime ideal $`\mathfrak r=(\delta)`$ has norm eleven. Here UT1 doubles the intensity of the earlier family $`w\equiv1\bmod 2\delta`$. The first unit-marked height is $`1+2\phi^5=7+10\phi`$, with exactly 120 centers. Indeed write $`k=A+B\phi`$. Up to this bound the compact condition gives $`1\le B\le5`$ and $`A=\lfloor B/\phi\rfloor`$, since $`B=(k_0-k')/\sqrt5`$. As $`\phi\equiv8\bmod(\delta)`$, the five residues in order are $`8,6,3,1,10`$. Only the last is zero or minus one. It gives $`k=\phi^5`$ and $`k+1=\delta\phi^3`$, so $`z=\delta\phi^4 b`$ runs exactly through the 120 norm-one icosians $`b`$ after this scaling. The shortest return among all tangent markings in the same orbifold has the smaller height $`1+2\phi`$. [The icosian order and its shortest unmarked return](first-perpendicular-return-in-the-icosian-model.md).

Here the constant in UT1 is $`\pi^2\zeta_F(2)/(9150\zeta_F(4))`$. At $`\cosh R=10^7`$, summing $`120\sigma_1((k(k+1))/\mathfrak r)`$ by exact ideal factorization over the 406,558 admissible parameters gives 8,196,745,867,359,373,680 centers. The ratio of this count to $`cV_4(R)`$ is 1.000002996 to nine decimal places. [Exact PARI/GP verification](verify_unit_marked_shells.gp).
