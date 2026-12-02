# Global second moments classify the first-order site interiors

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This continues the [global centroid estimate](global-centroid-spectrum.md) in the tight equal-population regular-polygon model. It permits arbitrary sharing of exact colors between branches and does not impose two-band hypotheses.

Consider a sequence of such models with $`N\to\infty`$, $`m`$ points at each site, $`n=Nm`$, displacement scale $`0<\rho\le1/(10N^2)`$, and $`\sigma/n\to0`$. After subtracting a common translation, regular radius/rotation corrections, and the even-$`N`$ alternating tangential correction from the normalized displacements, write $`x(p),u(p)`$ for the residual radial and tangential coordinates of $`p`$ at its site. Then for some $`\lambda\ge0`$ depending on the member of the sequence,
```math
 {\mathbb E}_{p}|x(p)|=o(1), \qquad
 {\mathbb E}_{p}|u(p)^2-\lambda^2|=o(1),
 \qquad |S|\lambda=o(1),
```
where $`S`$ is the coefficient of the normalized alternating correction (zero for odd $`N`$). All coordinate errors here are relative to the original scale $`\rho`$. If $`\lambda`$ stays bounded below, all but an $`o(1)`$ fraction of sites have two tangential layers at offsets $`\pm\lambda+o(1)`$, each containing a fraction $`1/2+o(1)`$ of their points. In that case $`S=o(1)`$. If $`\lambda=o(1)`$, the mean absolute residual displacement tends to zero with no claim that the alternating centroid correction vanishes.

## 1. Radial offsets already concentrate pointwise within sites

The centroid estimate supplies the corrections $`v,R,T,S`$; choose them by orthogonal projection as in its proof. They and all residual coordinates are uniformly bounded, since they involve only bounded original coordinates and finitely many Fourier coefficients. In particular the site means $`\bar x_i,\bar u_i`$ tend to zero in normalized RMS over sites.

Select one offset $`k`$ with $`k/N\in[1/8,1/4]`$ and global excess $`E_k=o(m)`$, possible by the ledger $`\sum E_k\le\sigma`$. In its paired bin all row means differ by $`o(\rho)`$, since the squared range is $`O(\rho)`$. For fixed site $`i`$, the row mean is the squared distance to the pooled receiver centroid plus a constant. This centroid differs by $`O(\rho)`$ from $`\cos(2\pi k/N)w_i`$. Expanding the difference for two pins in that site, dividing by $`\rho`$, and using $`1-\cos(2\pi k/N)\gtrsim1`$ proves $`|x(p)-x(p')|=o(1)`$ uniformly for all such pins: the quadratic errors are $`O(\rho)`$ after division. Along with the centroid bound this gives the asserted mean radial concentration.

## 2. Use shifts with no alternating phase change

For even $`N`$, take $`k`$ uniformly in the subgroup of even offsets; for odd $`N`$, take it uniformly in the whole group. Set $`\theta=2\pi k/N,\ s=\sin\theta`$, and $`M_i={\mathbb E}_{p\in A_i}u(p)^2`$. For each $`k\ne0`$ subtract the reference squared chord and $`4\rho(1-\cos\theta)R`$ from each squared distance and divide by $`\rho`$. Values remain uniformly bounded. By first-order expansion, the two branches have entries
```math
 2(1-\cos\theta)(x(p)+x(q))\ \pm\ 2s(u(q)-u(p)) + O(\rho),
```
with $`q`$ at $`i\pm k`$, respectively. Common translation cancels; common tangent and alternating tangent cancel for these offsets. At the antipode there is only one actual branch and $`s=0`$. The raw second moment of this scaled row is therefore
```math
 4s^2\left(u(p)^2+(M_{i+k}+M_{i-k})/2\right)
```
up to an error tending to zero in absolute mean over $`i,p,k`$. Indeed the radial terms have $`o(1)`$ mean absolute size, and the tangential cross terms are bounded by a constant times $`|\bar u_{i+k}|+|\bar u_{i-k}|`$. Boundedness of the scaled entries controls the error on squaring. The $`k=0`$ term may simply be defined to be zero throughout.

Two true second-moment rows of an unsigned offset differ by $`O(\min(1,E_k/m))`$ in scaled coordinates since the rows differ in at most $`E_k`$ exact labels on each side. Averaging this error over the chosen offsets still gives $`o(1)`$. In particular compare a pin row with the site average. Since $`{\mathbb E}_k s^2=1/2`$, the last expansion gives $`{\mathbb E}_p|u(p)^2-M_i|=o(1)`$. Comparing site averages with the global average at the same offset also gives
```math
 {\mathbb E}_{i,k}\left|s^2\big(F_i+(F_{i+k}+F_{i-k})/2\big)\right|=o(1),
 \qquad F_i=M_i-{\mathbb E}_{j}M_j .
```

Average the signed expression inside absolute values over $`k`$. On each shift coset its average is the operator
```math
 \mathcal L F=\tfrac12 F+\tfrac12 P_0F-\tfrac14 P_2F,
```
where $`P_0`$ averages on that coset, and $`P_2`$ projects to its two characters $`k\mapsto e^{\pm 2i(2\pi k/N)}`$ on the shift subgroup. This follows from $`s^2=\tfrac12-\tfrac12\cos(2\theta)`$; for large $`N`$ the two characters are distinct and nonconstant. $`\mathcal L`$ has eigenvalues $`1,1/4,1/2`$ on $`P_0,P_2,I-P_0-P_2`$, respectively. Its inverse is bounded in normalized $`L^1`$ uniformly, since $`P_0`$ has $`L^1`$-operator norm one and $`P_2`$ at most two (each character projector has norm at most one). Thus $`{\mathbb E}|F|=o(1)`$. Taking $`\lambda^2={\mathbb E}_i M_i`$ proves the two-layer squared-coordinate assertion, including agreement between the two parity classes.

## 3. A nontrivial split excludes the alternating correction

For even $`N`$ repeat the within-site centered second-moment comparison with odd offsets. The Taylor expression now has $`u(p)`$ replaced by $`u(p)+2S(-1)^i`$: each receiver tangential correction is the opposite parity of the pin's correction. All mean error estimates stay valid by boundedness and uniformity over these offsets; the average of $`s^2`$ on this coset is again $`1/2`$ for large $`N`$. Consequently, subtracting the site mean of the squared shifted pin variable gives
```math
 {\mathbb E}_p\big|u(p)^2-M_i+4S(-1)^i(u(p)-\bar u_i)\big|=o(1).
```
The preceding unshifted comparison then implies $`|S|{\mathbb E}_p|u(p)-\bar u_i|=o(1)`$. But $`{\mathbb E}_p\big||u(p)|-\lambda\big|=o(1)`$, by the square-root inequality applied to the squared-coordinate conclusion, and $`\mathbb E_i|\bar u_i|=o(1)`$. Hence $`|S|\lambda=o(1)`$.

When $`\lambda`$ is bounded below, the squared-coordinate result puts almost all points near one of the two levels, by Markov's inequality. At almost all sites the fraction of exceptions and $`|\bar u_i|`$ are both $`o(1)`$ (choose thresholds tending to zero slowly). The vanishing site mean, boundedness of all coordinates, and $`\lambda\gtrsim1`$ give the two population proportions. This proves the proposition.

## Scope

The surviving first-order possibilities are effectively one tiny core at each already-aligned site, or a balanced common dimer profile on a regular ring. There is no claim of exact regularity or of such a site decomposition for general configurations. If the distance ledger persists under a binary recentering, one could try to iterate at a smaller scale; this needs a new argument because labels shared between different refined bins need not stay separated. This does not resolve #657.
