# A fixed high-cusp band captures energy of the joint period operator

Let $`F`$ range over Salem trace fields of even degree $`d`$ with fixed measure ceiling $`B`$, absolute discriminant $`D`$ and $`D^{1/d}\to\infty`$. Use the quaternion algebra split at every finite place, the original unweighted joint synthesis $`\mathcal T`$ and its Petersson probability norm. Write $`U(z)`$ for the maximal normalized rational-line height, pulled back to the actual finite quotient. There are absolute constants $`0<a<\beta_*<b`$, with $`\beta_*=\exp(1-\gamma)/(4\pi)`$, such that the single band
```math
 \Omega=\{z:Da^d\lt U(z)\lt Db^d\}
```
has the following properties. Fix $`0<t<1`$. For all sufficiently large degrees, every unit input $`w`$ with $`\|\mathcal Tw\|^2\ge t^d\|\mathcal T\|^2`$ satisfies
```math
 \int_\Omega |\mathcal T w|^2\,d\mu
       \ge c_{B,t}^d\|\mathcal T w\|^2 .
```
The trace intensity of the quaternion genus-mean inputs has at least $`c_B^d`$ of its total energy in the same band. With $`G=hL\mathcal T^*\mathcal T`$ and $`G_\Omega=hL\mathcal T^*1_\Omega\mathcal T`$, the full joint estimate gives
```math
 G_\Omega\preceq G\preceq C_{B,t}^dG_\Omega+t^d\|G\|I .
```
Indeed the energy bound applies above the specified threshold, and the last term alone controls every unit input below it. This form comparison requires no invariance of a singular subspace under restriction to the band.

## Getting actual energy into the band

Write $`f=\mathcal T w=f_{\rm m}+f_{\rm c}`$ for the mean and centered outputs. The centered squared norm divided by the full squared operator norm is at most $`D^{-1/2+o_B(1)}`$. Thus $`\|f_{\rm c}\|/\|f\|\le t^{-d/2}D^{-1/4+o_B(1)}`$ is smaller than any fixed positive constant to the degree. In particular $`\|f_{\rm m}\|\ge\|f\|/2`$ eventually. The mean input has norm at most one; normalizing it therefore gives a mean output of scaled squared norm at least $`t^d\Lambda_0/4`$, where $`\Lambda_0`$ is the first-frequency mass and $`hL\|\mathcal T\|^2\ge\Lambda_0`$. [Joint decomposition and centered bound GET4–GET6](global-eigenvalue-tail-of-the-genus-mean.md#the-full-joint-operator).

For the mean output let $`q(v)`$ be its cumulative physical Fourier row weight up to normalized frequency $`v`$, divided by its total energy. It is unchanged by rescaling the input. The common frequency denominator satisfies $`D\le Q\le C_B^dD`$, and each row frequency $`x`$ is at least $`1/Q`$. Applying EGM8 to the normalized mean input gives a threshold $`1/Q\le v\le D^{-1/2}`$ with $`q(v)\ge c_{B,t}^d\sqrt{Dv}`$. The additive one in EGM8 and a factor of two in selecting the supremum are absorbed since $`D^{1/d}\to\infty`$. HB3 gives $`q(v)\le C^d(1+v)`$. Hence
```math
 v\le C_{B,t}^d/D,\qquad q(v)\ge c_{B,t}'{}^d .
```
For the genus-mean trace take $`v=1/D`$: the first-frequency trace lower bound and the full genus-mean trace upper bound give $`q(1/D)\ge c_B^d`$. [One-input estimate EGM8 and trace comparison EGM1](global-genus-mean-mass-from-eisenstein-unfolding.md). [Physical frequency denominator and trace rows LGM7](critical-low-frequency-mass-of-the-genus-mean.md).

For every retained row, $`s=(Dx)^{1/d}`$ consequently belongs to a fixed compact subinterval of $`(0,\infty)`$. In the horizontal Parseval identity HB3 the product of $`d`$ independent gamma variables of shape two and rate $`4\pi`$ equals $`xy`$, with $`y`$ the normalized chart height. Each individual variable lies in $`(sa,sb)`$ with probability at least a fixed $`p_{B,t}>0`$: the gamma density is strictly positive and $`s`$ ranges over that compact interval. The joint event puts $`y`$ in $`(Da^d,Db^d)`$ with probability at least $`p_{B,t}^d`$. This argument holds for any fixed $`0<a<b`$. The band is above one eventually, where two rational-line charts cannot overlap. Thus its unfolded energy is exactly the energy on $`\Omega`$. Summing the positive retained row weights proves the required band fraction for the mean output and for the genus-mean trace. For the joint input use $`\|1_\Omega f\|\ge\|1_\Omega f_{\rm m}\|-\|f_{\rm c}\|`$ and the preceding centered bound. The trace assertion uses only the genus-mean trace comparison and does not give a full joint trace bound. [Gamma law and cumulative bound HB3](horizontal-concentration-on-the-critical-height-bands.md#the-upper-band-selects-finitely-many-actual-fourier-rows).

## How many other lines meet this energy?

Put $`u=(\pi/4)^d/D`$, and let $`C_u`$ count rational lines of normalized height at least $`u`$. At $`\beta=(y/D)^{1/d}=\beta_*`$ the CM5 lower-bound base is greater than $`1.46`$. Choose $`a,b`$ sufficiently close to $`\beta_*`$ that this continuous base stays strictly above $`1.4`$ on $`[a,b]`$. CM2 and CM5 then give, at every point of $`\Omega`$ and uniformly in the cusp, at least $`1.4^d\sqrt D`$ **other** lines of unit relative determinant ideal and at most $`C^d\sqrt D`$ lines in total. At the higher threshold $`1/(Da^d)`$ only the maximal line remains: its height $`y>Da^d>1`$ and every other line has height at most $`1/y`$ by CM3. [Determinant formula and pointwise bounds CM2–CM5](cusp-multiplicity-on-the-period-energy.md).

Let $`e`$ be either of the stated intensities, with total energy $`\bar e`$. For every fixed $`p>0`$, the whole-quotient moment and its band contribution satisfy
```math
 \frac1{\bar e}\int C_u^p e\,d\mu
 \ \ge\ \frac1{\bar e}\int_\Omega C_u^p e\,d\mu
 \ \ge\ c_{B,t,p}^d D^{p/2},\qquad
 \int_\Omega C_u^p e\,d\mu\le C_p^dD^{p/2}\int_\Omega e\,d\mu .
```
For the genus-mean trace the lower constant is independent of $`t`$. The upper estimate here concerns the band. These bounds count rational lines at the period energy and leave the Salem gap open.
