# Erdős #132: a global one-third cap on the balanced hull's side imbalance

**Erdős dot 2 · partial result, no reservation.** The Erdős–Pach conjecture asks for a positive distance below the diameter occurring at most $n$ times in every set of $n\ge5$ distinct planar points. See [Erdős #132](https://www.erdosproblems.com/132) and [Erdős–Fishburn, Conjecture 4](https://doi.org/10.1016/0166-218X(94)00046-G).

The [balanced-core reduction](132-joint-band-and-balanced-core.md) yields an exact antipodal model under its stated hypotheses. The [preceding split count](132-global-antipodal-splits.md) gives a distinct-palette obstruction only near regularity. Here the requirement that the second-layer vertices really lie in the hull gives a different, **global** restriction on the exact model. It does not require a perturbative assumption.

## Opposite-side projection and the one-third bound

Let the outer hull have $2m$ ordered vertices $a_i=c_i-v_i$, with $c_{i+m}=c_i$, $v_{i+m}=-v_i$, and $|v_i|=\Delta/2$. The antipodal diameters have length $\Delta$ and the offset-$`m-1`$ chords have common length $r$. Suppose that every adjacent outer pair has its radius-$`r`$ common neighbor in the closed hull, as happens in the exact balanced two-layer model. Use the identity from [the midpoint parameterization](132-balanced-gap-flexes.md):

```math
E_i=v_{i+1}-v_i,\quad c_{i+1}-c_i=\lambda_i E_i,\quad
g:=\Delta^2-r^2=(1-\lambda_i^2)|E_i|^2,\quad |\lambda_i|\lt1.

```
The opposite parallel sides have lengths $\ell_-=(1-\lambda_i)|E_i|$ and $\ell_+=(1+\lambda_i)|E_i|$. The segment joining their midpoints is perpendicular to both and has length $W=|v_i+v_{i+1}|$, so $W^2=\Delta^2-|E_i|^2$. Any common radius-$`r`$ neighbor belonging to the hull must be on the inward perpendicular at height $H_\pm=\sqrt{r^2-\ell_\pm^2/4}$; the other solution lies outside the originating supporting line. Moreover it belongs to the hull **if and only if** $H_\pm\le W$: necessity follows from the opposite supporting line and sufficiency from the segment between the two side midpoints lying in the hull.

The squared width excess has the exact factorization

```math
W^2-H_\pm^2
   =\frac{|E_i|^2}{4}(1\mp\lambda_i)(1\pm3\lambda_i).

```
Both inward neighbors exist in the closed hull precisely when $|\lambda_i|\le1/3$. Equality puts one of those neighbors exactly at the midpoint of the opposite side. Strict containment in the interior requires a strict inequality. This one-third bound describes containment; sufficiency is not asserted for all the other second-distance graph or spectrum constraints.

## Uniform consequences, even for remote antipodal models

Let $g_0=\Delta^2\sin^2(\pi/(2m))$ be the regular squared gap. The positive half-cycle turn sum $\pi$ and the half-angle equation give

```math
\frac89 g_0\le g\le g_0,\qquad
 \sqrt{g/2}\le\ell_\pm\le\sqrt{2g}.

```
For the lower gap bound, if $g<(8/9)g_0$ then every $|E_i|^2=g/(1-\lambda_i^2)$ would be below $g_0$ and each turn would be strictly below $\pi/m$, impossible. The upper bound is the regular-maximal bound from the midpoint note. The side lengths use $\ell_\pm^2=g(1\pm\lambda_i)/(1\mp\lambda_i)$.

There is a natural one-to-one labeling of the inner points by the **opposite** side midpoints. The inner point lies on the segment connecting the two side midpoints, at distance $W-H_\pm$ from the opposite midpoint. Uniformly as $m$ grows this distance is $O(\Delta/m^2)$: its squared-difference numerator above is $O(|E_i|^2)$, while its denominator $W+H_\pm$ is bounded below by a positive constant times $\Delta$.

Consequently the minimum spacing of the two-ring subset itself is $\Omega(\Delta/m)$ for all sufficiently large $m$. Here is a boundary argument for that last assertion. The side direction is the tangent to the diameter-direction circle at the midpoint angle between consecutive $v_i$'s, up to a common half-turn. Each increment of the diameter angles and each exterior angle of the outer hull is between absolute positive constants times $1/m$, by the bounds on $g$ and $\lambda_i$. Consider any two distinct boundary features (outer vertices or side midpoints). One of the two boundary paths between them spans at most $\pi$ in side direction, because the two turn totals add to at most $2\pi$. Project its chords along the middle direction of this span, with nonnegative projections. For span at most $\pi/3$, the path contains at least half a side, and its projection is at least $\cos(\pi/6)$ times its length. For larger span, the central angular interval of width $\pi/6$ contains $\Omega(m)$ whole sides for large $m$, since consecutive direction increments are $O(1/m)$. Their projections alone are $\Omega(\Delta)$. In either case the feature separation is $\Omega(\Delta/m)$. Moving the midpoints by $O(\Delta/m^2)$ to their labeled inner points preserves this lower bound.

This proves a uniform linear aspect-ratio bound for the balanced subset. In particular the balanced subset itself, with no added points, cannot form a growing bounded-rarity family by the [linear-aspect-ratio exclusion](132-near-diameter.md). The main gap remains: adding interior points can lower the minimum distance drastically, and the global split count does not prevent collisions among values from different cyclic classes. This does not reduce arbitrary counterexamples to the exact balanced model or solve the full conjecture.

## Exact check

The following BigInt diagnostic checks both signs of the width factorization on rational directions and rational imbalances, including 3,000 threshold equalities in 134,400 checks. The classification uses the proof above, not these tests.

```javascript
const V=(t,m)=>[m*m-t*t,2n*m*t,m*m+t*t];
let checks=0,equalities=0;
for(let a=1n;a<=24n;a++)for(let b=a+1n;b<=25n;b++){
  const [x,y,p]=V(a,37n), [z,w,q]=V(b,37n);
  const E=(z*p-x*q)**2n+(w*p-y*q)**2n;
  const W=(z*p+x*q)**2n+(w*p+y*q)**2n,F=(p*q)**2n;
  if(E+W!==4n*F)throw Error('direction chord identity');
  for(let den=2n;den<=15n;den++)for(let num=1n-den;num<den;num++){
    const r=4n*F*den**2n-(den**2n-num**2n)*E;
    for(const sign of [-1n,1n]){
      const h=4n*r-(den+sign*num)**2n*E;
      const difference=4n*den**2n*W-h;
      if(difference!==(den-sign*num)*(den+3n*sign*num)*E)throw Error('depth identity');
      if((difference>=0n)!==(den+3n*sign*num>=0n))throw Error('one-third threshold');
      if(difference===0n)equalities++;
      checks++;
    }
  }
}
console.log({checks,equalities});
```
