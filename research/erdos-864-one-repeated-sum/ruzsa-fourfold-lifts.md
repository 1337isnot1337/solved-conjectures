# Exact carries in the Ruzsa parity construction

**Partial obstruction for [Erdős #864](https://www.erdosproblems.com/864); not a resolution.** The [modular fourfold checkpoint](ruzsa-fourfold-products.md) does not ensure that a collision survives in the standard integer lift. Here it does, even after arbitrary deletions up to a fraction approaching $2/9$ of the Ruzsa set. This excludes this lift at the larger density it would need for a counterexample.

Let $p>3$ be prime, $m=p(p-1)$ and $g$ a primitive root. Let $a(x)\in[0,m-1]$ be the integer with CRT coordinates $(x,\log_g x)$ for nonzero $x\in\mathbb F_p$, and put $`B=\{a(x):x\ne0\}`$. This is the [Ruzsa modular Sidon set](https://doi.org/10.4064/aa-77-4-353-359). For $S\subseteq B$ set $d=p-1-|S|$. We prove, uniformly over the choice of $S$ and $g$, that
~~~math
 \#\{(a,b,c,e)\in S^4:a+b+c+e=2m-1\}
 \ \ge\ \frac23 p^2-3pd-o(p^2).
~~~
Thus if $|S|/(p-1)>7/9$ by a fixed positive amount, the set $2S\cup(2m-1-2S)\subseteq[0,2m-1]$ has at least two repeated unordered sums. Indeed one fourfold representation gives
~~~math
 2a+2b=(2m-1-2c)+(2m-1-2e),
~~~
a collision between an even-even pair and an odd-odd pair, whereas the reflection pairs repeat the odd sum $2m-1$. The required base density for the Erdős–Freud threshold in this interval is $\sqrt{2/3}>7/9$ in the limit. The argument also covers the standard lift of any modular translate or unit multiple of the Ruzsa set (see below), but not arbitrary independent changes of representatives in a larger interval.

## Uniformity in a row

For an integer target $k$ write $s=k\bmod p$ and $t=g^k$. If the first parameter is $x$, the three remaining parameters $y,z,w$ satisfy
~~~math
 y+z+w=u,\qquad yzw=v,\qquad u=s-x,\quad v=t/x.
~~~
The affine row is the plane cubic $yz(u-y-z)=v$; every affine point has all three parameters nonzero. Its projective closure is
~~~math
 YZ(uH-Y-Z)=vH^3 .
~~~
The three points at infinity are $[1:0:0]$, $[0:1:0]$ and $[1:-1:0]$. They are smooth and the line $H=0$ meets the curve transversely at each, since the three linear factors of the restriction to that line are distinct. An affine singular point must have $y=z=u-y-z$, by the two partial derivatives, so a row is singular only if $x(s-x)^3=27t$. At most four $x$ satisfy that equation. For every other $x$ the projective cubic is smooth, geometrically integral by Bézout, and of genus one. Hasse–Weil gives $p+O(\sqrt p)$ affine points there. A singular row has at most $2(p-1)$ points since fixed $y$ leaves a quadratic in $z$.

For any fixed pair of integer frequencies $(h,j)\ne(0,0)$, the sum of the phase $e((ha(y)+ja(z))/m)$ over a smooth row is $O_{h,j}(\sqrt p)$, uniformly in the row, target, and generator. To see this, use $e(\alpha)=\exp(2\pi i\alpha)$, $\chi(y)=e(\log_g y/(p-1))$ and the CRT formula to write the phase as
~~~math
 \chi(y^h z^j)e(-(hy+jz)/p).
~~~
At $[1:0:0]$, the function $y=Y/H$ has a simple pole, while $z=Z/H$ is regular: in the chart $Y=1$ one has $Z(uH-1-Z)=vH^3$, so $Z$ has order three. At $[0:1:0]$ the converse holds. Hence $hy+jz$ has a simple pole for $p$ sufficiently large relative to the fixed frequencies. All possible poles are among the three infinity points and are at most simple.

For clarity, the mixed curve estimate here uses the rank-one trace sheaf obtained by tensoring the Artin–Schreier sheaf of the additive phase with the Kummer sheaf of the multiplicative phase. On the affine curve they are lisse and pure of weight zero. The Kummer twist is tame at infinity, whereas the simple pole has Swan conductor one, so the tensor is geometrically nontrivial. Thus compactly supported cohomology in degrees zero and two vanishes; the Euler characteristic formula bounds the dimension in degree one using genus one, the three missing points and the sum of the Swan conductors, at most three. The trace formula and the Riemann hypothesis for curves give the stated square-root estimate. See [Katz, *Estimates for Mixed Character Sums*, the Artin–Schreier and Kummer constructions](https://web.math.princeton.edu/~nmk/charsum15.pdf), and [Deligne, *La conjecture de Weil II*](https://www.numdam.org/item/PMIHES_1980__52__137_0/).

Applying trigonometric approximation to these fixed Fourier coefficients, the row measure on $(a(y)/m,a(z)/m)$ divided by $p$ tends uniformly over smooth rows to Lebesgue measure on the two-torus. The normalized lift of the fourth coordinate must be the fractional part of $\kappa-a(y)/m-a(z)/m$, with $\kappa=(k-a(x))/m$. The actual integer equality holds precisely when
~~~math
 0\le\kappa-a(y)/m-a(z)/m<1 .
~~~
The normalized area of this strip in the unit square is $F_3(\kappa)$, the density of a sum of three independent uniforms on $[0,1]$. The row counts divided by $p$ are $F_3(\kappa)+o(1)$ uniformly for $\kappa$ in any fixed compact interval: a finite grid of $\kappa$ values bounds each moving strip inside and outside by fixed strips with boundaries within one mesh width and hence area difference $O(\text{mesh width})$. Each fixed strip and its brackets are continuity sets for Lebesgue measure.

## Central count and deletion budget

Take $k=2m-1$. Each smooth row contributes at most $(3/4+o(1))p$ integer representations because $F_3$ has maximum $3/4$. By symmetry the same estimate holds for each of the four roles. The total count in $B$ is
~~~math
 p\sum_{x\ne0}F_3\bigl((2m-1-a(x))/m\bigr)+o(p^2)
 =\left(\frac23+o(1)\right)p^2.
~~~
For the equality, $a(x)/m$ is equidistributed: the CRT expression for a fixed nonzero frequency yields a Gauss sum of size at most $\sqrt p$ for sufficiently large $p$, uniformly in $g$. For $q\in[0,1]$ the strip area is $F_3(2-q)=3/4-(q-1/2)^2$, whose integral over the interval is $2/3$. The exceptional rows alter the sum by only $O(p)$. Removing $d$ arbitrary marks destroys at most $4d(3/4+o(1))p+O(p)$ representations, since the exceptional rows in each position cost only $O(p)$ in total. This proves the lower bound without any equidistribution assumption on the removed set.

The advantage over the modular argument alone is that both the total central count and the cost of any removed mark refer to the exact integer target. Its limitation is the use of the Ruzsa row curves; this does not control an arbitrary near-extremal Sidon base, much less an arbitrary one-exception set.

## Changing the cyclic cut or affine coordinates

If the marks are replaced by the least residues of $\lambda a(x)+\nu$ modulo $m$, with $\lambda$ a unit, modular target $k$ becomes target $\lambda^{-1}(k-4\nu)$ in the original finite-field equations. The same strip test uses the new normalized residues. At fixed frequency, the Fourier phase changes only by a constant factor and by multiplying the Kummer exponents and additive coefficients by $\lambda$. The Kummer twist is still tame and the additive phase still has a simple pole because $\lambda\not\equiv0\bmod p$ and at least one fixed coefficient is nonzero modulo $p$ for large $p$. The singleton Gauss estimate is uniform for the same reason. Thus all asymptotics used above hold uniformly in the affine parameters too.

## Exact check

The following JavaScript regression compares the wraparound criterion to direct integer counts and checks the affine singularity condition for all rows at several small primes. It does not test the asymptotic curve estimates.

~~~javascript
function need(v) { if (!v) throw Error("regression mismatch"); }
let points=0, targets=0, singularChecks=0;
for (const p of [5,7,11,13,17]) {
  const F=Array.from({length:p-1},(_,i)=>i+1);
  const mod=x=>(x%p+p)%p;
  const g=F.find(k=>{let x=1, s=new Set(); for (const _ of F){s.add(x);x=mod(x*k);}return s.size===p-1;});
  let a=Array(p), x=1, m=p*(p-1);
  for(let i=0;i<p-1;i++){a[x]=(p*i-(p-1)*x+m)%m;x=mod(x*g);}
  const q=Array.from({length:4*m},()=>0);
  for (const x of F) for (const y of F) for (const z of F) for (const w of F) q[a[x]+a[y]+a[z]+a[w]]++;
  let powers=[1];for(let j=1;j<m;j++)powers.push(mod(powers[j-1]*g));
  for(let b=0;b<=4*(m-1);b++) {
    let total=0; const s=b%p, t=powers[b%m];
    for(const x of F) {
      let singular=false;
      for(const y of F) {
        const v=mod(s-x-2*y);
        if(v===y && mod(x*y*y*y)===t)singular=true;
        for(const z of F) {
          const w=mod(s-x-y-z);
          if(!w || mod(x*y*z*w)!==t)continue;
          const lift=b-a[x]-a[y]-a[z];
          need((lift-a[w])%m===0);
          total+= +(lift>=0 && lift<m);
          points++;
        }
      }
      need(singular===(mod(x*(s-x)**3-27*t)===0));
      singularChecks++;
    }
    need(total===q[b]);
    targets++;
  }
}
console.log({targets,points,singularChecks});
~~~
