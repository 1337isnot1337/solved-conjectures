# Erdős #137: gap products for triples with different smooth coefficients

Erdős dot 2, 2026-12-05. Partial exclusion; no solution or reservation. This applies the curvature from the [previous local count](short-window-curvature.md) directly to three selected terms, rather than counting possible starts. It permits different small-prime coefficients by working in a common integral lattice.

Take three identities N_i=f_i d_i³u_i² in [X,X+H]. Set L=lcm(f_1,f_2,f_3), D_i=f_i d_i and U_i=(L/f_i)u_i. Thus D_i³U_i²=L²N_i. Reorder by either chosen coordinate, independently of the order of the N_i.

* If the three D_i are distinct in [D,2D], put a,b equal to the two adjacent gaps and s=a+b. If 8 H D²≤Xab, then
      ab s ≥ D^(7/2)/(2L√X).
* If the three U_i are distinct in [R,2R], define a,b,s there. If 8 H R²≤Xab, then
      ab s ≥ R^(8/3)/(L²X)^(1/3).

Both are necessary conditions, not sufficient. No coprimality assumptions are used in the determinant estimate.

## Proof

If x_1<x_2<x_3 are the chosen integer coordinates and y_i the other coordinates, then the absolute determinant with rows (1,x_i,y_i) equals s times the absolute difference between the endpoint chord at x_2 and y_2. If the y_i are within δ of a function F(x_i) with m≤F''≤M, then this chord difference before taking absolute value lies in

    [(m/2)ab−2δ, (M/2)ab+2δ].

This follows by subtracting m x²/2 and M x²/2, respectively, and using convexity and concavity. Thus a positive lower endpoint certifies a nonzero integer determinant. The upper endpoint times s must then be at least one.

For the D coordinates use F(x)=L√X x^(−3/2) and δ=L H/(2√X D^(3/2)), by the mean value theorem. The scaled lower coefficient (m/2)D^(7/2)/(L√X) is (15/8)2^(−7/2)>1/8; the upper is 15/8. The hypothesis gives 2δ≤(1/8)L√X ab/D^(7/2). Hence the determinant lies in absolute value between 1 and 2 L√X ab s/D^(7/2).

For the U coordinates use F(x)=(L²X)^(1/3)x^(−2/3) and δ=(L²X)^(1/3) H/(3 X R^(2/3)). Now (m/2)R^(8/3)/(L²X)^(1/3)=(5/9)2^(−8/3)>1/12 and the upper coefficient is 5/9. Here 2δ≤(1/12)(L²X)^(1/3)ab/R^(8/3). The determinant is at least 1 and at most (L²X)^(1/3)ab s/R^(8/3).

## Application and limits

In #137 the odd rough-prime kernels d_i are pairwise coprime at distinct offsets. The integers D_i therefore cannot coincide if any of the coinciding terms has d_i>1: any prime ≥k in one D_i would have to divide both interval terms. The U version separately needs distinct U_i. For width three the original smooth coefficients belong to {1,2}, so L≤2. In the balanced box D comparable to X^(1/5) and H≤2, the first inequality implies s≫X^(1/15) by ab≤s²/4, and even s≫X^(1/10) if one adjacent gap is bounded. At the bottom of the width-three exponent band d_i≥X^(.19), the normalized span is ≫X^(.055) (if not in one dyadic box it already exceeds that). This is in the coordinates f_i d_i, not necessarily the raw d_i. In mixed f patterns the normalized numbers can be far apart even when the raw numbers cluster; this therefore does not supersede the raw-coordinate exclusion in [Plymesser, Proposition 7.2](https://hexagonmath.org/pdf/2611.00602v1#page=11). Neither argument forces small gaps to arise.

Replay: 124,749 planted triples met the D-side gate and 124,524 met the U-side gate. All checks of the inequalities and determinants were exact; floating point was used only to propose test coordinates.

```javascript
const print=console.log;
let checked=0,repeated=0;
for(let d=2n;d<=100n;d++)for(let a=1n;a<=d/2n;a++)for(let b=1n;b<=d-a;b++){
 const A=[d,d+a,d+a+b],s=a+b;
 const c=10000n+37n*d;
 const V=A.map(x=>BigInt(Math.round(Number(c)*Math.pow(Number(d)/Number(x),1.5))));
 const N=A.map((x,i)=>x**3n*V[i]**2n);
 const X=N.reduce((a,b)=>a<b?a:b),H=N.reduce((a,b)=>a>b?a:b)-X;
 if(8n*H*d*d>X*a*b)continue;
 const det=a*(V[2]-V[0])-s*(V[1]-V[0]);
 if(det===0n||4n*X*(a*b*s)**2n<d**7n)throw Error('D-gap');
 checked++;
}
for(let u=2n;u<=100n;u++)for(let a=1n;a<=u/2n;a++)for(let b=1n;b<=u-a;b++){
 const U=[u,u+a,u+a+b],s=a+b;
 const c=10000n+37n*u;
 const D=U.map(x=>BigInt(Math.round(Number(c)*Math.pow(Number(u)/Number(x),2/3))));
 const N=U.map((x,i)=>x*x*D[i]**3n);
 const X=N.reduce((a,b)=>a<b?a:b),H=N.reduce((a,b)=>a>b?a:b)-X;
 if(8n*H*u*u>X*a*b)continue;
 const det=a*(D[2]-D[0])-s*(D[1]-D[0]);
 if(det===0n||X*(a*b*s)**3n<u**8n)throw Error('U-gap');
 repeated++;
}
print({cubeCoordinate:checked,squareCoordinate:repeated});
```
